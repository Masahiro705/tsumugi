# 旧 API からの移行

過去の証明を一段ずつ移すには `import Tsumugi.Compat` を追加する。必要な分野だけ
`Tsumugi.Compat.Linear`、`Tsumugi.Compat.RCLike`、`Tsumugi.Compat.ZF`
から選んでもよい。新しい定義は通常の入口から引き続き使える。
暗黙の型変換、論理原理のインスタンス、全体に効く書き換え規則は追加しない。

| 旧コードが利用した性質 | 既存の証明を生かす変更 | 新しく書く場合 |
| --- | --- | --- |
| [線形独立を先頭から調べる定義](https://github.com/Masahiro705/tsumugi/tree/f4a63e4334746da73a12c5285cd9cc3b53ee2714) | 環上で `have old := Compat.LinearIndependent.ofCurrent h` と置き、`old.1` などを使う | 半環にも通用する係数の一意性を使う |
| [同次元の単射・全射の同値に渡していた排中律](https://github.com/Masahiro705/tsumugi/tree/be3db8af8df91c6b2c5e5ce568e64fee1dcd13f0) | 定理名に `_withEM` を足せば `em hv hw` の順も `(em := em)` も保てる | `f.injective_iff_surjective_of_dimension_eq hv hw` と書き、他で不要なら `em` を外す |
| [実型と複素型の選言](https://github.com/Masahiro705/tsumugi/tree/742fa1bf507f890ec34277688f2355703d747fbe) | `.inl hr`、`.inr ⟨i, hi⟩`、`h.elim` は import で使える。パターン分解は `Compat.IsRCLike.ofCurrent h` に行う | 虚方向の積で議論し、場合分けが必要な場所で `IsRCLike.classification` を使う |
| [論理を第一フィールドに持つ ZF](https://github.com/Masahiro705/tsumugi/tree/982f8c84731e49be73eb9e83dd91e6a8fa28ae48) | 旧レコードには `Compat.ZF E M` と型を付け、利用箇所で `z.toCurrent` を渡す | 構築時の `logic` は省く。既存の読み出し `z.logic` はそのまま通る |

## 変換の境界

三つの命題にはそれぞれ `ofCurrent`、`toCurrent`、`iff_current` がある。
これらの同値に追加公理は要らない。ただし、命題の同値から定義上の等しさは得られない。
旧コードの `rfl` や分解を残したい箇所でのみ、旧表示を指定する。

```lean
import Tsumugi.Compat
open Tsumugi Tsumugi.RCLike Tsumugi.SetTheory

example {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (xs : List V) :
    Compat.LinearIndependent K xs ↔ LinearIndependent K xs :=
  Compat.LinearIndependent.iff_current

example {R K : Type} [CommRing R] [CommRing K] {s : ScalarMap R K}
    (h : IsRCLike s) : Function.Injective s := by
  rcases Compat.IsRCLike.ofCurrent h with hr | ⟨_, hc⟩
  · exact hr.injective
  · exact hc.injective

example {U : Type} {E : MembershipRel U} {M : Class U} (z : Compat.ZF E M) :
    ZF E M := z.toCurrent
```

逐次条件と係数の一意性を結ぶ証明には引き算を使う。一般の半環へのこの変換は提供していない。
また `_withEM` は証明に使わない引数を旧形式で受け取る。仮定の監査にはその `EM` が現れる。
移行後に引数を外せたかは [旧形式のテスト](../TsumugiTest/Compatibility.lean) と同じ方法で検査できる。

## 部分列の計算を使った証明

`Listing.selections` は順序と重複を含めて以前と同じ結果を返す。
一般の `x :: xs` と `k+1` で再帰式を展開していた箇所は、`rfl` や自動生成された等式の代わりに
`rw [Listing.selections_cons]` を使う。ゼロ個と空リストの式は
`selections_zero` と `selections_nil` で固定した。
`subgroups` を旧実装に展開するには `subgroups_eq_spec`、`sylow` については
`sylow_eq_head?` を使う。[探索順の証明と計算量](Group.ja.md)も参照。

## 更新するとき

公開名、引数順、レコードの構築、パターン分解のいずれかが変わる場合、
変更前の呼び出しを小さな例にし、移行方法と一緒に残す。
型を両側から確認し、必要な仮定と証明が依存する公理を区別する。
