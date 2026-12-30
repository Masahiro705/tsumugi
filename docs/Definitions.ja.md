# 定義域・添字・引数順を決める

[入門](Guide.ja.md) · [部分写像](../Tsumugi/Data/PartialMap.lean) · [境界例](../TsumugiTest/PartialMap.lean) · [公理の監査](Tactics.ja.md)

## 1. 答えが 0 の場合と、答えが定義されない場合

自然数の商を例にする。$0$ を $3$ で割った商は $0$。$8$ を $0$ で割った商は、この例では定義しない。両方を使うプログラムで答えの有無を区別できるようにする。

```lean
import Tsumugi.Data.PartialMap
open Tsumugi

def quotient : PartialMap (Nat × Nat) Nat where
  Defined p := 0 < p.2
  eval p _ := p.1 / p.2

example : quotient.eval (8, 3) (Nat.zero_lt_succ 2) = 2 := rfl

example (n : Nat) : ¬ ∃ y, quotient.Graph (n, 0) y :=
  fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h

local instance (p : Nat × Nat) : Decidable (quotient.Defined p) :=
  inferInstanceAs (Decidable (0 < p.2))

example : quotient.value? (0, 3) = some 0 := rfl
example : quotient.value? (8, 0) = none := rfl
```

| 手元にある情報 | 使う表現 | 保証 |
| --- | --- | --- |
| 入力と出力の候補 | `f.Graph x y` | $x$ が定義域に入り、値が $y$ である |
| 定義域に入る証明 `h` | `f.eval x h` | 値を直接返す。`graph_eval` が仕様を与える |
| その点での定義域の判定 | `f.value? x` | `some y` とグラフ所属が同値。`none` と定義域外が同値 |
| 関係 `R` と一意選択 `uc` | `PartialMap.ofUnique R uc` | 解がちょうど一つある入力で値を返す |

`PartialMap` 自体は一意選択も判定手続きも要求しない。解なしと多価性を区別したい場合は、元の関係 `R` とその解の個数についての命題を残す。合成した部分写像の定義域には、途中の計算も成功するという条件が入る。

```lean
import Tsumugi.Data.PartialMap
open Tsumugi
universe u v w

example {α : Type u} {β : Type v} {γ : Type w}
    (f : PartialMap α β) (g : PartialMap β γ) (x : α) (z : γ) :
    (g.comp f).Graph x z ↔ ∃ y, f.Graph x y ∧ g.Graph y z :=
  f.graph_comp g x z

example {α : Type u} {β : Type v} (f : PartialMap α β) (x : α)
    [Decidable (f.Defined x)] : f.value? x = none ↔ ¬ f.Defined x :=
  f.value?_eq_none_iff x
```

全域への拡張が数学的に便利なら、拡張の規約が分かる名前を付け、元の定義域で値が一致することを示す。例えば既定値を使う関数なら `valueOr` のように呼び出し側から既定値を受け取る設計が考えられる。

### 商と余りを同時に求める

[Division.lean](../Tsumugi/Data/Division.lean) の `natDivMod?` と `intDivMod?` は商と余りの組を返す。除数がゼロのとき、かつそのときに限り `none` になる。整数の場合は $a=bq+r$、$0≤r<|b|$ の規約を使う。例えば $-8=(-3)×3+1$ である。

```lean
import Tsumugi.Data.Division
open Tsumugi.Division

example : natDivMod? 0 3 = some (0, 0) := rfl
example : natDivMod? 8 0 = none := rfl
example : intDivMod? (-8) (-3) = some (3, 1) := rfl

example (a b : Int) : intDivMod? a b = none ↔ b = 0 :=
  intDivMod?_eq_none_iff a b

example (a b q r : Int) (h : intDivMod? a b = some (q,r)) :
    b ≠ 0 ∧ b*q + r = a ∧ 0 ≤ r ∧ r < (b.natAbs : Int) :=
  intDivMod_spec a b _ ((intDivMod?_eq_some_iff a b _).mp h)
```

`emod_lt_abs` は除数をその絶対値と符号に分け、正の除数についての補題を使う。Lean 4.37.1 で一般選択への依存が入る `Int.emod_lt` の使用を避け、依存公理を `propext` だけに抑えた。

### 割り切れる場合だけ値を求める

商と余りを求める操作と、整数の範囲で方程式 $bq=a$ を解く操作を区別する。
`natExactDiv?` と `intExactDiv?` は除数が非零で余りもゼロのときだけ値を返す。
$1/3$ は有理数としては定義されるが、自然数や整数の範囲では厳密な商は存在しない。
$0/3$ は正しく $0$ になり、$0/0$ は一意な答えがないので `none` になる。
定義域の証明が手元にあるときは、対応する部分写像の `eval` を使う。

```lean
import Tsumugi.Data.Division
open Tsumugi.Division

example : natExactDiv? 6 3 = some 2 := rfl
example : natExactDiv? 1 3 = none := rfl
example : natExactDiv? 0 3 = some 0 := rfl
example : natExactDiv? 0 0 = none := rfl
example : intExactDiv? (-8) 3 = none := rfl
example : intExactDiv? (-6) (-3) = some 2 := rfl

example (a b q : Int) : intExactDiv? a b = some q ↔ b ≠ 0 ∧ b*q = a :=
  intExactDiv?_eq_some_iff a b q

example (a b : Nat) : natExactDiv? a b = none ↔ b = 0 ∨ a % b ≠ 0 :=
  natExactDiv?_eq_none_iff a b
```

これらのAPIは通常の除算や剰余のインスタンスを変更しない。
計算関数の公理依存は空、グラフの仕様および `some`・`none` の同値定理は
Lean 4.37.1 では `propext` のみである。
これは現在の証明の依存関係であって、最小必要公理の主張ではない。

## 2. 同じ記号に複数の読み方があるとき

以下に解析での仕様例を挙げる。[実数と解析](Analysis.ja.md)では非負の平方根と、自然数順の部分和で定義した級数を実装している。一般の実指数の冪や複素対数の枝は今後の課題である。

- **冪と根。** 実数の立方根は $y^3=x$ の一意な実数解とする。$x=-8$ の答えは $-2$。正の実数を底とする実指数の冪、複素対数の枝を指定した冪とは、対象と成立条件をそれぞれ書く。有理指数では $1/3=2/6$ のような表示の違いで値が変わらないことも確認する。
- **無限和。** $\sum_{i=1}^{\infty}(-1)^{i+1}/i$ は $i=1$ から自然な順で取る部分和の極限を問う。有限部分集合全体を使う順序によらない和とは収束条件が異なる。どの極限を採るかを名前と型で表し、和が存在するという命題を先に用意する。自然数を 0 から動かす場合は第 $n$ 項を $(-1)^n/(n+1)$ と書ける。
- **空の場合。** データがないときも対象が定義できるなら、数学的に決めた値を明記する。[Baire 空間の符号](../Tsumugi/Topology/Baire.lean)では 0 本を $(1,0,0,\ldots)$ に符号化する。0 本の枝は入力の列を読まず、0 による除算や剰余も使わない。
- **量化の範囲。** $A⊆ℝ$ を判定するとき、$A$ の元をどこで動かすかを区別する。[内部モデル](InnerModels.ja.md)では `SubsetIn` と `Subset` の一致に推移性を使う。仮定を外したときの反例もテストする。

## 3. 引数の順序と名前

1. 数式に自然な順序がある場合はそれを保つ。`g.comp f` は $g∘f$ で、適用は $f$ が先になる。定義の前に代表的な呼び出し例を書き、ドット記法と通常の適用の両方を読む。
2. 同じ対象に対する操作を並べるときは、対象、入力、入力についての証明の順を基本にする。`f.eval x h` なら `h` の型は `f.Defined x` と分かる。出力から復元できる型引数は暗黙にできる。
3. 証明のための追加原理は、何に使うかが分かる位置に明示する。既に使われている API の引数順を変える場合は、従来の書き方から呼び出せる定理や移行例を用意する。
4. `_iff` は両方向、`_spec` は仕様、`_unique` は一意性を示す証明に使う。例として `Graph.exists_iff_acc` は再帰グラフの値が存在することと、その点での到達可能性 `Acc` を両方向に結ぶ。`Acc r x` は、$x$ の全ての先行点が再帰的に同じ条件を満たすという整礎性の局所条件である。

## 4. 仮定の強さをどう記録するか

証明に使った入力、完成した項が参照する公理定数、結論から逆に導ける条件を分ける。逆向きも証明できた場合は、どの範囲での同値かを示す。

| 定理 | 同値が成り立つ範囲 |
| --- | --- |
| [`Graph.exists_iff_acc`](../Tsumugi/Order/AccGraph.lean) | 指定した再帰グラフの値の存在と `Acc r x`。関係全体の整礎性や一意選択は不要 |
| [`determined_request_iff`](../Tsumugi/Game/CountableChoice.lean) | 一つの要求ゲームの決定性と、空の行の存在または二重否定つきの回答関数の存在 |
| [`Represented.power_iff`](../Tsumugi/SetTheory/Reflection.lean) | 外側の ZF と各段階の集合性のもとで、固定した内部対象の内部冪集合の存在と内部部分集合の有界性 |

公開時には通常例と境界例を用意し、型を明記した `example` と公理依存の検査を両方に使う。文書内の Lean 例も `sh scripts/check.sh` が個別にコンパイルする。
