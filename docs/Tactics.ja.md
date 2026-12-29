# どの原理を使った証明かを確かめる

[入門](Guide.ja.md) · [動作例](../TsumugiTest/Tactic.lean) · [依存が変わる例](../TsumugiTest/TacticBoundary.lean)

等式 $a=b$ と $b=c$ をつなぐとき、一般選択を仮定する理由はない。ところが Lean 4.37.1 の次の例では、同じ型に対して二つの異なる公理一覧が出る。

```lean
import Tsumugi.Tactic

theorem generalSearch {X : Type} (a b c : X) (h : a = b) (k : b = c) : a = c := by
  grind

theorem directChain {X : Type} (a b c : X) (_h : a = b) (_k : b = c) : a = c := by
  ts_chain

#tsumugi_audit generalSearch
#tsumugi_check generalSearch [propext, Classical.choice, Quot.sound]
#tsumugi_check directChain []
```

最初の証明には、自動化が使った補題を通じて一般選択が入る。後者は局所仮定を探し、ここでは `Eq.trans` でつなぐ。探索プログラム自体が何を使うかと、完成した証明項の検査に何が必要かは別の問いである。

## 1. 証明の候補を選ぶ

```lean
import Tsumugi.Tactic

theorem splitByDecision (P : Prop) [Decidable P] : P ∨ ¬ P := by
  first
  | ts_guard (exact Classical.em P)
  | ts_guard! (exact Decidable.em P)

#tsumugi_check splitByDecision []
```

`first` は最初に成功した枝を採る。ここでは最初の枝が数学的に正しい証明を作っても、`Classical.choice` に依存するため検査で失敗する。次の枝は与えられた判定を使って成功する。**各候補に検査を付ける**のが要点である。`first` 全体を一度だけ検査すると、検査失敗後に次の候補へ戻れない。

| 操作 | 何を調べるか |
| --- | --- |
| `ts_guard (証明)` | 今のゴールを一つ閉じる。型、項、そこから参照できる局所宣言の型と値をたどり、許す公理定数を `propext` と `Quot.sound` に限る |
| `ts_guard! (証明)` | 同じ範囲で公理定数を一つも許さない |
| `#tsumugi_check 名前` | 完成した宣言が共有部分の上限に収まるか検査する |
| `#tsumugi_check 名前 [公理名, …]` | 完成した宣言の依存集合が指定と一致するか検査する。順不同で、空なら `[]` |
| `#tsumugi_audit 名前` | 型と公理一覧を表示する。上限を超えた公理ごとに、型と本体のどの定数を経由したか、見える範囲で経路を一つ示す |

局所検査には範囲がある。たとえば外で `let bad := Classical.em P` と定義し、最後の一行だけを `ts_guard!` で閉じると、最後の行が `bad` を使わなくても外側の定義が宣言に残ることがある。局所仮定に値が見えない場合や、後から補助定理ができる場合もある。最後に完成した宣言を検査する。[実例](../TsumugiTest/TacticBoundary.lean)では、型の中に既に `Classical.choice` があるため `rfl` でも依存が残る場合も確認できる。別モジュールの本体が見えず経路を復元できないときも、公理一覧は Lean の `collectAxioms` で取得する。

## 2. 場合分けと背理法

```lean
import Tsumugi.Tactic
open Tsumugi

theorem bySplit (em : EM) (P : Prop) (h : ¬ ¬ P) : P := by
  ts_cases hp : P using em
  · exact hp
  · exact (h hp).elim

theorem byNegation (P : Prop) [Decidable P] (h : ¬ ¬ P) : P := by
  ts_contra hn
  exact h hn

theorem borrowDecision (em : EM) (P : Prop) : ¬ ¬ P ↔ P := by
  ts_with_decidable P using em
  ts_auto

#tsumugi_check bySplit []
#tsumugi_check byNegation []
#tsumugi_check borrowDecision []
```

`ts_cases hp : P` と `ts_contra hn` は今ある判定を検査して使う。`using em` を付けると指定した排中律を使って命題を証明する。通常の [`by_cases`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/ByCases.lean) は局所的に `Classical` を開く。判定がないと [`Classical.propDecidable`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Classical.lean) が選ばれうる。同じ綴りでも、もともと判定がある場合には結果が変わる。

`ts_with_decidable` は、目標が命題 $Q$ のときに「決定手続きがあれば $Q$ を証明できる」と示すための操作である。$P$ と $¬P$ の各場合で判定を作って後続の証明に渡す。判定そのものをデータとして返す際は、紬には `em.decidable uc P` がある。前者に一意選択は要らない。公理一覧が空でも、型に現れる `em` や `[Decidable P]` は利用者が用意する。

## 3. 存在証明と値の区別

| 手元のもの | 目的と書き方 |
| --- | --- |
| `h : ∃ x, P x` | 命題の証明中で使うなら `obtain ⟨x, hx⟩ := h` |
| `h : HasUnique P` と `uc` | 値と仕様を使うなら `ts_unique x hx from h using uc` |
| 各添字での一意存在と `uc` | 依存関数と仕様を得るなら `ts_unique_fn f hf from h using uc` |
| 一般の族の存在証明と `ac : AC` | 命題の証明中で選択関数を使うなら `obtain ⟨f, hf⟩ := ac.select h`。自然数添字なら `cc : CountableChoice` の `cc.select h` でもよい |

```lean
import Tsumugi.Tactic
open Tsumugi
universe u v

def sectionWithProof {X : Type u} {Y : Type v} (uc : UniqueChoice.{u})
    (p : X → Y) (h : ∀ y, HasUnique fun x => p x = y) :
    {s : Y → X // ∀ y, p (s y) = y} := by
  ts_unique_fn s hs from h using uc
  exact ⟨s, hs⟩

#tsumugi_check sectionWithProof []
```

存在だけを仮定してこの定義を書こうとすると `ts_unique_fn` は失敗する。関数を返す必要があるのか、関数の存在で十分かを先に決める。自然数上の決定可能な述語には [`searchNat`](../Tsumugi/Data/Nat/Search.lean) という別の構成もある。

## 4. 自動化を広げる

```lean
import Tsumugi.Tactic

theorem natBound (a b : Nat) : a - b = 0 ↔ a ≤ b := by
  ts_auto [Nat.sub_eq_zero_iff_le]

theorem intBound (a b c : Int) (_ab : a < b) (_bc : b < c) : a < c := by
  ts_chain

#tsumugi_check natBound [propext]
#tsumugi_check intBound [propext]
```

- `ts_chain` は等式・同値を両方向に、自然数と整数の `≤` または `<` を順方向にたどる。幅優先で一つの最短経路を選ぶ。同じ関係だけをつなぎ、端点は構文的に照合する。合同推論や異なる順序関係の混在は扱わない。
- `ts_auto` は仮定、反射律、連鎖、決定可能性、深さを制限した論理探索、`simp` などの候補を個別に検査する。`ts_auto [補題名, …]` は指定した補題を含む探索と書き換えを先に試す。すべての許容証明の探索や、公理数の最小化は保証しない。
- 手元の tactic を試すときは `ts_guard (…)` で囲む。失敗したらその証明を比較用の定理として分け、`#tsumugi_audit` でどの定数から依存したか調べる。よく使う代替証明は、適切な数学モジュールで小さい補題として証明し、依存を固定してから探索に追加する。

## 5. 帰納法の原理を指定する

整礎関係の上で、どの点も必ず小さい点に移す自己写像は、台集合が空でない限り存在しない。各点から一段下がったところで帰納法の仮定を使えば矛盾する。ここで必要なのは命題を証明する帰納法だけである。

```lean
import Tsumugi.Tactic
import Tsumugi.Order.WellFounded

theorem noDescent {X : Type} {r : X → X → Prop} (wf : WellFounded r)
    (ne : Nonempty X) (f : X → X) : ¬ (∀ x, r (f x) x) := by
  intro smaller
  obtain ⟨x⟩ := ne
  induction x using Tsumugi.WellFounded.inductionProp wf with
  | step y ih => exact ih (f y) (smaller y)

#tsumugi_check WellFounded.induction [Classical.choice]
#tsumugi_check Tsumugi.WellFounded.inductionProp []
#tsumugi_check noDescent []
```

Lean 4.37.1 の [`WellFounded.induction`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/WF.lean) は `recursion`、`fixF` を経由する。上のコードでは同じ `induction` 構文に、`Acc` から直接命題を証明する原理を渡した。データを再帰的に作る場合の選択肢は[整礎再帰の解説](Recursion.md)にまとめてある。

## 6. ライブラリ全体の検査

`import Tsumugi` は従来どおり軽量に保つ。`import Tsumugi.Tactic` が読み込むメタプログラムは [別ライブラリ](../TsumugiTactic.lean)に置く。メタプログラム側には標準 Lean の一般選択を許し、数学側の共有宣言と [tactic の正常系テスト](../TsumugiTest/Tactic.lean)には従来の上限を課す。宣言を追加したら `sh scripts/check.sh` で漏れ・公理依存・文書例・カーネルでの再検査をまとめて確認する。
