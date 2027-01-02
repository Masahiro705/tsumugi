# 紬の使い方と設計方針

[README](../README.md) · [実際にビルドされる例](../TsumugiTest/Applications.lean) · [整礎再帰の証明](Recursion.md) · [定義域・添字・引数順](Definitions.ja.md)

紬では、定理を使う側が何を用意すればよいかを型で表す。たとえば「自然数ごとに、条件を満たす無限列を一つずつ選びたい」という問題なら、その選択ができるという命題だけを入力にする。証明を使う人は、自分の立場に合う方法でこの入力を用意できる。

## 1. 最初の一歩

Lean 4.37.1 を指定している。Mathlib は不要。リポジトリのルートで `lake build` を実行すると、ライブラリ、用例、公理依存の検査をまとめてビルドする。以下の各コードブロックは個別のファイルとして読める。`sh scripts/check.sh` は文書中の Lean コードも独立にコンパイルする。Python 3 の標準ライブラリだけを補助に使い、Lean の外部パッケージは追加しない。重要な定理は `example : 期待する型 := @定理名` と書けば、必要な仮定が変わったときに検査で気付ける。文章そのものの数学的な正確さは別途レビューする。

```lean
import Tsumugi

open Tsumugi

example (em : EM) (P : Prop) (h : ¬ ¬ P) : P :=
  em.byContradiction h

def mark (uc : UniqueChoice.{0}) (em : EM) (P : Prop) : Nat := by
  letI := em.decidable uc P
  exact if P then 1 else 0

#print axioms mark
```

`mark` は公理定数に依存しない。型を見ると `uc` と `em` は呼び出し側の入力になっている。任意の命題について計算できる判定法が手に入ったという意味ではない。自然数の大小比較など、既に計算できる場合にはその判定法を使う。

一般の選択を許して通常の Lean と接続したいときは、専用のモジュールを読み込む。

```lean
import Tsumugi.Logic.Classical

open Tsumugi

example : DC.{0} := DC.ofClassical
example : CountableChoice.{0} := DC.ofClassical.toCountableChoice

#print axioms DC.ofClassical
```

証明を書きながら依存を検査するには `import Tsumugi.Tactic` を加える。[tactic の使い方](Tactics.ja.md)では、同じ等式を `grind` と `ts_chain` で証明し、公理依存の違いを調べる。

## 2. 原理を使い分ける

集合論では、[正則性と集合帰納法](Foundations.ja.md)を分けて使う。`import Tsumugi.SetTheory.Constructive` で IZF と CZF を扱える。明示した入力の組み合わせからどの排中律が従うかを調べるには、`import Tsumugi.Audit` と `#tsumugi_audit` を使う。

| 必要な操作 | 型または命題 | 意味 |
| --- | --- | --- |
| 一意性まで証明する | `HasUnique P` | 条件を満たす元がただ一つ存在する |
| 一意な値を手にする | `UniqueChoice` | 高々一元で非空の型から値を返す |
| 証明の中で場合分けする | `EM` | 任意の命題について $P\lor\neg P$ |
| 順番に選び続けられる | `DC` | 指定した始点から無限に進む列の存在 |
| 可算個の型から選べる | `CountableChoice` | 各自然数に対応する型の元を並べた関数の存在 |
| 任意の型の族から選べる | `AC` | 依存関数の存在を `Nonempty` で表す |
| 任意の非空型から実際に値を返す | `Selector` | 一つの宇宙で使える選択演算子 |
| ある範囲のゲームで必勝戦略が存在する | `Game.DetOn Γ` | 勝利集合の範囲を $Γ$ に限定する |

`Selector` と `UniqueChoice` はデータ、`AC` と `DC` は命題である。`AC.{u,v}` は添字が `Type u`、各ファイバーが `Type v`。すべての小さな非空型をひとまとめにした添字は一段上にある。このため次の対応には宇宙のずれが現れる。

```lean
import Tsumugi.Logic

open Tsumugi
universe u

example : Nonempty (Selector.{u}) ↔ AC.{u+1,u} :=
  nonemptySelector_iff_ac

example : AC.{u,u} ↔ SplitSurjections.{u} :=
  ac_iff_splitSurjections

example (ac : AC.{u,u}) : CountableChoice.{u} :=
  ac.toDC.toCountableChoice
```

`Nonempty (Selector.{u})` から任意の文脈で演算子そのものを取り出す操作はここには含まれない。反対に、DC の結論をあらゆる入力に一様に列を返す演算子 `Run` に強めれば、最初の一歩だけで一般の `Selector` が得られる。[証明](../Tsumugi/Logic/DependentChoice.lean)

経路を例にした[不動点と無限経路](Order.ja.md)では、「次の一歩が存在し続ける」「無限列が存在する」「一つの無限列を返せる」を区別する。どの言い換えが `DC` や `UniqueChoice` を必要とするか、逆向きの証明も読める。

## 3. 共有できる数学を先に探す

Baire 空間 $\mathbb N^{\mathbb N}$ の空でない部分集合を可算個並べ、各集合から一点ずつ取り出す。この原理を `CountableChoiceBaire` と呼ぶ。

```lean
import Tsumugi.Game

open Tsumugi Tsumugi.Game

example (dc : DC.{0}) : CountableChoiceBaire :=
  dc.toCountableChoice.toCountableChoiceBaire

example (ad : AD) : CountableChoiceBaire :=
  adToCountableChoice ad

example (em : EM) : DetOn Requests ↔ CountableChoiceBaire :=
  detOnRequests_iff em
```

先手の初手を $n$、後手の全応答を無限列 $y$ とする。先手の勝利条件を $\neg R(n,y)$ に決める。これが `request R` である。

先手の必勝戦略があれば、その最初の一手が、どの答えも受け付けない番号になる。後手の必勝戦略があれば、先手に同じ $n$ を繰り返し打たせて後手の答え $f(n)$ を読む。後手の勝利が直接保証するのは $¬¬R(n,f(n))$ までである。この違いを残すと、**一つのゲームの決定性を排中律なしで特徴づけられる**。

```lean
import Tsumugi.Game
open Tsumugi.Game

example (R : Nat → Play → Prop) :
    Determined (request R) ↔
      (∃ n, ∀ y, ¬ R n y) ∨ (∃ f : Nat → Play, ∀ n, ¬ ¬ R n (f n)) :=
  determined_request_iff R

example (R : Nat → Play → Prop) (stable : ∀ n y, ¬ ¬ R n y → R n y)
    (det : Determined (request R)) (ex : ∀ n, ∃ y, R n y) :
    ∃ f : Nat → Play, ∀ n, R n (f n) :=
  chooseOfDeterminedStable stable det ex
```

各番号に答えがあるなら左側の選択肢は消える。与えられた $R$ に対する二重否定除去だけで、右側から選択関数の存在が従う。例えば $R(n,y)$ が否定形の命題なら、この条件を満たす。逆に、全ての行に対する答えの族が与えられれば、後手は要求された列を一桁ずつ再生できる。任意の関係を一括して扱う上の `detOnRequests_iff` では、空の行の有無の判定にも排中律を使う。

対局の先頭 $n$ 手をまとめて生成するには `responseHistory` を使う。履歴を一手ずつ延ばし、一回の呼び出しの中で自分の各手につき戦略を一度評価する。リストへの末尾追加などに二次の手間がかかりうる。同じ結果を返すことは、旧方式と全戦略・全手番について比較した[証明](../TsumugiTest/Applications.lean)で確認できる。

後手の答えが全桁ゼロかどうかを問うだけでも有限手の一様な上限はない。`TsumugiTest.request_unbounded` がこの点を確認する。全 AD を仮定しなくても扱える無限ゲームの例である。

別の例では、勝敗が最初の $n$ 手だけで決まるゲームを扱う。各手の選択肢は自然数すべてでよい。`solveFinite` は部分ゲームの勝者を調べ、勝てる手があれば最小のものを採る。一意選択を使うことで、各部分ゲームの戦略を一般選択で集める必要がなくなる。[最小元](../Tsumugi/Data/Nat/Least.lean) · [後ろ向き帰納法](../Tsumugi/Game/Finite.lean)

## 4. 位相に接続する

Baire 空間の部分集合 $S$ と点 $x$ について、次の二条件を考える。

1. 任意の $n$ に対し、最初の $n$ 桁が $x$ と一致する $S$ の点がある。
2. $S$ の点の列で $x$ に収束するものがある。すなわち、任意の $n$ に対し、ある時点以降の各項は最初の $n$ 桁が $x$ と一致する。

2 から 1 はそのまま従う。1 から 2 へ進むとき、各 $n$ で近似点を一つずつ選ぶ必要がある。`CountableChoiceBaire` を仮定すれば、この構成はすぐに書ける。[順方向の証明](../Tsumugi/Topology/Baire/Basic.lean)

では、この選択を避けて証明できるだろうか。実は **零点についてだけ** 1 から 2 を仮定しても、`CountableChoiceBaire` が戻ってくる。

- 空でない部分集合の列を $A_0,A_1,\ldots$ とする。各 $m$ に対し、先頭 $m$ 個の集合から一点ずつ取れることは有限帰納法で示せる。
- 選んだ $m$ 本の列を一つの列に符号化する。先頭に $m$ 個の 0 と区切りの 1 を置き、その後に各列の第 0 桁を順に並べ、第 1 桁、第 2 桁と続ける。$m=0$ のときは常に $(1,0,0,\ldots)$ とする。割り算と剰余は $m>0$ の枝でだけ使う。
- 可能な符号全体を $S$ とする。任意に長い 0 の列で始まる符号があるから、零点は $S$ の閉包に属する。
- 零点に収束する $S$ 内の列を一つ取り、$i$ 番目の答えが欲しければ、少なくとも $i+1$ 個の 0 で始まる項を探す。区切りを見つけて第 $i$ 行を読むと $A_i$ の元になる。

二つの探索の条件は有限個の自然数を調べれば判定でき、停止の証明もある。[`searchNat`](../Tsumugi/Data/Nat/Search.lean) はこの場合を扱う。排中律、一意選択、一般選択のいずれも追加せずに[逆向き](../Tsumugi/Topology/Baire.lean)を証明できる。`Acc.rec` による定義なので Lean の実行コード生成は対象外である。

```lean
import Tsumugi.Topology.Baire
import Tsumugi.Game

open Tsumugi Tsumugi.Game

example : Baire.ClosureBySequences ↔ CountableChoiceBaire :=
  @Baire.closureBySequences_iff

-- This direction needs no EM, unique choice, or general selection argument.
example : (∀ S, Baire.InClosure S (fun _ => 0) →
    Baire.InSequentialClosure S (fun _ => 0)) → CountableChoiceBaire :=
  @Baire.countableChoiceOfClosureAtZero

example (em : EM) : DetOn Requests ↔ Baire.ClosureBySequences :=
  (detOnRequests_iff em).trans Baire.closureBySequences_iff.symm

#print axioms Baire.closureBySequences_iff
```

このコードで排中律を渡すのは要求ゲーム全体と位相の同値を示す箇所だけである。この例の[共通の命題](../Tsumugi/Data/Baire.lean)は位相とゲーム論のどちらにも依存しない。位相だけを使うファイルは `import Tsumugi.Topology.Baire` で足りる。

## 5. 両立の限界

同値類を作ること、各類に元があること、全類の代表元を一度に選ぶことを区別する。最後の操作をある特定の商で許すと、必勝戦略のないゲームができる。

対局 $x$ に対して $S_x(n)=\sum_{i<n}(x_i+1)$ とする。二つの累積和が先頭の有限個をそれぞれ取り除いた後で一致すれば同値とする。累積和は狭義単調なので、代表元に対する添字のずれの偶奇は一意である。偶数なら先手の勝ちと決める。

二手 $a,b$ を一手 $a+b+1$ にまとめると、累積和の末尾は同じまま、添字が一つずれる。同じ戦略に従う二つの対局でこの操作を実現できるため、必勝戦略は存在しない。[証明全体](../Tsumugi/Game/Tail.lean)

| 宣言 | 何が分かるか |
| --- | --- |
| `Game.adForbidsSection` | 全 AD はこの商の代表元選択を禁じる |
| `Game.sectionOfAC` | AC はこの商の代表元選択を許す |
| `Game.incompatible` | 同じ範囲で AC と全 AD を仮定すると矛盾する |
| `Game.requestsBoundary` | AC の下で要求ゲームの決定性が成立し、範囲外に非決定ゲームがある |
| `Game.notAD` | 標準 Lean の選択を明示的に使うと全 AD を否定できる |

**範囲に注意。** `Game.AD` は外側の Lean の全勝利集合を量化する。標準 Lean の環境ではこの仮定を反証できる。内部の部分集合判定を使う AD には `import Tsumugi.SetTheory` の `InternalADIn` を使う。実数をすべて共有するとき、内側の勝利条件 `PayoffsIn` に限った `Game.DetOn` と同値になる。推移的な領域なら従来の `InternalAD` も同じ意味になる。詳しくは[二つの宇宙と選択公理](InnerModels.ja.md)を参照。

## 6. 次の分野を加えるとき

代数なら、まず基底が与えられた空間についての定理を書く。任意の空間への基底の存在は別の定理にする。[解析](Analysis.ja.md)なら、極限の一意性と、極限を値として返す関数の定義を分ける。商に演算を降ろすだけなら `Quot.lift` で済むかを確認する。

[定義の指針](Definitions.ja.md)で、定義域・添字・引数順と境界例を確認する。`#tsumugi_audit` は型に書かれた仮定と公理定数の依存経路を表示する。仮定の必要性を主張するには、別に証明が要る。新しいファイルの登録方法と検査手順は [開発ガイド](../CONTRIBUTING.md) を参照。
