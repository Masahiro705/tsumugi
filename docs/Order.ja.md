# 不動点と無限経路

[README](../README.md) · [公開入口](../Tsumugi/Order.lean) · [検証例](../TsumugiTest/Order.lean) · [整礎再帰](Recursion.md)

ある状態から一歩ずつ進む。途中で行き止まりにならないように、どの地点でも次の一歩を取れるとしよう。このとき、最初の状態から出発する一本の無限列が存在すると言えるだろうか。

紬ではこの問いを二つの不動点で調べられる。状態を `X : Type u`、一歩進めることを `R x y` と書く。ある状態集合 $P$ に対し、

$$
  D(P)(x) \iff \exists y,\ R(x,y)\land P(y),\qquad
  B(P)(x) \iff \forall y,\ R(x,y)\to P(y)
$$

とする。$D$ は `Paths.Step R`、$B$ は `Paths.AllNext R` である。行き止まりでは $D(P)$ は偽、$B(P)$ は真になる。

| 状態 $x$ についての主張 | Lean | 内容 |
| --- | --- | --- |
| 最大不動点 $\nu D$ に属する | `Live R x` | $x$ を含み、各点から集合内のある点に進める集合が存在する |
| 経路が存在する | `HasPath R x` | $p(0)=x$ かつ全 $n$ で $R(p(n),p(n+1))$ となる列が存在する |
| 最小不動点 $\mu B$ に属する | `Stops R x` | 後続点がすべて整礎的なら自分も整礎的という規則で導ける |

`Stops` は Lean の `Acc (fun y z => R z y) x` である。再帰関数が $x$ の計算中に $y$ を呼ぶとき、Lean の整礎関係は $y$ を先に取る。引数を入れ替える理由はここにある。`Stops` から全分岐に共通する有限の上限は一般には出ない。

## 1. 一本の列を得るための仮定

経路の最初の辺を外す操作と、辺を一つ前に付ける操作から、選択を使わずに
$\mathrm{HasPath}=D(\mathrm{HasPath})$ が各点で成り立つ。従って最大性から `HasPath R x → Live R x` が従う。
逆向きには `Live R` を満たす状態の部分型に従属選択を適用する。この部分型の中では必ず次の点がある。

全状態で後続点が存在する関係を考えると、全体集合自身が $P\subseteq D(P)$ を満たす。この場合に逆向きが使えれば、指定した点から無限列を得られる。これが紬の `DC` の定義である。

```lean
import Tsumugi.Order
open Tsumugi Tsumugi.Order.Paths
universe u

example : (∀ (X : Type u) (R : X → X → Prop) (x : X),
    Live R x ↔ HasPath R x) ↔ DC.{u} :=
  all_live_iff_hasPath_iff_dc

example : (∀ (X : Type u) (R : X → X → Prop) (x : X),
    Stops R x ∨ HasPath R x) ↔ EM ∧ DC.{u} :=
  stops_or_hasPath_iff
```

以下の表の各行は、左の命題を**その宇宙のすべての型、関係、始点について**主張した場合の同値である。特定の関係なら、より弱い入力で済むことがある。

| 一様な命題 | 同値な原理 | 証明 |
| --- | --- | --- |
| `¬ Live R x ∨ ¬ Stops R x` | 弱排中律 `WEM` | `negative_cases_iff_wem` |
| `¬ Stops R x → Live R x` | 排中律 `EM` | `all_live_of_not_stops_iff_em` |
| `Stops R x ∨ Live R x` | `EM` | `stops_or_live_iff_em` |
| `Live R x ↔ HasPath R x` | 従属選択 `DC` | `all_live_iff_hasPath_iff_dc` |
| `Stops R x ∨ HasPath R x` | `EM ∧ DC` | `stops_or_hasPath_iff` |

排中律を取り出すには一点のグラフで十分である。命題 $A$ が成立するときに限り、自分自身に進めるようにする。`loop_live` は生存が $A$ と同値、`loop_stops` は整礎性が $\neg A$ と同値であることを示す。表の二行目はこのグラフで $\neg\neg A\to A$ を与える。

固定した関係では、整礎的でない点から整礎的でない点へ一歩進めるという条件がちょうどよい。`not_stops_iff_live_iff` はこの局所条件と全始点での `¬ Stops R x ↔ Live R x` を結ぶ。[証明を読む](../Tsumugi/Order/Accessibility.lean)

## 2. 存在証明を計算に使いたいとき

`HasPath` は `Prop` の存在量化である。経路そのものを返す場合は入力の形が効いてくる。

| 与えられたもの | 経路を返す手段 |
| --- | --- |
| 生存している入力ごとに生存している次の点を返す関数 | `realize` でそのまま反復する |
| `PartialMap X X` と始点での生存証明 | `iterate` が定義域の証明を作り、その都度 `eval` する |
| 後続点が高々一つという関係だけを扱う一様な操作 | `DeterministicExtract` と `UniqueChoice` を相互に構成できる |
| 任意の関係を扱う一様な操作 | `Extract` と `Run` を相互に構成できる |

最後の操作の**存在**は `AC.{u+1,u}` と同値になる。小さい型すべてを添字にするところで宇宙が一段上がる。決定的な関係で逆向きを示すには、非空で高々一元の型 $X$ に対し、`Option X` の `none` から必ず `some x` に移る経路の一歩目を読む。[経路の構成](../Tsumugi/Order/Paths.lean)

```lean
import Tsumugi.Order
open Tsumugi Tsumugi.Order.Paths

def up : PartialMap Nat Nat where
  Defined x := 0 < x
  eval x _ := x+1

theorem start : (iterate up).Defined 1 :=
  live_of_hasPath (R := up.Graph) (x := 1)
    ⟨fun n => n+1, rfl, fun n => ⟨Nat.zero_lt_succ n, rfl⟩⟩

example : (iterate up).eval 1 start 7 = 8 := rfl
example : ¬ (iterate up).Defined 0 := by
  intro h
  obtain ⟨_, ⟨h₀, _⟩, _⟩ := (live_iff_step up.Graph 0).mp h
  exact Nat.not_lt_zero _ h₀
```

`graph_iterate` はこの部分写像のグラフが、始点と各辺の条件を満たす列全体と一致することを保証する。経路の各項の一意性 `eq_at` に公理定数は要らない。列の等式にまとめる段階で関数外延性を使う。

## 3. 有限回で分かること

`Pred.stage F 0` は空集合、次の段階は $S_{n+1}=F(S_n)$ とする。単調性から $U=\bigcup_n S_n\subseteq\mu F$ が従う。逆の包含が成立するための必要十分条件は

$$
  F(U)=\bigcup_n F(S_n)
$$

である。右辺は初項の空集合を外した和集合なので $U$ に等しい。従ってこの等式なら $U$ は不動点であり、逆に $U=\mu F$ なら等式が従う。形式化では集合の等式を点ごとの同値として述べている。

```lean
import Tsumugi.Order.Iteration
open Tsumugi.Order.Pred
universe u

example : ∀ {X : Type u} {F : (X → Prop) → X → Prop}, Mono F →
    ((∀ x, lfp F x ↔ finiteStages F x) ↔ PreservesUnion F (stage F)) :=
  @lfp_iff_finiteStages_iff

example : lfp Limit.step none ∧ ¬ finiteStages Limit.step none := Limit.gap
example : PreservesUnion Limit.onlyLimit (stage Limit.onlyLimit) ∧
    ¬ OmegaContinuous Limit.onlyLimit := Limit.local_not_global
```

[二つの反例](../Tsumugi/Order/Iteration.lean)で仮定の差が見える。

* `Limit.step` は $0$ を無条件で加え、$n$ があれば $n+1$ を加え、自然数がすべてそろうと特別な点 $\infty$ を加える。第 $k$ 段階の自然数はちょうど $n<k$。どの有限段階にも $\infty$ は現れず、和集合を取ったあと一度作用させると現れる。
* `Limit.onlyLimit` には $\infty$ を加える規則だけを残す。空集合からの反復はずっと空集合なので上の等式が成り立つ。一方、先の例の有限段階からなる増大列では和集合を保たない。自分の反復列とすべての増大列とで、要求の違いがある。

結論一つごとに有限個の前提で済むなら、前提ごとに得た有限段階をまとめて一つの段階で覆える。`Finitary.omegaContinuous` はこの議論をリストの帰納法で実行する。可算選択も状態の等号判定も要らない。

`AllNext R` がこの有限性を持つことと、各点の後続点全体を列挙する有限リストが存在することは同値である。特に `stops_iff_finiteStages` から、有限分岐のとき整礎性には有限段階の証拠がある。

## 4. 部分写像の停止テスト

部分写像の後続点は高々一つである。その全リストの存在を言うには、空リストでよいか、一点が必要かを命題として区別できなければならない。`graph_finitelyBranching_iff` はこれが各 $x$ での `f.Defined x ∨ ¬ f.Defined x` と同値であることを証明する。

`stoppedBy f d n x` は判定関数 `d` を受け取り、始点を含めて最大 $n$ 回、定義域から外れたかを調べる。0 回では常に `false`、初めから未定義なら 1 回で `true` となる。

```lean
import Tsumugi.Order
open Tsumugi Tsumugi.Order.Paths

def bits (n : Nat) : Bool := n == 2
abbrev test : DecidablePred (scan bits).Defined :=
  fun n => inferInstanceAs (Decidable (bits n = false))

example : stoppedBy (scan bits) test 2 0 = false := rfl
example : stoppedBy (scan bits) test 3 0 = true := rfl

example : (∀ g : PartialMap Nat Nat, DecidablePred g.Defined →
    Stops g.Graph 0 ∨ HasPath g.Graph 0) ↔ LPO :=
  graph_cases_iff_lpo
```

`stops_iff_stoppedBy` により、整礎性はどこかの有限段階で `true` になることと同値である。`graph_hasPath_iff` により、経路の存在は全段階で `false` であることと同値である。両者の選言には二値列に関する限定全知原理 `LPO` が使える。逆に任意の二値列 $b$ を読み、偽の間だけ次の番号へ進む `scan b` を始点 0 から考えれば、まさに `LPO` が戻る。

ここまで判定できなくても、定義域が安定、すなわち各点で `¬ ¬ f.Defined x → f.Defined x` なら、整礎性の否定から生存が従う。未定義なら行き止まりなので整礎的になることを使う。[停止性の証明](../Tsumugi/Order/Stopping.lean)

## 5. 一般の前順序から不動点全体の完備性へ

`Order.Preorder` は順序関係と反射律・推移律を明示して渡す。反対称性 `p.Antisymmetric` と、あらゆる部分集合の下限の存在 `p.Complete` は別の命題である。同じ台集合上で双対順序を使うときも、型クラスの大域的な設定は変わらない。

単調写像 $f$ に対して $a=\inf\{x\mid f(x)\le x\}$ だけが与えられたとする。各候補について $f(a)\le f(x)\le x$ だから $f(a)\le a$。もう一度単調性を使うと $f(f(a))\le f(a)$ なので $f(a)$ 自身が候補になり、$a\le f(a)$。これが `IsInf.bounds` である。反対称性を足せば等式になり、すべての不動点は候補なので最小性も従う。最大側は双対順序で同じ議論を使う。

不動点全体に順序を制限して、任意の不動点族 $S$ の下限を作る。元の順序で

$$
  a=\sup\{z\mid z\le f(z)\ \land\ (\forall s\in S,\ z\le s)\}
$$

を取る。$a\le f(a)$ が成り立ち、さらに $f(a)\le f(s)=s$ だから $f(a)$ も候補に入る。これで $a$ が不動点となり、$S$ の任意の不動点下界が候補に入ることから最大性が分かる。空の族にも同じ証明が使える。

```lean
import Tsumugi.Order.Tarski
open Tsumugi.Order
universe u

example : ∀ {X : Type u} {p : Preorder X} {f : X → X},
    p.Complete → p.Mono f → p.Antisymmetric → (p.fixed f).Complete :=
  @Preorder.Complete.fixed

example : ∀ {X : Type u} {p : Preorder X} {f : X → X},
    p.Infima → p.Mono f → p.Antisymmetric → (p.fixed f).Infima :=
  @Preorder.Infima.fixed
```

[三点の例](../TsumugiTest/Order.lean)では、左右の葉をそのまま保ち、どちらかの葉があれば根を入れる写像を考える。左の葉と根、右の葉と根はそれぞれ不動点である。その共通部分には根だけが残るが、不動点全体の中での下限は空集合になる。

`Complete.fixed` は存在を命題の中に保つ。下限を返す操作があれば `Infima.fixed` はそれを直接使う。存在だけから反対称な任意の完備順序に対して一様に操作を作る要求は `UniqueChoice` と相互に変換できる。逆向きでは非空で高々一元の型に全関係を入れ、空集合の下限を読む。[一般の不動点](../Tsumugi/Order/FixedPoint.lean) · [不動点全体の完備性](../Tsumugi/Order/Tarski.lean)

## 6. 証明が使うものを調べる

```lean
import Tsumugi.Audit
open Tsumugi Tsumugi.Order Tsumugi.Order.Paths

#tsumugi_check Pred.lfp_iff []
#tsumugi_check Pred.lfp_eq [propext, Quot.sound]
#tsumugi_inputs hasPath_of_live [DC, Live]
#tsumugi_check stops_or_hasPath_iff []
#tsumugi_consequences graph_cases [LPO]
```

`#tsumugi_check` は公理定数を、`#tsumugi_inputs` は引数の型に現れる登録名を検査する。`#tsumugi_consequences` は入力から登録済みの規則で導ける原理を調べる。たとえば `DC` はこの最後の検査の表示対象に含まれない。`DC` との同値は定理と、その型を展開した独立の仕様で検査している。

点ごとの同値を述語の等式にまとめるときは `propext` と `Quot.sound` を使う。増大列の和の保存から単調性を取り出す `OmegaContinuous.mono` も、列 $P,Q,Q,\ldots$ の和を $Q$ と同一視するためこの二つを使う。単調性を直接与えれば `lfp_iff_finiteStages` の公理依存は空になる。

## 参考にした文献

* [Alfred Tarski, *A lattice-theoretical fixpoint theorem and its applications*, 1955, Theorem 1](https://msp.org/pjm/1955/5-2/pjm-v5-n2-p11-s.pdf) の不動点全体の完備性に対応するのが `Complete.fixed` と `Antisymmetric.fixed` である。
* [Cambridge, *Denotational Semantics*, §2.6, Theorem 6](https://www.cl.cam.ac.uk/teaching/2324/DenotSem/notes.pdf) の Kleene の反復を、ここでは述語の包含順序で扱い、反復列自体についての必要十分条件も分離した。
* [Nuria Brede and Hugo Herbelin, *On the logical structure of choice and bar induction principles*, §II.H](https://pauillac.inria.fr/~herbelin/articles/lics-BreHer21-barchoice.pdf) は従属選択と木の枝の関係を論じる。ここでは状態上の関係を直接使い、始点を固定している。
* [Martín Escardó, *Omniscience*](https://cs.ioc.ee/ewscs/2012/escardo/agda/Omniscience.html) の自然数上の全知原理と紬の `LPO` では、探索するビットの役割を交換している。
