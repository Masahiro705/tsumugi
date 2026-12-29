# 二つの宇宙と選択公理

[入門](Guide.ja.md) · [Lean での用例](../TsumugiTest/SetTheory.lean) · [公開定理](../Tsumugi/SetTheory/Worlds.lean)

同じ分割 $F$ を $V$ と $L(ℝ)$ の両方で考える。各部分から一つずつ代表元を取って集めた集合を $T$ としよう。次の二つの主張はどこで分かれるのだろうか。

- $V$ には、そのような $T$ が存在する。
- $L(ℝ)$ には、そのような $T$ が一つも存在しない。

個々の代表元はどれも実数なので内側にある。問題は **代表元を全部集めた集合自身が内側に属するか** である。`Worlds.sharedPartition` は、外側の ZFC と内側の ZF + AD を仮定して両方を満たす $F$ の存在を示す。さらに、内側の ZF 全体を使わずにこの分割を扱う定理もある。

## 1. 同じ証明で両方の仮定を使う

```lean
import Tsumugi.SetTheory

open Tsumugi Tsumugi.SetTheory Tsumugi.Game
universe u
variable {U : Type u} {E : MembershipRel U} {wf : _root_.WellFounded E} {c : BaireCode E}

example (w : Worlds E wf c) :
    ZFC E (UniverseClass U) ∧ ZF E (LReal E wf c) ∧
    InternalAD E (LReal E wf c) c.real c.space :=
  ⟨w.outer, w.inner, w.ad⟩

example (w : Worlds E wf c) :
    ∃ a, Subset E a c.space ∧ ¬ LReal E wf c a ∧ ¬ Determined (payoff E c.real a) :=
  w.missingPayoff

example (v : ZF E (UniverseClass U)) (ad : InternalAD E (LReal E wf c) c.real c.space) :
    ¬ InternalAC E (LReal E wf c) :=
  LReal.not_ac wf c v ad

#check Worlds.ofReflection
#check Worlds.sharedPartition
#print axioms Worlds.powerGap
```

| Lean の記法 | 数学的な読み方 |
| --- | --- |
| `U`、`E x y` | 外側の構造の対象と、その所属関係 $x∈y$ |
| `UniverseClass U` | $V$ の全対象を許す述語 |
| `M : Class U`、`M x` | 部分クラスと、そこに $x$ が入るという命題 |
| `LReal E wf c` | $ℝ$ を表す集合 `c.space` から計算した $L(ℝ)$ |
| `InternalAC E M` | $M$ 内の非空な集合からなる互いに素な族に、$M$ 内の代表元集合がある |
| `InternalAD E M c.real c.space` | $M$ にある各勝利集合について、どちらかに $M$ 内の必勝戦略がある |

$V$ は Lean の全型を集めたものではない。たとえば `AC.ofClassical` からメタ理論で代表元を選べても、それを表す $U$ の対象があることや、その対象が $M$ に入ることは別々に示す必要がある。両方のクラスで $E$ と等号は共通である。

## 2. 量化の範囲をどう管理するか

[Formula.lean](../Tsumugi/SetTheory/Formula.lean) の `Formula n` は自由変数が $n$ 個の一階論理式で、変数の添字は `Fin n`。束縛のたびに `extend` が新しい変数を添字 0 に置く。例えば `(.ex (.mem 1 0) : Formula 1)` は「与えた $x$ を元に持つ集合がある」という式である。

$$
(∃y\;x∈y)^M \quad\Longleftrightarrow\quad ∃y\;(M(y)∧E(x,y)).
$$

`Formula.realize_subtype` はこの解釈が部分型上の充足関係と一致することを証明する。さらに $M$ が推移的、$M⊆N$、パラメータがすべて $M$ に属するとき、限量式（Δ₀ 式）の真偽は両者で一致する（`Formula.absolute`）。無制限の存在量化まで広げると、上の式は $x=1$ に対して順序数 $2=\{0,1\}$ では偽であり、領域を $3=\{0,1,2\}$ に広げると真になる。

[ZF.lean](../Tsumugi/SetTheory/ZF.lean) では固定した公理を量化範囲つきで書き下し、分出と置換は `Formula` と有限個の内部パラメータに限定した。任意の Lean 述語に分出を許すと、外側で定義した勝利集合まで内側に持ち込めてしまう。

`IsPower.trace` が示すのは、推移的な二つの領域で $p=\mathcal P^M(a)$、$q=\mathcal P^N(a)$ としたときの関係

$$
x∈p \quad\Longleftrightarrow\quad M(x)∧x∈q
$$

である。$x⊆a$ の判定が共通でも、候補の $x$ をどこまで動かせるかは異なる。`Worlds.powerGap` は $a=ℝ$ について、その差に必勝戦略のないゲームが存在するところまで示す。

## 3. $L(ℝ)$ をどう作るか

[Constructible.lean](../Tsumugi/SetTheory/Constructible.lean) は任意の対象 $a$ から始める。`seed` は $a$ を元に持つ最小の推移的クラス。`Def` は、その段階の有限個のパラメータを使った一階論理式で定義でき、かつ外側の構造に集合として存在する部分集合を集める。

$$
L_0(a)=\mathrm{TC}(\{a\}),\qquad
L_{α+1}(a)=\mathrm{Def}(L_α(a)),\qquad
L_λ(a)=\bigcup_{β<λ} L_β(a)
$$

最後の等式は非零の極限順序数に対するもの。実装では `AccRec.fix` で「初期クラスと、全ての先行段階の Def の合併」を一つの再帰式として定めた。零・後続・極限の各等式、段階の単調性、推移性、一意性を証明した上で、順序数全体で合併する。$a$ に `c.space` を代入したのが `LReal` である。

**何を別途仮定しているか** は次の表の通り。下の三通りの入口のどれでも、外側の ZFC と内側の AD は入力である。

| 入口 | 内側の ZF に関する入力 |
| --- | --- |
| `Worlds.mk` | 内側の ZF 全体 |
| `Worlds.ofRemainder` | メタ理論の命題的排中律 `EM`、内側の冪集合公理と置換公理図式 |
| `Worlds.ofReflection` | `EM` と、後述する階層についての三条件 |

[Closure.lean](../Tsumugi/SetTheory/Closure.lean) では、外側の ZF と `EM` から全順序数の包含、対、和集合、無限公理、限量式の分出などを示す。一般の分出は置換から導く。分出する集合が空でなければ、採用しない元を採用する元の一つに写すと、その像が目的の集合になる。

[Reflection.lean](../Tsumugi/SetTheory/Reflection.lean) の三条件は以下の通り。

1. 各順序数段階が外側の集合で表される。
2. 各 $x∈L(a)$ について、$x$ 自身と、$L(a)$ に属する $x$ の部分集合すべてが一つの段階に収まる。
3. 任意の段階とグラフを表す式 $φ(y,x,\vec p)$ に対し、その段階を含む段階で $φ$ と $∃y\,φ$ の両方が $L(a)$ と同じ真偽を持つ。パラメータはその段階から取る。

2 があれば部分集合を一つの段階で集められる。3 の存在量化の反映があれば、置換で必要な出力がその段階に見つかる。関数性から他の出力はあり得ない。これらの条件から内側の ZF を導く証明は実装済みであり、三条件そのものを外側の ZFC だけから導く証明は含まない。

## 4. 実数の共有とゲームの決定性

[RealCoding.lean](../Tsumugi/SetTheory/RealCoding.lean) の `BaireCode` は、標準的な有限順序数、$ω$、全ての外部対局 $x:ℕ→ℕ$ の符号、および符号全体の集合を与える。対局を 1 と 0 が交互に現れる二進列とみなし、最初の 1 の塊の長さを $x(0)+1$、次の 0 の塊の長さを $x(1)+1$ とする。1 の位置の集合が実数の符号になる。単射性と両方の値がどこまでも現れることを [Blocks.lean](../Tsumugi/SetTheory/Blocks.lean) で証明した。

[Determinacy.lean](../Tsumugi/SetTheory/Determinacy.lean) では有限履歴と自然数の全単射を構成し、両方の合成が恒等写像になることを証明した。従って戦略も一つの実数で符号化できる。実数全体が内側に入ると、対局と戦略のガードは外せる。勝利集合のガードは残る。

$$
\mathrm{AD}^{L(ℝ)}
\quad\Longleftrightarrow\quad
∀A∈\mathcal P^{L(ℝ)}(ℝ),\;\mathrm{Determined}(A).
$$

右辺では既存の `Game.Determined` を使える（`LReal.ad_iff`）。また [DefinableGames.lean](../Tsumugi/SetTheory/DefinableGames.lean) では、外側で Δ₀ 式によって定義したゲームが非決定的なら、パラメータをすべて内側から取ることはできないと示した。

## 5. 代表元を選ぶとどこで差が出るか

1. 二つの実数の二進列が、ある位置以降ずっと一致するか、ある位置以降ずっと互いに反転していれば同値とする。同値類はすべて同じ段階で定義でき、その次の段階では類全体の族 $F$ を定義できる。[階層での証明](../Tsumugi/SetTheory/LReal.lean)
2. $V$ の分出と置換で各類と $F$ を集合として作り、$V$ の AC で代表元集合 $T$ を得る。ある $t∈T$ と最終的に一致する対局を先手の勝ちとする。勝利集合は $T,ω,ℝ$ をパラメータとする限量式の分出で作れる。[実際の一階論理式](../Tsumugi/SetTheory/InternalChoice.lean)
3. 隣り合う二手を一手にまとめると、十分後のビットがすべて反転する。同値類は変わらず、共通の代表元に対する勝敗だけが入れ替わる。既存の `Game.twin` は、どちらのプレイヤーの戦略を固定しても、その戦略に従う対局を併合の前後で同時に作る。従ってどちらにも必勝戦略はない。[勝敗反転の証明](../Tsumugi/SetTheory/PartitionGame.lean)
4. $T∈L(ℝ)$ なら同じ分出が内側でもでき、内側の AD に矛盾する。よってどの $T$ も入らない。ここでは特定の段階での限量式の分出だけで足りる。

## 6. この形式化の範囲

- `wf` は外部から見た所属関係の整礎性であり、内部の正則性公理だけから得たものではない。`BaireCode` も全ての外部実数を含むという強い仮定を置く。任意の可算モデルや非標準モデルへの適用は主張しない。
- AD は標準の自然数と符号を用いた意味論的な定義である。集合論の言語で書いた一つの AD 文との同値や、大基数からの導出、モデルの存在、相対的無矛盾性は証明していない。
- [テストの Sample](../TsumugiTest/SetTheory.lean) は、全実数を共有する二領域に勝利集合を一つ足す効果を切り出した例である。ZF を満たすという主張はない。
- リポジトリ直下で `sh scripts/check.sh` を実行すると、ビルド、公理監査、モジュールの網羅性検査、文書内の Lean 例のコンパイル、カーネルによる再検査が走る。`#print axioms` に出ない明示的な仮定は `#check` で確認する。

背景の参考資料として、[Stanford Encyclopedia of Philosophy の構成可能宇宙と L(A) の解説](https://plato.stanford.edu/entries/set-theory/)と、[Andrew Marks の集合論講義録](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf)の選択集合による AC の定式化を挙げる。
