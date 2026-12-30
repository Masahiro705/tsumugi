# 二つの宇宙と選択公理

[入門](Guide.ja.md) · [Lean での用例](../TsumugiTest/SetTheory.lean) · [公開定理](../Tsumugi/SetTheory/Worlds.lean)

同じ分割 $F$ を $V$ と $L(ℝ)$ の両方で考える。各部分から一つずつ代表元を取って集めた集合を $T$ としよう。次の二つの主張はどこで分かれるのだろうか。

- $V$ には、そのような $T$ が存在する。
- $L(ℝ)$ には、そのような $T$ が一つも存在しない。

個々の代表元はどれも実数なので内側にある。問題は **代表元を全部集めた集合自身が内側に属するか** である。`Worlds.sharedPartition` は、外側の ZFC と内側の ZF + AD を仮定して両方を満たす $F$ の存在を示す。`Worlds.sharedPartition_spec` を使うと、得られた $F$ が第5節のどの分割かを `∀ a, E a f ↔ ∃ x, c.Fibre x a` として取り出せる。内側の ZF 全体を使わずにこの分割を扱う定理もある。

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
| `InternalADIn E M c.real c.space` | $M$ が実数の部分集合と判定する各勝利集合について、どちらかに $M$ 内の必勝戦略がある |
| `InternalAD E M c.real c.space` | 勝利集合が実数の部分集合かどうかを外側で判定する。推移的な $M$ では上の行と同値 |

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

外側の `zf.logic` は空集合・対・分出・正則性から証明する定理である。さらに全プレイの符号があれば、外側の論理だけで Lean の二進列に対する `LPO` が従う（`Worlds.lpo`）。集合帰納法と正則性の違い、外部の任意の命題まで排中律が及ぶための追加条件は[構成的基礎の解説](Foundations.ja.md)にまとめた。

## 3. $L(ℝ)$ をどう作るか

[Constructible.lean](../Tsumugi/SetTheory/Constructible.lean) は任意の対象 $a$ から始める。`seed` は $a$ を元に持つ最小の推移的クラス。`Def` は、その段階の有限個のパラメータを使った一階論理式で定義でき、かつ外側の構造に集合として存在する部分集合を集める。

$$
L_0(a)=\mathrm{TC}(\{a\}),\qquad
L_{α+1}(a)=\mathrm{Def}(L_α(a)),\qquad
L_λ(a)=\bigcup_{β<λ} L_β(a)
$$

最後の等式は非零の極限順序数に対するもの。実装では `AccRec.fix` で「初期クラスと、全ての先行段階の Def の合併」を一つの再帰式として定めた。零・後続・極限の各等式、段階の単調性、推移性、一意性を証明した上で、順序数全体で合併する。$a$ に `c.space` を代入したのが `LReal` である。

**何を別途仮定しているか** は次の表の通り。どの入口でも、外側の ZFC と内側の AD は入力である。

| 入口 | 内側の ZF に関する入力 |
| --- | --- |
| `Worlds.mk` | 内側の ZF 全体 |
| `Worlds.ofRemainder` | メタ理論の命題的排中律 `EM`、内側の冪集合公理と置換公理図式 |
| `Worlds.ofReflection` | `EM` と後述の三条件。従来の呼び出し方を維持 |
| `Worlds.ofReflectionIn` | 後述の三条件だけ |
| `Worlds.ofLevelDefinition` | 段階への所属を表す一つの一階論理式と、後述の条件3 |

最後の二つは `InternalADIn` を受け取る。既存の `ad : InternalAD …` からは `(LReal.adIn_iff wf c).mpr ad` で変換できる。

[Closure.lean](../Tsumugi/SetTheory/Closure.lean) では、外側の ZF と `EM` から全順序数の包含、対、和集合、無限公理、限量式の分出などを示す。一般の分出は置換から導く。分出する集合が空でなければ、採用しない元を採用する元の一つに写すと、その像が目的の集合になる。

[Reflection.lean](../Tsumugi/SetTheory/Reflection.lean) の三条件は以下の通り。

1. 各順序数段階が外側の集合で表される。
2. 各 $x∈L(a)$ について、$x$ 自身と、$L(a)$ に属する $x$ の部分集合すべてが一つの段階に収まる。
3. 任意の段階とグラフを表す式 $φ(y,x,\vec p)$ に対し、その段階を含む段階で $φ$ と $∃y\,φ$ の両方が $L(a)$ と同じ真偽を持つ。パラメータはその段階から取る。

外側の ZF と条件1のもとで、条件2は各 $x$ に対する内部冪集合の存在と同値である（`Represented.power_iff`）。内部冪集合があれば、それを含む段階は推移性により全ての内部部分集合を含む。逆に条件2があれば、その一つの段階の上で部分集合を集められる。条件3の存在量化の反映により、置換で必要な出力も段階内に見つかる。関数性から他の出力はあり得ない。

**どこで場合分けを行うか。** `Reflection.innerModel` はメタ理論全体の排中律を要求しない。順序数の比較に必要な $x∈y$ の真偽は、外側の ZF の `logic` から得る。条件1があれば $i∈L_i(a)$ も同様である。任意の内部式については、その式を条件3である段階に反映し、段階を表す集合に量化を制限した式を外側で判定する。これで内側の式に限った排中律が得られる。

### 段階の集合性と有界性を導く方法

[Stages.lean](../Tsumugi/SetTheory/Stages.lean) の `LevelDefinition` は、ある一階論理式 $θ$ と固定した有限個のパラメータ $\vec p$ が存在し、任意の $i,x$ について次の同値が成り立つという仮定である。

$$
V ⊨ θ(i,x,\vec p) \quad\Longleftrightarrow\quad
i \text{ は順序数 } ∧ x∈L_i(a).
$$

この仮定から、外側の置換公理図式を二度使って条件1、2を導く。

1. **段階の集合性。** 順序数 $i$ について帰納する。$j<i$ に対し、$L_j(a)$ を表す集合は帰納法の仮定で存在し、外延性で一意である。$θ$ を使ってこの対応を一階論理式で書き、置換で先行段階の族を作る。その和集合の冪集合は、先行段階から新たに定義できる集合を全て含む。さらに初期クラスを覆う集合を合わせ、$θ(i,x,\vec p)$ で分出する。$a=ℝ$ の場合、初期クラスは $\{ℝ\}∪ℝ∪ω$ に含まれる（`BaireCode.seed_bound`）。
2. **部分集合の有界性。** 外側の $\mathcal P(x)$ から $∃i\,θ(i,y,\vec p)$ を満たす $y$ を分出する。それぞれの $y$ が初めて現れる最小の順序数を置換で集める。これらの順序数の和集合が求める上界になる。最小の段階が一意なので、選択関数を別に仮定する必要はない。

```lean
import Tsumugi.SetTheory
open Tsumugi.SetTheory
universe u
variable {U : Type u} {E : MembershipRel U} {wf : WellFounded E} {c : BaireCode E}

example (v : ZF E (UniverseClass U)) (d : Constructible.LevelDefinition E wf c.space)
    (r : Constructible.GraphReflection E wf c.space) : InnerModel E (LReal E wf c) :=
  LReal.innerModel_of_definition wf c v d r

example (v : ZFC E (UniverseClass U)) (d : Constructible.LevelDefinition E wf c.space)
    (r : Constructible.GraphReflection E wf c.space)
    (ad : InternalADIn E (LReal E wf c) c.real c.space) : Worlds E wf c :=
  Worlds.ofLevelDefinition v d r ad
```

この経路でも、$θ$ の具体的な構成と条件3の証明は残る。外側の ZFC だけから内側の ZF を導いたとは主張していない。

## 4. 実数の共有とゲームの決定性

[RealCoding.lean](../Tsumugi/SetTheory/RealCoding.lean) の `BaireCode` は、標準的な有限順序数、$ω$、全ての外部対局 $x:ℕ→ℕ$ の符号、および符号全体の集合を与える。対局を 1 と 0 が交互に現れる二進列とみなし、最初の 1 の塊の長さを $x(0)+1$、次の 0 の塊の長さを $x(1)+1$ とする。1 の位置の集合が実数の符号になる。単射性と両方の値がどこまでも現れることを [Blocks.lean](../Tsumugi/SetTheory/Blocks.lean) で証明した。

[Determinacy.lean](../Tsumugi/SetTheory/Determinacy.lean) では有限履歴と自然数の全単射を構成し、両方の合成が恒等写像になることを証明した。従って戦略も一つの実数で符号化できる。実数全体が内側に入ると、対局と戦略のガードは外せる。勝利集合のガードは残る。

$$
\mathrm{AD}^{L(ℝ)}
\quad\Longleftrightarrow\quad
∀A∈\mathcal P^{L(ℝ)}(ℝ),\;\mathrm{Determined}(A).
$$

右辺では既存の `Game.Determined` を使える（`LReal.ad_iff`）。また [DefinableGames.lean](../Tsumugi/SetTheory/DefinableGames.lean) では、外側で Δ₀ 式によって定義したゲームが非決定的なら、パラメータをすべて内側から取ることはできないと示した。

### 一般の領域における部分集合の判定

`InternalADIn` と `PayoffsIn` は $A⊆ℝ$ を $∀x∈M\,(x∈A→x∈ℝ)$ と読む。従来の `InternalAD` と `Payoffs` は $x$ を外側全体で動かす。$M$ が推移的で $A∈M$ なら $A$ の要素は全て $M$ に入るため、判定は一致する（`internalADIn_iff_of_transitive`、`payoffsIn_iff_of_transitive`）。

[非推移的な領域のテスト](../TsumugiTest/SetTheory.lean) では、非決定的なゲームを表す集合 $A$ に $M$ から見えない実数以外の元を一つだけ加える。こうすると外側の部分集合判定では $A$ が対象から外れ、内側の判定では残る。全ての対局と戦略を共有していてもこの差は生じる。この例には ZF を仮定しない。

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
