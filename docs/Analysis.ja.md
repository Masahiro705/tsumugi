# 紬の実数・複素数と微積分

[解析の入口](../Tsumugi/Analysis.lean) · [境界例のテスト](../TsumugiTest/Analysis.lean) · [代数の入口](../Tsumugi/Algebra.lean) · [論理の設計](Guide.ja.md)

$x^2$ と $|x|$ はどちらも原点で値が 0 になる。微分すると、前者の微分係数は 0 で、後者には微分係数がない。この違いを、そのまま二つの定理文に書ける。

```lean
import Tsumugi.Analysis
open Tsumugi

example : (Real.deriv (fun x => x*x)).Graph 0 0 := by
  have h := hasDerivAt_square (0 : Real)
  rw [zero_add] at h
  exact Real.deriv_graph.mpr h

example : ¬ (Real.deriv Real.abs).Defined 0 := Real.deriv_abs_undefined
```

`Graph x y` は、入力 $x$ が定義域に属し、そこでの値が $y$ であることを同時に述べる。値だけが欲しいときは `eval x h` に定義域の証明 $h$ を渡す。実数の等号や定義域を判定するアルゴリズムは仮定しない。

## 1　どの実数を使っているか

| 型 | データ | 使い分け |
| --- | --- | --- |
| `RealCut` | 非空、真部分、下に閉じ、最大元をもたない有理数の集合 | 非空で上に有界な族の和集合を作れる |
| `Real` | `RealCut.LocatedCut` の別名 | 二つの有理数の間に隙間を設けた比較ができ、加法逆元・乗法・完備性を使える |
| `Complex` | `AdjoinI Real` の別名 | 実部と虚部をもち、既存の共役、座標、二次形式を再利用できる |

実数 $x$ の切断を $L_x$ とする。追加の条件は
$$
  p<q \quad\Longrightarrow\quad p\in L_x\ \lor\ q\notin L_x
  \qquad(p,q\in\mathbb Q).
$$
これを locatedness と呼ぶ。任意の実数どうしの等号判定は要求しない。$x<y$ の証拠は $r\notin L_x$ かつ $r\in L_y$ となる有理数 $r$ の存在である。$x\le y$ は包含 $L_x\subseteq L_y$ である。

[非負の積](../Tsumugi/Algebra/RealCuts/ProductCone.lean)は非負の有理下界どうしの積より小さい有理数を集めて作る。非負の部分で分配法則を証明し、[符号付きの積](../Tsumugi/Algebra/RealCuts/Product.lean)へ進む。ここでは $x=\max(x,0)-\max(-x,0)$ と書く。二項の最大値は切断の和集合だから、$x$ の符号を決めずに済む。差の表示への非依存性を利用して結合則を証明した。

[逆数](../Tsumugi/Algebra/RealCuts/ProductInverse.lean)は $0<x$ または $x<0$ という条件 `Real.Apart x` で構成できる。この条件が $\exists y,xy=1$ と同値であることも証明した。`x ≠ 0` からこの二択を得る原理を追加すると、紬の通常の体の仕様を満たす。その十分条件の一つが排中律である。

```lean
import Tsumugi.Algebra.Complex
open Tsumugi

example {x y : Real} : Real.reciprocal.Graph x y ↔ x*y = 1 :=
  Real.reciprocal_graph

example : IsField Real ↔ ∀ x : Real, x ≠ 0 → Real.Apart x :=
  Real.isField_iff

example (em : EM) (z : Complex) (h : z ≠ 0) :
    letI := Complex.field em
    z * Field.inv z h = 1 := by
  letI := Complex.field em
  exact mul_inv_cancel z h
```

[平方根](../Tsumugi/Algebra/RealCuts/Sqrt.lean)の切断は $p<0$ または $p^2<x$ で定める。公開演算は $0\le x$ を要求し、非負で二乗が $x$ になるという仕様をもつ。複素数では $\lvert z\rvert=\sqrt{(\Re z)^2+(\Im z)^2}$ を常に構成できる。[三角不等式](../Tsumugi/Analysis/Modulus.lean)は既存の `RCLike.Frame.triangle_sq` にこの長さを入れて得る。ガウス有理数の $1+i$ には有理数値の長さがなかったが、ここでは実数値の長さがある。

## 2　完備性で何を使ったか

[極限](../Tsumugi/Analysis/Limit.lean)の `Tendsto f F G` は、$G$ の各条件を $f$ で引き戻すと $F$ でやがて成立するという意味である。数列では $F$ を自然数の末尾で与える。相対極限では近傍を集合に制限する。空集合への制限はすべての条件を満たしてしまうため、極限の一意性には `F.NeBot` を要求する。これは成立する各条件に実際の点があるという形である。

実数の近傍は正の有理数 $e$ による閉じた誤差範囲 $|y-x|\le e$ を使う。任意に小さな $e$ が使える。複素数については二座標の収束と、絶対値による収束の両方を [同じ極限に結びつけた](../Tsumugi/Analysis/Complex.lean)。

**コーシー完備性。** [極限の構成](../Tsumugi/Analysis/Complete.lean)では、やがて $f(i)$ の下界になる切断をすべて合併する。振れ幅が $d$ 以下の部分では、合併した切断は $f(i)-d$ と $f(i)+d$ の間に挟まれる。この評価から、合併が実数を定めることと、そこへの収束を同時に得る。各精度の代表点を無限に集める操作は要らない。タグ付き分割のフィルターにもそのまま使える。

```lean
import Tsumugi.Analysis
open Tsumugi

example (s : Nat → Real) (h : Real.Cauchy s Filter.atTop) :
    Converges s (h.limit Filter.atTop_neBot) := h.tendsto Filter.atTop_neBot

example (f : Nat → Real) :
    Real.series.Defined f ↔ Real.Cauchy (prefixSum f) Filter.atTop :=
  Real.series_defined_iff f
```

**上限と単調収束。** [上限の定理群](../Tsumugi/Analysis/Supremum.lean)では二つの結論を区別する。`IsLUB` は順序に関する最小上界性、`IsSupremum` は上界性と、上限未満の各有理数を超える項の存在である。後者から前者が従う。

| 証明した主張 | 論理上の条件 |
| --- | --- |
| 増加列が収束することと、上に有界かつ `LocatedAbove` であることが同値 | 追加原理なし |
| 有理数の有界増加列が実数に収束するという原理と LPO が同値 | 追加原理なし |
| 実数の有界増加列がすべて収束するなら LPO | 追加原理なし |
| LPO から実数の有界増加列すべての収束を導く | この証明では二元集合上の可算選択 `CountableChoiceOn Bool` を使用 |
| 非空で上に有界な任意の小さい族に `IsSupremum` を満たす実数があるという原理と排中律が同値 | 追加原理なし |

LPO は、任意の二値列について「どこかに真が現れる」か「全項が偽」のいずれかが成立するという命題である。例えば二値列を先頭から $n$ 番目まで調べ、真が既に現れたら 1、まだなら 0 とした列は有界で単調に増加する。この列の極限を精度 $1/3$ で知ることができれば、真がいつか現れるかを区別できる。逆向きに実数列を扱うとき、各項が有理数の隙間に対して返す二つの答えのうち一つを各項ごとに選び、二値列にまとめる。この操作だけに二元集合上の可算選択を使う。その必要性や、単なる最小上界の存在と排中律の同値性までは主張していない。

[級数](../Tsumugi/Analysis/Series.lean)では `prefixSum f n` が $0$ 番から $n-1$ 番までの和を表す。この順に取った和の極限を `HasSeries f x` と書く。並べ替えへの不変性は含めない。$1/(n+1)\to0$ と、差分に分解した $\sum_{n=0}^\infty 1/((n+1)(n+2))=1$ を証明した。

## 3　微分係数の存在と一意性

[微分の定義](../Tsumugi/Analysis/CalculusBasic.lean) `HasDerivWithinAt f d s x` は次を意味する。

> $d$ の任意の近傍 $U$ について、$x$ に十分近い $s$ の各点 $y$ で
> $f(y)=f(x)+(y-x)m$ を満たす $m\in U$ が存在する。

$y=x$ でも $m=d$ を使える。$m$ は近傍と点ごとに存在すればよく、関数 $y\mapsto m(y)$ を一斉に選ぶ必要はない。この順序で量化すると、[連鎖律](../Tsumugi/Analysis/CalculusRules.lean)の証明で二つの増分の係数を掛けることができる。内側の関数が局所的に定数でも同じ証明が通る。相対微分の合成では、内側の関数が基点の近くで外側の接近集合に入ることを使う。

**普通の差商との関係。** [差商による判定](../Tsumugi/Analysis/CalculusQuotient.lean)では、体上でこの条件から、$y-x\ne0$ での差商が $d$ に収束することを導いた。逆向きは近くの点について $y=x\lor y\ne x$ があればよい。さらに基点との等号を判定できれば、基点の値を $d$ とする連続な傾きの関数を明示できる。三つの命題の仮定を別々に表示した。

**孤立点。** $s=\{x\}$ では、どの $d$ も上の条件を満たす。そこで `derivWithin` は微分係数が一意に存在するときだけ値を返す。`RegularApproach s x` はどれほど近くにも $y\in s$ があり、$y-x$ を掛ける写像が単射になるという条件である。この条件と近傍の分離性から一意性を証明した。実数では有理数幅の増分で片側から近づけるため、$a<b$ のとき $[a,b]$ の端点でも一意性が得られる。

**一意解から値を取り出す仕組み。** [UniqueDescription](../Tsumugi/Data/UniqueDescription.lean) は値域を一つに固定する。[実数の場合](../Tsumugi/Algebra/Real.lean)、一意解をもつ述語 $P$ に対し、$p$ が求める切断に属することを $\exists x,\ P(x)\land p\in L_x$ で定義する。一意性からこれが解の切断と一致する。複素数では実部と虚部にこの構成を使う。どちらにも全型にわたる一意選択を引数として渡す必要はない。

```lean
import Tsumugi.Analysis
open Tsumugi

example (x : Real) (f : Real → Real) :
    ¬ (derivWithin f (fun y => y = x) Real.description).Defined x :=
  derivWithin_singleton_undefined f _ x

example (cs : List Real) (x : Real) :
    (Real.deriv (Horner.eval cs)).Graph x (Horner.evalDeriv cs x).2 :=
  Real.deriv_graph.mpr (Horner.hasDerivAt cs x)
```

[多項式の計算](../Tsumugi/Analysis/CalculusHorner.lean)はホーナー法で値と微分係数を一度に求める。[商の微分](../Tsumugi/Analysis/RealInverse.lean)では、分母が 0 から離れている点の近くで商も引き続き定義できることを証明に含めた。

[複素微分](../Tsumugi/Analysis/AdjoinI.lean)では実軸と虚軸に平行な直線への制限を調べる。複素微分係数が $a+bi$ なら、実部・虚部の偏微分の組は水平方向で $(a,b)$、垂直方向で $(-b,a)$ になる。これでコーシー・リーマン方程式の必要性が従う。共役写像 $z\mapsto\bar z$ は連続だが、複素差商の値が水平方向で $1$、垂直方向で $-1$ となり、どの点にも複素微分係数がない。偏微分の存在と方程式だけで十分だという主張は含まない。

## 4　積分を作ってから微分する

[タグ付き分割](../Tsumugi/Analysis/RiemannPartition.lean)は各小区間 $[x_i,x_{i+1}]$ に評価点 $t_i$ を一つ持つ。すべての小区間の幅が十分に小さければ、どの分割と評価点を使っても
$$
 \sum_i (x_{i+1}-x_i) f(t_i)
$$
が指定した値に近いというのが [HasRiemannIntegral](../Tsumugi/Analysis/RiemannBasic.lean) の条件である。$a\le b$ を含め、いくらでも細かい分割が存在することを証明している。$a=b$ ではすべての関数の積分が 0 になる。$b<a$ はこの演算の定義域外である。

**一様連続なら積分が存在する。** 二つの分割の端点をまとめて整列すると、任意の実数の大小を判定する問題が生じる。そこで [各小区間の重なり](../Tsumugi/Analysis/RiemannContinuous.lean)を次の式で計算する。$x\le y,\ u\le v$ とし、$\vee$ は二数の最大値を表す。
$$
 \ell([x,y]\cap[u,v])=((y\vee u)-(x\vee u))-((y\vee v)-(x\vee v)).
$$
片方の分割について足すともう片方の区間幅が残る。重なりが正なら二つの評価点の距離は最大幅の二倍以下になる。この評価から二つのリーマン和の差を一様に抑え、コーシー完備性で積分値を得る。

**微積分の基本定理には二つの向きがある。**

1. [積分から微分へ](../Tsumugi/Analysis/RiemannSlope.lean)。$F(v)-F(u)=\int_u^v f$ が区間内で成立していれば、$f$ がある点 $x$ で相対連続であることから、その点での $F$ の相対微分係数として $f(x)$ を得る。始点を固定した積分だけが与えられた場合も、`HasRiemannIntegral.sub_left` で必要な区間の積分を導ける。
2. [微分から積分へ](../Tsumugi/Analysis/RiemannPrimitive.lean)。`UniformDerivativeOn F f s` は、先ほどの増分の係数が $f(x)$ に近くなる半径を $x$ によらず取れることをいう。この条件で $\int_a^b f=F(b)-F(a)$ を証明した。各小区間を評価点で分け、両側の誤差を足すと総誤差は許容誤差と区間長の積以下になる。各点での微分可能性だけを仮定した主張へは広げていない。

一様連続な $f$ には [原始関数](../Tsumugi/Analysis/Primitive.lean) $F(x)=\int_a^x f$ を実際に作れる。区間外の引数は近い方の端点に移して定義する。したがって右端で保証するのは左からの微分である。区間外の値に影響される両側微分を結論にすると、定数関数 $f=1$ でも正しくない。

```lean
import Tsumugi.Analysis
open Tsumugi

example (f : Real → Real) (a b : Real) (hab : a < b)
    (h : UniformContinuousOn f (Real.Icc a b)) :
    (derivWithin (Real.primitive f a b (Real.le_of_lt hab) h)
      (Real.Icc a b) Real.description).Graph b (f b) :=
  Real.primitive_derivWithin hab h ⟨Real.le_of_lt hab, Real.le_refl _⟩

example : HasRiemannIntegral (fun x : Real => x+x) 0 1 1 := by
  have h := hasRiemannIntegral_double (Real.le_of_lt Real.zero_lt_one)
  rwa [one_mul,zero_mul,neg_zero,add_zero] at h
```

[複素数値の場合](../Tsumugi/Analysis/ComplexSum.lean)には、級数の和と実区間上の積分をともに実部・虚部の二つの条件に分解できる。例えば $t\mapsto 2t+i$ の $[0,1]$ 上の積分は $1+i$ になる。実数によるスカラー倍は既存の `RCLike.extension` から得る。汎用の `HasRiemannIntegral` でこの作用を使う場合、`open scoped Tsumugi.Complex` を宣言する。`Complex.integral` の利用だけなら不要である。

## 5　中間値の定理はどの上限を使うか

[中間値の定理](../Tsumugi/Analysis/IntermediateValue.lean)では、$a\le b$、$f(a)\le c\le f(b)$、$[a,b]$ 上の相対連続性を仮定する。考える集合は
$$
 S=\{x\in[a,b]\mid f(x)\le c\}.
$$
`Real.intermediateValue_of_located` で追加する条件は、この $S$ の `LocatedAbove` だけである。つまり任意の有理数 $p<q$ に対し、$p$ を超える $S$ の点があるか、$q$ が $S$ の上界になる。これで $s=\sup S$ を作れる。$f(s)>c$ なら $s$ の十分近くに $S$ の元がない。$f(s)<c$ なら $b$ での条件と連続性から $s<b$ が従い、$s$ のすぐ右に $S$ の元がある。いずれも矛盾する。

- `Real.intermediateValue` は排中律から上の条件を得る。一般の中間値の定理に排中律が必要だという逆向きは主張しない。
- `Real.StrictMonoOn.intermediateValue` は $f$ が狭義単調増加なら追加原理なしで解の一意存在を与える。$p<r<t<q$ となる有理数を二つ取る。区間の端で結論がすぐに出る場合を除くと $a<r<t<b$ とできる。$f(r)<f(t)$ から $f(r)<c$ または $c<f(t)$ を得て、前者では $r$ が証人になり、後者では $q$ が上界になる。

[テスト](../TsumugiTest/Analysis.lean)ではこの定理を $[0,1]$ 上の $x\mapsto x^2$ に適用し、切断で平方根を直接作った証明とは別に、各 $c\in[0,1]$ の平方根の一意存在を確かめている。

## 6　Mathlib との比較

以下は [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/v4.37.1/Mathlib) の設計を、定義域と論理的仮定を追跡する目的で調べた結果である。Mathlib の全域関数には、合成や書き換えを簡潔にできる利点がある。`HasDerivAt` や `HasSum`、`IntervalIntegrable` もあり、存在や可積分性を別途証明できる。ここでの課題は、値の等式だけが手元に残ったときに、何が読み取れるかである。

| 着目した仕様 | 紬で採った方法とその代償 |
| --- | --- |
| [実数の表現](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Basic/Real/Basic.lean#L35-L40) は有理コーシー列の同値類 | 切断の述語から一意解や極限を直接作れる。乗法は非負部分の積から組み立てる手間がある。両ライブラリの実数型を比較する同型は実装していない |
| [実平方根](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/Real/Sqrt.lean#L146) は負の入力でも 0 | 定義域は非負の実数。複素絶対値では二乗和の非負性を内部で証明する |
| [差商の基点](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/Calculus/Deriv/Slope.lean#L50-L54) では零の逆元の規約が現れる | 微分の基本定義では増分を因数分解する。差商へ移るとき分母の非零性を渡す |
| [微分不能・相対微分の非一意性](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L239-L248) に伴う値 0 | 微分関係と部分写像を併設。後者の評価には一意存在が必要になる |
| [総和の規約](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Topology/Algebra/InfiniteSum/Defs.lean#L211-L213) では指定した方法で和が存在しない場合に加法版の `tsum` が 0 | `HasSeries` は自然数順の部分和を明示する。発散時に値を与えない。任意の添字や並べ替えを扱う Mathlib の一般性は持たない |
| [区間積分](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L739-L745) は区間可積分でないとき 0 | 紬の積分はタグ付きリーマン和の極限である。逆向きの区間、測度に関する積分とは仕様が異なる。両者の一致定理は未実装 |

## 7　検証と範囲

`sh scripts/check.sh` で全体のビルド、[主要定理の公理検査](../TsumugiTest/Axioms.lean)、[明示的な仮定の検査](../TsumugiTest/Audit.lean)、文書例のコンパイル、カーネルでの再検証を行う。`#print axioms` の出力には引数として渡す排中律や可算選択は現れない。後者は定理文と `#tsumugi_inputs` で確認する。公理一覧が空でも、使われた仮定がすべて必要であることまでは従わない。

扱った微分は一変数のスカラー値関数が中心である。多変数のフレシェ微分、平均値の定理、指数・対数・三角関数、留数定理、測度・ルベーグ積分などはこの実装に含めていない。
