# 紬で学ぶ数と線形代数

同じ左辺をもつ二つの式を考える。

$$
x+y=1,\qquad x+y=b.
$$

$b=0$ なら矛盾し、$b=1$ なら $(1-t,t)$ が全解である。係数行列はどちらも同じで、階数は 1、逆行列は存在しない。**「逆行列がない」と「解がない」は違う。** 紬では、係数行列だけから決まる事実と右辺に依存する事実を別々に検査できる。

```lean
import Tsumugi.Linear
open Tsumugi

def A : Matrix Rational 2 2 := Matrix.two 1 1 1 1

example : A.rank = 1 := by decide
example : A.nullity = 1 := by decide
example : A.inverse? = none := by decide
example : (A.solve? (fun _ => 1)).isSome := by decide
example : (A.solve? (fun i => if i = 0 then 1 else 0)).isNone := by decide
```

## 1　何を読み込むか

| 読みたい内容 | 入口 | 最初に読む証明 |
| --- | --- | --- |
| 自然数・整数・有理数・ガウス有理数 | [Tsumugi.Algebra.Numbers](../Tsumugi/Algebra/Numbers.lean) | [分数の等号](../Tsumugi/Algebra/Numbers/Fractions.lean)、[順序と床関数](../Tsumugi/Algebra/Numbers/Order.lean) |
| デデキント切断 | [Tsumugi.Algebra.RealCuts](../Tsumugi/Algebra/RealCuts.lean) | [上限と下限](../Tsumugi/Algebra/RealCuts/Sup.lean)、[加法逆元の条件](../Tsumugi/Algebra/RealCuts/Located.lean) |
| 代数構造と有限和 | [Tsumugi.Algebra](../Tsumugi/Algebra.lean) | [体と除法](../Tsumugi/Algebra/Basic.lean)、[二重和の交換](../Tsumugi/Algebra/FiniteSum.lean) |
| 部分空間と基底 | [Tsumugi.Linear.Basis](../Tsumugi/Linear/Basis.lean) | [基底の長さ](../Tsumugi/Linear/Basis/Dimension.lean)、[座標](../Tsumugi/Linear/Basis/Coordinates.lean) |
| 商空間と直和 | [Tsumugi.Linear.Quotient](../Tsumugi/Linear/Quotient.lean) | [第一同型定理](../Tsumugi/Linear/Quotient/Isomorphism.lean)、[グラスマンの公式](../Tsumugi/Linear/Quotient/Grassmann.lean) |
| 計算と証明を併用する線形代数 | [Tsumugi.Linear](../Tsumugi/Linear.lean) | [消去法](../Tsumugi/Linear/Solve.lean)、[階数](../Tsumugi/Linear/Rank.lean)、[固有空間](../Tsumugi/Linear/Eigen.lean)、[直交化](../Tsumugi/Linear/Orthogonal.lean) |

従来の `import Tsumugi` は小さく保っている。数学的な仮定は型を読み、証明が使った公理は `#print axioms` や `#tsumugi_audit` で確認する。[回帰テスト](../TsumugiTest/LinearAlgebra.lean) は両方を検査する。

## 2　Mathlib の規約をどこで変えたか

比較対象は Mathlib **v4.37.1**。以下はソースが定める規約であり、矛盾を示す反例ではない。とくに全域の演算は、式変形を一様に書ける利点がある。紬では、値だけを見て定義域内だったか判断できない場面を減らす。

| 問題になる場面 | Mathlib または Lean の規約 | 紬で見える条件 |
| --- | --- | --- |
| $0/3$ と $3/0$ | [div_zero](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Algebra/GroupWithZero/Basic.lean#L411) は零除算を 0 に全域化する | `quotient a b h` は $b\ne0$ を要求する。等号判定付きの体で、`fieldDiv?` は分母が非零の 0 の商を `some 0`、零除算は `none` と区別できる |
| $2-3$ と $2-2$ を自然数で計算する | Lean の自然数の減算は 0 で打ち切る | `natDifference? a b = some c` と $c+b=a$ が同値。整数に移しても整合する |
| 無限次元と零次元 | [Module.finrank](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/LinearAlgebra/Dimension/Finrank.lean#L65) は基数値の次元を自然数に写し、無限の場合は 0 となる | `HasDimension S n` は長さ $n$ の有限基底が存在するという命題。0 には零空間という意味しかない |
| 特異な正方行列 | [nonsing_inv_apply_not_isUnit](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L165-L173) では逆行列を零行列とする | `inverse? A = some B` は $AB=BA=I$ と同値。空行列にも適用できる |
| 元の型を変える関数を部分適用する | [Matrix.map](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/LinearAlgebra/Matrix/Defs.lean#L121) は行列を先に取る | `Matrix.map f A` の順で、`List.map (Matrix.map f)` と書ける |
| 上に有界でない集合の上限 | [ConditionallyCompleteLinearOrder](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Order/ConditionallyCompleteLattice/Defs.lean#L80) はその値を空集合の上限と同じにする | `RealCut.sup` は非空性と上界の存在を要求する。空集合と全体集合についてはグラフに値がないことを証明する |
| 行列から階数を求める | [Matrix.rank](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/LinearAlgebra/Matrix/Rank.lean#L135) は一般の半環にも定義される非計算的な次元 | 紬の `Matrix.rank` は等号判定付きの体で実行できる。像の次元との一致を `rank_spec` が保証する |

型の適用範囲にも差がある。Mathlib には任意の行・列の添字型、基数値の次元、単元や逆元の証拠を取る別の API もある。紬の行列は有限順序数 `Fin n` に絞った。Lean 本体の演算や記法は書き換えていない。普通の `Nat` の減算を使えば従来どおり打ち切られる。

## 3　数をどのように積み上げるか

自然数と整数には Lean の `Nat` と `Int` を用い、既存の演算が半環・可換環の法則を満たすことを登録する。例えば $7$ を $3$ で割ると、ユークリッド除法なら商 $2$、余り $1$ となり、割り切れることを要求する整数の除法では値がなく、有理数の除法では $7/3$ になる。整数の除法で値が得られることと、有理数として割った結果がその整数になることの同値を証明した。

有理数は $b\ne0$ の整数対 $(a,b)$ を $ad=cb$ で割った商である。分母の符号は自由であり、分母が負のときに大小関係が逆転することを考慮している。加法・乗法の結果は最大公約数で約分し、その前後で同じ商の元を表すことも証明する。

```lean
import Tsumugi.Algebra
open Tsumugi
open Tsumugi.Rational (frac ofInt)

example : natDifference? 2 3 = none := rfl
example : natDifference? 2 2 = some 0 := rfl
example : frac 1 2 (by decide) = frac (-3) (-6) (by decide) := by decide
example : (frac 7 (-3) (by decide)).floor = -3 := by decide
example : Division.intExactDiv? 7 3 = none := by decide
example : fieldDiv? (ofInt 7) (ofInt 3) = some (frac 7 3 (by decide)) := by decide
example (a b q : Int) : Division.intExactDiv? a b = some q ↔
    fieldDiv? (ofInt a) (ofInt b) = some (ofInt q) := Rational.intExactDiv?_iff a b q
example : fieldDiv? (ofInt 3) 0 = none := by decide
example : fieldDiv? 0 (ofInt 3) = some 0 := by decide
example : fieldDiv? (1 : GaussianRational) AdjoinI.i = some (-AdjoinI.i) := by decide
```

$\mathbb Q(i)$ の構成では、$i^2=-1$ という関係だけで体になるとは限らない。$a^2+b^2=0$ から $a=b=0$ が従うという条件を `AnisotropicSumSquares` として分離し、有理数では平方の非負性から証明する。この条件のもとで共役とノルム平方による逆元公式が使える。

## 4　実数の順序と排中律

`RealCut` は非空で、全体ではなく、下に閉じ、最大元をもたない有理数の集合である。$r$ に対応する切断には $r$ 自身を入れない。上限は和集合で構成できる。下限を単純な共通部分にすると、正の有理数すべてに対応する切断の共通部分は 0 を含んでしまう。そのため下界全体の上限を取る。

切断 $X$ が *located* であるとは、任意の有理数 $p<q$ について $p\in X$ または $q\notin X$ を示せることをいう。二つの端点の間には幅があるため、一点での所属判定とは強さが違う。紬ではこの性質をもつ切断に加法群の構造を与えた。

重要な例は任意の命題 $P$ から作る $\{0\}\cup\{1\mid P\}$ である。上限が必ず located なら、$0<1/2$ を使って $P\lor\neg P$ を導ける。逆も成り立つ。ここで排中律が必要になる箇所は「和集合を作る」段階より先にある。

```lean
import Tsumugi.Algebra.RealCuts
open Tsumugi Tsumugi.RealCut

example (S : RealCut → Prop) (h : ∃ x, S x) (b : ∃ u, UpperBound S u) :
    IsLUB S (sup S h b) := isLUB_sup S h b
example : LocatedSup ↔ EM := locatedSup_iff_em
example : (∀ x : RealCut, ∃ y, x + y = 0) ↔ EM := all_invertible_iff_em
```

ここまでの切断に、[実数と複素数の構成](Analysis.ja.md)で乗法、定義域をもつ逆元、平方根を加えた。体の構造が必要なら、そのための論理的仮定を明示する。以下の線形代数は引き続き各定理に必要な代数構造だけを使う。

## 5　線形独立から次元まで

### 体の性質、逆元の値、計算に使う判定

$K$ 上のベクトル空間を表すには `[CommRing K] [IsField K] [AddCommGroup V] [Module K V]` で足りる。`VectorSpace K V` はこの状況での `Module K V` の別名である。線形写像が零を保つことは零スカラーの作用から従う。この議論は半環上の半加群でも通る。

| 段階 | Lean で渡すもの | できること |
| --- | --- | --- |
| 1　体であるという命題 | `[CommRing K] [IsField K]` | $0\ne1$ と、非零の各 $a$ について $ab=1$ を満たす $b$ の存在を使う。逆元の一意性も証明できる |
| 2　非零元の逆元を返す操作 | `[Field K]` | `Field.inv a ha` を式に書ける。ここで `ha : a ≠ 0` が必要になる |
| 3　判定付きの操作 | `[Field K] [DecidableEq K]` | ピボットを探し、階数や解の表示をデータとして返せる。実行には各操作の計算できる実装を使う |

上の段階を必要に応じて使い分ける。段階2から1は自動で得られる。1から2へ進むときは `IsField.toField K uc` に一意選択を明示的に渡す。この方法で得る逆元は、既に逆元の実装がある場合に元の値と一致する。この一致を証明したのが `Field.inv_agrees` である。一意選択自体は計算方法を与えない。

零に関する論理的な条件は独立に指定する。等号判定があれば、任意の $a$ について $a=0\lor a\ne0$ が従う（`ZeroCases`）。そこから $\neg\neg(a=0)\Rightarrow a=0$ も従う（`StableZero`）。この含意を逆向きに使う型クラスの登録はない。たとえば第1段階に `ZeroCases` を加えれば、全解の表示が存在することを命題として証明できる。

[定理ごとの仮定と公理の対照表](LinearAssumptions.ja.md) に全モジュールの見直し結果を載せた。

### 線形独立と座標

リスト $b=(b_0,\ldots,b_{n-1})$ は順序と重複を保つ。$L_b(p)=\sum_i p_i b_i$ とおく。紬での `LinearIndependent K xs` は、任意の半環上で

$$
 L_b(p)=L_b(q)\quad\Longrightarrow\quad \forall i,\ p_i=q_i
$$

を意味する。`linearIndependent_ofFn_iff` が座標写像の単射性との同値を、`span_eq_range` がその像と生成空間の一致を与える。`IsBasis.uniqueCoordinates` は座標の存在と一意性を命題として返す。座標そのものを返す一般の `IsBasis.coordinates` は一意選択を引数に取る。

しかし、有限座標空間 $K^m$ では等号判定付きの体 $K$ に対して、基底の列を行列にして連立方程式を解くだけで座標を計算できる。`h : S.IsBasis (List.ofFn b)` を基底の証明とすると、[計算用API](../Tsumugi/Linear/Basis/Compute.lean) は次の三つを区別する。

- `h.coordinates? x = some c` は $L_b(c)=x$ と同値。
- `h.coordinates? x = none` は $x\notin S$ と同値。
- `h.computedCoordinates` は定義域 $S$ の証明付き部分関数であり、既存の一意選択を用いた座標関数とグラフが一致する。

実際に基底 $(1,1,0),(1,0,1)$ を考えると、$(5,3,2)$ の座標は $(3,2)$、$(5,3,4)$ は生成空間の外、零ベクトルの座標は $(0,0)$ になる。空基底でも零空間の座標は空の組として存在する。[回帰試験](../TsumugiTest/BasisCompute.lean) はこれらの計算と、重複したベクトルが基底でないことを検査する。一般の連立方程式の `Matrix.solve?` は解が複数でも一解を返せるので、座標APIには別に基底の証明を要求する。

Mathlib v4.37.1 の [`Basis`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/LinearAlgebra/Basis/Defs.lean#L87-L92) は任意の添字集合について座標の線形同値をデータとして保持し、独立性と生成性の証明から構築する [`Basis.mk`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/LinearAlgebra/Basis/Basic.lean#L114) は非計算的である。紬はこの一般性を否定せず、有限座標空間について計算の経路を追加する。具体的に実行可能な体の演算・等号判定が必要であり、任意の体の構造を与えただけで実行可能性が得られると主張するものではない。

部分半加群 $S$ を法とするときは、$s,t\in S$ に対して $L_b(p)+s=L_b(q)+t$ なら全係数が一致することを要求する。これが `S.IndependentMod xs` である。後で定義する商への射影を通した族の独立性と同値になる。$S=0$ が通常の独立性である。

**順番に生成空間の外にあるか調べるだけで十分だろうか。** 旧来の `IndependentOver` は、各ベクトル $x$ を追加する前に $ax\in S\Rightarrow a=0$ を検査する。環上では減算によりこの検査から係数の一意性が従う。半環では、次の例が二つを分ける。

ブール半環 $\mathbb B$ の加法を OR、乗法を AND とする。$x=(1,1),y=(1,0),z=(0,1)$ をこの順で加えると、$x$ は零でなく、$y$ は $x$ から生成できず、$z$ も $x,y$ から生成できない。それでも $x=y+z$ であり、3 個のベクトルは 2 個で生成できる。[反例の検査](../TsumugiTest/SemiringSRC.lean) では、逐次条件の成立と `IndependentMod` の不成立を両方証明している。環向けの証明で旧形式が必要なら `linearIndependent_iff_independentOver` を使う。

### 非自明な可換半環上の Strong Rank Condition

$R$ を可換半環とする。$F:R^m\to R^n$ が線形かつ単射で、$n<m$ なら $1=0$ が従う。従って $0\ne1$ のもとで $m\le n$ である。ここでは加法の消去則も仮定しない。[証明本体](../Tsumugi/Linear/StrongRankCondition.lean) には二つの工夫がある。

**1. 二つの入力を一組にして運ぶ。** $T=R\times R$ に成分別の和と

$$
(a,b)(c,d)=(ac+bd,ad+bc)
$$

を入れる。$D=\{(a,a)\mid a\in R\}$ は任意の元による乗法で閉じ、$s=(0,1)$ とおけば $1+s=(1,1)\in D$ である。$s$ を掛けると左右が入れ替わる。$F$ を左右に同時に作用させる $G(x,y)=(Fx,Fy)$ は $T$ 線形であり、$Gz$ が全成分で $D$ に入れば、単射性から $z$ も全成分で $D$ に入る。対を差に変換する操作は一切要らない。

**2. ピボットの可否を判定する代わりに、消去に必要な含意を帰納法で受け取る。** `collapse` は、任意の可換半環 $T$ と、任意の元による乗法で閉じ $1+s\in D$ を満たす部分集合 $D$ について、次を示す。

$$
 n<m,\qquad
 \forall z,\quad dGz\in D^n\ \Rightarrow\ dz\in D^m
 \qquad\Longrightarrow\qquad d\in D.
$$

先頭列を $a=G(e_0)$ とする。補題 `sweep` は $u=d$ から出発し、すでに調べた行で $u a_i\in D$ という事実を保持する。全行が済めば $u=dt$ と書いて $z=t e_0$ に仮定を適用すると $u\in D$ である。次の候補を $b=a_i$ とする。任意の $r$ で $urb\in D$ なら、倍率を $ur$ として残りの候補を調べられる。既に済んだ行は乗法で閉じているので保たれる。従って、残りの行に関する帰納法から

$$
 \forall r,\qquad urb\in D\ \Longrightarrow\ ur\in D
$$

を得る。これがこの段階で必要な消去則のすべてである。$b$ が零因子でも、$b=0$ かどうかわからなくてもよい。

残りの変数を $w$ として $\lambda(w)=G(0,w)_i$、$Lw=(s\lambda(w),bw)$ とおく。すると

$$
 (G Lw)_i=b s\lambda(w)+b\lambda(w)=(1+s)b\lambda(w)\in D.
$$

よってこの行を省いて $GL$ から $G'$ を作れる。$uG'w$ が全成分で $D$ に入れば、省いた行を戻して $uGLw\in D^n$。$u=dt$ なので仮定を $tLw$ に使うと $ubw_j\in D$。先ほどの含意により $uw_j\in D$ を得る。行と列が一つずつ減っても横長のままなので、列数に関する帰納法で $u\in D$ が従う。行が 0 本なら最初から全行が済んでいる。

対の半環で $d=1_T=(1_R,0_R)$ とすれば、結論 $d\in D$ がちょうど $1_R=0_R$ である。一般の命題について排中律を用いる箇所も、非零のピボットを選ぶ箇所もない。行列式も除算も使わない。

### 長さの比較と選択

独立な族 $x$ の各元を生成族 $y$ で表示する。有限個の表示を命題の中で集めれば、係数の線形写像 $A$ が得られる。$Ap=Aq$ なら元の $x$ についての和も一致し、独立性により $p=q$ となる。従って $|x|\le |y|$。二つの基底に両方向から適用すると長さが一致する。[リスト版](../Tsumugi/Linear/Basis/Length.lean) は係数関数を各位置で比較し、関数外延性も使わずに済む。倍率付きの比較 `length_le_scaled` では「相異なるものを相異なるものに移す」という弱い仮定に合わせ、二重否定した対角条件を用いる。有限個の二重否定をまとめるだけで、二重否定を外す原理は要らない。

`HasDimension S n` は「$S$ に長さ $n$ の基底がある」という意味で、有限自由性を含む。零半環ではどのベクトルも零であり、空リストと零ベクトル一つのリストがともに基底になる。`dimension_unique_iff_nontrivial` は、固定した半加群について基底の長さが存在すれば一意であることと $0\ne1$ の同値を述べる。

### 零次元と無限次元をどう区別するか

数列全体 $K^{\mathbb N}$ に長さ $n$ の基底があると仮定する。最初の $n+1$ 項への射影は全射である。任意の $n+1$ 項の後ろに零を並べればよいからである。ところが全射ならその基底の像が $K^{n+1}$ を生成する。非自明な可換半環上の長さの比較から $n+1\le n$ となり矛盾する。この議論に無限基底の存在定理は要らない。

```lean
import Tsumugi.Linear.Basis
open Tsumugi Tsumugi.Subspace

example {K : Type} [CommSemiring K] [NontrivialSemiring K] (uc : UniqueChoice.{0}) :
    (dimension uc).Graph (top K (Fin 0 → K)) 0 :=
  (dimension_graph uc).mpr (hasDimension_fin K 0)

example {K : Type} [CommSemiring K] (uc : UniqueChoice.{0}) :
    ¬ (dimension uc).Defined (top K (Nat → K)) :=
  dimension_undefined_sequences K uc
```

## 6　どこで選択や排中律が現れるか

| 目標 | 証明に渡す情報 | なぜそれで足りるか |
| --- | --- | --- |
| 階数・退化次数定理 `LinearMap.rank_nullity` | 非自明な可換半環、加法群である定義域、定義域・核・像の各次元 | 像の有限基底の原像を一つずつ存在命題の中で取り、核の基底の後ろに並べる |
| `rank_nullity_of_kNormal` | 非自明な可換半環、定義域の加法消去則、$k$-正規性と三つの次元 | 核の元を左右に一つずつ残したまま長さを比較する |
| `rank_nullity_of_finite` | `IsField` と定義域の次元、`EM` | 任意の部分空間に対し、現在の生成空間の外に元が残っているか場合分けする |
| `Matrix.exists_rank_nullity` | `IsField` と命題としての零・非零の場合分け | 有限個のピボットの選択をすべて存在命題の中で行う |
| `Matrix.rank_nullity` | `[Field K] [DecidableEq K]` | 有限行列では連立方程式で生成空間への所属を判定でき、核と像の基底が実際に計算できる |
| 第一同型定理 `first_isomorphism` | 半環上の線形写像で定義域が加法群 | $[x]\mapsto f(x)$ の線形性と全単射性を証明する。代表元を選ぶ関数は不要 |
| 逆の向きの線形写像 `firstIsoInv` | `UniqueChoice` | 原像の元を一つに決める必要はない。一意に決まる剰余類を取り出せばよい |
| グラスマンの公式 `dimension_sum_inter_eq` | 非自明な可換環と二空間、和、共通部分の各次元 | $S\times T\to S+T$ の加法写像のグラフに長さ比較を適用し、環上で成り立つ合同の性質を使う |

```lean
import Tsumugi.Linear
open Tsumugi
open Tsumugi.Subspace

example {K V W : Type} [CommSemiring K] [NontrivialSemiring K] [AddCommGroup V] [AddCommMonoid W]
    [Module K V] [Module K W] (f : LinearMap K V W) {n k r : Nat}
    (hn : (top K V).HasDimension n) (hk : f.ker.HasDimension k)
    (hr : f.range.HasDimension r) : n = k + r :=
  f.rank_nullity hn hk hr

example {K : Type} [Field K] [DecidableEq K] {m n : Nat} (A : Matrix K m n) :
    A.rank + A.nullity = n := A.rank_nullity
```

### 引き算のできない空間で核と像を扱う

[商の定義](../Tsumugi/Linear/Quotient/Basic.lean) は Bourne 合同
$$
 x\sim_S y\quad\Longleftrightarrow\quad \exists s,t\in S,\ x+s=y+t
$$
を使う。商写像の核は $S$ を含む。その核がちょうど $S$ になる必要十分条件は、$a,a+b\in S$ なら $b\in S$ が成立すること（`Subtractive`）である。どの半環でも $V/\ker f\to\operatorname{im}f$ は全射となり、単射になる必要十分条件が次の **$k$-正規性** である。

$$
 f(x)=f(y)\quad\Longrightarrow\quad
 \exists s,t\in\ker f,\ x+s=y+t.
$$

$V$ の加法が消去可能で、$V,\ker f,\operatorname{im}f$ がそれぞれ長さ $n,k,r$ の有限基底を持つとする。非自明な可換半環で次の二段階が成り立つ。

1. 核の基底と、像の基底の持ち上げを並べる。二つの和が一致したら $f$ を作用させ、像の基底の係数を確定する。同じ持ち上げの和を消去すると核側の係数も一致する。従って $k+r\le n$ である。
2. $f$ が $k$-正規なら、各 $x$ に対し、持ち上げの和 $y$ で $f(x)=f(y)$ とできるので、$x+s=y+t$ と書ける。ここで $s,t\in\ker f$ である。連結した族を $b$ として、定義域の基底の各元をこの形で表示すると、線形な係数写像 $A,B$ が得られ、$L(p)+L_b(Bp)=L_b(Ap)$ が成り立つ。$L$ は定義域の基底による座標展開である。$Ap+Bq=Aq+Bp$ なら、両辺を展開して共通項を消すと $L(p)=L(q)$、従って $p=q$。対の半環で $(p,q)\mapsto(Ap+Bq,Aq+Bp)$ に `collapse` を適用すると $n\le k+r$ が従う。これが[差を許した長さ比較](../Tsumugi/Linear/Basis/Difference.lean)の使い所である。

この証明では、連結した族そのものが生成するとは仮定しない。商写像への応用では、合同を定める $S$ の元をそのまま使える。このため `dimension_quotient_add_of_cancel` は $S$ が `Subtractive` でなくても使える。

**境界例。** $\mathbb N^2\to\mathbb N,\ (x,y)\mapsto x+y$ は全射で核は零だが、$(1,0)$ と $(0,1)$ の像が一致する。$k$-正規性は成立せず、$2\ne 0+1$ となる。さらに $S=\{(a,b)\mid a\le b\}$ と $T=\mathbb N\times\{0\}$ は共通部分が零で和が全体でも、$(1,1)=(0,1)+(1,0)$ によって和の表示は一意でない。[自然数上の反例](../TsumugiTest/SemiringMaps.lean) を参照。

グラスマンの公式については、4 空間の有限基底があり加法が消去可能なら $\dim(S+T)+\dim(S\cap T)\le\dim S+\dim T$ が成立する。さらに $S$ 上で $T$ による合同が $S\cap T$ による合同と一致すれば等号になる。環上では $x-y$ を使えるのでこの条件は自動的に満たされる。

### 有限行列と抽象的な部分空間の差

体 $K$ を一つ固定する。すべての有限行列に階数が存在すれば、行列 $(a)$ の像が零次元か否かで $a=0$ と $a\ne0$ を場合分けできる。逆にこの場合分けがあれば、消去法を存在命題の中で実行できる。したがって全行列の階数の存在も、全連立方程式系について矛盾か全解表示のいずれかが存在することも、ちょうど `ZeroCases` の内容と同値になる。

ところが、任意の命題 $P$ を使って直線上の部分空間 $S_P=\{x\mid x=0\lor P\}$ を作れる。基底が空なら $P$ は偽であり、空でなければ先頭の非零元から $P$ が従う。よって直線の全部分空間が有限基底を持つという主張だけで排中律が従う。商写像 $K\to K/S_P$ の核は $S_P$ なので、終域を任意に取る場合の核と像の次元の存在にも同じ問題が現れる。[逆向きも含む証明](../Tsumugi/Linear/Logic.lean) を参照。

一方、両空間の次元が同じ有限値と分かっていれば、[有限個の基底ベクトルの像から表現行列を作れる](../Tsumugi/Linear/Basis/Comparison.lean)。全射なら単射という向きは可換半環で成立し、体なら逆も成り立つ。以前の呼び出し `f.injective_iff_surjective_of_dimension_eq em hv hw` から `em` を外して使える。

この表は各実装の仮定を述べている。より弱い仮定で証明できないという最小性の主張は、切断の例のように逆向きの含意まで証明した場合に限る。

## 7　連立一次方程式から行列式へ

`Matrix K m n` は $m$ 行 $n$ 列。添字は 0 から始め、列ベクトルに左から作用させる。$A$ が $m\times n$、$B$ が $n\times p$ のとき、$AB$ の作用は最初に $B$、次に $A$ を施す合成になる。行列から線形写像への変換とその逆は、両方向の合成が恒等であることを証明してある。

### 全解を表す

`Matrix.solve` は「矛盾の証明」か「全解の表示とその証明」を返す。解集合を $p+Pt$ と書く。初期値は $p=0, P=I$ である。式 $l(x)=b$ を一つ加えると、次の二通りになる。

1. ある座標方向で $l(Pe_j)\ne 0$ なら、$v=e_j/l(Pe_j)$ を作る。候補 $x$ を $x+(b-l(x))Pv$ に移す。元の方程式をすべて保ち、追加した式も満たす。既に解だった $x$ は動かない。したがって解の取りこぼしがない。
2. 全座標で零なら、標準基底展開から $l(Pt)=0$ である。$l(p)=b$ なら新しい式は重複しており、そうでなければ矛盾する。

パラメータには重複があり得る。独立な方向だけが必要なら `kernelBasis` を使う。解を一つ取りたいときは `solve?` が $t=0$ を用いる。計算中は各段階の点と方向写像の行列を保存する。`Elimination.Family.cache_eq` は保存前後で同じ写像を表すという証明である。

```lean
import Tsumugi.Linear
open Tsumugi

example {K : Type} [Field K] [DecidableEq K] {m n : Nat}
    (A : Matrix K m n) (b : Fin m → K) :
    A.solve? b = none ↔ ¬ ∃ x, A.act x = b :=
  A.solve?_eq_none_iff b

example {K : Type} [Field K] [DecidableEq K] {m n : Nat} (A : Matrix K m n) :
    A.transpose.rank = A.rank := A.rank_transpose
```

`A.HasRank r` は、像が長さ $r$ の基底をもつという命題である。非自明な可換半環上で像と転置の像がともに有限自由なら、`Matrix.HasRank.transpose_eq` が両者の階数の一致を証明する。計算した階数については `Matrix.rank_transpose` がこれを適用する。証明には、像の基底を列に並べた $B$、元の列の座標を並べた $C$ による分解 $A=BC$ を使う。すると $A^t=C^tB^t$ の像の次元は $C^t$ の列数以下である。転置を二度施して逆の不等式も得る。階数 0 も同じ議論に含まれる。

両方の像に基底があるという条件は重要である。自然数上の行列 $[2\;3]$ の転置の像は 1 個の元で自由に生成される。元の像は $2,3$ で生成されるが、1 は含まず、1 個の元では生成できない。長さ比較により基底の長さは 1 以下なので有限基底は存在しない。[この非対称性のテスト](../TsumugiTest/SemiringMatrix.lean) と [有限自由な像の階数](../Tsumugi/Linear/Matrix/FreeRank.lean) を参照。

### 逆行列を三つの方法で扱う

| 得ている情報 | 使うもの | 返る内容 |
| --- | --- | --- |
| 可逆性を命題として証明済み | `Matrix.inverse uc` | 一意選択を使い、両側逆があるときだけ値を取る部分写像 |
| 体上で $\det A\ne0$ の証明がある | `Matrix.inverseByDet.eval A h` | 余因子行列から計算した逆行列。等号判定は不要 |
| 体の等号を判定できる | `A.inverse?` | 消去法で計算した逆行列、または `none` |

三者は `IsInverse` という同じ関係を満たし、両側逆の一意性から一致する。長方形の行列には `leftInverse?` と `rightInverse?` を使う。例えば $K^2\to K$ の第一座標への射影には右逆があり、左逆はない。

正方行列なら可換半環上で $AB=I\Rightarrow BA=I$ が成立する。[直接有限性の証明](../Tsumugi/Linear/Matrix/DirectFinite.lean) は $AB=dI$ のとき、ある $k$ が存在して $Ax=Ay\Rightarrow d^kx=d^ky$ となることを示す。先頭行のすべての列 $p$ を検討する。$t_p=A_{0p}B_{p0}$ と、他の列にわたる和 $w_i=\sum_{j\ne p} A_{ij}B_{j0}$ を用いる。$i>0$ なら $A_{ip}B_{p0}+w_i=0$ なので、第 $i$ 行の $t_p$ 倍と先頭行の $w_i$ 倍の和では第 $p$ 列が消える。これでサイズを一つ減らし、最後に $\sum_p t_p=d$ から各候補で得た冪の情報をまとめる。$d=1$ なら $A$ は単射であり、$A(BA)=A$ から $BA=I$ となる。`inverse?` では右逆の計算結果をそのまま用いる。

### 行列式をどこまで一般化できるか

任意の半環上で、交代多重線形形式の標準基底での値はその形式を一意に定める。ただし $n\ge 2$ では、標準基底で 1 を取る形式の存在は、乗法の可換性と $1+c=0$ を満たす $c$ の存在に同値である（`Alternating.exists_normalized_iff`）。最初の 2 ベクトルを交換した値が $1$ の加法逆元となり、各 $a$ の加法逆元は $ac$ で得られる。通常の行列式の定義を残した理由がここにある。一方、$A=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ なら、可換半環でも $A^2+adI=(a+d)A+bcI$ が成り立つ（`Matrix.cayleyHamilton_two_balanced`）。

[行列式の証明](../Tsumugi/Linear/Determinant/Multiplicative.lean) は、交代多重線形形式が標準基底での値によって決まることから始まる。$A$ の各行を右から $B$ 倍して行列式を取る操作もそのような形式である。標準基底での値は $\det B$ なので $\det(AB)=\det A\det B$ を得る。標数によらず、可換環上で成り立つ。環上で可逆性を判定する条件は行列式が**単元**になること。[整数行列 $(2)$](../TsumugiTest/FieldLayers.lean) は単射で列階数が 1 でも全射ではない。`Matrix.injective_iff_det_regular` は、単射性が行列式の正則性（$z\det A=0$ なら $z=0$）と同値であると述べる。さらに $1\times1$ 行列すべてについて行列式の非零性が可逆性と同値なら、係数環は体だと証明できる。

```lean
import Tsumugi.Linear.Determinant
open Tsumugi

example {R : Type} [CommRing R] {n : Nat} (A B : Matrix R n n) :
    (A.mul B).det = A.det * B.det := Matrix.det_mul A B

example {K : Type} [CommRing K] [IsField K] {n : Nat} (A : Matrix K n n) (h : A.det ≠ 0)
    (b : Fin n → K) : HasUnique (fun x => A.act x = b) :=
  (A.det_ne_zero_iff_unique_solution.mp h) b
```

## 8　固有値と直交化で体の違いを見る

固有空間は $f(x)=ax$ によって可換半環上で定まる。環上のシフトの核との同値は別に証明する。`independent_eigenvectors_of_separation` では、$cb_i+z=db_i+z$ から $c=d$ が従い、異なる添字について $a_i c+a_j d=a_i d+a_j c$ からも $c=d$ が従えば、固有ベクトル族は独立である。二つの和に $f$ を作用させ、互いの反対側に $a_j$ 倍を加えると、第 $j$ 項を消せる。

任意の半環でも、直交族について各自己積による乗法で係数が区別できれば独立性が従う。各自己積の逆元を具体的に与えると、`projectionSum` によってその族の張る空間への射影を作れる。像・核・冪等性・自己共役性を証明し、体上ではグラム・シュミット法で構成した射影との一致を確認している。

[90 度回転の例](../TsumugiTest/Eigen.lean) では、同じ行列を二つの体で調べる。

$$
A=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
\det(A-\lambda I)=\lambda^2+1.
$$

有理数では平方が非負なので、固有値がない。係数を $\mathbb Q(i)$ に移すと、固有値は $i,-i$ となり、固有ベクトル $(1,-i)^t,(1,i)^t$ を並べた行列で対角化できる。どちらの主張も証明してある。一般の正方行列では、与えられたスカラーが固有値かを調べ、固有空間の基底を計算できる。候補をすべて求めるには別途、多項式の求根が必要になる。

```lean
import Tsumugi.Linear
open Tsumugi

example {K : Type} [CommRing K] [IsField K] [ZeroCases K] {n : Nat} (A : Matrix K n n) (a : K) :
    A.IsEigenvalue a ↔ (A.shift a).det = 0 := A.eigenvalue_iff_det a

def rotation : Matrix Rational 2 2 := Matrix.two 0 (-1) 1 0
def extended : Matrix GaussianRational 2 2 := Matrix.map AdjoinI.ofScalar rotation

example : (extended.eigenbasis AdjoinI.i).val.length = 1 := by decide
```

一般の空間で一つの非零ベクトルの固有値が一意に決まるという主張は、体を固定し、すべての空間と自己準同型にわたって述べると `StableZero` と同値になる。逆向きの鍵は、$a=0$ の証明を添字にした関数空間である。$\neg\neg(a=0)$ のもとで定数関数 $1$ は非零で、零写像について $a$ と $0$ の両方がその固有値になるため、一意性が $a=0$ を与える。

一方、$n$ 個の相異なる固有値と対応する固有ベクトルが $K^n$ で与えられたとき、`Matrix.diagonalize_distinct` は第1段階だけで成立する。各列以外を消す作用素を使い、二重否定の中で左逆に必要な行を有限個そろえる。これで基底行列の行列式が零なら矛盾する。非零性を得た後は体の性質から逆行列の存在が従う。

体を広げると、直交化には注意が要る。対称双線形形式 $B$ について、$v$ 方向への射影は $B(x,v)v/B(v,v)$ である。$v\ne 0$ でも分母が零になる例がある。実際に $\mathbb Q(i)^2$ の通常の双線形なドット積では $(1,i)$ と自分自身の積が $1+i^2=0$ となる。そこで非零ベクトルの自己積が非零という仮定を明記した。複素内積で使う共役を含むエルミート形式とは区別する必要がある。

[有理数での直交化](../TsumugiTest/Orthogonal.lean) ではその条件を証明し、零ベクトルや重複を含む入力からも、同じ空間を張る直交基底を得る。例えば $(1,1),(1,0)$ から $(1,1),(1/2,-1/2)$ を得る。正規化には一般に平方根が要るため、長さを 1 にする操作は含めていない。射影が距離の二乗を最小にすることも証明した。

```lean
import Tsumugi.Linear.Orthogonal
open Tsumugi Tsumugi.SymmetricForm

example (n : Nat) (xs : List (Fin n → Rational)) :
    (Subspace.span Rational xs).IsBasis
      ((dot Rational n).gramSchmidt (rational_dot_anisotropic n) xs) :=
  (dot Rational n).gramSchmidt_basis _ xs
```

## 9　検証と適用範囲

```sh
lake build TsumugiTest.LinearAlgebra
sh scripts/check.sh
```

前者は数と線形代数のテストで、後者はリポジトリ全体のビルド、公理監査、カーネルによる再検査、文書の Lean 例の検査を含む。個々の定理に対して、仮定と公理を次のように別々に固定できる。

```lean
import Tsumugi.Linear
import Tsumugi.Tactic
open Tsumugi

#tsumugi_inputs LinearMap.rank_nullity_of_finite [EM]
#tsumugi_inputs Matrix.rank_nullity [DecidableEq]
#tsumugi_inputs LinearMap.eigenvalue_unique [StableZero]
#tsumugi_inputs Matrix.eigenvalue_iff_det [ZeroCases]
#tsumugi_inputs Matrix.diagonalize_distinct []
#tsumugi_check Matrix.rank_nullity [propext, Quot.sound]
#tsumugi_check BalancedElimination.strongRankCondition []
#tsumugi_check Subspace.IsBasis.length_eq []
#tsumugi_check Matrix.mul_eq_identity_comm [propext, Quot.sound]
```

`#tsumugi_inputs` は外側の引数に現れる既知の論理原理の名前を順に調べる。`[]` でも係数環の構造、体の性質、明示した局所的な場合分けなどはあり得る。完全な定理文は `#check`、各引数の型と公理への経路は `#tsumugi_audit` で読める。

行列式とその積公式は任意の有限サイズに対応する。ケイリー・ハミルトンの定理は現在 $2\times 2$ の場合を扱う。行列式の定義は余因子展開を用いるので、大きな行列での連立方程式には直接 `solve` や `solve?` を使う。数値誤差を含む浮動小数点計算は対象外である。

教科書と照合する際は、Sheldon Axler, [Linear Algebra Done Right, 4th ed.](https://linear.axler.net/) の第 2 章（基底・次元）、第 3 章（線形写像・行列・商空間）、第 5 章（固有値）、第 6 章（直交化・射影）が対応する。各定理の係数体、決定可能性、次元に関する条件は、本書と紬の間で異なることがある。
