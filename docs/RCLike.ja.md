# 実型と複素型のスカラーを同じ証明で扱う

[公開入口](../Tsumugi/RCLike.lean) · [実行例と反例](../TsumugiTest/RCLike.lean) · [数と線形代数](LinearAlgebra.ja.md)

有理数上で成立する内積の計算をガウス有理数上でも使いたい。
例えば、ベクトル $(1,i)$ と自分自身を対にすると、対称双線形形式では
$1+i^2=0$、エルミート形式では $1+\bar i i=2$ になる。
複素型のスカラーで必要になる演算は、ここでは共役だけである。
実部と虚部を読み出す手続きも、平方根も必要ない。

この違いを定理の型に表すため、紬では次の四段階を使う。共通の仮定を一つの型クラスにまとめると、どの結論がどこまで一般化できるかが見えにくくなる。必要なデータと命題を各定理の引数にした。

| 段階 | 入口と主な入力 | 得られるもの |
| --- | --- | --- |
| 1 | [共役](../Tsumugi/RCLike/Star.lean)、[形式](../Tsumugi/RCLike/Hermitian.lean)、[錐](../Tsumugi/RCLike/Cone.lean) | 実部や基礎体を選ばずに、直交性・射影・加法と両立する順序を扱う |
| 2 | [スカラー写像](../Tsumugi/RCLike/Scalar.lean)、[長さのグラフ](../Tsumugi/RCLike/Length.lean) | 係数の制限、トレースとノルム平方の関係式、証拠付きの長さを扱う |
| 3 | [モデルの存在](../Tsumugi/RCLike/Model.lean)、[内在的な値](../Tsumugi/RCLike/Intrinsic.lean)、[次元](../Tsumugi/RCLike/Dimension.lean)、[体の条件](../Tsumugi/RCLike/Field.lean) | 座標関数を選ばずに、基底の存在や体であるための必要十分条件を証明する |
| 4 | [座標データ](../Tsumugi/RCLike/Frame.lean)、[演算](../Tsumugi/RCLike/Coordinates.lean)、[向き](../Tsumugi/RCLike/Orientation.lean) | 実部・虚部・共役・ノルム平方を計算し、向きを変えた結果と比較する |

第1段階の部品同士は独立に使える。第2段階ではスカラー作用を局所的に導入できる。有限生成性だけが欲しいときは `ScalarMap.mem_span_pair` で個々の表示を使える。モデル全体を仮定すれば有限次元性は定理になる。

## まず計算する

ここでいう実型・複素型は指定した基礎環 $R$ に対する相対的な概念である。
`baseFrame R` は $R$ 自身、`extensionFrame R` は $R[X]/(X^2+1)$ の標準座標を与える。
後者の台は既存の `AdjoinI R` である。$R=\mathbb Q$ ならそれぞれ有理数とガウス有理数になる。
紬の `RealCut` は順序・上限・加法の段階にあり、本機能から実数体の乗法や完備性を仮定することはない。

```lean
import Tsumugi.RCLike
open Tsumugi Tsumugi.RCLike

example : (baseFrame Int).im 7 = 0 := rfl

def z : AdjoinI Int := ⟨3,4⟩
example : (extensionFrame Int).normSq z = 25 := by decide
example : (extensionFrame Int).flip.im z = -4 := by decide
example : (extensionFrame Int).flip.normSq z = 25 := by decide
```

## 第1段階で終わる証明

`Conjugation K` が持つのは写像、加法と乗法の保存、二度適用すると元に戻るという法則である。零と単位元の保存は導ける。例えば $c(0+c(0))=c(0)+c(c(0))$ を整理すると $0=c(0)$ になる。半環で十分である。積の順序は保存する。非可換環の積の順序を逆転する一般の対合は対象外である。

`SesquilinearForm σ V W` は別々の加群と任意の写像 $σ$ を受け取る。
`HermitianForm c V` では、第2変数の線形性と共役対称性から第1変数の共役線形性を導く。射影には一つのスカラー $b$ と $b B(u,u)=1$ があればよい。正定値性も全域的な逆数演算も要求しない。

```lean
import Tsumugi.RCLike.Hermitian
open Tsumugi

example {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    {c : Conjugation K} (B : HermitianForm c V) (u : V) (b : K)
    (hb : b * B.pair u u = 1) (x : V) :
    B.projectionWith u b hb (B.projectionWith u b hb x) = B.projectionWith u b hb x :=
  B.projectionWith_idempotent u b hb x
```

## 第2段階で値の存在と演算を分ける

`ScalarMap R K` は可換環の単位的準同型 $s$ である。零と負号の保存は加法の保存から従う。単射性はここでは要求しない。
`s.restrict V` は $a\cdot v=s(a)\cdot v$ による係数制限で、`s.module` は $V=K$ の場合である。
同じ体を複数の基礎環上で扱えるよう、グローバルなインスタンスを登録しない。

共役 $c$ が別途与えられた場合、次の二つの関係を用いる。

| 関係 | 意味 | 値の一意性を得る仮定 |
| --- | --- | --- |
| `IsRe s c x a` | $s(a+a)=x+c(x)$ | $s$ が単射で、倍加が単射 |
| `IsNormSq s c x q` | $s(q)=x c(x)$ | $s$ が単射 |

例えばノルム平方の積の法則 `IsNormSq.mul` には単射性さえ要らない。二つの入力について関係式が成り立てば、その積についても成り立つ。

[順序](../Tsumugi/RCLike/Order.lean)は非負錐を $s$ で移して作る。$x$ から $y$ への増分が非負のスカラー像に入るときに $x\leq y$ とする。座標があればこれは実部の大小と虚部の一致に同値である。特に非自明な環の標準拡大で $0$ と $i$ は比較できない。基礎環上の順序を拡大環全体の全順序へ延長する仮定はない。

## 第3段階で何を存在させるか

`IsReal s` は各 $x$ に対して $s(a)=x$ となる $a$ がただ一つ存在するという命題である。
`IsComplex s i` は $i^2=-1$ と、各 $x$ に対して $s(a)+s(b)i=x$ の解 $(a,b)$ がただ一つ存在することを表す。
`IsRCLike s` は前者と、後者を満たす $i$ の存在との論理和である。零環でも扱えるよう排他的な論理和にはしていない。

* 表示の存在だけから生成性が従う。一意性もあれば基底が得られる。この二つの証明は $i^2=-1$ を使わない。
* 基礎環が体のとき、複素型の拡大が体であるための必要十分条件は $R$ に $-1$ の平方根がないことである。根 $a$ があれば $(a+i)(a-i)=0$ が非自明な零積を与える。逆向きでは個々の逆元の存在だけで足りる。実型にはこの制約がない。
* `IsRCLike.conj_unique` と `IsRCLike.normSq_unique` は共役とノルム平方の一意存在を返す。どちらにも座標関数や一意選択は要らない。

```lean
import Tsumugi.RCLike
open Tsumugi Tsumugi.RCLike

example {R K : Type} [CommRing R] [CommRing K] {s : ScalarMap R K}
    (h : IsRCLike s) (x : K) : HasUnique (NormSqAt s x) :=
  h.normSq_unique x

example {R K : Type} [CommRing R] [CommRing K] [IsField R]
    {s : ScalarMap R K} {i : K} (h : IsComplex s i) :
    IsField K ↔ ∀ a : R, a*a ≠ -1 :=
  h.isField_iff
```

`IsReal.frame` と `IsComplex.frame` は特定のモデルについて一意選択を引数に取り、各元の座標を返す関数を作る。これだけではモデルの論理和を計算用のタグに変えたり、複数ある $i$ を選んだりできない。`isRCLike_iff_nonempty_frame` の右辺は `Nonempty (Frame s)` であり、結論は依然として命題である。

## 第4段階で選んだものと、選び方によらないもの

`Frame.real` は $s$ の逆写像、`Frame.complex` は $i$ と $i^2=-1$ の証明および $(a,b)\mapsto s(a)+s(b)i$ の逆写像を受け取る。いずれも左右の逆であることを証明する。実型では $I=0$、虚部も常に零と定義する。共役とノルム平方は座標から構成する。以下はすべて証明済みの結論である。

| 結論 | 定理 | 追加条件 |
| --- | --- | --- |
| $x=s(\operatorname{Re}x)+s(\operatorname{Im}x)I$ | `Frame.decompose` | なし |
| $\operatorname{Im}x=-\operatorname{Re}(x I)$ | `Frame.im_eq_neg_re_mul_I` | なし |
| $s(Q(x))=x\bar x$、$Q(xy)=Q(x)Q(y)$ | `Frame.mul_conj`, `Frame.normSq_mul` | なし |
| $Q(x)=0\iff x=0$ | `Frame.normSq_eq_zero_iff` | 基礎環の二平方和の異方性 |
| 同じ $s$ に対して共役と $Q$ は一致 | `Frame.conj_independent`, `Frame.normSq_independent` | なし |
| 同じ $s$ に対して実部が一致 | `Frame.re_independent` | `CancelDouble R` で十分 |
| 向きの反転で実部が不変、虚部は反転 | `Frame.flip_re`, `Frame.flip_im` | なし |

**なぜ共役に倍加の単射性が要らないか。**
別の生成元を $j=a+bi$ と書く。$i$ も $j$ で書けるので、虚部を比べると $b$ は単元である。
$j^2=-1$ の虚部から $2ab=0$ が従い、$a=-a$ を得る。したがって $i$ による共役で $j$ は $-j$ に移る。
これで全ての元に対する共役が一致する。ここで $a=0$ と結論する必要はない。
$-1$ の任意の二つの平方根が符号を除いて一致すると主張するには別の議論が要る。
`square_neg_one_sign` は特定の零積を二つの場合に分ける証明を受け取る。

**反例。** $A=\mathbb F_2[i]$ で $i^2=-1$ とし、$\varepsilon=1+i$ と置く。
$\varepsilon\ne0$ だが $\varepsilon^2=0$ である。$A[I]$ で $I^2=-1$ とすると、
$J=I+\varepsilon$ も生成元で $J^2=-1$ となる。$I$ 自身の実部は標準座標で $0$、$J$ 座標では $\varepsilon$ になる。
[標数2のテスト](../TsumugiTest/RCLike.lean)では、この座標変換を二度行うと恒等写像になることも確認している。

## 利用例と仮定の境界

### 直交性を検査する

$B(x+y,x+y)=B(x,x)+B(y,y)$ は交差項のトレースが零という情報しか与えない。
ガウス有理数の標準エルミート形式で $x=1,y=i$ はこの等式を満たすが直交しない。
[二方向の検査](../Tsumugi/RCLike/Applications.lean)では $y$ と $Iy$ の双方についてこの等式を確認すればよい。実型では二番目は自動的に成立する。

`Frame.traceSeparates_iff` は全スカラー倍でのトレースが零を分離することと `CancelDouble R` の同値を証明している。
`IsRCLike.re_unique_zero_iff` は原点におけるトレース方程式の解の一意存在も同じ条件と同値であることを示す。これらの必要十分条件は特定の主張についてのものである。

### 実部から線形汎関数を復元する

$V$ を $K$ 加群とする。$R$ 線形汎関数 $g$ を
$f(x)=s(g(x))+s(-g(Ix))I$ で $K$ 線形汎関数に持ち上げる。
[双対のモジュール](../Tsumugi/RCLike/Dual.lean)では `realPart` と `lift` を点ごとに互いの逆として証明した。
この代数的な部分には連続性、完備性、ノルムの仮定が要らない。解析的なハーン・バナッハの拡張定理は範囲外である。

```lean
import Tsumugi.RCLike.Dual
open Tsumugi Tsumugi.RCLike

example {R K V : Type} [CommRing R] [CommRing K] [AddCommMonoid V] [Module K V]
    {s : ScalarMap R K} (F : Frame s) (g : BaseDual s V) (x : V) :
    F.flip.lift g x = F.lift g x :=
  F.lift_flip g x
```

### 定義域を保つ

[逆数](../Tsumugi/RCLike/Reciprocal.lean)の計算 `Frame.inverseWith` は $Q(x)a=1$ を満たす $a$ があれば使える。
基礎環に `Field` のデータがあり、複素型の場合の障害を除外できれば `Frame.toField` で非零元に限って逆数を計算できる。

`IsLength Q x r` は $0\le r$ かつ $r^2=Q(x)$ というグラフである。証拠付きの値 `Length Q x` が二つあれば適切な乗法則のもとで積の長さも作れる。
[三角不等式](../Tsumugi/RCLike/Bounds.lean)の二乗版は和の長さが存在しなくても使える。
[ガウス有理数](../Tsumugi/RCLike/Gaussian.lean)では $3+4i$ の長さは $5$ だが $1+i$ の長さは有理数に存在しない。
後者は $a^2=2b^2$ の自然数解からより小さな正の分母を持つ解を作る降下法で証明した。

## 監査を再現する

リポジトリ直下で `sh scripts/check.sh` を実行する。
[公理の回帰検査](../TsumugiTest/Axioms.lean)は推移的な依存集合を、[入力の回帰検査](../TsumugiTest/Audit.lean)は指定された引数の種別と順序を固定する。
`.lake/axioms.tsv` の第1列が `Tsumugi.RCLike` で始まる行がこの機能の監査対象である。自動生成された宣言や非公開の補題も含む。

`IsRCLike.basis_cases` のように各元の所属で述べた結論は公理依存が空である。
部分空間そのものの等式を使う `IsRCLike.dimension` では `propext` と `Quot.sound` が現れる。同じ依存は関数空間での有限和や有理数の商表現にも現れる。
`UniqueChoice` を明示的に受け取る関数は、公理依存の一覧だけではその入力が見えない。定理の型と依存集合の両方を確認する。
