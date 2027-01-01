# 実部の剛性と有限可換環の直積分解

対象は [95b5fa9](https://github.com/Masahiro705/tsumugi/commit/95b5fa96dd610ea0c43db7cc2bdf441cab609f0a) で導入された [RealPartRigid](../Tsumugi/RCLike/Rebase.lean) である。環は単位元をもつ可換環とし、零環も含める。以下で $2$ は $1+1$ を表す。

## 結論

$R$ を有限環、$R[2]=\{x\in R:2x=0\}$ とする。次の条件は同値である。

1. $2a=0$ かつ $1+a\in R^\times$ なら $a=0$ となる。
2. すべての $a\in R[2]$ が $a^2=a$ を満たす。
3. ある奇数位数の有限可換環 $A$ と有限 Boolean 環 $B$ によって $R\simeq A\times B$ と書ける。Boolean 環とはすべての元が冪等な環のことである。
4. 有限局所環への直積分解において、各因子は奇数位数であるか、$\mathbf F_2$ と同型である。

さらに **$A=2R$、$B=R[2]$ を取れる**。両者は $R$ のイデアルであり、単位元はそれぞれ補い合う冪等元 $e$ と $1-e$ である。包含写像が $1_R$ を保つとは限らない。$B\simeq\mathbf F_2^s$ であり、$|R|=m2^s$（$m$ は奇数）なら $|A|=m$ となる。$s=0$ のときの空直積は零環で、その位数は $1$ である。

| 内容 | 名前空間 $\,\text{Tsumugi.RCLike.RealPartRigid}\,$ 内の定理 |
| --- | --- |
| 1 と 2、1 と 3 | `iff_idempotent`、`classification` |
| 1 と 4 | `localClassification`、`local_iff` |
| 像・核と射影の一意性 | `canonical` |
| 位数と Boolean 環の分解 | `sizeClassification`、`booleanCRT`、`booleanOrder` |
| 複素型の全座標に対する実部の一致 | `frame_iff` |
| 正の整数を法とする剰余環 | `residue_iff` |

## なぜ実部と単元が関係するか

[座標変換の定理](RCLike.ja.md) で、固定した複素型の座標 $I$ に対し別の生成元を $J=a+bI$ と書く。ここではスカラー写像を省略した。必要十分条件は

$$
b\in R^\times,\qquad 2a=0,\qquad b^2=1+a^2
$$

である。$2a=0$ なら $(1+a)^2=1+a^2=b^2$。したがって $b$ が単元なら $1+a$ も単元であり、逆に $1+a$ が単元なら $b=1+a$ と置ける。$J$ 自身の実部は新しい座標で $0$、古い座標で $a$ である。これが条件 1 の由来である。実型のみの場合は元の定理により実部は常に一致する。任意の $R$ について複素型の標準例 $R[I]/(I^2+1)$ があるので、この判定は空虚ではない。

## 1 と 2 の同値

### 2 から 1 へは有限性を使わない

$2a=0$、$a^2=a$ なら $a(1+a)=a+a^2=0$ である。$1+a$ が単元なら両辺に逆元を掛けて $a=0$ を得る。

### 1 から 2 への鍵は正の冪に現れる冪等元

有限環の任意の $a$ に対して、ある $i\ge 0$ と $d>0$ で $a^{i+d}=a^i$ となる。この時点以降の指数には $d$ を何度加えてもよい。そこで $N=d(i+1)>0$ と取ると $a^{2N}=a^N$ を得る。$e=a^N$ と置く。

ここで $2a=0$ を仮定すると $2e=0$ でもある。$u=1+a+e$ が単元であることを示す。$ux=0$ なら、$2ax=0$ より $ax=x+ex$。$y=x+ex$ と置くと

$$
ey=ex+e^2x=0,\qquad ay=ax+eax=y+ey=y.
$$

したがって正の整数 $j$ すべてについて $a^jx=y$ である。$j=N$ とすれば $ex=x+ex$ となり、$x=0$ が従う。よって $u$ 倍は単射であり、有限性によって全射である。$1$ の逆像が $u$ の逆元を与える。

$2(a+e)=0$ で $1+(a+e)$ は単元なので、条件 1 より $a+e=0$。$2a=0$ と合わせて $a=e$ を得る。特に $a^2=a$ である。この議論は局所環論を必要としない。

## 2 倍写像からの分解

まず剛性を仮定せず、$a=2$ に正の冪の補題を適用する。$e=2^N$ が冪等なら $f=1-e$ も冪等で、$ef=0$ かつ $e+f=1$。次の二写像は互いに逆である。

$$
R\longrightarrow eR\times fR,\quad x\longmapsto(ex,fx),
\qquad (u,v)\longmapsto u+v.
$$

$eR$ では $2x=0$ なら $x=ex=2^Nx=0$ となる。有限加法群で 2 倍が単射であることは位数が奇数であることと同値である。偶数位数なら Cauchy の定理で位数 2 の元が存在する。逆に位数 $2q+1$ で $2x=0$ なら $0=(2q+1)x=x$ である。

$fR$ は $2^N$ で消える。ここで条件 2 を仮定する。$4z=0$ なら $w=2z$ は $2w=0$ を満たし、$w=w^2=4z^2=0$ となる。この操作を繰り返すと $2^Nx=0$ から $2x=0$ が従う。よって $fR$ の全元が冪等である。

さらに $e=2^N$ より $eR\subseteq 2R$ であり、$2f=0$ より $2x=e(2x)$。また $2x=0$ なら $ex=0$ なので $fx=x$ である。これで $eR=2R$ と $fR=R[2]$ を得た。$e'R=2R$ となる別の冪等元 $e'$ があれば $ee'=e'$ かつ $e'e=e$ なので $e=e'$ である。

逆に直積の第 1 成分では $2x=0$ が $x=0$ を強制し、第 2 成分ではすべての元が冪等である。よって条件 2 が成り立つ。

## 一般の中国剰余定理と局所環分解

[中国剰余定理](../Tsumugi/RCLike/ChineseRemainder.lean) は任意の単位的可換環と有限個の全射準同型 $\pi_i:R\to S_i$ に対して使える。仮定は、異なる $i,j$ ごとに $\pi_i(x)=1,\ \pi_j(x)=0$ となる $x$ が存在することである。これは $\ker\pi_i+\ker\pi_j=R$ と同値である。実際 $1=(1-x)+x$ と分ければよく、逆もこの等式から従う。

各 $i$ での指定値 $y_i$ を同時に実現する元は、写像の個数に関する帰納法で作れる。第 0 成分以外を解いた元を $a$、第 0 成分の誤差 $y_0-\pi_0(a)$ の持ち上げを $b$ とする。第 0 成分で 1、他で 0 となる $c$ は上の二成分ごとの証人を掛け合わせて得られる。$cb+a$ が求める元である。核の共通部分が零なら解は一意である。これが `ScalarMap.chineseRemainder` と `ScalarMap.chineseRemainder_unique` である。$R$ 自体の有限性は使わない。

[有限環の分解](../Tsumugi/RCLike/LocalCRT.lean) では、互いに素なイデアルの族を先に与える必要もない。

- 非自明な冪等元 $e$ があるとき、二つの射影の核は $(1-e)R$ と $eR$ である。和は $R$、共通部分は零で、上の明示的な同型が中国剰余同型になる。両因子とも位数が真に小さいので再帰できる。
- 零環は空直積として止める。非零環で冪等元が $0,1$ に限られるなら、各 $x$ のある正の冪が $0$ または $1$ となる。前者なら $1-x$ が単元、後者なら $x$ が単元である。これがここで使う局所環の判定条件である。
- 逆に局所環の冪等元 $e$ は $e(1-e)=0$ と、$e,1-e$ の一方が単元であることから $0,1$ に限られる。剛性があれば $2$ の冪等な正の冪が $1$ のときは奇数位数、$0$ のときは Boolean 環になる。非零の局所 Boolean 環の全元は $0,1$ のいずれかであり、$1+1=0$ なので $\mathbf F_2$ に同型である。逆向きは各因子で確認できる。

Lean の `LocalProduct` は、葉に局所環、各分岐に実際の積同型を持つ有限二分木の存在を `Prop` で表す。$\mathbf F_2$ 型の葉は「$0\ne 1$ かつ全元が $0,1$ のいずれか」で指定する。`booleanOrder` は葉の位数を 2 と数え、直積で位数が乗法的になることから $2^s$ を導く。極大イデアルの列挙や商環の代表元の選択は不要である。

## 剰余環の場合

$n\ge1$、$0\le a<n$ とする。$2a\equiv0\pmod n$ なら、$0\le 2a<2n$ より $a=0$ または $2a=n$ である。後者で $n=2m$ と書くと、唯一の非零候補は $m$ である。

$$
m^2\equiv m\pmod{2m}\quad\Longleftrightarrow\quad
2m\mid m(m-1)\quad\Longleftrightarrow\quad m\text{ は奇数}.
$$

従って剛性は $4\nmid n$ と同値である。$n=4k>0$ なら $a=2k$ が具体的な反例で、$a^2=0$、$(1+a)^2=1$ となる。$n=1$ も定理に含む。$n=0$ では $\mathbb Z/0\mathbb Z\simeq\mathbb Z$ 上の 2 倍は単射なので、同じ判定は適用できない。

**この判定を一般の環の位数に適用してはいけない。** 次の三環の位数はすべて 4 である。[回帰テスト](../TsumugiTest/FiniteRigid.lean) では同じ二次代数のパラメータだけを変えて検査する。

| 環 | 剛性 | 根拠 |
| --- | --- | --- |
| $\mathbf F_2[t]/(t^2+t)$ | 成立 | 全元が冪等。$\mathbf F_2\times\mathbf F_2$ に同型 |
| $\mathbf F_2[t]/(t^2)$ | 不成立 | $t\ne0$ で $(1+t)^2=1$ |
| $\mathbf F_2[t]/(t^2+t+1)$ | 不成立 | $t\ne0$ で $(1+t)t=1$ |

## 無限環に広げると何が壊れるか

$\mathbf F_2[T]$ の単元は $1$ だけである。したがって $1+a$ が単元なら $a=0$ であり、剛性が成立する。一方で $2T=0$ かつ $T^2\ne T$ なので条件 2 は成立しない。さらに、第 1 因子を「2 倍が単射な任意の環」に、第 2 因子を「任意の Boolean 環」に広げても直積表示は存在しない。どのような直積同型を与えても、2 倍で消える元の第 1 成分は零で、第 2 成分は冪等になるからである。

[無限反例の実装](../Tsumugi/RCLike/InfiniteRigid.lean) では二進列 $x$ への左シフト $(Tx)_i=x_{i+1}$ を用いる。零作用素から $p\mapsto cI+Tp$（$c=0,1$）で有限回生成した作用素を全体とし、加法は点ごと、積は合成とする。すべての非零作用素 $p$ について、ある $d$ が存在し、$x_i,\ldots,x_{i+d-1}$ が零なら $(px)_i=x_{i+d}$ となる。この性質は合成で次数が加わる。単位作用素は正の次数を持てないので、単元は次数 0、従って単位作用素に限られる。$T$ と $T^2$ は位置 2 だけが 1 の列で区別できる。これで剛性、冪等性の破れ、無限性、より広い直積表示の不可能性を示している。外部の多項式ライブラリとの同型を仮定する箇所はない。

## Lean で使う

```lean
import Tsumugi.RCLike
open Tsumugi Tsumugi.RCLike Tsumugi.RCLike.RealPartRigid

example {R : Type} [CommRing R] {n : Nat} (h : HasOrder R n) :
    RealPartRigid R ↔ OddBoolean R := classification h

example (n : Nat) [NeZero n] :
    RealPartRigid (Fin n) ↔ ¬ 4 ∣ n := residue_iff n

example : ¬ RealPartRigid (Fin 20) :=
  fun h => (residue_iff 20).mp h (by decide)
```

有限性 `HasOrder R n` は、重複のない長さ $n$ の全列挙が存在するという命題である。等号の二者択一は列挙から命題の中で導く。環に `DecidableEq` を仮定せず、列挙や分解を全環から一斉に取り出す関数は作らない。`Projector.split` は冪等元が与えられたときの射影と逆写像を計算できる。一般の同時合同式の一意解は `HasUnique` で表す。

| 定理の例 | 推移的な Lean 公理 |
| --- | --- |
| `of_idempotent`, `ProductIso.iff_factors`, `Projector.split`, `Projector.kernels`, `descend`, `product_idempotent` | なし |
| `ScalarMap.chineseRemainder_unique`, `residueRing`, `double_zero_cases` | `propext` |
| `classification`, `frame_iff`, `localCRT`, `canonical`, `residue_iff`, `Shift.rigid`, `Shift.no_product` | `propext`, `Quot.sound` |

`Classical.choice`、明示的な `UniqueChoice`、一般の排中律は不要である。公理の集計だけから論理原理の独立性を主張するものではない。引数の検査は [Audit.lean](../TsumugiTest/Audit.lean)、推移的公理の固定は [Axioms.lean](../TsumugiTest/Axioms.lean) にある。Lean 4.37.1 でリポジトリ直下から `sh scripts/check.sh` を実行すると、文書中の例と `leanchecker` の再検査も走る。
