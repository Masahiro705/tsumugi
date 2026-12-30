# 二次代数と生成元の取り替え

`Quadratic t n` は可換環 $R$ 上に生成元 $u$ を一つ加え、$u^2=tu-n$ とした代数を表す。
係数 $t,n$ は型の引数である。異なる関係式に対する乗法が同じ型の上で競合しない。
座標を `const`, `coeff` と呼ぶ。一般の $u$ には虚方向という仮定を置かない。

```lean
import Tsumugi.Algebra.Quadratic
open Tsumugi Tsumugi.Quadratic

universe u
example {R : Type u} [CommRing R] {t n : R} :
    IsField (Quadratic t n) ↔ IsField R ∧ NoRoot t n :=
  @isField_iff R t n _

example {R : Type u} [CommRing R] {t n : R} (x : Quadratic t n) :
    (scalar t n).HasBasis [x] ↔ IsUnit x.coeff :=
  basis_iff x
```

## 何を「一般」とするか

ここで扱うのは $1,u$ を基底に持つ単位的可換代数である。局所的に自由な階数 2 の代数に大域基底があるとは仮定できない。
零環も含むので、基底はリストと係数の一意性で扱う。リストの長さから非自明性を推論しない。

`scalar t n` は既存の `RCLike.ScalarMap` による係数の埋め込み。
`basis` は `(scalar t n).HasBasis [gen]` を示す。この API は先頭の $1$ を暗黙に補う。
`presentation` は逆方向を示す。可換代数 $s:R→A$ と基底 $1,r$ があれば、
$r^2=s(c)+s(d)r$ という一意な表示を使い、$t=d$、$n=-c$ と置く。
この組は、生成元を $r$ に送る $R$ 代数同型が存在する唯一の組である。
各元の座標が一意に存在するという命題から、座標関数を選び出す操作は行わない。

## 積と共役

$$
(a+bu)(c+du)=(ac-nbd)+(ad+bc+tbd)u.
$$

$x=a+bu$ の共役は $a+bt-bu$。
`add_conj` と `mul_conj` は次の二式を係数の埋め込みを明記して証明する。

$$
x+\bar x=s(2a+bt),\qquad x\bar x=s(a^2+tab+nb^2).
$$

`characteristic` は $x^2=s(\operatorname{Tr}x)x-s(Nx)$ を与える。
`conj_mul` では $\bar u$ も同じ関係式を満たすことから乗法性を導く。
`conjugation` は既存の `Tsumugi.Conjugation` を返す。
`trace_add` と `norm_mul` の証明は、係数の埋め込みの単射性を使う。

## 二つの普遍性

* `exists_lift_iff` は $s:R→S$ を延長し $u$ を $r$ に送る環準同型の存在と
  $r^2=s(t)r-s(n)$ の同値を示す。`lift` が実際の写像を返す。
  `lift_unique` は任意の延長が各 $a+bu$ で $s(a)+s(b)r$ に等しいことを証明する。
  写像の等式への変換に関数外延性を使わず、各入力で等しい形を保つ。
* `map s` は係数を $s$ で移す。`map_conj`、`map_trace`、`map_norm` が対応する。
  $A=Q_R(t,n)$ とおく。写像 $S→B$ と $A→B$ の $R$ 上の制限が一致すれば、
  `descend` が $Q_S(s(t),s(n))→B$ を構成する。
  `descend_scalar`、`descend_map`、`descend_unique` が押し出しの普遍性を与える。
  $s$ の単射性や平坦性は仮定しない。

## 生成元を取り替える

$v=a+bu$ とする。`rebase v` の向きに注意する。

$$
Q_R(2a+bt,a^2+tab+nb^2)\longrightarrow Q_R(t,n),
\qquad (c,d)\longmapsto(c+da,db).
$$

$b$ が単元なら、$be=1$ の証人を一つ受け取り、逆写像を
$(x,y)\mapsto(x-yea,ye)$ と計算できる。`inverse` はこれを環準同型として返す。
逆に $u$ に原像が一つあれば $db=1$ なので $b$ は単元である。
`rebase_surjective_iff`、`rebase_bijective_iff`、`basis_iff` が三つの判定を与える。
`change_iff` は任意の係数 $p,q$ の表示から $v$ に送る同型の存在を判定する。

`rebase_conj`、`rebase_trace`、`rebase_norm` は $b$ が単元でないときにも成立する。
同じく `discriminant_change` は

$$
(\operatorname{Tr}v)^2-4N(v)=b^2(t^2-4n)
$$

を与える。任意の根への代入が常に共役を保つという主張とは区別が必要である。
ここでは始域の係数を $\operatorname{Tr}v,N(v)$ に指定している。

## 単元と体

`unit_iff` により $x$ が単元であることと $N(x)$ が単元であることは同値。
$N(x)c=1$ なら $\bar x s(c)$ が逆元である。
`regular_iff` は $x$ 倍の単射性と $N(x)$ 倍の単射性が同値であることを示す。
基礎環に零因子があるとき、非零性だけでこれらを置き換えることはできない。

`isField_iff` は基礎環が体で、かつ $r^2=tr-n$ に基礎環内の解がないことを必要十分条件とする。
必要性では、拡大側でスカラーの逆元が得られればその定数項が基礎環での逆元になる。
根 $r$ があれば $u-r$ は非零でノルムが零になる。
十分性では $x=a+bu\ne0$ で $N(x)=0$ と仮定すると、$b=0$ なら $a^2=0$ で矛盾する。
よって $b\ne0$。この段階で初めて逆元 $d$ を取り、$dx$ のノルムから根 $-da$ を得る。
零判定も二重否定除去も必要ない。

`IsField` の逆元は存在命題である。計算する `fieldOfNoRoot` は基礎環の `Field` に含まれる逆元演算を用いる。
新しい大域的な体インスタンスは登録していない。

## IsRCLike との境界

`isRCLike_iff` により、この代数が既存の虚方向の条件を満たすことは
$\operatorname{Tr}v=0$、$N(v)=1$、$b$ が単元という三条件を満たす $v=a+bu$ の存在と同値である。
実型の分岐では $u$ 自身がスカラーになるので $0=1$ が従い、同じ三条件が成立する。

$Q_R(0,1)$ では `toAdjoinI` と `fromAdjoinI` が互いに逆の環準同型となる。
`to_normSq`、`to_conj`、`to_trace`、`to_reciprocal` も参照。
元の `AdjoinI` の定義上の等しさはそのまま保たれる。

[境界例](../TsumugiTest/Quadratic.lean) では次を検査する。

* $\mathbf F_2[u]/(u^2+u+1)$ は体で、共役は生成元をその二乗へ送る。基礎環に対する `IsRCLike` は成立しない。
* $\mathbf F_2[u]/(u^2+1)$ は $v=1+u$ によって双対数環の表示を持ち、体にはならない。
* 基礎環を $D=\mathbf F_2[ε]/(ε^2)$ にすると、$b=ε$ は基底変換に使えず、$b=1+ε$ は使える。
  また $t=ε,n=0$ では判別式が零でも共役は恒等写像にならない。
  正確な条件は `conj_identity_iff` の $1+1=0$ かつ $t=0$ である。

## 検証

Lean 4.37.1 で `lake build TsumugiTest.Quadratic` を実行すると、新規数学モジュールの非公開宣言と自動生成宣言を含め、
依存グラフと Lean の `collectAxioms` の両方が空集合を返すことを検査する。
リポジトリ全体の確認には `sh scripts/check.sh` を使う。
