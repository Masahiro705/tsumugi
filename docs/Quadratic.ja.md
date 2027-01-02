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

## 自己準同型・自己同型の完全分類（T-005）

実数を固定した複素共役は、生成元を $i$ と $-i$ のどちらに送るかという選択である。
一般の基礎環では成分ごとに選択でき、非可逆な自己準同型も存在しうる。
「関係式の根である」ことと「元に戻せる写像である」ことを同一視しない。

$A=Q_R(t,n)$、$u$ を生成元、$\bar u=t-u$、$\Delta=t^2-4n$、
$\delta=u-\bar u$ とおく。既存の `diff_sq` から $\delta^2=s(\Delta)$。
任意の $r\in A$ について

$$
r^2=tr-n \quad\Longleftrightarrow\quad (r-u)(r-\bar u)=0.
$$

ここでスカラーの埋め込み $s$ を式では省略した。
$e^2=e$ ならば $r_e=\bar u+e\delta=eu+(1-e)\bar u$ は常に根である。
`endomorphismOfIdempotent` は $u\mapsto r_e$ から実際の写像を構成し、
`endomorphismOfIdempotent_apply` は任意の $x$ について

$$
F_e(x)=ex+(1-e)\bar x
$$

を示す。ここまでは判別式の仮定がない。
$\Delta d=1$ という逆元データがある場合、$\delta^{-1}=\delta s(d)$ を実際に構成できる。
任意の根について $e=(r-\bar u)\delta s(d)$ と置くと $e^2=e$ で、二つの構成は互いに逆になる。
従って判別式が単元であるとき、**基礎環を固定する自己準同型は $A$ の冪等元と一対一に対応する**。
`root_classification` と `endomorphism_classification` は存在・一意性を命題として返す。
`rootIdempotent` は逆元の証人を引数とする計算であり、命題から逆元を選ぶ操作ではない。
写像の一意性は `endomorphism_classification_apply` によって各入力で表す。

自己同型に対してはさらに強い条件が成立する。
$F(u)=a+bu$ と書くと、一般の可換環で座標変換は $(x,y)\mapsto(x+ay,by)$ であり、
全射であることと $b$ が単元であることが同値になる。
逆元の証人があれば三角行列の逆を直接構成でき、全射は単射も導く。
`presents_self_iff` は関係式と係数の単元性の必要十分条件を与える。
この段階でも判別式は仮定していない。
また自己同型は生成元のトレースとノルムを保つ。
判別式が単元である場合、上の $e$ は共役で固定される。
`diff_scalar` と $\delta$ の可逆性から、そのような $e$ の第2係数は零である。
従って **自己同型は $R$ の冪等元と一対一に対応する**。
実際の逆写像は自己同型自身であり、成分ごとに恒等写像または共役を施すことに対応する。
合成は

$$
F_e\circ F_f=F_{ef+(1-e)(1-f)}.
$$

単位は $e=1$ である。非零の連結環（冪等元が $0,1$ のみ）では
恒等写像と共役という相異なる二つだけが得られる。
零環では二つが一致するため「必ず二つ」とは述べない。

```lean
import Tsumugi.Algebra.Quadratic
open Tsumugi Tsumugi.Quadratic Tsumugi.RCLike
universe u
variable {R : Type u} [CommRing R] {t n : R}
example (r : Quadratic t n) :
    Presents (scalar t n) r t n ↔ IsRoot r ∧ IsUnit r.coeff :=
  presents_self_iff r
example (h : IsUnit (discriminant t n))
    (f : ScalarMap (Quadratic t n) (Quadratic t n))
    (hf : FixesScalars f) (hs : Function.Surjective f) :
    HasUnique (fun a : R => a*a = a ∧ idempotentRoot (scalar t n a) = f gen) :=
  automorphism_classification h f hf hs
example (h : Regular (discriminant t n))
    (f : ScalarMap (Quadratic t n) (Quadratic t n))
    (hf : FixesScalars f) (hs : Function.Surjective f) (x : Quadratic t n) :
    f (f x) = x :=
  automorphism_involution_of_regular h f hf hs x
```

### 仮定を切り分ける

* 連結な基礎環という条件は、二つの写像に絞るときだけ必要である。
  `connected_automorphism` は明示的な冪等元の二択を仮定し、
  大域的な排中律や決定手続を導入しない。
* $\Delta$ が単元でなくとも、$\Delta$ 倍が単射（`Regular`）なら
  共役の固定元はちょうど基礎環であり、すべての自己同型は2乗すると恒等写像になる。
  後者は判別式の変換式から $b^2=1$ を導き、2乗の平行移動量
  $c=(1+b)a$ が $2c=0$、$c^2=0$、$tc=0$ を満たすことから $\Delta c=0$ を得る。
  ただしこの弱い条件だけでは冪等元による完全分類までは得られない。
  例えば $R=\mathbb Z[s]/(s^2-1)$ は
  $\{(x,y)\in\mathbb Z^2:x\equiv y\pmod2\}$ に同型で、連結である。
  $R[i]$ の判別式 $-4$ は正則な非単元だが、$i\mapsto si$ は恒等写像・共役と異なる自己同型になる。
  この無限環の反例は数学的な説明であり、下の有限例のような Lean 検査対象ではない。
* $\mathbf F_2[u]/(u^2-u)$ は根が4つ、自己同型が2つ。
  $\mathbf F_2[u]/(u^2+u+1)$ は根も自己同型も2つ。
  $\mathbb Z/15\mathbb Z[i]$ は4つの自己同型を持つ。
  $\mathbb Z/4\mathbb Z$ 上でも $u^2-u+1=0$ なら判別式は単元なので2つである。
  反対に $\mathbb Z/4\mathbb Z[i]$ は4つ、$\mathbb Z/8\mathbb Z[i]$ は8つの自己同型を持つ。
  後者を法4へ還元すると恒等写像か共役になるため、法4での追加自己同型は法8に持ち上がらない。
  [有限境界検査](../TsumugiTest/QuadraticAutomorphism.lean) ではこれらの有限例を検証する。

### 計算する場合

`automorphismRoots t n xs` はリスト上の冪等元だけを探し、対応する生成元の像を返す。
`automorphismRoots_sound` は判別式の仮定なしに返された像が自己同型を与えることを証明し、
`automorphismRoots_complete` は判別式が単元でリストが全係数を網羅する場合の完全性を証明する。
重複入力は重複出力になるので、有限集合として列挙する場合は重複のないリストを渡す。
サイズ $m$ の基礎環について全座標対の探索には $m^2$ 候補があるが、
新しい方法は $m$ 候補で済む。判別式が単元でない場合に全列挙結果だと思ってはならない。

```lean
import Tsumugi.Algebra.Quadratic
import Tsumugi.RCLike.ResidueRigid
open Tsumugi Tsumugi.Quadratic
open scoped Tsumugi.RCLike.RealPartRigid
example :
    automorphismRoots (0 : Fin 15) 1 (List.finRange 15) =
      [⟨0,14⟩,⟨0,1⟩,⟨0,11⟩,⟨0,4⟩] := by decide
```

[ベンチマーク](../scripts/BenchQuadratic.lean) は既存の根・単元判定を使う全座標対の参照探索と
直接構成で、全ての生成元の像（整列済み）を照合しつつ交互に七回の計測を行う。
従来の専用列挙器があったという意味ではなく、同一数学的問題の参照実装との比較である。

Lean 4.37.1 の同一 Linux 実行環境での中央値（リスト準備を除き、全結果を整列する時間を含む論理的に同じ探索）:

| 法 $m$ | $(t,n)$ | 自己同型数 | 参照 (ms) | 直接構成 (ms) | 速度比 |
|---:|:---:|---:|---:|---:|---:|
| 101 | (0,1) | 2 | 19.802 | 0.043 | 462.1× |
| 315 | (0,1) | 8 | 196.120 | 0.120 | 1635.3× |
| 1001 | (1,0) | 8 | 1983.685 | 0.261 | 7591.7× |
| 1001 | (0,1) | 8 | 1939.314 | 0.265 | 7321.4× |

[全試行の生データ](Quadratic-benchmark.json) を参照。これは全体ビルドの速度比ではない。
各試行の壁時計時間だけを比較しており、CPU 時間・最大 RSS は個別測定していない。

Mathlib でも [QuadraticAlgebra.lift](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/QuadraticAlgebra/Basic.html#QuadraticAlgebra.lift)
が根と代数準同型を対応させる。ここでは既存の紬の普遍性・座標表示を利用して、
自己同型の分類、仮定の境界、有限な直接探索を追加した。
環のパラメータは Mathlib の $u^2=a+bu$ に対し紬では $a=-n,b=t$。
外部ライブラリはインポートしていない。

## 検証

Lean 4.37.1 で `lake build TsumugiTest.Quadratic` を実行すると、新規数学モジュールの非公開宣言と自動生成宣言を含め、
依存グラフと Lean の `collectAxioms` の両方が空集合を返すことを検査する。
リポジトリ全体の確認には `sh scripts/check.sh` を使う。

T-005 では新モジュールの86宣言（自動生成・非公開を含む）の公理集合が全て空であり、
旧5778宣言の公理報告も変更されなかった。全264モジュールを `leanchecker` で再検証した。
さらに `leanexport` と `con-leche --verified` で新モジュールのカーネル側85宣言を根とする
依存閉包451宣言を独立再検証した。残る1宣言は再帰リスト関数の Lean コンパイラが生成する
`automorphismRoots._unsafe_rec`（実行用 partial 補助定義）で、数学的な根から到達せず、
`con-leche` の verified モードの対象外である。この除外は公理監査を免除するものではない。

全体のクリーン検査は旧93.60秒、新98.36秒（各1回、同一環境・Lean版・実行手順）だった。
新しい検査対象を追加しているため、全体が高速化したという主張ではない。
CPU時間・最大RSSの値も [生データ](Quadratic-benchmark.json) に記録した。
