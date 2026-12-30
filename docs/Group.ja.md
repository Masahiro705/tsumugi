# 基礎群論から Sylow の定理まで

`import Tsumugi.Group` で使える。群・部分群・準同型・群作用・商群の議論に有限性は要らない。
個数を述べるときは、その都度どの集合の大きさが分かっているかを明示する。
最初の実例は [三角形の対称群](../TsumugiTest/Group.lean) である。

## 1. 正規性はどこで必要になるか

積・単位元・逆元を与え、結合律、左単位律、左逆元律を証明する。
左からの消去ができるので、$x^{-1}(x1)=x^{-1}x$ から $x1=x$ が従う。
次に $x^{-1}(xx^{-1})=x^{-1}1$ から $xx^{-1}=1$ を得る。
`GroupHom` の証明義務は積の保存だけで、単位元の保存は $f(1)f(1)=f(1)$ から従う。

左剰余類の等号は $xH=yH\iff x^{-1}y\in H$ と定義する。
左から $g$ を掛けても $x^{-1}y$ は変わらないので、任意の部分群に対して剰余類の集合 `H.Cosets` に $G$ が作用する。
右から掛けると $g^{-1}(x^{-1}y)g$ が現れる。この差が正規性を要求する箇所である。

```lean
import Tsumugi.Group

open Tsumugi
variable {G : Type} [Group G] (H : Subgroup G)

example : H.Normal ↔
    ∀ x y z w, H.coset x = H.coset y → H.coset z = H.coset w →
      H.coset (x*z) = H.coset (y*w) :=
  Subgroup.normal_iff_mul_congr

example : H.Normal ↔ ∃ (K : Type) (_ : Group K) (f : GroupHom G K), f.ker = H :=
  Subgroup.normal_iff_kernel
```

逆向きでは $h\in H$ に対し $1H=hH$ の両辺に右から $g^{-1}H$ を掛けて $ghg^{-1}\in H$ を得る。
`h : H.Normal` を渡すと `H.Factor h` に商群構造が入る。`Subgroup.lift` は
$H\leq\ker f$ を受け取り、`lift_mk` と `lift_unique` が商の普遍性を与える。

### 同型と逆写像

`GroupIso G K` は写像 $G\to K$、積の保存、単射性、全射性を持つ。
全射性の証明は `Prop` にあり、`GroupIso.fiber` が各逆像の一意存在を証明する。
逆写像を実行するには、さらに元を返す手順が要る。

| 定理 | 写像と仮定 | Lean での入口 |
| --- | --- | --- |
| 第一同型定理 | $G/\ker f\to\operatorname{im}f$ が $[x]\mapsto f(x)$ で全単射 | `GroupHom.firstIso` |
| 第二同型定理 | $H\leq N_G(N)$ のもとで $H/(H\cap N)\to HN/N$ が全単射 | `Subgroup.Normalizes.secondIso` |
| 第三同型定理 | $N\leq M$、両方が $G$ で正規なら $(G/N)/(M/N)\simeq G/M$ | `Subgroup.thirdIso` と `thirdInverse` |
| 部分群対応定理 | 全射の逆像と像が、終域の部分群と核を含む部分群の間で互いに逆。包含と正規性を保存・反映する | `GroupHom.correspondence` と `Subgroup.correspondence` |

`N.inside H` は $H$ への制限で、台は $H\cap N$ である。第二定理では
$HN$ を積に分解できる元全体として構成する。分解は一意とは限らず、特定の分解は保存しない。
`Normalizes.least` により、これが $H,N$ を含む最小の部分群である。

```lean
import Tsumugi.Group

open Tsumugi Subgroup
variable {G K : Type} [Group G] [Group K] (f : GroupHom G K)

example (x : G) : (f.firstIso (classOf f.ker_normal x)).val = f x := rfl

example [DecidableEq K] (c : Cover G) (x : G) :
    f.firstInverse c (f.ontoRange x) = classOf f.ker_normal x :=
  f.first_inverse_spec c x

example {N M : Subgroup G} (h : N.Normal) (k : M.Normal) (le : N ≤ M) (x : G) :
    thirdInverse h k le (classOf k x) = classOf _ (classOf h x) := rfl
```

第一定理の逆方向は `G` の重複を許す列挙と `K` の等号判定だけで計算できる。
第三定理では $[x]_M\mapsto [[x]_N]_{M/N}$ が商に降りるため、列挙も判定も不要になる。
`third_left` と `third_right` が両合成を確認する。一般の全単射には
`GroupIso.reverse` に右逆を渡すか、`GroupIso.inverse` に `UniqueDescription G` を渡せる。

## 2. 作用、置換表現、軌道と共役類

`Action G X` は作用を一つ指定するデータである。同じ $G$ 上の左移動と共役を
`Action.regular G` と `Action.conjugation G` として同時に扱える。
`Action.representation` は $g$ を置換 $x\mapsto gx$ に送り、逆置換として $g^{-1}$ の作用を使う。
`of_representation` と `representation_of` は作用と置換表現の往復を証明する。

- `Action.faithful_iff_ker` は忠実性と表現の核が自明であることの同値を与える。核は全点の安定化群の共通部分になる。
- `Action.cayley` は左移動による置換群の部分群への同型である。逆写像 `cayleyInverse` は置換を $1$ で評価する。
- `Subgroup.core H` は $G/H$ への作用の核で、$H$ に含まれる最大の正規部分群になる。`core_eq_iff` が正規性を特徴付ける。
- `Action.stabilizer_act` は $G_{gx}=gG_xg^{-1}$ である。剰余類から軌道への写像の同変性は `orbitMap_act` が与える。

```lean
import Tsumugi.Group

open Tsumugi
variable {G X : Type} [Group G] (A : Action G X) (x : X)

example : Function.Injective (A.orbitMap x) ∧ Function.Surjective (A.orbitMap x) :=
  A.orbit_stabilizer x

example {n r b : Nat} (g : HasOrder G n) (o : HasSize (A.orbit x) r)
    (s : HasSize (A.stabilizer x).carrier b) : n = r*b :=
  A.card_orbit_stabilizer g o s
```

第一の結論は $G/G_x\to Gx,\ gG_x\mapsto gx$ の全単射性で、有限性を一切使わない。
第二の結論は $\lvert G\rvert=\lvert Gx\rvert\lvert G_x\rvert$ である。有限な不変集合内でこれらの位数自体の存在も必要なら
`A.orbit_count` を使う。有限部分群 $H$ の作用なら安定化群は $H\cap G_x$ になる。
`Subgroup.lagrange_relative` は同様に $H\leq K\leq G$ から
$|K|=[K:H]|H|$ を与え、周囲の $G$ の有限性は要求しない。

共役作用の軌道が `Subgroup.conjClass x`、安定化群が `centralizer x`、
全体の固定点が `center G` である。部分群に対する共役作用の安定化群が `normalizer H` になる。
`Subgroup.class_equation` は各共役類の代表と大きさの組のリストが存在すること、重複がなく全元を覆うこと、
大きさの和が群の位数に等しいことをまとめて証明する。
`conjugacy_class_size` は各項に対して $\lvert G\rvert=|\mathrm{Cl}(x)||C_G(x)|$ を与える。
`Action.fixed_count` を共役作用に適用すると、非自明な有限 $p$ 群では $p\mid |Z(G)|$ かつ $p\le |Z(G)|$ となる。

## 3. 有限性の論理的な強さ

`HasSize s n` は、重複なしに $s$ をちょうど列挙する長さ $n$ のリストが存在するという命題である。
`HasOrder G n` はこれを全体集合に適用したもの。`HasSize.subtype` で部分型の位数に読み替えられる。
列挙の存在から、列挙された元同士が等しいか異なるかを `Prop` 内で証明できる。
実際にプログラムを動かすための `DecidableEq G` やリストをここから自動的に取り出すことはしない。

**有限群のすべての正規部分群が、この意味で有限といえるだろうか。**
非単位元を一つ指定できる場合、この一般原理は排中律と同値である。

```lean
import Tsumugi.Group

open Tsumugi
variable {G : Type} [Group G] {n : Nat} (g : HasOrder G n)
include g

example (H : Subgroup G) :
    (∃ k, HasSize H.carrier k) ↔ ∀ x, x ∈ H ∨ x ∉ H :=
  Subgroup.size_iff g

example {x : G} (hx : x ≠ 1) :
    (∀ H : Subgroup G, H.Normal → ∃ k, HasSize H.carrier k) ↔ EM :=
  Subgroup.all_normal_sizes_iff_em g hx
```

任意の命題 $P$ に対して $H_P=\{y\mid y=1\lor P\}$ と置く。$P$ の真偽を知らずに積・逆元・共役で閉じていることを示せる。
$x\ne1$ なら $x\in H_P\iff P$ である。もし $H_P$ をいつでも重複なく列挙できるとすれば、$x$ が属するかどうかの場合分けから $P\lor\neg P$ が従う。
逆向きは排中律を各元の所属に使って有限リストを絞ればよい。ここでは各 $H$ について列挙が**存在する**という主張の強さだけを測っている。

このため `Subgroup.lagrange` は部分群の大きさも明示的に受け取る。
`size_iff_cosets` によれば有限群では、部分群とその剰余類空間に列挙が存在する条件は同値である。
Sylow の証明中では扱う部分群について必要な列挙の存在を一つずつ導く。
たとえば正規化群については、$gPg^{-1}$ と $P$ がともに同じ位数を持つ部分群であることを使う。

## 4. 素数冪位数の部分群と Sylow の三定理

```lean
import Tsumugi.Group

open Tsumugi
variable {G : Type} [Group G] {n a p m : Nat}

example (hp : Prime p) (g : HasOrder G n) (h : p^a ∣ n) :
    ∃ H : Subgroup G, HasSize H.carrier (p^a) :=
  Subgroup.exists_of_pow_dvd hp g h

example {P Q : Subgroup G} (h : P.IsSylow p) (k : Q.IsSylow p) :
    ∃ g, Subgroup.conjugate g P = Q :=
  Subgroup.sylow_conjugate h k

example (hp : Prime p) (g : HasOrder G (p^a*m)) (t : ¬ p ∣ m) :
    ∃ r, HasSize (fun P : Subgroup G => P.IsSylow p) r ∧ r ∣ m ∧ r % p = 1 :=
  Subgroup.sylow_count hp g t
```

### 存在定理で余因子が素数の倍数でもよい理由

$k=p^a,\ N=km=|G|$ とする。ここでは $p\mid m$ でもよい。

1. $k$ 元部分集合全体の大きさを Pascal の漸化式で数える。固定した一元を含む場合と含まない場合に分ける。述語全体に対する判定器は要求しない。
2. $mp\nmid\binom{km}{k}$ を示す。$b_j=\binom{N-1}{j}$ とおくと、$0<j<k$ で $j(b_j+b_{j-1})=N\binom{N-1}{j-1}$。右辺は $k$ の倍数で $k\nmid j$ だから、$p\mid b_j+b_{j-1}$ である。$b_0=1$ から帰納的に $p\nmid b_{k-1}$。最後に $\binom{N}{k}=m b_{k-1}$ を使う。
3. 左移動による軌道分解の中に、大きさ $r$ が $mp$ で割れない軌道がある。その代表を $S$、安定化群を $H$、$|H|=b$ と置く。$H$ は $S$ 上に自由に作用するので $k=bd$ と書ける。
4. 軌道安定化群定理より $rb=km=bdm$。よって $r=dm$ であり $p\nmid d$。さらに $d\mid p^a$ なので $d=1$、すなわち $|H|=p^a$ を得る。

[二項係数](../Tsumugi/Group/Prime.lean) と [部分集合の計数](../Tsumugi/Group/Subsets.lean) が
[存在証明](../Tsumugi/Group/SylowExistence.lean) に合流する。$a=1$ では素数位数の群が巡回群になることから
`Group.cauchy` を得る。元の位数は `Group.HasPeriod x d` で最小の正周期を表し、
`HasPeriod.iff_dvd` で $x^n=1\iff d\mid n$ を示す。

### 包含・共役・個数

ここからは $p\nmid m$ とし、位数 $p^a$ の部分群を $P$ とする。

- 任意の有限 $p$ 部分群 $H$ を $G/P$ に作用させる。軌道の大きさは $1$ または $p$ の倍数なので、$m$ 個の剰余類のうち少なくとも一つ $gP$ が固定される。これは $H\leq gPg^{-1}$ を意味する。$H$ も Sylow 部分群なら位数が一致し等号になる。
- `isSylow_iff_maximal` は有限群で極大 $p$ 部分群という定義との同値性を示す。`IsSylow.normal_iff_unique` は正規性と一意性の同値を示す。
- 共役による $P$ の軌道が Sylow 部分群全体なので $n_p=[G:N_G(P)]$ かつ $n_p\mid m$ である。その集合に $P$ を作用させる。固定された $Q$ に対し $P\le N_G(Q)$ だから、今度は $N_G(Q)/Q$ 上で固定点を探せば $P\le Q$、したがって $P=Q$ になる。固定点がただ一つなので $n_p\equiv1\pmod p$。

`Subgroup.IsSylow.count` は個数、正規化群の位数、指数、積等式、整除性、合同式を同時に返す。
`HasOrder G n` からの `sylow_exists` は因数分解を呼出側に要求しない。
$p\nmid n$ のときも $a=0$ が許され、自明部分群が得られる。

## 5. 実行できる部分と検算

| 入力 | 使える操作 |
| --- | --- |
| `HasOrder G n` | 有限性を使う定理。列挙に依存しない存在・整除性・合同式 |
| さらに `DecidableEq G` | `Group.order` で $1,\ldots,n$ から最小の正周期を計算。`order_spec` が仕様を証明 |
| `Cover G` と `DecidableEq K` | 全射 $G\to K$ の原像探索。`Cover.section_spec` が右逆であることを保証 |
| `Listing G` と `DecidableEq G` | `subgroups k` で位数 $k$ の部分群をすべて一度ずつ生成。`mem_subgroups` と `nodup_subgroups` が保証 |
| さらに `Prime p` と $n=p^am$、$p\nmid m$ | `Listing.sylow` が一つを証明付きで返す。`Listing.sylow_spec` がリスト長と実際の個数を結び付ける |

列挙順を変えた場合、全単射の逆写像は点ごとに同じである（`GroupIso.search_independent`）。
Sylow 部分群は複数あり得るので、`Listing.sylow_conjugate` が結果同士の共役を保証する。

### 列挙順を保ったまま探索を減らす

[探索の実装](../Tsumugi/Group/Enumerate.lean) では `subgroups k` が全件、`firstSubgroup? k` が先頭の一件を返す。
`sylow` は後者を使う。入力順が固定されていれば、旧実装と全件の順序が等しいことを
`subgroups_eq_spec`、選ばれる部分群が等しいことを `sylow_eq_head?` が証明する。

1. $k=n$ なら全体群を返す。$k∤n$ なら Lagrange の定理により該当する部分群はない。
2. 位数 $k$ の部分群に属する元は $x^k=1$ を満たす。この必要条件で元を先に絞る。
   二乗法が通常の累乗に一致することは `squarePow_eq` で証明した。前処理の群の積は $O(n\log(k+1))$ 回で済む。
3. [部分列の探索](../Tsumugi/Group/Selections.lean) は残数が不足した枝を打ち切る。
   残りをすべて取る場合はまとめて渡し、単位元を飛ばす分岐も省く。
   完成した候補ごとに単位元・逆元・積の閉性を検査する。最初の一件が目的なら、成功後の枝は評価しない。

[テスト](../TsumugiTest/GroupSearch.lean) の $C_{18}$ で $k=9$ のとき、
$9x=0\pmod {18}$ を満たすのは偶数剰余の9元だけである。
閉性を調べる候補は $\binom{18}{9}=48{,}620$ 通りから1通りになる。
この例では最初の一件と全件の両方で同じ候補を検査する。
残る元が多い群では、調べる組合せが依然として指数的に増え得る。
一般の存在定理は探索プログラムに依存しない。

`lake env lean --run scripts/BenchSylow.lean` でこの例を再測定できる。
旧仕様の全列挙、新しい全列挙、先頭検索のそれぞれで、結果の有無を評価するまでの5回の中央値を表示する。
時間は実行環境に左右されるので、テストの成否は返り値と証明で判定する。

[回帰テスト](../TsumugiTest/Group.lean) は三つの頂点への忠実な作用で、六元の積表の結合律を確かめる。
単位元、鏡映、回転の位数をそれぞれ $1,2,3$ と計算し、位数 $0,1,4$ の部分群の個数が $0,1,0$ と確認する。
さらに $n_2=3,\ n_3=1,\ n_5=1$ を部分群全体についての `HasSize` として検査する。
順序を固定したとき、選ばれた Sylow 2 部分群が頂点の安定化群、Sylow 3 部分群が符号に相当する準同型の核と一致することも検査する。

## 6. Mathlib 4.37.1 との比較

リンク先は比較に使った版の実装である。Mathlib は広い代数階層や無限群も対象にする。
ここでは、仮定と計算手順を個別に監査したい利用者が困りやすい点を整理した。

| 調べた箇所 | 紬で採用した方針と代償 |
| --- | --- |
| [Group](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Algebra/Group/Defs.lean#L28-L38) は [DivInvMonoid](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Algebra/Group/DivInvMonoid.lean#L151-L160) を継承し、除算や整数冪も備える。左公理だけを渡す構成関数もある | 三つの演算と左側の法則を構造に直接置く。自然数冪は別の定義で導入する。汎用の除算や整数冪の自動推論は付けない |
| [第一同型定理](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/QuotientGroup/Basic.lean#L117-L150) は計算可能な順写像、非計算的な同値、右逆を使う実装を用意する | 標準の返り値を全単射準同型にする。元を返す逆写像を求める段階で初めて入力を追加する。一般の `GroupIso` から無条件に逆関数を呼ぶ API は持たない |
| [第二同型定理](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/QuotientGroup/Basic.lean#L284-L313) には正規化条件だけを使う版がある | この弱い仮定をそのまま採用し、積の閉性・最小性・正規性を個別に公開した。$G$ 全体での正規性を利用者に課さない |
| [第三同型定理](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/QuotientGroup/Basic.lean#L330-L363) は逆方向も商から構成する | 同じ利点を維持し、両方向について代表元上の等式を `rfl` で検査する |
| [MulAction](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Algebra/Group/Action/Defs.lean#L137-L145) は型クラスとして作用を供給する | 作用を引数で指定する。同型の台に複数の作用を載せても作用の選択が式に残る。記述はやや長くなる |
| [軌道安定化群定理](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/GroupAction/Quotient.lean#L144-L178) は商からの写像を持ち、軌道から商への同値を非計算的に作る | $[g]\mapsto gx$ を主役にし、全単射、同変性、個数の式を分ける。代表元の選択を要求しない |
| [Nat.card](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/SetTheory/Cardinal/Finite.lean#L38-L45) は無限の場合にも $0$ を返す。拡張自然数値の [ENat.card](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/SetTheory/Cardinal/Finite.lean#L277-L292) もある | 個数を関係で記す。`HasSize s 0` なら空集合だと結論できる。数だけを返す汎用関数の手軽さは失う |
| [部分群指数](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Index.lean#L558-L567) は無限指数を $0$ と表現する | `HasOrder H.Cosets d` と記し、`index_pos` で必ず $0<d$ を得る |
| [元の位数](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/OrderOfElement.lean#L182-L218) は無限位数を $0$ と表現する | `HasPeriod` には正値性が含まれる。無限位数の元に架空の最小正周期を割り当てる余地がない |
| [Sylow の定義](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Sylow.lean#L48-L56) は任意の自然数に対する極大性で、[0 と 1 の場合](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Sylow.lean#L125-L133) も意味を持つ | `IsPGroup` と `IsSylow` の両方に素数性を含める。有限群で位数による定義と極大性の一致を別に証明する |
| [任意の群での極大化](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Sylow.lean#L199-L223) には Zorn の補題と、非空性を使った非計算的な既定元がある | 有限版は二項係数と群作用で証明する。既定元を登録せず、列挙を指定した利用者にだけ具体的な出力を返す。無限群版の極大化は扱わない |
| [素数冪位数の部分群](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Sylow.lean#L717-L730) の存在も Mathlib にある | 紬では $p\mid m$ の場合も同じ非整除性から直接扱う。一般の冪集合の列挙、部分群全体の有限性、Zorn のいずれも前提にしない |

## 7. 検証と読み方

[公開入口](../Tsumugi/Group.lean) から必要なモジュールだけを直接 import してもよい。
群論の証明には Mathlib を読み込まず、独自の公理も置いていない。

- [型の監査](../TsumugiTest/Audit.lean) は `#tsumugi_inputs` によって素数性・位数・正規性・列挙・等号判定など、登録された名前を持つ引数の変化を検出する。任意の命題や不等式の確認には定理の型全体を読む。
- [公理の回帰テスト](../TsumugiTest/Axioms.lean) は主定理の依存集合を固定する。たとえば `GroupHom.ker_normal` には公理依存がなく、`Prime.not_dvd_scaled_choose` は `propext`、`Subgroup.sylow_count` は `propext` と `Quot.sound` に依存する。
- `sh scripts/check.sh` は文書の Lean 例も個別にコンパイルし、全体の宣言をカーネルで再検証する。監査の詳細は `.lake/axioms.tsv` に出る。
