# 線形代数の定理ごとの仮定と公理

[基礎から読む](LinearAlgebra.ja.md) · [型の定義](../Tsumugi/Algebra/Basic.lean) · [境界を検査する例](../TsumugiTest/FieldLayers.lean)

## どの仮定を選ぶか

まず必要な結論を決める。たとえば正方行列 $A$ が与えられたとき、次の問いにはそれぞれ違う情報が要る。

| 問い | 仮定と使う定理 |
| --- | --- |
| $Ax=b$ の解は高々一つか | 可換環上で $z\det A=0\Rightarrow z=0$ と単射性が同値。解の一意性はすべての $b$ について考える。`Matrix.injective_iff_det_regular` |
| どの $b$ に対してもちょうど一つか | 可換環上で行列式が単元ならよい。体では非零性が必要十分。`Matrix.det_ne_zero_iff_unique_solution` |
| 非零な行列式から実際に逆行列を返せるか | 非零元の逆元を返す操作 `Field` と非零の証明を渡す。`Matrix.inverseByDet` |
| 可逆かどうかも計算し、成功時に逆行列を返せるか | `Matrix.inverse?` は `Field` と `DecidableEq` を使う。2 次専用の `Matrix.inverse2?` は行列式が零かどうかだけ判定する |

## 逆向きまで証明した境界

| 条件 | 同値な主張 | 定理名 |
| --- | --- | --- |
| 非自明な可換半環 | 固定した半加群の全体空間で、基底の長さは存在すれば一意 | `Subspace.dimension_unique_iff_nontrivial` |
| 可換環が体であること | すべての 1 行 1 列の行列について、行列式の非零性と可逆性が同値 | `Matrix.det_criterion_one_iff_isField` |
| 体上の零等式の二重否定除去 | 同じ宇宙の任意の空間・自己準同型で、同じ非零ベクトルに対する固有値の一意性 | `LinearMap.eigenvalue_unique_iff_stableZero` |
| 体上の零・非零の選言 | すべての有限行列の像に有限基底が存在する | `Matrix.ranks_iff_zero_cases` |
| 同じ選言 | 任意の有限連立一次方程式に、矛盾の証明または全解の表示が存在する | `Matrix.descriptions_iff_zero_cases` |
| 排中律 | 固定した体上の 1 次元空間のすべての部分空間が有限基底をもつ | `Subspace.line_dimensions_iff_em` |
| 排中律 | 同じ直線から任意の終域への全線形写像について、核と像に有限基底があり、次元の和が 1 になる | `Subspace.rank_nullity_line_iff_em` |
| 乗法が可換で $1$ に加法逆元がある半環 | 次元 2 以上で標準基底上の値が 1 の交代多重線形形式が存在する | `Alternating.exists_normalized_iff` |
| $S$ が減法閉（$x,x+y$ が属せば $y$ も属する） | $S$ を法とする商写像の核が $S$ に等しい | `Subspace.projection_ker_iff_subtractive` |
| $f$ が $k$-正規 | 核による商から像への自然な写像が単射 | `LinearMap.firstIso_injective_iff` |

この表の同値性は、各行で指定した量化範囲に関するもの。例として、第 4 行は個別の行列の階数を示すたびに零の場合分けが必要だという主張を含まない。以下の対照表は実際に証明した十分条件を示す。一般の全定理について論理的な最小性を保証するものではない。

## 可換半環への一般化で変更した仮定

[比較元 f4a63e4](https://github.com/Masahiro705/tsumugi/tree/f4a63e4334746da73a12c5285cd9cc3b53ee2714/Tsumugi/Linear) の公開定理 408 件を名前で突き合わせた。全件が現在も公開されている。以下の 89 件で型クラスの要求を弱めた。分類は重複を除いている。

| 旧仮定 | 新仮定 | 件数 |
| --- | --- | ---: |
| 可換環 | 半環（乗法の可換性も不要） | 30 |
| 可換環 | 可換半環 | 27 |
| 可換半環 | 半環 | 3 |
| スカラーの段階は同じで、少なくとも一つの空間で加法群 | その空間で加法可換モノイド | 29 |

残りの 319 件には、すでに半環で成立する命題、添字の操作、符号・除法を含む式、計算結果に言及する命題などがある。従来の定理を維持し、追加条件や式の変更で一般化できる場合に別の定理を設けた。公開定理は 129 件増えた。元の公開定理の公理集合は 406 件で不変、`LinearMap.map_eq_iff` と `LinearMap.mem_eigenspace` は空集合になった。

### 呼び出し側で注意する点

- `LinearIndependent` は各位置の係数の一意性を表す。環上で従来の逐次条件を使う証明は `rw [linearIndependent_iff_independentOver] at h` とする。半環で使える一方向の含意は `Subspace.IndependentMod.independentOver`。ブール半環で逆が成立しないことを [SemiringSRC.lean](../TsumugiTest/SemiringSRC.lean) で検査している。
- 商は両側に部分半加群の元を足して定義する。環上で差による記述に戻すには `coset_eq_iff` を使う。固有空間は固有方程式で定義し、差の核との同値は `Matrix.eigenspace_eq_ker_shift` で得る。定義の展開や型クラス引数を直接指定する証明には調整が要る。
- 行列の `HasRank` は像に基底があるという命題で、`rank` は消去法の計算結果。半環版の転置不変性は両方の像の有限自由性を必要とする。[自然数上の非対称性](../TsumugiTest/SemiringMatrix.lean) を参照。
- [基底と次元](LinearAlgebra.ja.md) の解説に、差を用いない長さ比較、$k$-正規性、加法消去、グラスマンの公式の条件をまとめた。旧内部補題 `split_generator`、`scaled_exchange`、`length_le_scaled` は対の半環による消去と `IndependentMod.length_le_scaled` に、`SymmetricForm.independent_over` は `independentMod_of_cancel` に置き換えた。

## 表の読み方と再検査

各節の見出しから定理文と証明を開ける。名前の先頭の `Tsumugi.` を省き、ファイル内の宣言順に並べた。更新時点の集計は公開 537 件、内部 58 件。対象は `Tsumugi.Linear` 以下で明示的に宣言した定理であり、定義、構造体の射影、自動生成の等式補題、テスト例は含めていない。

- 入力欄は Lean が補った型クラス引数の型名と、論理原理および特定の明示的な場合分けの要約。複数の空間に同じ構造を要求すると同じ名前が繰り返される。加法消去や $k$-正規性などの明示的な仮説、基底・可逆性・非零性等の証拠や具体型に固定された構造は定理文で確認する。
- `casesZero` と `stable` はそれぞれ `ZeroCases` と `StableZero` の内容を直接渡す形。`spanTest` は生成空間が対象を含むか、そこからはみ出す元があるかの選言。
- `splitSelf` は各自己積が零か非零かの選言。`instance-function` は現在の直交化の節では各自己積の零判定を返す関数。`Decidable` は指定した命題一つの判定。
- 「–」は該当欄に記載する入力または公理がないことを表す。`EM` や `UniqueChoice` を仮定として渡すことと、カーネル公理への依存は別々に調べる。
- `sh scripts/check.sh` が [Lean での抽出](../scripts/LinearReport.lean) と [対照表との照合](../scripts/check_linear.py) を行う。現行の定理名、公開区分、モジュール、入力欄、公理欄が検査対象。旧版の欄と解説は比較時点の記録である。抽出結果は `.lake/linear-inputs.txt` に残る。

## [Tsumugi.Linear.Basic](../Tsumugi/Linear/Basic.lean)

負号を写像の外に出すには両方の加法群構造を使う。差が核に属するという同値には定義域の加法逆元だけで足りる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.ext` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `Quot.sound` |
| 公開 | `LinearMap.map_zero` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.comp_apply` | `Semiring,AddCommMonoid,AddCommMonoid,AddCommMonoid,Module,Module,Module` | 同左 | – |
| 公開 | `LinearMap.comp_id` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.id_comp` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.comp_assoc` | `Semiring,AddCommMonoid,AddCommMonoid,AddCommMonoid,AddCommMonoid,Module,Module,Module,Module` | 同左 | – |
| 公開 | `LinearMap.map_neg` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | 同左 | – |
| 公開 | `LinearMap.map_eq_iff` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | – |

## [Tsumugi.Linear.Basis](../Tsumugi/Linear/Basis.lean)

数列の有限個の成分への射影は半環上で全射になる。基底の長さが一意なら、零半環で空リストと零ベクトル一つのリストがともに基底となることから非自明性が従う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.dimension_le_of_surjective` | `CommRing,NontrivialSemiring,AddCommGroup,AddCommGroup,Module,Module` | `CommSemiring,NontrivialSemiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.takeCoordinates_surjective` | `Semiring` | 同左 | `Quot.sound` |
| 公開 | `Subspace.not_hasDimension_sequences` | `CommRing,NontrivialSemiring` | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_unique_iff_nontrivial` | `CommRing,AddCommGroup,Module` | `CommSemiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_undefined_sequences` | `CommRing,UniqueChoice` | `CommSemiring,UniqueChoice` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Append](../Tsumugi/Linear/Basis/Append.lean)

連結したリストの係数を二つのブロックに分ける。加法消去も仮定しない。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `append_coefficients` | 新規 | `AddCommMonoid,Semiring,Module` | `Quot.sound` |
| 公開 | `linearIndependent_iff_injective_listCombination` | 新規 | `AddCommMonoid,Semiring,Module` | `Quot.sound` |
| 公開 | `linearIndependent_append_iff` | 新規 | `AddCommMonoid,Semiring,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.mem_iff_listCombination` | 新規 | `AddCommMonoid,Semiring,Module` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Comparison](../Tsumugi/Linear/Basis/Comparison.lean)

座標表示の存在は半環で十分。可換半環で単射から次元を比較でき、等次元での全射から単射が従う。逆向きは整数の 2 倍写像が反例になる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.HasDimension.exists_parametrization` | `CommRing,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.exists_matrix_lift` | `CommSemiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 内部 | `LinearMap.compare_matrix` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `CommSemiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.injective_of_surjective_of_dimension_eq` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `CommSemiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.dimension_le_of_injective` | 新規 | `CommSemiring,AddCommMonoid,AddCommMonoid,Module,Module,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `LinearMap.injective_iff_surjective_of_dimension_eq` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,IsField` | `CommRing,AddCommMonoid,AddCommMonoid,Module,Module,IsField` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Compute](../Tsumugi/Linear/Basis/Compute.lean)

有限座標空間上で、体の演算と等号判定を使う消去法から座標を得る。比較定理だけが一意選択を引数に取る。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 内部 | `Subspace.IsBasis.act_combination` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.computedCoordinates_agrees` | 新規 | `Field,DecidableEq,UniqueChoice` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.computedCoordinates_graph` | 新規 | `Field,DecidableEq` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.coordinates?_eq_none_iff` | 新規 | `Field,DecidableEq` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.coordinates?_eq_some_iff` | 新規 | `Field,DecidableEq` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.coordinates?_isSome_iff` | 新規 | `Field,DecidableEq` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Coordinates](../Tsumugi/Linear/Basis/Coordinates.lean)

座標の存在と一意性には任意の半環で足りる。旧式の逐次条件を零関係で言い換えるときには係数の符号を反転する。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Coordinates.ofFn_cons` | – | 同左 | `propext` |
| 公開 | `Coordinates.ofFn_get` | – | 同左 | `propext` |
| 公開 | `Subspace.mem_spanFrom_ofFn` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.span_eq_range` | `AddCommMonoid,Semiring,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.independentOver_ofFn` | `CommRing,AddCommGroup,Module` | `CommRing,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `listCombination_eq_linearCombination` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.independentMod_iff` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.independentMod_ofFn` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `linearIndependent_ofFn_iff` | `AddCommGroup,CommRing,Module` | `AddCommMonoid,Semiring,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.isBasis_ofFn_iff` | `CommRing,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.uniqueCoordinates` | `CommRing,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.coordinates_graph` | `CommRing,AddCommGroup,Module,UniqueChoice` | `Semiring,AddCommMonoid,Module,UniqueChoice` | `propext,Quot.sound` |
| 公開 | `LinearMap.map_linearCombination` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.map_ofFn` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext` |
| 公開 | `LinearMap.isBasis_map_iff` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Difference](../Tsumugi/Linear/Basis/Difference.lean)

各元に生成空間の元を加えて同じ生成空間に入れられれば、加法消去を仮定して長さを比較できる。二つの係数表示を交換して対の半環に渡す。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 内部 | `differencePresentation` | 新規 | `CommSemiring,AddCommMonoid,Module` | – |
| 内部 | `crossed_linear` | 新規 | `CommSemiring` | – |
| 公開 | `LinearIndependent.length_le_of_difference_span` | 新規 | `CommSemiring,AddCommMonoid,Module,NontrivialSemiring` | – |

## [Tsumugi.Linear.Basis.Dimension](../Tsumugi/Linear/Basis/Dimension.lean)

長さの比較は零因子を許す。実際の生成元の交換には非零係数での除算の存在が必要になる。基底の延長では零に関する安定性と生成空間に関する場合分けを分離した。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 内部 | `Subspace.adjoin_swap` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 内部 | `Subspace.exchange_cases` | `CommRing,AddCommGroup,Module,IsField` | `CommRing,AddCommMonoid,Module,IsField` | – |
| 公開 | `Subspace.exchange_of_zero_cases` | `CommRing,AddCommGroup,Module,IsField,casesZero` | `CommRing,AddCommMonoid,Module,IsField,casesZero` | `propext,Quot.sound` |
| 公開 | `Subspace.exchange` | `CommRing,AddCommGroup,Module,IsField,ZeroCases` | `CommRing,AddCommMonoid,Module,IsField,ZeroCases` | `propext,Quot.sound` |
| 公開 | `Subspace.IndependentOver.length_le` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | `CommRing,AddCommMonoid,Module,NontrivialSemiring` | – |
| 公開 | `BalancedElimination.preservesOn_iff` | 新規 | `CommRing` | – |
| 公開 | `Subspace.IsBasis.mem` | `CommRing,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `Subspace.hasDimension_zero_iff` | `CommRing,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Subspace.IsBasis.length_le` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | `CommSemiring,AddCommMonoid,Module,NontrivialSemiring` | – |
| 公開 | `Subspace.IsBasis.length_eq` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | `CommSemiring,AddCommMonoid,Module,NontrivialSemiring` | – |
| 公開 | `Subspace.HasDimension.unique` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | `CommSemiring,AddCommMonoid,Module,NontrivialSemiring` | – |
| 公開 | `Subspace.HasDimension.mono` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | `CommSemiring,AddCommMonoid,Module,NontrivialSemiring` | – |
| 公開 | `Subspace.dimension_graph` | `CommRing,AddCommGroup,Module,NontrivialSemiring,UniqueChoice` | `CommSemiring,AddCommMonoid,Module,NontrivialSemiring,UniqueChoice` | – |
| 公開 | `Subspace.dimension_defined` | `CommRing,AddCommGroup,Module,NontrivialSemiring,UniqueChoice` | `CommSemiring,AddCommMonoid,Module,NontrivialSemiring,UniqueChoice` | – |
| 公開 | `Subspace.independent_append_of_not_mem` | `CommRing,AddCommGroup,Module,IsField,stable` | `CommRing,AddCommMonoid,Module,IsField,stable` | `propext` |
| 公開 | `Subspace.extend_basis_of_cases` | `CommRing,AddCommGroup,Module,IsField,stable,spanTest` | `CommRing,AddCommMonoid,Module,IsField,stable,spanTest` | `propext,Quot.sound` |
| 公開 | `Subspace.extend_basis` | `CommRing,AddCommGroup,Module,IsField,EM` | `CommRing,AddCommMonoid,Module,IsField,EM` | `propext,Quot.sound` |
| 公開 | `Subspace.exists_dimension_of_le_span` | `CommRing,AddCommGroup,Module,IsField,EM` | `CommRing,AddCommMonoid,Module,IsField,EM` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Length](../Tsumugi/Linear/Basis/Length.lean)

部分半加群を法とした表示を有限個集める。倍率付きの版では指定した元の倍数の区別だけを要求する。通常の長さ比較には加法消去、除法、零判定が不要。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `listCombination_add_mul` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `Subspace.exists_listCombination` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 内部 | `Subspace.buildPresentation` | 新規 | `CommSemiring,AddCommMonoid,Module` | – |
| 公開 | `Subspace.IndependentMod.le_of_scaled_presentations` | 新規 | `CommSemiring,AddCommMonoid,Module` | – |
| 公開 | `Subspace.IndependentMod.length_le_scaled` | 新規 | `CommSemiring,AddCommMonoid,Module` | – |
| 公開 | `Subspace.IndependentMod.length_le` | 新規 | `CommSemiring,AddCommMonoid,Module,NontrivialSemiring` | – |
| 公開 | `LinearIndependent.length_le` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,Module` | – |

## [Tsumugi.Linear.Basis.RankNullity](../Tsumugi/Linear/Basis/RankNullity.lean)

定義域の加法消去で核と像の次元の和が定義域の次元以下になる。逆の不等式には合同を生成する条件を使う。加法群なら核と持ち上げから実際に基底を作れる。体と排中律を使うのは核と像の次元を新たに得る版。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.lift_list` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.range_le_span_map` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.comap_adjoin` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.comap_spanFrom` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.independentOver_comap` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.independent_ker_lifts` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 内部 | `LinearMap.mem_lift_span` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.nullity_add_rank_le_of_le_ker` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.rank_nullity_of_congruence` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.nullity_add_rank_le` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.rank_nullity_of_kNormal` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.basis_of_ker_range` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.hasDimension_of_ker_range` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.rank_nullity` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,NontrivialSemiring` | `CommSemiring,AddCommGroup,AddCommMonoid,Module,Module,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `LinearMap.rank_nullity_of_finite` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,IsField,EM` | `CommRing,AddCommMonoid,AddCommMonoid,Module,Module,IsField,EM` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Span](../Tsumugi/Linear/Basis/Span.lean)

逐次条件 IndependentOver と合同を法とする係数の一意性 IndependentMod を分ける。環上の加法逆元はスカラー −1 の作用で得られる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.le_adjoin` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.mem_adjoin` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.adjoin_le` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.le_spanFrom` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.mem_spanFrom` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.spanFrom_le` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.spanFrom_mono` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.spanFrom_append` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.mem_span` | `AddCommMonoid,Semiring,Module` | 同左 | – |
| 公開 | `Subspace.span_le` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.independentOver_append` | `Semiring,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Subspace.independentMod_nil` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `listCombination_congr` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `listCombination_zero` | 新規 | `AddCommMonoid,Semiring,Module` | – |
| 公開 | `Subspace.IndependentMod.independentOver` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `Subspace.IndependentOver.independentMod` | 新規 | `CommRing,AddCommMonoid,Module` | – |
| 公開 | `linearIndependent_iff_independentOver` | 新規 | `CommRing,AddCommMonoid,Module` | – |
| 公開 | `linearIndependent_nil` | 新規 | `Semiring,AddCommMonoid,Module` | – |

## [Tsumugi.Linear.Basis.Standard](../Tsumugi/Linear/Basis/Standard.lean)

標準基底の展開は乗法が非可換でも成立する。零半環も許す。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.standard_basis` | `CommRing` | `Semiring` | `propext,Quot.sound` |
| 公開 | `Subspace.hasDimension_fin` | `CommRing` | `Semiring` | `propext,Quot.sound` |

## [Tsumugi.Linear.Determinant](../Tsumugi/Linear/Determinant.lean)

余因子から逆行列を返す操作では逆元のデータを使う。分母を払ったクラメルの公式は Adjugate の cramer_identity にある。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.inverseByDet_spec` | `Field` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverseByDet_graph` | `Field` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverseByDet_agrees_two` | `Field` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.cramer` | `Field` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverseByDet_agrees` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse?_none_iff_det` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_iff_full_rank` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Determinant.Adjugate](../Tsumugi/Linear/Determinant/Adjugate.lean)

可換環上で行列式の正則性が単射性に、単元性が全射性に対応する。非零性で可逆性を特徴づける仮定の逆向きは 1 行 1 列で足りる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.adjugate_transpose` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_repeated_head` | `CommRing` | 同左 | `propext,Quot.sound` |
| 内部 | `Matrix.sign_cancel` | `CommRing` | 同左 | – |
| 公開 | `Matrix.mul_adjugate` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.adjugate_mul` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse_of_det_unit` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.invertible_iff_det_unit` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.replaceColumn_self` | – | 同左 | `propext` |
| 公開 | `Matrix.replaceColumn_ne` | – | 同左 | `propext` |
| 公開 | `Matrix.adjugate_replaceColumn` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_replaceColumn` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.cramer_identity` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_mul_of_null_vector` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_det_regular` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_of_right_inverse` | `CommRing,NontrivialSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_iff` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_criterion_one_iff_isField` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_invertible` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_surjective` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_iff_unique_solution` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_zero_of_null_coordinate` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_zero_of_null_vector` | `CommRing,IsField,StableZero` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_left_inverse` | `CommRing,IsField,ZeroCases` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Determinant.Alternating](../Tsumugi/Linear/Determinant/Alternating.lean)

交代性からの展開は半環上で可能。係数を別の係数の前に出す操作には可換性を使い、符号には加法逆元を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Tuple.cons_zero` | – | 同左 | `propext` |
| 公開 | `Tuple.cons_succ` | – | 同左 | `propext` |
| 公開 | `Tuple.eta` | – | 同左 | `propext,Quot.sound` |
| 公開 | `Tuple.map_cons` | – | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.add` | `Semiring,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Alternating.smul` | `Semiring,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Alternating.rest` | `Semiring,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Alternating.zero` | `Semiring,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Alternating.map_sum` | `Semiring,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Alternating.repeated` | `Semiring,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Alternating.swap_add` | 新規 | `Semiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Alternating.exists_add_inv_of_normalized` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 内部 | `Alternating.eq_of_common_inverse` | 新規 | `Semiring` | – |
| 公開 | `Alternating.mul_comm_of_normalized` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Alternating.shear_add` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Alternating.shear` | `CommRing,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Alternating.rotate_parity` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Alternating.rotate_eq_of_eq` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Alternating.vanishes_of_zero` | `CommRing,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Alternating.sum` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.precomp` | `Semiring,AddCommMonoid,Module,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.scale_right` | 新規 | `Semiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Alternating.scale` | `CommSemiring,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Alternating.swap` | `CommRing,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Alternating.rotate` | `CommRing,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Determinant.Expansion](../Tsumugi/Linear/Determinant/Expansion.lean)

行や添字の操作と符号を含む余因子展開の仮定を分離した。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.Expansion.project_apply` | `Semiring` | 同左 | `Quot.sound` |
| 公開 | `Matrix.Expansion.insert_unit` | `CommSemiring` | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.Expansion.insert_at` | `CommSemiring` | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.Expansion.insert_skip` | `CommSemiring` | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.Expansion.insert_project_add` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.Expansion.insert_project` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.Expansion.expand` | `CommRing` | 同左 | `propext,Quot.sound` |
| 内部 | `Matrix.Expansion.weights` | `CommRing` | 同左 | – |
| 公開 | `Matrix.Expansion.repeated` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_alternating` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_zero_row` | `CommRing` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Determinant.Indices](../Tsumugi/Linear/Determinant/Indices.lean)

有限順序数の削除・挿入は係数に依存しない。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.skip_lt` | – | 同左 | – |
| 公開 | `Matrix.skip_ge` | – | 同左 | – |
| 公開 | `Matrix.skip_succ_zero` | – | 同左 | `propext` |
| 公開 | `Matrix.skip_succ_succ` | – | 同左 | – |
| 公開 | `Matrix.skip_injective` | – | 同左 | – |
| 公開 | `Matrix.eq_or_skip` | – | 同左 | `propext` |
| 公開 | `Matrix.skip_comm` | – | 同左 | – |
| 公開 | `Matrix.Expansion.fsum_last` | `AddCommMonoid` | 同左 | `propext` |
| 公開 | `Matrix.Expansion.pair_cancel` | `AddCommMonoid` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.Expansion.sign_succ` | `One,AddCommGroup` | 同左 | `propext` |
| 公開 | `Matrix.Expansion.sign_mul` | `CommRing` | 同左 | – |

## [Tsumugi.Linear.Determinant.Multiplicative](../Tsumugi/Linear/Determinant/Multiplicative.lean)

任意の半環で交代形式の一意性を示す。次元 2 以上の正規化の存在は可換性と加法逆元を強制する。積公式は可換環で扱う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Alternating.head_formula` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.eq_of_basis` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Alternating.exists_normalized_iff` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Alternating.volume_formula` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.normalized_eq_det` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.zero_of_rows` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.null_or_rows` | `Semiring,ZeroCases` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_rows` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_mul` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.selectRows_eq_mul` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_regular_of_injective` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_of_injective` | `CommRing,NontrivialSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.null_or_nonzero_minor` | `CommRing,NontrivialSemiring,ZeroCases` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.null_vector_of_det_zero` | `CommRing,NontrivialSemiring,ZeroCases` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Determinant.Transpose](../Tsumugi/Linear/Determinant/Transpose.lean)

添字交換と交代性を使う。対角積そのものを転置で保つことには符号も分配法則も要らない。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.det_sign_expansion` | `CommRing` | 同左 | `propext,Quot.sound` |
| 内部 | `Matrix.doubleExpansion` | `CommRing` | 同左 | `propext,Quot.sound` |
| 内部 | `Matrix.crossMinor` | – | 同左 | `Quot.sound` |
| 内部 | `Matrix.crossTerm_swap` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_transpose` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.diagProduct_transpose` | `One,Mul` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_upperTriangular` | `CommRing` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Eigen](../Tsumugi/Linear/Eigen.lean)

固有ベクトルによる係数の識別と固有値の対による識別を別に仮定すれば可換半環で独立性を証明できる。差を使うシフト、体上の対角化は別の段階で扱う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.eigenvalue_unique_of_injective` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `LinearMap.independent_eigenvectors_of_separation` | 新規 | `CommSemiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.shift_apply` | `CommRing,AddCommGroup,Module` | `CommSemiring,AddCommGroup,Module` | `Quot.sound` |
| 公開 | `LinearMap.eigenspace_eq_ker_shift` | 新規 | `CommSemiring,AddCommGroup,Module` | `propext,Quot.sound` |
| 内部 | `LinearMap.coefficient_eq_zero` | `CommRing,AddCommGroup,Module,IsField,StableZero` | `CommRing,AddCommMonoid,Module,IsField,StableZero` | – |
| 公開 | `LinearMap.eigenvalue_unique` | `CommRing,AddCommGroup,Module,IsField,StableZero` | `CommRing,AddCommMonoid,Module,IsField,StableZero` | – |
| 公開 | `LinearMap.independent_eigenvectors_of_cancel` | `CommRing,AddCommGroup,Module` | `CommRing,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.independent_eigenvectors` | `CommRing,AddCommGroup,Module,IsField,StableZero` | `CommRing,AddCommMonoid,Module,IsField,StableZero` | `propext,Quot.sound` |
| 内部 | `LinearMap.separate` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.eigenvalue_unique_iff_stableZero` | `CommRing,IsField` | 同左 | `Quot.sound` |
| 公開 | `Matrix.toLinearMap_shift` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigenspace_eq` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.isEigenvalue_iff` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_diagonal_right` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_diagonal` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigen_columns_iff` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.diagonalization_iff` | `CommSemiring,NontrivialSemiring` | 同左 | `propext,Quot.sound` |
| 内部 | `Matrix.nn_assemble` | – | 同左 | `propext` |
| 内部 | `Matrix.nn_nonzero_coordinate` | `Zero` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.diagonalize_distinct` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvector?_sound` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvector?_eq_none_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Inverse](../Tsumugi/Linear/Inverse.lean)

計算で右逆を求めた正方行列には直接有限性を適用する。固有空間は方程式で定義し、シフトの核への書き換えに減算を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 内部 | `Matrix.gather_sound` | – | 同左 | `propext` |
| 内部 | `Matrix.gather_complete` | – | 同左 | `propext` |
| 公開 | `Matrix.rightInverse?_sound` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rightInverse?_of_surjective` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rightInverse?_complete` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rightInverse?_eq_none_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.leftInverse?_sound` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.leftInverse?_eq_none_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse?_eq_some_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse?_eq_none_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse?_agrees` | `Field,DecidableEq,UniqueChoice` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse?_eq_inverse2?` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_transpose_injective` | `CommRing,IsField,ZeroCases` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_hasRank_rows` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_factorization` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_mul_le_left` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_transpose` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_mul_le_right` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_rank_eq_rows` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse?_none_iff_null_vector` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.act_shift` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mem_eigenspace` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.eigenspace_eq_ker_shift` | 新規 | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_iff_null_vector` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_zero_of_eigenvalue` | `CommRing,IsField,StableZero` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_of_det_zero` | `CommRing,NontrivialSemiring,ZeroCases` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_iff_det` | `CommRing,IsField,ZeroCases` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_iff_det_two` | `CommRing,IsField,ZeroCases` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Logic](../Tsumugi/Linear/Logic.lean)

部分空間の所属条件に任意の命題を埋め込む。任意の終域について主張する版には商空間への射影を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.cases_of_conditional_dimension` | `CommRing,NontrivialSemiring` | `Semiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Subspace.line_dimensions_iff_em` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.rank_nullity_line_iff_em` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Matrix.Basic](../Tsumugi/Linear/Matrix/Basic.lean)

成分の写像は代数構造を使わない。半環上でも標準基底の有限個の原像から右逆を得られる。転置積では係数の順序を交換する。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.ext` | – | 同左 | `Quot.sound` |
| 公開 | `Matrix.map_apply` | – | 同左 | – |
| 公開 | `Matrix.map_id` | – | 同左 | – |
| 公開 | `Matrix.map_comp` | – | 同左 | – |
| 公開 | `Matrix.transpose_transpose` | – | 同左 | – |
| 公開 | `Matrix.transpose_map` | – | 同左 | – |
| 公開 | `Matrix.transpose_identity` | `Zero,One` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.trace_add` | `AddCommMonoid` | 同左 | `propext` |
| 公開 | `Matrix.mul_apply` | `AddCommMonoid,Mul` | 同左 | `propext` |
| 公開 | `Matrix.mul_empty` | `AddCommMonoid,Mul` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_assoc` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_add` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.add_mul` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.zero_mul` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_zero` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.scale_scale` | `Semiring` | 同左 | `Quot.sound` |
| 公開 | `Matrix.one_scale` | `Semiring` | 同左 | `Quot.sound` |
| 公開 | `Matrix.scale_mul` | `Semiring` | 同左 | `propext,Quot.sound` |
| 内部 | `Matrix.unit_contract` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.identity_mul` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_identity` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.act_identity` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.act_unitVector` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.standard_expansion` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.act_mul` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.act_scale` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.act_zero` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.act_add` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.left_eq_right_inverse` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.solve_of_right_inverse` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.symm` | `Semiring` | 同左 | `propext` |
| 公開 | `Matrix.IsInverse.unique` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.solve` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.solve_iff` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.hasUnique_solution` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse_graph` | `Semiring,UniqueChoice` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.assemble` | – | 同左 | `propext` |
| 公開 | `Matrix.mul_eq_of_columns` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_right_inverse` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.injective_of_left_inverse` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.left_of_injective_right` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.unique_solution_iff_invertible` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_scale` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.transpose_mul` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.trace_mul_comm` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.act_smul` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.toLinearMap_mul` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.toLinearMap_identity` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.ofLinearMap_toLinearMap` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.toLinearMap_ofLinearMap` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.ofLinearMap_comp` | `CommSemiring` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Matrix.Determinant](../Tsumugi/Linear/Matrix/Determinant.lean)

2 次のケイリー・ハミルトン恒等式は項を移した形で可換半環に拡張する。符号付きの行列式には可換環を、行列式で割る計算には逆元のデータを使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.skip_zero` | – | 同左 | `propext` |
| 公開 | `Matrix.skip_ne` | – | 同左 | `propext` |
| 公開 | `Matrix.minor_zero` | – | 同左 | `propext` |
| 公開 | `Matrix.minor_identity` | `Zero,One` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_empty` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.det_expand` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.det_one` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.det_two` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.det_first` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_lowerTriangular` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_identity` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_zero` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.ext_two` | – | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_two` | `AddCommMonoid,Mul` | 同左 | `propext` |
| 公開 | `Matrix.adjugate2_adjugate2` | `AddCommGroup` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.trace_two` | `AddCommMonoid` | 同左 | `propext` |
| 公開 | `Matrix.cayleyHamilton_two_balanced` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.det_adjugate2` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.mul_adjugate2` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.adjugate2_mul` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.adjugate2_product` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_mul_two` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.adjugate2_add` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.cayleyHamilton_two` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.det_ne_zero_two` | `CommRing,NontrivialSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_iff_two` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2_spec` | `Field` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2_graph` | `Field` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2_agrees` | `Field,UniqueChoice` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2?_eq_some_iff` | `Field,Decidable` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2?_eq_none_iff` | `Field,Decidable` | 同左 | `propext` |

## [Tsumugi.Linear.Matrix.DirectFinite](../Tsumugi/Linear/Matrix/DirectFinite.lean)

可換半環上で AB = dI なら、ある d の冪を掛ければ A の像の等しさから元の等しさを得る。d = 1 で正方行列の右逆が左逆になる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 内部 | `Matrix.DirectFinite.swap_swap` | 新規 | – | `propext` |
| 内部 | `Matrix.DirectFinite.split` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.DirectFinite.row_pivot` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.DirectFinite.reduce` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.DirectFinite.tail_lift` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.DirectFinite.reduce_lift` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.DirectFinite.recover` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.DirectFinite.lift_tail` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.DirectFinite.lift_recover` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.DirectFinite.step` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.DirectFinite.induction_bound` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.separates_of_mul_eq_scale_identity` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.mul_eq_identity_comm` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_invertible` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.injective_of_surjective` | 新規 | `CommSemiring` | `propext,Quot.sound` |

## [Tsumugi.Linear.Matrix.FreeRank](../Tsumugi/Linear/Matrix/FreeRank.lean)

次元の大小比較と、像の有限基底が与えられる場合の階数を分離する。転置の階数比較は転置側の基底も仮定する。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.linearCombination_columns` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.columns_independent_iff` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.cols_le_rows_of_injective` | `CommRing,NontrivialSemiring` | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.transpose_injective_of_surjective` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.rows_le_cols_of_surjective` | 新規 | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.factor` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.hasRank_rows_of_surjective` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_hasRank_cols` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.le_inner` | `CommRing,NontrivialSemiring` | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.le_rows` | 新規 | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.le_cols` | 新規 | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.transpose_le` | `CommRing,NontrivialSemiring` | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.transpose_eq` | `CommRing,NontrivialSemiring` | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.mul_le_left` | `CommRing,NontrivialSemiring` | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.mul_le_right` | `CommRing,NontrivialSemiring` | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |

## [Tsumugi.Linear.Matrix.Radical](../Tsumugi/Linear/Matrix/Radical.lean)

乗法で閉じた性質について、各項のある冪で成立するなら和のある冪でも成立する。加法閉性と零での成立も仮定する。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.Radical.pow_zero` | 新規 | `Semiring` | – |
| 公開 | `Matrix.Radical.pow_succ` | 新規 | `Semiring` | – |
| 公開 | `Matrix.Radical.pow_add` | 新規 | `Semiring` | – |
| 公開 | `Matrix.Radical.mul_pow` | 新規 | `CommSemiring` | – |
| 内部 | `Matrix.Radical.sum_pow` | 新規 | `CommSemiring` | – |
| 公開 | `Matrix.Radical.fsum_pow` | 新規 | `CommSemiring` | `propext` |
| 公開 | `Matrix.Radical.of_fsum` | 新規 | `CommSemiring` | `propext` |

## [Tsumugi.Linear.Operations](../Tsumugi/Linear/Operations.lean)

写像の加法と射影には半環、写像のスカラー倍には係数の可換性を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.map_fsum` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `propext` |
| 公開 | `LinearMap.add_apply` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `Quot.sound` |
| 公開 | `LinearMap.zero_apply` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `Quot.sound` |
| 公開 | `LinearMap.comp_add` | `Semiring,AddCommMonoid,AddCommMonoid,AddCommMonoid,Module,Module,Module` | 同左 | `Quot.sound` |
| 公開 | `LinearMap.add_comp` | `Semiring,AddCommMonoid,AddCommMonoid,AddCommMonoid,Module,Module,Module` | 同左 | `Quot.sound` |
| 公開 | `LinearMap.smul_apply` | `CommSemiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `Quot.sound` |
| 公開 | `LinearMap.neg_apply` | `Semiring,AddCommMonoid,AddCommGroup,Module,Module` | 同左 | `Quot.sound` |

## [Tsumugi.Linear.Orthogonal](../Tsumugi/Linear/Orthogonal.lean)

自己積による係数の区別で独立性が従う。自己積の逆元を受け取る射影は半環で成立する。残差の減算とグラム・シュミット法での零判定は別に扱う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `SymmetricForm.add_left` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `SymmetricForm.smul_left` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `SymmetricForm.pythagoras` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `SymmetricForm.mem_perp_span` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `SymmetricForm.le_perp_perp` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `SymmetricForm.inter_perp_eq_bot` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.perp_perp_of_sum_eq_top` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.pair_projectionWith` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `SymmetricForm.projectionWith_idempotent` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `SymmetricForm.projectionWith_ker` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectionWith_self` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.projectionWith_range` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectionWith_selfAdjoint` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.projectionSum_selfAdjoint` | 新規 | `Semiring,AddCommMonoid,Module` | `Quot.sound` |
| 公開 | `SymmetricForm.projectionSum_mem` | 新規 | `Semiring,AddCommMonoid,Module` | `Quot.sound` |
| 内部 | `SymmetricForm.projectionSum_eq_of_pair` | 新規 | `Semiring,AddCommMonoid,Module` | `Quot.sound` |
| 内部 | `SymmetricForm.projectionSum_generator` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectionSum_fixed` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectionSum_eq_iff` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectionSum_idempotent` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectionSum_range` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectionSum_ker` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectionSum_congr` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 内部 | `SymmetricForm.pair_combination_zero` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.independentMod_of_cancel` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.independent_of_cancel` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.independent_of_regular` | `CommRing,AddCommGroup,Module` | `CommRing,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.independent` | `CommRing,AddCommGroup,Module,IsField` | `CommRing,AddCommMonoid,Module,IsField` | – |
| 公開 | `SymmetricForm.projection_apply` | `Field,AddCommMonoid,Module` | 同左 | – |
| 公開 | `SymmetricForm.pair_projection` | `Field,AddCommMonoid,Module` | 同左 | – |
| 公開 | `SymmetricForm.projection_idempotent` | `Field,AddCommMonoid,Module` | 同左 | – |
| 内部 | `SymmetricForm.decompose_spanFrom` | `CommRing,AddCommGroup,Module` | 同左 | – |
| 公開 | `SymmetricForm.span_sum_perp_of_solvable` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.span_perp_complement_of_split` | `CommRing,AddCommGroup,Module,IsField,splitSelf` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.span_perp_complement` | `CommRing,AddCommGroup,Module,IsField,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.perp_perp_span` | `CommRing,AddCommGroup,Module,IsField,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.pair_residual` | `Field,AddCommGroup,Module` | 同左 | – |
| 内部 | `SymmetricForm.residual_mem` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext` |
| 内部 | `SymmetricForm.residual_perp` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 内部 | `SymmetricForm.step_orthogonal` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 内部 | `SymmetricForm.step_mem` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 内部 | `SymmetricForm.fold_mem` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.gramSchmidt_orthogonal` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.gramSchmidt_span` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.gramSchmidt_basis` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 内部 | `SymmetricForm.removed_mem` | `Field,AddCommGroup,Module,instance-function` | 同左 | – |
| 内部 | `SymmetricForm.projectSpan_apply` | `Field,AddCommGroup,Module,instance-function` | 同左 | `Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_mem` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_perp` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_eq_iff` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_idempotent` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_range` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_ker` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_selfAdjoint` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_eq_projectionSum` | 新規 | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_congr` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.gramSchmidt_length_of_independent` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.distance_decomposition` | `Field,AddCommGroup,Module,instance-function` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.dot_apply` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_dot_nonneg` | – | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_dot_anisotropic` | – | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_dot_pos` | – | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_cauchy_schwarz` | – | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_best_approximation` | – | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Basic](../Tsumugi/Linear/Quotient/Basic.lean)

左右それぞれに部分半加群の元を加える Bourne 合同を使う。商写像の核と元の部分半加群の一致は減法閉性と同値。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.inclusion_injective` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.inclusion_range` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.coset_eq_iff_add` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.projection_surjective` | `CommRing,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.le_projection_ker` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.projection_ker_iff_subtractive` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.descend_projection` | `CommRing,AddCommGroup,Module,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.descend_unique` | `CommRing,AddCommGroup,Module,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.factors_iff` | `CommRing,AddCommGroup,Module,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.coset_eq_iff_of_subtractive` | 新規 | `Semiring,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.projection_ker` | `CommRing,AddCommGroup,Module` | `CommRing,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.coset_eq_iff` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Dimension](../Tsumugi/Linear/Quotient/Dimension.lean)

加法消去があれば商の次元公式が成り立つ。合同の定義に使った元を用いるので部分半加群の減法閉性は不要。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.linearIndependent_map_iff_of_congruence` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.linearIndependent_map_iff_of_kNormal` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.linearIndependent_map_iff` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.span_map` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.basis_range_iff_of_injective` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.basis_range_of_injective` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.dimension_range_of_injective` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.dimension_of_bijective` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.hasDimension_self` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_space_iff` | `CommRing,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.independentMod_iff_projection` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.dimension_quotient_ker_of_kNormal` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.dimension_range_le` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_quotient_le` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_quotient_add_of_cancel` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.dimension_quotient_ker` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_quotient_add` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | `CommSemiring,NontrivialSemiring,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_quotient` | `CommRing,AddCommGroup,Module,IsField,EM` | `CommRing,AddCommMonoid,Module,IsField,EM` | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Grassmann](../Tsumugi/Linear/Quotient/Grassmann.lean)

直和は加法写像の単射性で扱う。加法消去でグラスマンの不等式が成立する。合同の制限が共通部分の合同と一致するときに等号が得られる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.range_addition` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.inter_eq_bot_of_addition_injective` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.addition_injective_iff_of_congruence` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.addition_bijective_iff_unique` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `Subspace.IsBasis.append_iff` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.basis_sum_iff` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_sum_of_addition_injective` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_sum_le` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 内部 | `Subspace.dimension_sum_inter_bounds` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_sum_inter_le` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_sum_inter_eq_of_congruence` | 新規 | `CommSemiring,NontrivialSemiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.antiDiagonalOfSubtractive_injective` | 新規 | `Semiring,AddCommGroup,Module` | – |
| 公開 | `Subspace.ker_addition_of_subtractive` | 新規 | `Semiring,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.antiDiagonal_injective` | `CommRing,AddCommGroup,Module` | 同左 | – |
| 公開 | `Subspace.ker_addition` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.coset_inter_of_coset` | 新規 | `CommRing,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.addition_injective_iff` | `CommRing,AddCommGroup,Module` | `CommRing,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.complementary_iff_unique` | `CommRing,AddCommGroup,Module` | `CommRing,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_sum_inter_eq` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | `CommRing,AddCommMonoid,Module,NontrivialSemiring` | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Isomorphism](../Tsumugi/Linear/Quotient/Isomorphism.lean)

核による商から像への写像は常に全射で、単射性は k-正規性と同値。逆写像の構成には一意の剰余類を選ぶ。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.toRange_surjective` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.unique_preimage_of_bijective` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.inverseOfBijective_apply` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module,UniqueChoice` | 同左 | – |
| 公開 | `LinearMap.apply_inverseOfBijective` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module,UniqueChoice` | 同左 | – |
| 公開 | `LinearMap.isKNormal_of_injective` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | – |
| 公開 | `LinearMap.injective_iff_ker_eq_bot_of_kNormal` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.firstIso_coset` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.firstIso_factor` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.firstIso_surjective` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.firstIso_injective_iff` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.first_isomorphism_of_kNormal` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.isKNormal` | 新規 | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | – |
| 公開 | `LinearMap.first_isomorphism` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.unique_coset` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.firstIsoInv_firstIso` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,UniqueChoice` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module,UniqueChoice` | `propext,Quot.sound` |
| 公開 | `LinearMap.firstIso_firstIsoInv` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,UniqueChoice` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module,UniqueChoice` | `propext,Quot.sound` |
| 公開 | `Subspace.projection_isKNormal` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Product](../Tsumugi/Linear/Quotient/Product.lean)

座標の二つのブロックを組み合わせ、加法逆元、消去則、階数・退化次数の公式を使わずに積の次元を得る。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.ker_snd` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_prod` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Sum](../Tsumugi/Linear/Quotient/Sum.lean)

和と共通部分の記述を、次元や基底の存在から独立させる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.inter_le_left` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.inter_le_right` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.le_inter_iff` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.le_sum_left` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.le_sum_right` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.sum_le_iff` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.sum_comm` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.span_append` | 新規 | `AddCommMonoid,Semiring,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.inter_adjoin_of_subtractive` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.independentOver_of_inter_of_subtractive` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.span_sum` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.inter_adjoin` | `CommRing,AddCommGroup,Module` | `CommRing,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.independentOver_of_inter` | `CommRing,AddCommGroup,Module` | `CommRing,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.basis_sum` | `CommRing,AddCommGroup,Module` | `CommRing,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_sum_inter` | `CommRing,AddCommGroup,Module,IsField,EM` | `CommRing,AddCommMonoid,Module,IsField,EM` | `propext,Quot.sound` |

## [Tsumugi.Linear.Rank](../Tsumugi/Linear/Rank.lean)

有限行列の階数の存在を体上で得るには零に関する命題の選言で足りる。逆向きは非自明な可換半環上で 1 次行列から従う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 内部 | `Subspace.span_cons_eq` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.span_cases` | `CommRing,IsField,casesZero` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.exists_basis_of_generators` | `CommRing,IsField,casesZero` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.range_eq_span_of_generators` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.exists_range_dimension` | `CommRing,IsField,casesZero` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.directions_range_of_cancel` | 新規 | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.directions_range` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.exists_rank_nullity` | `CommRing,IsField,casesZero` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.zero_cases_of_line_ranks` | 新規 | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.ranks_iff_zero_cases` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_spec` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.nullity_spec` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_nullity` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_le_rows` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_le_cols` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_rank_eq_cols` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Solve](../Tsumugi/Linear/Solve.lean)

消去法の解集合の不変性、解の表示の存在、具体的な解の抽出を分ける。零の場合分けは全解表示の存在と同値になる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Elimination.Family.eval_zero` | `Semiring` | 同左 | `Quot.sound` |
| 公開 | `Elimination.Family.cut_eval` | `CommRing` | 同左 | `Quot.sound` |
| 公開 | `Elimination.Family.cut_old` | `CommRing` | 同左 | `Quot.sound` |
| 公開 | `Elimination.Family.cut_new` | `CommRing` | 同左 | `Quot.sound` |
| 公開 | `Elimination.Family.cut_fixed` | `CommRing` | 同左 | `Quot.sound` |
| 内部 | `Elimination.Family.tabulate_get` | – | 同左 | `propext` |
| 公開 | `Elimination.Family.cache_eq` | `CommSemiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Elimination.vanishes` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Elimination.Result.sound` | `Semiring` | 同左 | `Quot.sound` |
| 公開 | `Elimination.Result.none_iff` | `Semiring` | 同左 | `Quot.sound` |
| 公開 | `Elimination.pivot_exists` | `Zero,casesZero` | 同左 | `propext` |
| 公開 | `Elimination.Result.exists_step` | `CommRing,IsField,casesZero` | 同左 | `propext,Quot.sound` |
| 公開 | `Elimination.exists_elimination` | `CommRing,IsField,casesZero` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.exists_description` | `CommRing,IsField,casesZero` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.zero_cases_of_descriptions` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.descriptions_iff_zero_cases` | `CommRing,IsField` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.solve?_sound` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.solve?_eq_none_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.StrongRankCondition](../Tsumugi/Linear/StrongRankCondition.lean)

二つの入力を対に持ち、対角成分を検出する。先頭列の候補を有限帰納法で処理する。横長の単射なら 1 = 0 という形では非自明性も仮定しない。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 内部 | `BalancedElimination.cover` | 新規 | – | – |
| 公開 | `BalancedElimination.scale` | 新規 | `CommSemiring` | – |
| 内部 | `BalancedElimination.sweep` | 新規 | `CommSemiring` | – |
| 内部 | `BalancedElimination.pad_linear` | 新規 | `CommSemiring` | – |
| 内部 | `BalancedElimination.lift_linear` | 新規 | `CommSemiring` | – |
| 内部 | `BalancedElimination.lift_row` | 新規 | `CommSemiring` | – |
| 公開 | `BalancedElimination.collapse` | 新規 | `CommSemiring` | – |
| 内部 | `BalancedElimination.Pair.eq` | 新規 | – | – |
| 内部 | `BalancedElimination.Pair.regroup` | 新規 | `CommSemiring` | – |
| 内部 | `BalancedElimination.Pair.distrib` | 新規 | `CommSemiring` | – |
| 内部 | `BalancedElimination.Pair.distrib'` | 新規 | `CommSemiring` | – |
| 公開 | `BalancedElimination.Pair.mul_balanced` | 新規 | `CommSemiring` | – |
| 内部 | `BalancedElimination.Pair.four` | 新規 | `CommSemiring` | – |
| 公開 | `BalancedElimination.Pair.both_linear` | 新規 | `CommSemiring` | – |
| 公開 | `BalancedElimination.IsLinear.extendColumn` | 新規 | `CommSemiring` | – |
| 公開 | `BalancedElimination.one_eq_zero_of_wide` | 新規 | `CommSemiring` | – |
| 公開 | `BalancedElimination.strongRankCondition` | 新規 | `CommSemiring,NontrivialSemiring` | – |
| 内部 | `BalancedElimination.finite_nn` | 新規 | – | – |
| 内部 | `BalancedElimination.scalar_balanced` | 新規 | `CommSemiring` | – |
| 公開 | `BalancedElimination.le_of_separates_multiples` | 新規 | `CommSemiring` | – |
| 公開 | `LinearMap.isLinear_pointwise` | 新規 | `CommSemiring` | `Quot.sound` |
| 公開 | `LinearMap.one_eq_zero_of_injective_of_wide` | 新規 | `CommSemiring` | `Quot.sound` |
| 公開 | `LinearMap.le_of_fin_injective` | 新規 | `CommSemiring,NontrivialSemiring` | `Quot.sound` |

## [Tsumugi.Linear.Subspace](../Tsumugi/Linear/Subspace.lean)

核と像、減法閉性の条件は半環で定義できる。単射性を零核から得るには定義域での差、または別途 k-正規性を使う。固有空間の閉性にはスカラーの可換性を用いる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.ext` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.map_le_iff_le_comap` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `Subspace.subtractive_iff_neg_mem` | 新規 | `Semiring,AddCommGroup,Module` | – |
| 公開 | `Subspace.neg_mem` | `CommRing,AddCommGroup,Module` | 同左 | – |
| 公開 | `Subspace.subtractive` | 新規 | `CommRing,AddCommMonoid,Module` | – |
| 公開 | `LinearMap.mem_ker` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.mem_range` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.surjective_iff_range_eq_top` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.ker_subtractive` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | – |
| 公開 | `LinearMap.ker_eq_bot_of_injective` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.injective_iff_ker_eq_bot` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.mem_eigenspace` | `CommRing,AddCommGroup,Module` | `CommSemiring,AddCommMonoid,Module` | – |
