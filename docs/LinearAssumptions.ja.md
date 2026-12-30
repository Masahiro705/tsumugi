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
| 非自明な可換環 | 固定した加群の全体空間で、基底の長さは存在すれば一意 | `Subspace.dimension_unique_iff_nontrivial` |
| 可換環が体であること | すべての 1 行 1 列の行列について、行列式の非零性と可逆性が同値 | `Matrix.det_criterion_one_iff_isField` |
| 体上の零等式の二重否定除去 | 同じ宇宙の任意の空間・自己準同型で、同じ非零ベクトルに対する固有値の一意性 | `LinearMap.eigenvalue_unique_iff_stableZero` |
| 体上の零・非零の選言 | すべての有限行列の像に有限基底が存在する | `Matrix.ranks_iff_zero_cases` |
| 同じ選言 | 任意の有限連立一次方程式に、矛盾の証明または全解の表示が存在する | `Matrix.descriptions_iff_zero_cases` |
| 排中律 | 固定した体上の 1 次元空間のすべての部分空間が有限基底をもつ | `Subspace.line_dimensions_iff_em` |
| 排中律 | 同じ直線から任意の終域への全線形写像について、核と像に有限基底があり、次元の和が 1 になる | `Subspace.rank_nullity_line_iff_em` |

この表の同値性は、各行で指定した量化範囲に関するもの。例として、第 4 行は個別の行列の階数を示すたびに零の場合分けが必要だという主張を含まない。以下の対照表は実際に証明した十分条件を示す。一般の全定理について論理的な最小性を保証するものではない。

## 更新前との比較

[比較元のコード](https://github.com/Masahiro705/tsumugi/tree/9c3eca5664566eb45c9c57320b73618c8459abe0/Tsumugi/Linear) にあった公開定理 348 件の名前をすべて維持し、134 件で下記の入力欄が変わった。すべての既存公開定理でカーネル公理の集合は以前と一致した。

| 既存の公開定理について集計 | 更新前 | 更新後 |
| --- | ---: | ---: |
| 逆元を返す `Field` | 149 | 56 |
| スカラーの `DecidableEq` | 60 | 30 |
| `EM` | 6 | 5 |
| `UniqueChoice` | 11 | 11 |

従来の `Field` が外れた 93 件のうち 24 件は命題の `IsField` を使い、残る 69 件は体であることを仮定しない。可換環 44 件、可換半環 7 件、半環 18 件で、非自明性などを別途要求するものを含む。計算結果を定理文に含む場合は、その演算を定義するための入力も残る。例として `A.rank` を使う定理と、像の基底の長さを仮定する `A.HasRank r` の定理を併記した。

呼び出し側では `f.injective_iff_surjective_of_dimension_eq hv hw` の旧引数 `em` を取り除く。型クラスの引数を `@` で直接渡していた箇所も新しい型に合わせる必要がある。内部補題の `Matrix.missing_column` と `Matrix.rank_transpose_le` は、いずれも旧版では `Field,DecidableEq` と公理 `propext,Quot.sound` に依存した。前者の役割は `Matrix.surjective_iff_transpose_injective`、後者の役割は `Matrix.HasRank.transpose_le` が担う。

## 表の読み方と再検査

各節の見出しから定理文と証明を開ける。名前の先頭の `Tsumugi.` を省き、ファイル内の宣言順に並べた。更新時点の集計は公開 408 件、内部 29 件。対象は `Tsumugi.Linear` 以下で明示的に宣言した定理であり、定義、構造体の射影、自動生成の等式補題、テスト例は含めていない。

- 入力欄は Lean が補った型クラス引数の型名と、論理原理および特定の明示的な場合分けの要約。複数の空間に同じ構造を要求すると同じ名前が繰り返される。一般の仮説、基底・可逆性・非零性等の証拠や具体型に固定された構造は定理文で確認する。
- `casesZero` と `stable` はそれぞれ `ZeroCases` と `StableZero` の内容を直接渡す形。`spanTest` は生成空間が対象を含むか、そこからはみ出す元があるかの選言。
- `splitSelf` は各自己積が零か非零かの選言。`instance-function` は現在の直交化の節では各自己積の零判定を返す関数。`Decidable` は指定した命題一つの判定。
- 「–」は該当欄に記載する入力または公理がないことを表す。`EM` や `UniqueChoice` を仮定として渡すことと、カーネル公理への依存は別々に調べる。
- `sh scripts/check.sh` が [Lean での抽出](../scripts/LinearReport.lean) と [対照表との照合](../scripts/check_linear.py) を行う。現行の定理名、公開区分、モジュール、入力欄、公理欄が検査対象。旧版の欄と解説は比較時点の記録である。抽出結果は `.lake/linear-inputs.txt` に残る。

## [Tsumugi.Linear.Basic](../Tsumugi/Linear/Basic.lean)

線形写像の零保存には零スカラーを使う。負号を移す箇所だけ、ベクトルの加法逆元を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.ext` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `Quot.sound` |
| 公開 | `LinearMap.map_zero` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.comp_apply` | `Semiring,AddCommMonoid,AddCommMonoid,AddCommMonoid,Module,Module,Module` | 同左 | – |
| 公開 | `LinearMap.comp_id` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.id_comp` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.comp_assoc` | `Semiring,AddCommMonoid,AddCommMonoid,AddCommMonoid,AddCommMonoid,Module,Module,Module,Module` | 同左 | – |
| 公開 | `LinearMap.map_neg` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | 同左 | – |
| 公開 | `LinearMap.map_eq_iff` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | 同左 | `propext` |

## [Tsumugi.Linear.Basis](../Tsumugi/Linear/Basis.lean)

数列空間から有限個の座標を取る写像は半環上ですでに全射になる。長さの一意性の逆向きには零環で長さの異なる二つの基底を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.dimension_le_of_surjective` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `CommRing,NontrivialSemiring,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.takeCoordinates_surjective` | `Field` | `Semiring` | `Quot.sound` |
| 公開 | `Subspace.not_hasDimension_sequences` | `Field` | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_unique_iff_nontrivial` | 新規 | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_undefined_sequences` | `Field,UniqueChoice` | `CommRing,UniqueChoice` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Comparison](../Tsumugi/Linear/Basis/Comparison.lean)

有限基底を取り、各基底ベクトルの像の座標を存在命題の中だけでそろえる。両方向に使える座標演算や排中律は不要。全射から単射への向きは可換環で成立する。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.HasDimension.exists_parametrization` | 新規 | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.exists_matrix_lift` | 新規 | `CommSemiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 内部 | `LinearMap.compare_matrix` | 新規 | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.injective_of_surjective_of_dimension_eq` | 新規 | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.injective_iff_surjective_of_dimension_eq` | `Field,AddCommGroup,AddCommGroup,Module,Module,EM` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,IsField` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Coordinates](../Tsumugi/Linear/Basis/Coordinates.lean)

座標を一意に表せることは可換環上の基底の性質。座標の値を返す部分写像だけが選択を受け取る。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Coordinates.ofFn_cons` | – | 同左 | `propext` |
| 公開 | `Coordinates.ofFn_get` | – | 同左 | `propext` |
| 公開 | `Subspace.mem_spanFrom_ofFn` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.span_eq_range` | `AddCommMonoid,Semiring,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.independentOver_ofFn` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `linearIndependent_ofFn_iff` | `AddCommGroup,CommRing,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.isBasis_ofFn_iff` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.uniqueCoordinates` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.IsBasis.coordinates_graph` | `Field,AddCommGroup,Module,UniqueChoice` | `CommRing,AddCommGroup,Module,UniqueChoice` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Dimension](../Tsumugi/Linear/Basis/Dimension.lean)

長さの比較は零因子を許す。実際の生成元の交換には非零係数での除算の存在が必要になる。基底の延長では零に関する安定性と生成空間に関する場合分けを分離した。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 内部 | `Subspace.adjoin_swap` | `Field,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | – |
| 内部 | `Subspace.exchange_cases` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module,IsField` | – |
| 公開 | `Subspace.exchange_of_zero_cases` | 新規 | `CommRing,AddCommGroup,Module,IsField,casesZero` | `propext,Quot.sound` |
| 公開 | `Subspace.exchange` | `Field,AddCommGroup,Module,DecidableEq` | `CommRing,AddCommGroup,Module,IsField,ZeroCases` | `propext,Quot.sound` |
| 内部 | `Subspace.split_generator` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 内部 | `Subspace.scaled_exchange` | 新規 | `CommRing,AddCommGroup,Module` | – |
| 内部 | `Subspace.length_le_scaled` | 新規 | `CommRing,AddCommGroup,Module` | – |
| 公開 | `Subspace.IndependentOver.length_le` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | – |
| 公開 | `Subspace.IsBasis.mem` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module` | – |
| 公開 | `Subspace.IsBasis.length_le` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | – |
| 公開 | `Subspace.IsBasis.length_eq` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | – |
| 公開 | `Subspace.HasDimension.unique` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | – |
| 公開 | `Subspace.HasDimension.mono` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | – |
| 公開 | `Subspace.hasDimension_zero_iff` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module` | `propext` |
| 公開 | `Subspace.dimension_graph` | `Field,AddCommGroup,Module,UniqueChoice` | `CommRing,AddCommGroup,Module,NontrivialSemiring,UniqueChoice` | – |
| 公開 | `Subspace.dimension_defined` | `Field,AddCommGroup,Module,UniqueChoice` | `CommRing,AddCommGroup,Module,NontrivialSemiring,UniqueChoice` | – |
| 公開 | `Subspace.independent_append_of_not_mem` | `Field,AddCommGroup,Module,stable` | `CommRing,AddCommGroup,Module,IsField,stable` | `propext` |
| 公開 | `Subspace.extend_basis_of_cases` | 新規 | `CommRing,AddCommGroup,Module,IsField,stable,spanTest` | `propext,Quot.sound` |
| 公開 | `Subspace.extend_basis` | `Field,AddCommGroup,Module,EM` | `CommRing,AddCommGroup,Module,IsField,EM` | `propext,Quot.sound` |
| 公開 | `Subspace.exists_dimension_of_le_span` | `Field,AddCommGroup,Module,EM` | `CommRing,AddCommGroup,Module,IsField,EM` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.RankNullity](../Tsumugi/Linear/Basis/RankNullity.lean)

核の基底と像の基底の持ち上げを連結する。長さを比較する段階で初めて非自明性を使う。核・像の有限基底の存在を導く版では体の性質と排中律を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.lift_list` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | – |
| 公開 | `LinearMap.range_le_span_map` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.comap_adjoin` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.comap_spanFrom` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.independentOver_comap` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.basis_of_ker_range` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.hasDimension_of_ker_range` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.rank_nullity` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `LinearMap.rank_nullity_of_finite` | `Field,AddCommGroup,AddCommGroup,Module,Module,EM` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,IsField,EM` | `propext,Quot.sound` |

## [Tsumugi.Linear.Basis.Span](../Tsumugi/Linear/Basis/Span.lean)

部分加群に一元を加えて生成する操作と線形結合。加法とスカラー作用で閉じる段階を分けた。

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

## [Tsumugi.Linear.Basis.Standard](../Tsumugi/Linear/Basis/Standard.lean)

標準基底の展開には除法も零判定も不要。零環では基底があっても長さが一意とは限らない。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.standard_basis` | `Field` | `CommRing` | `propext,Quot.sound` |
| 公開 | `Subspace.hasDimension_fin` | `Field` | `CommRing` | `propext,Quot.sound` |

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
| 公開 | `Matrix.act_scale` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.cramer_identity` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_invertible` | 新規 | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.det_mul_of_null_vector` | 新規 | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_det_regular` | 新規 | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_of_right_inverse` | `Field` | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_iff` | `Field` | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Matrix.det_criterion_one_iff_isField` | 新規 | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_invertible` | `Field,DecidableEq` | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_surjective` | `Field,DecidableEq` | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_iff_unique_solution` | `Field,DecidableEq` | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Matrix.det_zero_of_null_coordinate` | `Field` | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Matrix.det_zero_of_null_vector` | `Field,DecidableEq` | `CommRing,IsField,StableZero` | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_left_inverse` | `Field,DecidableEq` | `CommRing,IsField,ZeroCases` | `propext,Quot.sound` |

## [Tsumugi.Linear.Determinant.Alternating](../Tsumugi/Linear/Determinant/Alternating.lean)

交代性からの展開は半環上で可能。係数を別の係数の前に出す操作には可換性を使い、符号には加法逆元を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Tuple.cons_zero` | – | 同左 | `propext` |
| 公開 | `Tuple.cons_succ` | – | 同左 | `propext` |
| 公開 | `Tuple.eta` | – | 同左 | `propext,Quot.sound` |
| 公開 | `Tuple.map_cons` | – | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.add` | `CommRing,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Alternating.smul` | `CommRing,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Alternating.rest` | `CommRing,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Alternating.zero` | `CommRing,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Alternating.map_sum` | `CommRing,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Alternating.repeated` | `CommRing,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Alternating.sum` | `CommRing,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Alternating.precomp` | `CommRing,AddCommMonoid,Module,AddCommMonoid,Module` | `Semiring,AddCommMonoid,Module,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Alternating.scale` | `CommRing,AddCommMonoid,Module` | `CommSemiring,AddCommMonoid,Module` | `propext` |
| 公開 | `Alternating.swap` | `CommRing,AddCommMonoid,Module` | 同左 | `propext` |
| 公開 | `Alternating.rotate` | `CommRing,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.shear` | `CommRing,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.vanishes_of_zero` | `CommRing,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Determinant.Expansion](../Tsumugi/Linear/Determinant/Expansion.lean)

行や添字の操作と符号を含む余因子展開の仮定を分離した。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.Expansion.project_apply` | `CommRing` | `Semiring` | `Quot.sound` |
| 公開 | `Matrix.Expansion.insert_unit` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.Expansion.insert_at` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.Expansion.insert_skip` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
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
| 公開 | `Matrix.Expansion.sign_succ` | `CommRing` | `One,AddCommGroup` | `propext` |
| 公開 | `Matrix.Expansion.sign_mul` | `CommRing` | 同左 | – |

## [Tsumugi.Linear.Determinant.Multiplicative](../Tsumugi/Linear/Determinant/Multiplicative.lean)

積公式は可換環上で成立する。行列式の正則性には交代形式を使い、実際の非零な小行列式を探す箇所に零の場合分けを限定した。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Alternating.volume_formula` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.normalized_eq_det` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Alternating.head_formula` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Alternating.zero_of_rows` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Alternating.null_or_rows` | 新規 | `Semiring,ZeroCases` | `propext,Quot.sound` |
| 公開 | `Matrix.mul_rows` | `CommRing` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.det_mul` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.selectRows_eq_mul` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.det_regular_of_injective` | 新規 | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_of_injective` | 新規 | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.null_or_nonzero_minor` | 新規 | `CommRing,NontrivialSemiring,ZeroCases` | `propext,Quot.sound` |
| 公開 | `Matrix.null_vector_of_det_zero` | 新規 | `CommRing,NontrivialSemiring,ZeroCases` | `propext,Quot.sound` |

## [Tsumugi.Linear.Determinant.Transpose](../Tsumugi/Linear/Determinant/Transpose.lean)

添字交換と交代性を使う。対角積そのものを転置で保つことには符号も分配法則も要らない。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.det_sign_expansion` | `CommRing` | 同左 | `propext,Quot.sound` |
| 内部 | `Matrix.doubleExpansion` | `CommRing` | 同左 | `propext,Quot.sound` |
| 内部 | `Matrix.crossMinor` | – | 同左 | `Quot.sound` |
| 内部 | `Matrix.crossTerm_swap` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_transpose` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.diagProduct_transpose` | `CommRing` | `One,Mul` | `propext,Quot.sound` |
| 公開 | `Matrix.det_upperTriangular` | `CommRing` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Eigen](../Tsumugi/Linear/Eigen.lean)

指定したベクトルでのスカラー作用の単射性、任意の空間での安定性、有限個の列の対角化を区別する。最後の証明は左逆を二重否定の中で組み立てる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.eigenvalue_unique_of_injective` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `LinearMap.shift_apply` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module` | `Quot.sound` |
| 公開 | `LinearMap.mem_eigenspace` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 内部 | `LinearMap.coefficient_eq_zero` | 新規 | `CommRing,AddCommGroup,Module,IsField,StableZero` | – |
| 公開 | `LinearMap.eigenvalue_unique` | `Field,AddCommGroup,Module,DecidableEq` | `CommRing,AddCommGroup,Module,IsField,StableZero` | – |
| 内部 | `LinearMap.separate` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.independent_eigenvectors_of_cancel` | 新規 | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.independent_eigenvectors` | `Field,AddCommGroup,Module,DecidableEq` | `CommRing,AddCommGroup,Module,IsField,StableZero` | `propext,Quot.sound` |
| 公開 | `LinearMap.eigenvalue_unique_iff_stableZero` | 新規 | `CommRing,IsField` | `Quot.sound` |
| 公開 | `Matrix.toLinearMap_shift` | `Field` | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.eigenspace_eq` | `Field` | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.isEigenvalue_iff` | `Field` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.mul_diagonal_right` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.mul_diagonal` | `Field` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.eigen_columns_iff` | `Field` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.diagonalization_iff` | `Field` | `CommSemiring,NontrivialSemiring` | `propext,Quot.sound` |
| 内部 | `Matrix.nn_assemble` | 新規 | – | `propext` |
| 内部 | `Matrix.nn_nonzero_coordinate` | 新規 | `Zero` | `propext,Quot.sound` |
| 公開 | `Matrix.diagonalize_distinct` | `Field,DecidableEq` | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvector?_sound` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvector?_eq_none_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Inverse](../Tsumugi/Linear/Inverse.lean)

階数の関係を扱う HasRank と計算結果 rank を分ける。固有値判定では核に非零ベクトルを作る向きと、行列式を零と示す向きで異なる仮定を使う。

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
| 公開 | `Matrix.linearCombination_columns` | `Field` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.columns_independent_iff` | `Field` | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.cols_le_rows_of_injective` | `Field` | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_transpose_injective` | 新規 | `CommRing,IsField,ZeroCases` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.factor` | 新規 | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_hasRank_rows` | 新規 | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Matrix.injective_iff_hasRank_cols` | 新規 | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.le_inner` | 新規 | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.transpose_le` | 新規 | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.transpose_eq` | 新規 | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.mul_le_left` | 新規 | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.HasRank.mul_le_right` | 新規 | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.rank_factorization` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_mul_le_left` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_transpose` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.rank_mul_le_right` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_rank_eq_rows` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse?_none_iff_null_vector` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.act_shift` | `Field` | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.mem_eigenspace` | `Field` | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_iff_null_vector` | 新規 | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.det_zero_of_eigenvalue` | 新規 | `CommRing,IsField,StableZero` | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_of_det_zero` | 新規 | `CommRing,NontrivialSemiring,ZeroCases` | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_iff_det` | `Field,DecidableEq` | `CommRing,IsField,ZeroCases` | `propext,Quot.sound` |
| 公開 | `Matrix.eigenvalue_iff_det_two` | `Field,DecidableEq` | `CommRing,IsField,ZeroCases` | `propext,Quot.sound` |

## [Tsumugi.Linear.Logic](../Tsumugi/Linear/Logic.lean)

部分空間の所属条件に任意の命題を埋め込む。任意の終域について主張する版には商空間への射影を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.cases_of_conditional_dimension` | 新規 | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Subspace.line_dimensions_iff_em` | 新規 | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Subspace.rank_nullity_line_iff_em` | 新規 | `CommRing,IsField` | `propext,Quot.sound` |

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
| 公開 | `Matrix.mul_apply` | `Semiring` | `AddCommMonoid,Mul` | `propext` |
| 公開 | `Matrix.mul_empty` | `Semiring` | `AddCommMonoid,Mul` | `propext,Quot.sound` |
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
| 公開 | `Matrix.act_zero` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.act_add` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.left_eq_right_inverse` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.solve_of_right_inverse` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.symm` | `Semiring` | 同左 | `propext` |
| 公開 | `Matrix.IsInverse.unique` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.solve` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.solve_iff` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.hasUnique_solution` | `Semiring` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse_graph` | `Semiring,UniqueChoice` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.assemble` | 新規 | – | `propext` |
| 公開 | `Matrix.mul_eq_of_columns` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.surjective_iff_right_inverse` | `Field,DecidableEq` | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.injective_of_left_inverse` | `Field` | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.left_of_injective_right` | `Field` | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.unique_solution_iff_invertible` | `Field,DecidableEq` | `Semiring` | `propext,Quot.sound` |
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

逆行列の候補を作るには非零な行列式の逆元を使う。2 次の逆行列を Option で返すときは個々の行列式の零判定で足りる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Matrix.skip_zero` | – | 同左 | `propext` |
| 公開 | `Matrix.skip_ne` | – | 同左 | `propext` |
| 公開 | `Matrix.minor_zero` | – | 同左 | `propext` |
| 公開 | `Matrix.minor_identity` | `CommRing` | `Zero,One` | `propext,Quot.sound` |
| 公開 | `Matrix.det_empty` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.det_expand` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.det_one` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.det_two` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.det_first` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_lowerTriangular` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_identity` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_zero` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.ext_two` | – | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.mul_two` | `Semiring` | `AddCommMonoid,Mul` | `propext` |
| 公開 | `Matrix.adjugate2_adjugate2` | `CommRing` | `AddCommGroup` | `propext,Quot.sound` |
| 公開 | `Matrix.trace_two` | `CommRing` | `AddCommMonoid` | `propext` |
| 公開 | `Matrix.det_adjugate2` | `CommRing` | 同左 | `propext` |
| 公開 | `Matrix.mul_adjugate2` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.adjugate2_mul` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.adjugate2_product` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.det_mul_two` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.adjugate2_add` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.cayleyHamilton_two` | `CommRing` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.IsInverse.det_ne_zero_two` | `Field` | `CommRing,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Matrix.det_ne_zero_iff_two` | `Field` | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2_spec` | `Field` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2_graph` | `Field` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2_agrees` | `Field,UniqueChoice` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2?_eq_some_iff` | `Field,DecidableEq` | `Field,Decidable` | `propext,Quot.sound` |
| 公開 | `Matrix.inverse2?_eq_none_iff` | `Field,DecidableEq` | `Field,Decidable` | `propext` |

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
| 公開 | `LinearMap.neg_apply` | `CommRing,AddCommMonoid,AddCommGroup,Module,Module` | `Semiring,AddCommMonoid,AddCommGroup,Module,Module` | `Quot.sound` |

## [Tsumugi.Linear.Orthogonal](../Tsumugi/Linear/Orthogonal.lean)

自己積の正則性、一次方程式の可解性、自己積の零判定を切り分けた。Gram–Schmidt の実行は自己積の判定だけを使う。有理数に特化した末尾の定理では体の実装を具体化済み。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `SymmetricForm.add_left` | `Field,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.smul_left` | `Field,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.pythagoras` | `Field,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.mem_perp_span` | `Field,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.le_perp_perp` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.inter_perp_eq_bot` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.perp_perp_of_sum_eq_top` | 新規 | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.pair_projectionWith` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.projectionWith_idempotent` | 新規 | `Semiring,AddCommMonoid,Module` | – |
| 内部 | `SymmetricForm.independent_over` | `Field,AddCommGroup,Module` | `Semiring,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.independent_of_regular` | 新規 | `CommRing,AddCommGroup,Module` | – |
| 公開 | `SymmetricForm.independent` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module,IsField` | – |
| 公開 | `SymmetricForm.projection_apply` | `Field,AddCommGroup,Module` | `Field,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.pair_projection` | `Field,AddCommGroup,Module` | `Field,AddCommMonoid,Module` | – |
| 公開 | `SymmetricForm.projection_idempotent` | `Field,AddCommGroup,Module` | `Field,AddCommMonoid,Module` | – |
| 内部 | `SymmetricForm.decompose_spanFrom` | 新規 | `CommRing,AddCommGroup,Module` | – |
| 公開 | `SymmetricForm.span_sum_perp_of_solvable` | 新規 | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.span_perp_complement_of_split` | 新規 | `CommRing,AddCommGroup,Module,IsField,splitSelf` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.span_perp_complement` | `Field,AddCommGroup,Module,DecidableEq` | `CommRing,AddCommGroup,Module,IsField,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.perp_perp_span` | `Field,AddCommGroup,Module,DecidableEq` | `CommRing,AddCommGroup,Module,IsField,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.pair_residual` | `Field,AddCommGroup,Module` | 同左 | – |
| 内部 | `SymmetricForm.residual_mem` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext` |
| 内部 | `SymmetricForm.residual_perp` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 内部 | `SymmetricForm.step_orthogonal` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 内部 | `SymmetricForm.step_mem` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 内部 | `SymmetricForm.fold_mem` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.gramSchmidt_orthogonal` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.gramSchmidt_span` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.gramSchmidt_basis` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 内部 | `SymmetricForm.removed_mem` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | – |
| 内部 | `SymmetricForm.projectSpan_apply` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_mem` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_perp` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_eq_iff` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_idempotent` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_range` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_ker` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_selfAdjoint` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.projectSpan_congr` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.gramSchmidt_length_of_independent` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.distance_decomposition` | `Field,AddCommGroup,Module,DecidableEq` | `Field,AddCommGroup,Module,instance-function` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.dot_apply` | `Field` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_dot_nonneg` | – | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_dot_anisotropic` | – | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_dot_pos` | – | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_cauchy_schwarz` | – | 同左 | `propext,Quot.sound` |
| 公開 | `SymmetricForm.rational_best_approximation` | – | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Basic](../Tsumugi/Linear/Quotient/Basic.lean)

剰余類の同値関係には差を使う。商への射影には代表元を選ぶ操作が不要。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.inclusion_injective` | `Semiring,AddCommMonoid,Module` | 同左 | – |
| 公開 | `Subspace.inclusion_range` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.coset_eq_iff` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.projection_surjective` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.projection_ker` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.descend_projection` | `CommRing,AddCommGroup,Module,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.descend_unique` | `CommRing,AddCommGroup,Module,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.factors_iff` | `CommRing,AddCommGroup,Module,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Dimension](../Tsumugi/Linear/Quotient/Dimension.lean)

次元の関係式を証明する版と、部分加群・商の有限基底も得る版を分ける。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.basis_range_of_injective` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.dimension_range_of_injective` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.dimension_of_bijective` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_space_iff` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_quotient_add` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_quotient` | `Field,AddCommGroup,Module,EM` | `CommRing,AddCommGroup,Module,IsField,EM` | `propext,Quot.sound` |
| 公開 | `LinearMap.dimension_quotient_ker` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Grassmann](../Tsumugi/Linear/Quotient/Grassmann.lean)

和への写像と核の同型を使う。必要な全次元が既知なら、体の性質と排中律を外せる。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.range_addition` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.antiDiagonal_injective` | `CommRing,AddCommGroup,Module` | 同左 | – |
| 公開 | `Subspace.ker_addition` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.addition_injective_iff` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.complementary_iff_unique` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_sum_inter_eq` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module,NontrivialSemiring` | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Isomorphism](../Tsumugi/Linear/Quotient/Isomorphism.lean)

商から像への全単射までは一意選択が不要。逆写像をデータとして返す際は一意の剰余類を選ぶ。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.toRange_surjective` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.unique_preimage_of_bijective` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.inverseOfBijective_apply` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module,UniqueChoice` | 同左 | – |
| 公開 | `LinearMap.apply_inverseOfBijective` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module,UniqueChoice` | 同左 | – |
| 公開 | `LinearMap.firstIso_coset` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.firstIso_factor` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.first_isomorphism` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.unique_coset` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.firstIsoInv_firstIso` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,UniqueChoice` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.firstIso_firstIsoInv` | `CommRing,AddCommGroup,AddCommGroup,Module,Module,UniqueChoice` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Quotient.Product](../Tsumugi/Linear/Quotient/Product.lean)

基底を二つの成分に入れて連結する。各射影と核・像を用いて次元の和を得る。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `LinearMap.ker_snd` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_prod` | `Field,AddCommGroup,AddCommGroup,Module,Module` | `CommRing,AddCommGroup,AddCommGroup,Module,Module` | `propext,Quot.sound` |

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
| 公開 | `Subspace.inter_adjoin` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.independentOver_of_inter` | `CommRing,AddCommGroup,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.basis_sum` | `Field,AddCommGroup,Module` | `CommRing,AddCommGroup,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.dimension_sum_inter` | `Field,AddCommGroup,Module,EM` | `CommRing,AddCommGroup,Module,IsField,EM` | `propext,Quot.sound` |

## [Tsumugi.Linear.Rank](../Tsumugi/Linear/Rank.lean)

有限行列の階数の存在には零に関する命題の選言で足りる。階数を自然数として計算するには消去法の実装を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 内部 | `Subspace.span_cons_eq` | `Field` | `Semiring,AddCommMonoid,Module` | `propext,Quot.sound` |
| 公開 | `Subspace.span_cases` | 新規 | `CommRing,IsField,casesZero` | `propext,Quot.sound` |
| 公開 | `Subspace.exists_basis_of_generators` | 新規 | `CommRing,IsField,casesZero` | `propext,Quot.sound` |
| 公開 | `LinearMap.range_eq_span_of_generators` | 新規 | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | `propext,Quot.sound` |
| 公開 | `LinearMap.exists_range_dimension` | 新規 | `CommRing,IsField,casesZero` | `propext,Quot.sound` |
| 公開 | `Matrix.directions_range` | `Field` | `CommRing` | `propext,Quot.sound` |
| 公開 | `Matrix.exists_rank_nullity` | 新規 | `CommRing,IsField,casesZero` | `propext,Quot.sound` |
| 公開 | `Matrix.ranks_iff_zero_cases` | 新規 | `CommRing,IsField` | `propext,Quot.sound` |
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
| 公開 | `Elimination.Family.eval_zero` | `Field` | `Semiring` | `Quot.sound` |
| 公開 | `Elimination.Family.cut_eval` | `Field` | `CommRing` | `Quot.sound` |
| 公開 | `Elimination.Family.cut_old` | `Field` | `CommRing` | `Quot.sound` |
| 公開 | `Elimination.Family.cut_new` | `Field` | `CommRing` | `Quot.sound` |
| 公開 | `Elimination.Family.cut_fixed` | `Field` | `CommRing` | `Quot.sound` |
| 内部 | `Elimination.Family.tabulate_get` | – | 同左 | `propext` |
| 公開 | `Elimination.Family.cache_eq` | `Field` | `CommSemiring` | `propext,Quot.sound` |
| 公開 | `Elimination.vanishes` | `Field` | `Semiring` | `propext,Quot.sound` |
| 公開 | `Elimination.Result.sound` | `Field` | `Semiring` | `Quot.sound` |
| 公開 | `Elimination.Result.none_iff` | `Field` | `Semiring` | `Quot.sound` |
| 公開 | `Elimination.pivot_exists` | 新規 | `Zero,casesZero` | `propext` |
| 公開 | `Elimination.Result.exists_step` | 新規 | `CommRing,IsField,casesZero` | `propext,Quot.sound` |
| 公開 | `Elimination.exists_elimination` | 新規 | `CommRing,IsField,casesZero` | `propext,Quot.sound` |
| 公開 | `Matrix.exists_description` | 新規 | `CommRing,IsField,casesZero` | `propext,Quot.sound` |
| 公開 | `Matrix.zero_cases_of_descriptions` | 新規 | `Semiring` | `propext,Quot.sound` |
| 公開 | `Matrix.descriptions_iff_zero_cases` | 新規 | `CommRing,IsField` | `propext,Quot.sound` |
| 公開 | `Matrix.solve?_sound` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |
| 公開 | `Matrix.solve?_eq_none_iff` | `Field,DecidableEq` | 同左 | `propext,Quot.sound` |

## [Tsumugi.Linear.Subspace](../Tsumugi/Linear/Subspace.lean)

核・像の所属と全射性の議論は半環でも通る。単射性を差の消滅から導く際は加法逆元を使う。

| 区分 | 定理 | 旧入力 | 現入力 | 公理 |
| --- | --- | --- | --- | --- |
| 公開 | `Subspace.ext` | `Semiring,AddCommMonoid,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `Subspace.map_le_iff_le_comap` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `Subspace.neg_mem` | `CommRing,AddCommGroup,Module` | 同左 | – |
| 公開 | `LinearMap.mem_ker` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.mem_range` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | – |
| 公開 | `LinearMap.surjective_iff_range_eq_top` | `Semiring,AddCommMonoid,AddCommMonoid,Module,Module` | 同左 | `propext,Quot.sound` |
| 公開 | `LinearMap.injective_iff_ker_eq_bot` | `Semiring,AddCommGroup,AddCommGroup,Module,Module` | 同左 | `propext,Quot.sound` |
