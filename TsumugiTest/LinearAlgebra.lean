import Tsumugi.Algebra
import Tsumugi.Linear
import TsumugiTactic.Audit
import TsumugiTest.Numbers
import TsumugiTest.Basis
import TsumugiTest.BasisCompute
import TsumugiTest.SemiringSRC
import TsumugiTest.SemiringMaps
import TsumugiTest.SemiringMatrix
import TsumugiTest.SemiringOrtho
import TsumugiTest.FieldLayers
import TsumugiTest.Matrix
import TsumugiTest.Solve
import TsumugiTest.RealCuts
import TsumugiTest.Quotient
import TsumugiTest.Inverse
import TsumugiTest.Determinant
import TsumugiTest.Eigen
import TsumugiTest.Orthogonal

/-!
# Algebra regression contracts

Check kernel dependencies separately from mathematical hypotheses.
In particular, the matrix algorithms are computed with scalar equality,
whereas abstract basis extension takes an explicit logical principle.
-/
open Tsumugi

#tsumugi_check fieldDiv_graph []
#tsumugi_check fieldDiv?_eq_none_iff []
#tsumugi_check natDifference?_eq_none_iff []
#tsumugi_check Division.natDivMod_graph [propext]
#tsumugi_check Division.intDivMod_graph [propext]
#tsumugi_check rationalField [propext, Quot.sound]
#tsumugi_check Rational.frac_eq_iff [propext, Quot.sound]
#tsumugi_check Rational.intExactDiv?_iff [propext, Quot.sound]
#tsumugi_check Rational.natExactDiv?_iff [propext, Quot.sound]
#tsumugi_check Rational.floor_spec [propext, Quot.sound]
#tsumugi_check AdjoinI.i_mul_i []
#tsumugi_check RealCut.isLUB_sup [propext, Quot.sound]
#tsumugi_check RealCut.locatedSup_iff_em [propext, Quot.sound]
#tsumugi_check RealCut.all_invertible_iff_em [propext, Quot.sound]

#tsumugi_check LinearMap.map_zero []
#tsumugi_check LinearMap.map_neg []
#tsumugi_check Subspace.IndependentOver.length_le []
#tsumugi_check Subspace.IsBasis.length_eq []
#tsumugi_check Subspace.dimension_graph []
#tsumugi_check Subspace.dimension_sum_inter_eq [propext, Quot.sound]
#tsumugi_check Subspace.hasDimension_fin [propext, Quot.sound]
#tsumugi_check Subspace.not_hasDimension_sequences [propext, Quot.sound]
#tsumugi_inputs Subspace.not_hasDimension_sequences []
#tsumugi_inputs Subspace.dimension_undefined_sequences [UniqueChoice]
#tsumugi_check LinearMap.rank_nullity [propext, Quot.sound]
#tsumugi_check LinearMap.rank_nullity_of_finite [propext, Quot.sound]
#tsumugi_check LinearMap.first_isomorphism [propext, Quot.sound]
#tsumugi_check LinearMap.independent_eigenvectors [propext, Quot.sound]

#tsumugi_check Matrix.map_comp []
#tsumugi_check Matrix.mul_assoc [propext, Quot.sound]
#tsumugi_check Matrix.toLinearMap_ofLinearMap [propext, Quot.sound]
#tsumugi_check Matrix.det_two [propext]
#tsumugi_check Matrix.rank_nullity [propext, Quot.sound]
#tsumugi_check Matrix.rank_transpose [propext, Quot.sound]
#tsumugi_check Matrix.solve?_eq_none_iff [propext, Quot.sound]
#tsumugi_check Matrix.solve?_sound [propext, Quot.sound]
#tsumugi_check Matrix.inverse?_eq_some_iff [propext, Quot.sound]
#tsumugi_check Matrix.inverse?_eq_none_iff [propext, Quot.sound]
#tsumugi_check Matrix.eigenvector?_sound [propext, Quot.sound]
#tsumugi_check Matrix.diagonalize_distinct [propext, Quot.sound]

#tsumugi_inputs LinearMap.rank_nullity []
#tsumugi_inputs LinearMap.rank_nullity_of_finite [EM]
#tsumugi_inputs Subspace.dimension_graph [UniqueChoice]
#tsumugi_inputs Subspace.extend_basis [EM]
#tsumugi_inputs LinearMap.first_isomorphism []
#tsumugi_inputs LinearMap.firstIsoInv [UniqueChoice]
#tsumugi_inputs Matrix.inverse_graph [UniqueChoice]
#tsumugi_inputs Matrix.inverse?_eq_some_iff [DecidableEq]
#tsumugi_inputs Matrix.rank_nullity [DecidableEq]
#tsumugi_inputs Matrix.solve?_eq_none_iff [DecidableEq]
#tsumugi_inputs Matrix.diagonalize_distinct []
#tsumugi_inputs RealCut.isLUB_sup []
#tsumugi_inputs RealCut.le_total [EM]

#tsumugi_check SymmetricForm.gramSchmidt_basis [propext, Quot.sound]
#tsumugi_check SymmetricForm.rational_best_approximation [propext, Quot.sound]
#tsumugi_check SymmetricForm.rational_cauchy_schwarz [propext, Quot.sound]
#tsumugi_check SymmetricForm.gramSchmidt []
#tsumugi_check Matrix.det_mul [propext, Quot.sound]
#tsumugi_check Matrix.det_transpose [propext, Quot.sound]
#tsumugi_check Matrix.invertible_iff_det_unit [propext, Quot.sound]
#tsumugi_check Matrix.inverseByDet_graph [propext, Quot.sound]
#tsumugi_check Matrix.eigenvalue_iff_det [propext, Quot.sound]
#tsumugi_inputs Matrix.det_mul []
#tsumugi_inputs Matrix.inverseByDet_graph []
#tsumugi_inputs Matrix.det_ne_zero_iff []
#tsumugi_inputs Matrix.det_ne_zero_iff_full_rank [DecidableEq]

#tsumugi_check Subspace.IsBasis.coordinates? [propext, Quot.sound]
#tsumugi_check Subspace.IsBasis.coordinates?_eq_some_iff [propext, Quot.sound]
#tsumugi_check Subspace.IsBasis.coordinates?_eq_none_iff [propext, Quot.sound]
#tsumugi_check Subspace.IsBasis.coordinates?_isSome_iff [propext, Quot.sound]
#tsumugi_check Subspace.IsBasis.computedCoordinates [propext, Quot.sound]
#tsumugi_check Subspace.IsBasis.computedCoordinates_graph [propext, Quot.sound]
#tsumugi_check Subspace.IsBasis.computedCoordinates_agrees [propext, Quot.sound]

#tsumugi_inputs Subspace.IsBasis.coordinates? [DecidableEq]
#tsumugi_inputs Subspace.IsBasis.coordinates?_eq_some_iff [DecidableEq]
#tsumugi_inputs Subspace.IsBasis.coordinates?_eq_none_iff [DecidableEq]
#tsumugi_inputs Subspace.IsBasis.coordinates?_isSome_iff [DecidableEq]
#tsumugi_inputs Subspace.IsBasis.computedCoordinates [DecidableEq]
#tsumugi_inputs Subspace.IsBasis.computedCoordinates_graph [DecidableEq]
#tsumugi_inputs Subspace.IsBasis.computedCoordinates_agrees [DecidableEq, UniqueChoice]
