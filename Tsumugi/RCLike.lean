import Tsumugi.RCLike.ChineseRemainder
import Tsumugi.RCLike.LocalCRT
import Tsumugi.RCLike.InfiniteRigid
import Tsumugi.RCLike.Rebase
import Tsumugi.RCLike.Applications
import Tsumugi.RCLike.Dimension
import Tsumugi.RCLike.Dual
import Tsumugi.RCLike.Field
import Tsumugi.RCLike.Gaussian
import Tsumugi.RCLike.Generators
import Tsumugi.RCLike.Order
import Tsumugi.RCLike.Reciprocal

/-!
# Relative real and complex scalars

* Conjugation, sesquilinear and Hermitian pairings, additive cones.
* A scalar map, its action, trace and norm graphs, and partial lengths.
* `Tsumugi.RCLike.IsRCLike s` specifies a basis and scalar products of imaginary directions.
  `IsRCLike.classification` derives the real or complex alternative in Prop.
* `Tsumugi.RCLike.Frame s` supplies coordinates for computation.

The base is explicit. Neither an ordered field nor a complete real number
system is postulated. See docs/RCLike.ja.md for the boundaries and examples.
-/
