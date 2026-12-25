import ProximityPrize.SubmissionBinaryLower.NativeEven53
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R
def Strong53 (x:ℕ→ℚ) (z db dt back δ:ℚ):Prop:=
 ((wall1RowI x∧lossE x∧Point39.Extra53 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) ∨
 (wall1RowIII x∧lossEven72 x∧EvenProof53 x z db dt back δ)) ∨
 (wall1RowI x∧lossE x∧(Point39.Witness53 .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) ∨
  Point39.Witness53 .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)))
