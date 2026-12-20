import ProximityPrize.SubmissionLower.Prices7034R1
import ProximityPrize.SubmissionLower.Prices7034R2
import ProximityPrize.SubmissionLower.Prices7034R3
import ProximityPrize.SubmissionLower.Prices7034R4
import ProximityPrize.SubmissionLower.Prices7034R5
import ProximityPrize.SubmissionLower.Prices7034R6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7034
noncomputable section

theorem complete_table : Table :=
  full_rows band_1 band_2 band_3 band_4 band_5 band_6

theorem last_bound {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K1.K}
    (F : P1.FamilyAt 179050 M Γ) (hlo : 3323 ≤ M.overhead) (hhi : M.overhead ≤ 3951) :
    Γ.card ≤ 273000000000000000 :=
  close_table M F hlo hhi complete_table

end
end Koala7034
