import ProximityPrize.SubmissionLower.Prices7034R1
import ProximityPrize.SubmissionLower.Prices7034R2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7034
noncomputable section

theorem complete_table : Table :=
  full_rows band_1 band_2 band_3 band_4 band_5 band_6 band_7

theorem last_bound {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K1.K}
    (F : P1.FamilyAt 179002 M Γ) (hlo : 3440 ≤ M.overhead) (hhi : M.overhead ≤ 4059) :
    Γ.card ≤ 269000000000000000 :=
  close_table M F hlo hhi complete_table

end
end Koala7034

#print axioms Koala7034.last_bound
