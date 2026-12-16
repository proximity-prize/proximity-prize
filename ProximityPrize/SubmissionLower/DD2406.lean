import ProximityPrize.SubmissionLower.DDLow
import ProximityPrize.SubmissionLower.DDHigh

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

namespace Koala6978.Band78A1.PairBanks
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open Research6969 Research6966
open PhysicalWindow PhysicalWindow.Compact
open Koala6978.Band78A1.Banks
open scoped Classical

theorem certDD (t : Fin 9) (i : Fin 6) : DDCert (reqDD t i) := by
  fin_cases t
  · exact certifyDD_0 i
  · exact certifyDD_1 i
  · exact certifyDD_2 i
  · exact certifyDD_3 i
  · exact certifyDD_4 i
  · exact certifyDD_5 i
  · exact certifyDD_6 i
  · exact certifyDD_7 i
  · exact certifyDD_8 i

theorem avoiding_DD (t : Fin 9) {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 2 ≤ jetDegree G₁) (ha₂ : 2 ≤ jetDegree G₂)
    (hedge : PairEdgeDD t (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word (bankDD t (jetDegree G₁)).shape (Lower6960.HelperSource.cutoffCount (bankDD t (jetDegree G₁)).shape 179516 h (resDD t) - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word (bankDD t (jetDegree G₂)).shape (Lower6960.HelperSource.cutoffCount (bankDD t (jetDegree G₂)).shape 179516 h (resDD t) - 1), ¬ G₂ ∣ Q) := by
  exact avoiding_DD_from t (certDD t) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hw₁ hw₂ ha₁ ha₂ hedge

#print axioms avoiding_DD

end
end Koala6978.Band78A1.PairBanks
