import ProximityPrize.SubmissionLower.Meter88
import ProximityPrize.SubmissionLower.Height2415
import ProximityPrize.SubmissionLower.Merge03Price
import ProximityPrize.SubmissionLower.Port79_01

/-!
Five contact estimates cover the geometric window through 2392.
The four-jet message bound is made explicit at the extended endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Finish14
noncomputable section
open P1 (Words I K)
open Polynomial Finset
open Proof04 (idx)
open scoped Classical Polynomial

variable {u : Words} {D : Finset I} {Γ : Finset K}

theorem pricedWithMessages (M : P1.ModelAt 34163 u D) (F : P1.FamilyAt 179526 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2392)
    (hm : Part19.Messages6979 M.word Γ F.scalar) :
    Γ.card ≤ 274750733437250543 := by
  obtain ⟨E,size,A⟩ := supply87 (Koala6980.Height2415.family_contact2415 M F lo hi)
    (Koala6980.Height2415.family_contact88_1 M F lo hi)
    (Koala6980.Height2415.family_contact88_2 M F lo hi)
    (Koala6980.Height2415.family_contact88_3 M F lo hi)
    (Koala6980.Height2415.family_contact88_4 M F lo hi)
  obtain ⟨H,full⟩ := Join03.full_head M.word
  have price := Merge03.price_pair Proof07.Retained.all_orders88 hm A H full
  have used : (Γ ∩ E).card ≤ 298000 := (Finset.card_le_card Finset.inter_subset_right).trans size
  omega

theorem priced (M : P1.ModelAt 34163 u D) (F : P1.FamilyAt 179526 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2389) :
    Γ.card ≤ 274750733437250543 :=
  pricedWithMessages M F lo (hi.trans (by decide)) (Part19.messages_of_family2389 M F hi)

theorem through2415 : Part01.WindowBound 1 2389 274750733437250543 :=
  fun _ _ M _ F lo hi => priced M F lo hi

end
end Koala6979.Finish14

#print axioms Koala6979.Finish14.through2415
