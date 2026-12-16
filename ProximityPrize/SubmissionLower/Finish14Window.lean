import ProximityPrize.SubmissionLower.Meter88
import ProximityPrize.SubmissionLower.Height2415
import ProximityPrize.SubmissionLower.Merge03Price
import ProximityPrize.SubmissionLower.Port79_01

/-!
Five contact estimates cover all positive overheads through 2403.
The pair and the message bound use the same family of scalar polynomials.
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

theorem priced (M : P1.ModelAt 34125 u D) (F : P1.FamilyAt 179545 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2403) :
    Γ.card ≤ 274734299959335529 := by
  obtain ⟨E,size,A⟩ := supply87 (Koala6980.Height2415.family_contact2415 M F lo hi)
    (Koala6980.Height2415.family_contact88_1 M F lo hi)
    (Koala6980.Height2415.family_contact88_2 M F lo hi)
    (Koala6980.Height2415.family_contact88_3 M F lo hi)
    (Koala6980.Height2415.family_contact88_4 M F lo hi)
  have hm := Part19.messages_of_family M F hi
  obtain ⟨H,full⟩ := Join03.full_head M.word
  have price := Merge03.price_pair Proof07.Retained.all_orders88 hm A H full
  have used : (Γ ∩ E).card ≤ 298000 := (Finset.card_le_card Finset.inter_subset_right).trans size
  omega

theorem through2415 : Part01.WindowBound 1 2403 274734299959335529 :=
  fun _ _ M _ F lo hi => priced M F lo hi

end
end Koala6979.Finish14

#print axioms Koala6979.Finish14.through2415
