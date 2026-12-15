import ProximityPrize.SubmissionLower.Height2415
import ProximityPrize.SubmissionLower.Merge03Price
import ProximityPrize.SubmissionLower.Port79_01

/-!
One contact estimate covers all positive overheads through 2399.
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

theorem to_pair {s : K → K[X]} {r : ℕ} (high : 15146 ≤ r)
    (data : Contact Γ s r) :
    ∃ E ⊆ Γ, E.card ≤ 59600 ∧ Nonempty (Solve14.Pair Γ E s) := by
  obtain ⟨E,H,F,G,J,sub,hc,hn,ht,hi,_,orders⟩ := data
  let R := Low6969Fat.seedResultant27 (K1_13_4.pad F J.a) (K1_13_4.pad G J.b)
  have hj : idx R ≤ 107295000 := (K1_13_4_5.lowerIndex_eq_weighted R).symm.le.trans J.index
  refine ⟨E,sub,hc,⟨⟨R,H,J.nonzero,hn,J.total,hj,ht,hi,?_⟩⟩⟩
  intro a ha hH
  generalize (15146 : ℕ) = n at high ⊢
  rw [Solve14.mark3_eq] at hH ⊢
  obtain ⟨hg,hne⟩ := mem_sdiff.mp ha
  refine Ideal.pow_le_pow_right high ?_
  exact lower_order_mem ((orders a hg hne).resolve_left (fun hz => hH (RingHom.mem_ker.mpr hz)))

/-- The pair needs no extra early charge. Only the labels in the
intersection with the seed book remain to be paid. -/
theorem price_contact (packed:Solve12.PackedBounds) {s : K → K[X]} {w : I → K} {r : ℕ} (high : 15146 ≤ r)
    (hm : Part19.Messages6979 w Γ s) (data : Contact Γ s r) :
    Γ.card ≤ 274782774821945686 := by
  obtain ⟨E,_,size,⟨A⟩⟩ := to_pair high data
  obtain ⟨H,full⟩ := Join03.full_head w
  have price := Merge03.price_pair packed hm A size H full
  have used : (Γ ∩ E).card ≤ 59600 := (Finset.card_le_card Finset.inter_subset_right).trans size
  omega

theorem family_contact (M : P1.ModelAt 34027 u D) (F : P1.FamilyAt 179594 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2399) : Contact Γ F.scalar 15146 :=
  Koala6980.Height2415.family_contact_strong M F lo (by omega)

theorem priced (packed:Solve12.PackedBounds) (M : P1.ModelAt 34027 u D) (F : P1.FamilyAt 179594 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2399) :
    Γ.card ≤ 274782774821945686 :=
  price_contact packed (le_refl 15146) (Part19.messages_of_family M F hi) (family_contact M F lo hi)

theorem through2399_of_packed (packed:Solve12.PackedBounds) : Part01.WindowBound 1 2399 274782774821945686 :=
  fun _ _ M _ F lo hi => priced packed M F lo hi

end
end Koala6979.Finish14

#print axioms Koala6979.Finish14.through2399_of_packed
