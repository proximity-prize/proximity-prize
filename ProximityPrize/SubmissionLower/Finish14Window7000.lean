import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Height1640
import ProximityPrize.SubmissionLower.Merge03Price
import ProximityPrize.SubmissionLower.Port79_01

/-!
One contact estimate covers all positive overheads through 1400.
The pair and the message bound use the same family of scalar polynomials.
-/
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Finish14
noncomputable section
open P1 (Words I K)
open Polynomial Finset
open Koala6979
open Proof04 (idx)
open Koala6979.Finish14 (Contact lower_order_mem)
open scoped Classical Polynomial

variable {u : Words} {D : Finset I} {Γ : Finset K}

theorem to_pair {s : K → K[X]} {r : ℕ} (high : 10076 ≤ r)
    (data : Contact Γ s r) :
    ∃ E ⊆ Γ, E.card ≤ 59600 ∧ Nonempty (Solve14.Pair Γ E s) := by
  obtain ⟨E,H,F,G,J,sub,hc,hn,ht,hi,_,orders⟩ := data
  let R := Low6969Fat.seedResultant27 (K1_13_4.pad F J.a) (K1_13_4.pad G J.b)
  have hj : idx R ≤ 71070000 := (K1_13_4_5.lowerIndex_eq_weighted R).symm.le.trans J.index
  refine ⟨E,sub,hc,⟨⟨R,H,J.nonzero,hn,J.total,hj,ht.trans (by decide),hi,?_⟩⟩⟩
  intro a ha hH
  generalize (10076 : ℕ) = n at high ⊢
  rw [Solve14.mark3_eq] at hH ⊢
  obtain ⟨hg,hne⟩ := mem_sdiff.mp ha
  refine Ideal.pow_le_pow_right high ?_
  exact lower_order_mem ((orders a hg hne).resolve_left (fun hz => hH (RingHom.mem_ker.mpr hz)))

/-- The pair price includes the extra early cost. Only the labels in the
intersection with the seed book remain to be paid. -/
theorem price_contact {s : K → K[X]} {w : I → K} {r : ℕ} (high : 10076 ≤ r)
    (hm : Part19.Messages6979 w Γ s) (data : Contact Γ s r) :
    Γ.card ≤ 274145586787903766 := by
  obtain ⟨E,_,size,⟨A⟩⟩ := to_pair high data
  obtain ⟨H,full⟩ := Join03.full_head w
  have price := Merge03.price_pair hm A size H full
  have used : (Γ ∩ E).card ≤ 59600 := (Finset.card_le_card Finset.inter_subset_right).trans size
  omega

theorem family_contact {C₀ N : ℕ} (M : P1.ModelAt C₀ u D) (F : P1.FamilyAt N M Γ) (ha : 179244 ≤ N)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 1400) : Contact Γ F.scalar 10076 :=
  Koala7000.Height1640.family_contact1640 M F ha lo (by omega)

theorem priced {C₀ N : ℕ} (M : P1.ModelAt C₀ u D) (F : P1.FamilyAt N M Γ) (ha : 179244 ≤ N)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 1400) :
    Γ.card ≤ 274145586787903766 :=
  by
    have hm : Part19.Messages6979 M.word Γ F.scalar := by
      refine ⟨F.distinct, ?_, ?_⟩
      · intro γ hγ
        have := Koala7000.Height1640.scalar_degree M F γ hγ
        omega
      · intro γ hγ
        exact ⟨(F.mark γ hγ).bad.support, ha.trans (F.mark γ hγ).bad.agreement,
          (F.mark γ hγ).scalar_hits⟩
    exact price_contact (le_refl 10076) hm (family_contact M F ha lo hi)

theorem through1640 : Part01.WindowBound 1 1400 274145586787903766 :=
  fun _ _ M _ F lo hi => priced M F (by decide) lo hi

end
end Koala7000.Finish14



namespace Koala7000.Closing

theorem low_window_975 : WindowBound 1 1400 lowBudget7000 := by
  intro u D M Γ F hlo hhi
  exact (Koala7000.Finish14.priced M F (by decide) hlo hhi).trans (by decide)

theorem low_window_7000 : LowWindow1640 := by
  intro u D M Γ F hlo hhi
  exact low_window_975 u D M Γ F hlo (hhi.trans (by decide))

end Koala7000.Closing
