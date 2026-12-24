import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Height1640
import ProximityPrize.SubmissionLower.Merge03Price
import ProximityPrize.SubmissionLower.Port79_01

/-!
One contact estimate covers all positive overheads through 260.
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
open Koala6979.Finish14 (lower_order_mem)
open Koala7000.Height1640 (SquareContact squareResultant)
open scoped Classical Polynomial

variable {u : Words} {D : Finset I} {Γ : Finset K}

theorem to_pair {s : K → K[X]} {r : ℕ} (high : 9004 ≤ r)
    (data : SquareContact Γ s r) :
    ∃ E ⊆ Γ, E.card ≤ 59600 ∧ Nonempty (Solve14.Pair Γ E s) := by
  obtain ⟨E,P,H,F,G,J,sub,hc,hpn,hn,hr,hj,ht,hi,_,orders⟩ := data
  let R := squareResultant (K1_13_4.pad F J.a) (K1_13_4.pad G J.b)
  have tb : (R * P ^ 9004).totalDegree ≤ 210145900 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add_left (MvPolynomial.totalDegree_pow _ _) _).trans hr)
  simp only [K1_13_4_5.lowerIndex_eq_weighted] at hj
  have ib : idx (R * P ^ 9004) ≤ 71070000 :=
    (MvPolynomial.weightedTotalDegree_mul_le Fin.val _ _).trans
      ((Nat.add_le_add_left (MvPolynomial.weightedTotalDegree_pow_le Fin.val P 9004) _).trans hj)
  refine ⟨E,sub,hc,⟨⟨R * P ^ 9004,H,mul_ne_zero J.nonzero (pow_ne_zero _ hpn),hn,
    tb,ib,ht.trans (by decide),hi,?_⟩⟩⟩
  intro a ha hH
  generalize (9004 : ℕ) = n at high ⊢
  rw [Solve14.mark3_eq] at hH ⊢
  obtain ⟨hg,hne⟩ := mem_sdiff.mp ha
  rcases orders a hg hne with h | h
  · rw [map_mul] at h
    have hp := (mul_eq_zero.mp h).resolve_right (fun hz => hH (RingHom.mem_ker.mpr hz))
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (RingHom.mem_ker.mpr hp) n)
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right high (lower_order_mem h))

/-- The pair price includes the extra early cost. Only the labels in the
intersection with the seed book remain to be paid. -/
theorem price_contact {s : K → K[X]} {w : I → K} {r : ℕ} (high : 9004 ≤ r)
    (hm : Part19.Messages6979 w Γ s) (data : SquareContact Γ s r) :
    Γ.card ≤ 269269686787903766 := by
  obtain ⟨E,_,size,⟨A⟩⟩ := to_pair high data
  obtain ⟨H,full⟩ := Join03.full_head w
  have price := Merge03.price_pair hm A size H full
  have used : (Γ ∩ E).card ≤ 59600 := (Finset.card_le_card Finset.inter_subset_right).trans size
  omega

theorem family_contact {C₀ N : ℕ} (M : P1.ModelAt C₀ u D) (F : P1.FamilyAt N M Γ) (ha : 178798 ≤ N)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 260) : SquareContact Γ F.scalar 9004 :=
  Koala7000.Height1640.family_contact1640 M F ha lo (by omega)

theorem priced {C₀ N : ℕ} (M : P1.ModelAt C₀ u D) (F : P1.FamilyAt N M Γ) (ha : 178798 ≤ N)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 260) :
    Γ.card ≤ 269269686787903766 :=
  by
    have hm : Part19.Messages6979 M.word Γ F.scalar := by
      refine ⟨F.distinct, ?_, ?_⟩
      · intro γ hγ
        have := Koala7000.Height1640.scalar_degree M F γ hγ
        omega
      · intro γ hγ
        exact ⟨(F.mark γ hγ).bad.support, ha.trans (F.mark γ hγ).bad.agreement,
          (F.mark γ hγ).scalar_hits⟩
    exact price_contact (le_refl 9004) hm (family_contact M F ha lo hi)

theorem through1640 : Part01.WindowBound 1 260 269269686787903766 :=
  fun _ _ M _ F lo hi => priced M F (by decide) lo hi

end
end Koala7000.Finish14



namespace Koala7000.Closing

theorem low_window_260 : WindowBound 1 260 lowBudget7000 := by
  intro u D M Γ F hlo hhi
  exact (Koala7000.Finish14.priced M F (by decide) hlo hhi).trans (by decide)

theorem low_window_7000 : LowWindow1640 := by
  intro u D M Γ F hlo hhi
  exact low_window_260 u D M Γ F hlo (hhi.trans (by decide))

end Koala7000.Closing
