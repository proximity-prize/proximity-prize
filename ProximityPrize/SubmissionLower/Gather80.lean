import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Tight80
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tight80
noncomputable section
open Polynomial Finset
open K1_14 (Jet Shape seedHasse)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active dual orderOn RowCaps sectionDegree FixedPart fixedOn)
open K1_14_2_2_3 (shiftedWord)
open K1_14_2_6_2 (seedIndex seed_iter coordDeriv)
open K1_14_2_4_2 (factorial_ne_zero)
open K1_14_2_2_4 (pairCap)
open Lower6960 DifferentialContact
open P1_7_4_1
open K1_14 (FX L)
open UniqueFactorizationMonoid
open scoped Classical
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open IsLocalRing K1_14_2_2_4_4
open K1_14_2_2 (mass)
open scoped ENat

/-- A single high-order row can be paired with any linear system without
a common component. Only the second row needs order one. -/
theorem gather {s t : Shape} {P : Jet} {n : ℕ} (pos : 0 < n)
    (pn : P ≠ 0) (pc : RowCaps P s) (js : s.J ≤ s.B) (jt : t.J ≤ t.B)
    {S : Finset (Ideal Ambient)}
    (live : ∀ I ∈ S, Active I ∧ dual I ∧ orderOn I P n)
    (proper : ∀ G : Jet, Irreducible G → G ∣ P →
      ∃ Q : Jet, RowCaps Q t ∧ (∀ I ∈ S, toJet Q ∈ I) ∧ ¬ G ∣ Q)
    (one : ∃ Q : Jet, RowCaps Q t ∧ (∀ I ∈ S, toJet Q ∈ I) ∧ Q ≠ 0) :
    ∀ k, n * mass S k ≤ pairCap s t k := by
  let V : Submodule FX Jet := {
    carrier := {Q | RowCaps Q t ∧ ∀ I ∈ S, toJet Q ∈ I}
    zero_mem' := ⟨by intro i j; simp, by intro I _;simp⟩
    add_mem' := by
      intro P Q hp hq
      refine ⟨?_,fun I hi => by rw [map_add]; exact I.add_mem (hp.2 I hi) (hq.2 I hi)⟩
      intro j k h
      rw [coeff_add, coeff_add] at h ⊢
      by_cases p : (P.coeff j).coeff k = 0
      · rw [p,zero_add] at h ⊢; exact hq.1 j k h
      by_cases q : (Q.coeff j).coeff k = 0
      · rw [q,add_zero] at h ⊢; exact hp.1 j k h
      obtain ⟨a,b,c⟩ := hp.1 j k p
      exact ⟨a,b,(MvPolynomial.totalDegree_add ..).trans (max_le c (hq.1 j k q).2.2)⟩
    smul_mem' := by
      intro a P hp
      constructor
      · intro j k h
        rw [Polynomial.coeff_smul,Polynomial.coeff_smul] at h ⊢
        have nz : (P.coeff j).coeff k ≠ 0 := fun e => h (by rw [e,smul_zero])
        obtain ⟨b,c,d⟩ := hp.1 j k nz
        exact ⟨b,c,(MvPolynomial.totalDegree_smul_le a _).trans d⟩
      · intro I hi
        rw [Algebra.smul_def, map_mul]
        exact I.mul_mem_left _ (hp.2 I hi)
  }
  obtain ⟨Q, ⟨qc, onQ⟩, qn, avoid⟩ := choose_proper P pn V
    (by obtain ⟨Q,h,u,v⟩ := one;exact ⟨Q,⟨h,u⟩,v⟩)
    (by intro G h d;obtain ⟨Q,a,b,c⟩ := proper G h d; exact ⟨Q,⟨a,b⟩,c⟩)
  have pr : K1_14_3_2.ProperPair P Q := ⟨pn,qn,avoid⟩
  intro k
  refine P1_7_4_2.sections P Q s t S k n pn qn
    (K1_14_2_2R.toJet_relPrime_of_properPair pr) js jt pc qc pos ?_
  intro I hi
  obtain ⟨act,du,ord⟩ := live I hi
  refine ⟨act,fun _ => ?_⟩
  let : I.IsPrime := act.prime
  let R := Localization.AtPrime I
  let φ := algebraMap Ambient R
  have hdim : ringKrullDim R = 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height I R, active_height act]
    rfl
  change (↑n : ℕ∞) ≤
    Module.length R (R ⧸ ((Ideal.span {toJet P, toJet Q}).map φ : Submodule R R))
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  have hX : φ (toJet Q) ∈ maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R I _).mpr (onQ I hi)
  have hM : 1 < (maximalIdeal R).height := by
    have h := maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hdim] at h
    have he : (maximalIdeal R).height = 2 := WithBot.coe_injective h
    rw [he]
    decide
  rw [orderOn,ite_eq_left du] at ord
  have hp := local_mem_of_order ord
  simp only [Ideal.map_bot, sup_bot_eq] at hp
  exact linear_length hX hM (Submodule.mem_sup_left hp)
    (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))

end
end Tight80
#print axioms Tight80.gather
