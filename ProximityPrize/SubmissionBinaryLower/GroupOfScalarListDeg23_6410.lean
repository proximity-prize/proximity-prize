import ProximityPrize.SubmissionBinaryLower.GroupOfUltra0X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.ScalarLift
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedTailInterpolation6407
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedQuadratic6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicMiss45
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicCaseS36410
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6410
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2

-- Source unit Ultra0X42Scalar6430.lean
section UnitOfUltra0X42Scalar6430
/-! The scalar specialization of the Large interpolation. The height bound
and forced-fit proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HybridP64 (A eval_linePow)
open B6407HardScalarResidual (fits)
open B6407LabelFibre (exceptional order_three_exceptional leading leading_ne leading_seed_cap order_three_fits)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem scalar_mixed_le_five {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) :
    mixed 1 f.F ≤ 5 := by
  have zero : wYZ 0 f.F = 0 := by rw [lift]; exact B6402ScalarLift.constant_height F₀
  have coeff : ∀ k j i, (((f.F.coeff k).coeff j).coeff i).natDegree ≤ 0 :=
    natDegree_Z_le_of_wYZ zero.le
  rw [mixed_le_iff]
  intro k j i hne
  have hkj : f.F.coeff k ≠ 0 := fun h0 => hne (by simp [h0])
  have hk : k ≤ 1 := (Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
  have hja : (f.F.coeff k).coeff j ≠ 0 := fun h0 => hne (by simp [h0])
  have hj : j ≤ 5 := (Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
  have hdeg0 := coeff k j i
  have h4 : k = 1 → j ≤ 4 := by
    intro hk1; subst hk1
    exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · omega
  · have := h4 rfl; omega

private theorem scalar_order_three_fits {u : I → K} {F₀ : ContactPoly K} (f : Model u (fun _ => 0) 1)
    (lift : f.F = cLiftZ F₀) (i : I) (h3 : f.k i = 3)
    (P : K[X]) (root : evalContact F₀ P = 0) : P.eval (BinaryIRSProfile.domain i) = u i := by
  have hex : exceptional f i := order_three_exceptional f i h3
  have hne : leading f i ≠ 0 := leading_ne f i hex
  have hdeg : (leading f i).natDegree ≤ 106 * 1 :=
    leading_seed_cap f ((scalar_mixed_le_five f lift).trans (by decide)) i
  have hlt : (leading f i).roots.toFinset.card < Fintype.card K := by
    rw [BF64.card_ext3]
    exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
  obtain ⟨z, hz⟩ : ∃ z : K, z ∉ (leading f i).roots.toFinset := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show (Finset.univ : Finset K) ⊆ (leading f i).roots.toFinset from fun x _ => hall x)
    rw [Finset.card_univ] at this; omega
  have hsafe : (leading f i).eval z ≠ 0 := fun h0 =>
    hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
  have hvan : evalContact (evalZContact f.F z) P = 0 := by rw [lift, evalZContact_cLiftZ]; exact root
  simpa using order_three_fits f i h3 z hsafe P hvan

/-- Every scalar root with large gap lies on the same nonzero auxiliary
equation. A good specialization bounds the number of roots by its ordinate
degree, uniformly over the entire weight window. -/
theorem scalar_card_le_ordinate {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀)
    (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (many : ∀ P ∈ S, A ≤ (fits u P).card)
    (roots : ∀ P ∈ S, evalContact F₀ P = 0)
    (hl : 5242874 ≤ f.WF) (hu : f.WF < 5872020)
    (profile : 440000 + 0 * orderCount f.k 3 ≤
      f.WF - 5242874 + 4 * orderCount f.k 0 + 2 * orderCount f.k 1)
    (gap : ∀ P ∈ S, (39000 - (orderCount f.k 3 : ℤ)/3) ≤ G_val f.WF f.k (fits u P)) :
    S.card ≤ 5296 := by
  by_cases nonempty : S.Nonempty
  · obtain ⟨P₀, hP₀⟩ := nonempty
    have forced (P : K[X]) (hP : P ∈ S) (i : I) (h : f.k i = 3) : i ∈ fits u P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, scalar_order_three_fits f lift i h P (roots P hP)⟩
    obtain ⟨Q, cert⟩ := capture (Or.inl rfl) f lo hi hl hu
      ((scalar_mixed_le_five f lift).trans (by decide)) profile
    have vanish (z : K) (_ : z ∉ (∅ : Finset K)) (P : K[X]) (hP : P ∈ S) :
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
      have onF : evalContact (evalZContact f.F z) P = 0 := by
        rw [lift, evalZContact_cLiftZ]
        exact roots P hP
      exact cert.roots z P (fits u P) (deg P hP) onF
        (fun i => by rw [eval_linePow]; simp [fits]) (many P hP) (forced P hP) (gap P hP)
    have room : (∅ : Finset K).card + 9147052 * 1 < Fintype.card K := by
      rw [BF64.card_ext3]
      norm_num
    exact (B6402ScalarEquation.count Q cert.nonzero _ cert.seed ∅ room S vanish).trans cert.degree
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.card_empty]
    exact Nat.zero_le _


end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end UnitOfUltra0X42Scalar6430

-- Source unit ScalarListCore6410.lean
section UnitOfScalarListCore6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HardScalarResidual (fits)
open B6407NativeLabelAssembly
open BCHKSSubstitutionVanish
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 1: Degree/height extraction from `SliceTicket` at `q = 1`, `A = 1478981` -/

theorem arklibBoundPowQ_one_ge {deg height : ℕ} (hdeg : 1 ≤ deg) :
    ((1048576 * deg : ℕ) : ℚ) ≤ arklibBoundPowQ 1 deg height := by
  unfold arklibBoundPowQ
  have h1 : (0 : ℚ) ≤ 2 * (deg : ℚ) - 1 := by
    have : (1 : ℚ) ≤ (deg : ℚ) := by exact_mod_cast hdeg
    linarith
  have h2 : (0 : ℚ) ≤ (height : ℚ) := by positivity
  have h3 : (0 : ℚ) ≤ ((N - wY : ℕ) : ℚ) / ((A - wY : ℕ) : ℚ) := by positivity
  have h4 : (0 : ℚ) ≤ 1 + (2 * (wY : ℚ) - 1) * (2 * (deg : ℚ) - 1) + 2 * ((deg - (2 * wY + 1) : ℕ) : ℚ) := by
    have hw : (0 : ℚ) ≤ 2 * (wY : ℚ) - 1 := by norm_num [wY]
    have hrem : (0 : ℚ) ≤ 2 * ((deg - (2 * wY + 1) : ℕ) : ℚ) := by positivity
    nlinarith
  have hterm1 : (0 : ℚ) ≤ (2 * (deg : ℚ) - 1) * (height : ℚ) := mul_nonneg h1 h2
  have hterm2 : (0 : ℚ) ≤ (((N - wY : ℕ) : ℚ) / ((A - wY : ℕ) : ℚ)) *
      ((1 : ℚ) * (deg : ℚ) + (height : ℚ) *
        (1 + (2 * (wY : ℚ) - 1) * (2 * (deg : ℚ) - 1) + 2 * ((deg - (2 * wY + 1) : ℕ) : ℚ))) := by
    apply mul_nonneg h3
    have hd0 : (0 : ℚ) ≤ (deg : ℚ) := by positivity
    nlinarith
  have htail : ((1048576 * deg : ℕ) : ℚ) = (1 : ℚ) * ((N - wY - 1 : ℕ) : ℚ) * (deg : ℚ) := by
    have hval : N - wY - 1 = 1048576 := by decide
    rw [hval]; push_cast; ring
  linarith

private theorem ticket_scalar_bounds {u₀ u₁ : I → K} {S : Finset K}
    {P : K → K[X]} {Az : K → Finset I} {budget : ℕ}
    (t : SliceTicket u₀ u₁ 1 S P Az budget) :
    ∃ (Q : BiPoly (Polynomial K)) (deg height : ℕ),
      Q ≠ 0 ∧ Q.natDegree ≤ deg ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ height) ∧
      (∀ z ∈ S, triEval Q z (P z) = 0) ∧ height ≤ budget ∧ 1048576 * deg ≤ budget := by
  cases t with
  | ordinary Q deg height nonzero hdeg hseed hcap hpaid =>
    have hH : height ≤ budget := by
      exact_mod_cast (le_max_left (height : ℚ) _).trans hpaid
    have hD : 1048576 * deg ≤ budget := by
      rcases Nat.eq_zero_or_pos deg with rfl | hpos
      · simp
      · have h1 := arklibBoundPowQ_one_ge (height := height) hpos
        exact_mod_cast (h1.trans ((le_max_right (height : ℚ) _).trans hpaid))
    exact ⟨Q, deg, height, nonzero, hdeg, hseed, hcap, hH, hD⟩
  | lineOrder Q m deg height weight gap wit chk nonzero hdeg hseed _ hcap _ =>
    by_cases hp64 : wit.useP64 = true
    · simp only [Binary6407NativeCaps.allowance, hp64, ite_true, Bool.and_eq_true, decide_eq_true_eq] at chk
      have hside := chk.1
      have hle := chk.2
      unfold B6407IntFarkas.checkSideP64 at hside
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hside
      have hCd_c6 : 16 * ((A - wY) + gap) * N + N * 10000 ^ 2 ≤ wit.Cd * 10000 ^ 2 :=
        hside.1.1.1.1.1.2
      clear hside
      have hCd_ge : 1048576 ≤ wit.Cd := by
        have h1 : N * 10000 ^ 2 ≤ wit.Cd * 10000 ^ 2 := le_trans (Nat.le_add_left _ _) hCd_c6
        have h2 : N ≤ wit.Cd := Nat.le_of_mul_le_mul_right h1 (by decide : 0 < 10000 ^ 2)
        exact (by decide : 1048576 ≤ N).trans h2
      have hH : height ≤ budget := by
        have h1 : 1 ≤ wit.Cd + max (4 * weight / 1048575) (4 * deg) + deg + 1 := Nat.le_add_left 1 _
        have h2 : height ≤ (wit.Cd + max (4 * weight / 1048575) (4 * deg) + deg + 1) * height :=
          Nat.le_mul_of_pos_left height h1
        exact h2.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hle))
      have hD : 1048576 * deg ≤ budget := by
        have h1 : 1048576 * deg ≤ (wit.Cd + max (4 * weight / 1048575) (4 * deg) + deg) * 1 * deg := by
          rw [mul_one]
          exact Nat.mul_le_mul_right deg (hCd_ge.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
        exact h1.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hle))
      exact ⟨Q, deg, height, nonzero, hdeg, hseed, hcap, hH, hD⟩
    · simp only [Binary6407NativeCaps.allowance, ite_eq_right hp64, decide_eq_true_eq] at chk
      rcases chk with ⟨hdeg1, hprice⟩
      set den : ℕ := 1478981 - 1048575
      have hden_pos : 0 < den := by decide
      have hH : height ≤ budget := by
        have h1 : 1 ≤ 2 * deg - 1 := by omega
        have h2 : height * den ≤ ((2 * deg - 1) * den + (2097152 - 1048575) *
            (1 + (2 * 1048575 - 1) * (2 * deg - 1) + 2 * (deg - (2 * 1048575 + 1)))) * height := by
          rw [Nat.mul_comm height den]
          exact Nat.mul_le_mul_right height (Nat.le_trans (Nat.le_mul_of_pos_left den h1) (Nat.le_add_right _ _))
        exact Nat.le_of_mul_le_mul_right (h2.trans (by omega)) hden_pos
      have hD : 1048576 * deg ≤ budget := by
        have hval : 1 * (2097152 - 1048575 - 1) * deg * den = (1048576 * deg) * den := by ring
        have h1 : (1048576 * deg) * den ≤ budget * den := by
          rw [← hval]; omega
        exact Nat.le_of_mul_le_mul_right h1 hden_pos
      exact ⟨Q, deg, height, nonzero, hdeg, hseed, hcap, hH, hD⟩

private theorem coeff_mul_map_C_natDegree_le {R : Type*} [CommRing R]
    (A : Polynomial (Polynomial R)) (B : Polynomial R) (H : ℕ)
    (hA : ∀ a, (A.coeff a).natDegree ≤ H) (a : ℕ) :
    ((A * B.map Polynomial.C).coeff a).natDegree ≤ H := by
  rw [Polynomial.coeff_mul]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab _ => ?_)
  dsimp only [Function.comp_apply]
  rw [Polynomial.coeff_map]
  exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, add_zero]; exact hA ab.1)

private theorem eval_lift_natDegree_le
    (Q : BiPoly (Polynomial K)) (P : Polynomial K) (H : ℕ)
    (hH : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ H) (a : ℕ) :
    ((Q.eval (P.map Polynomial.C)).coeff a).natDegree ≤ H := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  dsimp only [Function.comp_apply]
  rw [← Polynomial.map_pow]
  exact coeff_mul_map_C_natDegree_le (Q.coeff j) (P ^ j) H (hH j) a

private theorem map_eval_lift_eq_triEval
    (Q : BiPoly (Polynomial K)) (P : Polynomial K) (z : K) :
    (Q.eval (P.map Polynomial.C)).map (Polynomial.evalRingHom z) = triEval Q z P := by
  unfold triEval
  have h1 := Polynomial.eval_map_apply (p := Q) (Polynomial.mapRingHom (Polynomial.evalRingHom z)) (P.map Polynomial.C)
  have h2 : (Polynomial.mapRingHom (Polynomial.evalRingHom z)) (P.map Polynomial.C) = P := by
    rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
    have hid : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id K := by ext c; simp
    rw [hid, Polynomial.map_id]
  rw [h2] at h1
  exact h1.symm

private theorem triEval_all_z_of_many
    (Q : BiPoly (Polynomial K)) (P : Polynomial K) (H : ℕ)
    (hH : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ H)
    (Tz : Finset K) (hmany : H < Tz.card)
    (hvan : ∀ z ∈ Tz, triEval Q z P = 0) :
    ∀ z : K, triEval Q z P = 0 := by
  have hzero : Q.eval (P.map Polynomial.C) = 0 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro a
    change (Q.eval (P.map Polynomial.C)).coeff a = 0
    set c : Polynomial K := (Q.eval (P.map Polynomial.C)).coeff a
    by_contra hc
    have hroots : Tz ⊆ c.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hc, Polynomial.IsRoot.def]
      have h1 := congrArg (fun p : Polynomial K => p.coeff a) (map_eval_lift_eq_triEval Q P z)
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, hvan z hz, Polynomial.coeff_zero] at h1
      exact h1
    have hle := (Finset.card_le_card hroots).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' c).trans
        (eval_lift_natDegree_le Q P H hH a)))
    omega
  intro z
  rw [← map_eval_lift_eq_triEval, hzero, Polynomial.map_zero]

theorem scalar_card_of_single_Q
    (Q : BiPoly (Polynomial K)) (deg H : ℕ)
    (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ deg)
    (hH : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ H)
    (hroom : H < Fintype.card K)
    (T : Finset (Polynomial K)) :
    (T.filter fun P => ∃ Tz : Finset K, H < Tz.card ∧ ∀ z ∈ Tz, triEval Q z P = 0).card ≤ deg := by
  classical
  let j := Q.natDegree
  let a := (Q.coeff j).natDegree
  let c := (Q.coeff j).coeff a
  have hQj : Q.coeff j ≠ 0 := by simpa only [j, Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hc : c ≠ 0 := by simpa only [c, a, Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hQj
  have hbad : c.roots.toFinset.card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' c).trans (hH j a))).trans_lt hroom
  obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  have hcz : c.eval z₀ ≠ 0 := fun h0 =>
    hz₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc).mpr h0))
  let q := specializeZ Q z₀
  have hq : q ≠ 0 := by
    intro eq0
    have h1 := congrArg (fun g : BiPoly K => (g.coeff j).coeff a) eq0
    apply hcz
    simpa only [q, specializeZ, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.coe_evalRingHom, Polynomial.coeff_zero, c] using h1
  let F := T.filter fun P => ∃ Tz : Finset K, H < Tz.card ∧ ∀ z ∈ Tz, triEval Q z P = 0
  have hsub : F ⊆ q.roots.toFinset := by
    intro P hP
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
    obtain ⟨Tz, hmany, hvan⟩ := (Finset.mem_filter.mp hP).2
    exact triEval_all_z_of_many Q P H hH Tz hmany hvan z₀
  calc F.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' _
    _ ≤ Q.natDegree := Polynomial.natDegree_map_le
    _ ≤ deg := hdeg

theorem scalar_card_of_family_payment
    {u : I → K} {budget : ℕ} (hbudget : budget < Fintype.card K)
    (T : Finset (Polynomial K)) (U : Polynomial K → Finset K)
    (hsize : ∀ P ∈ T, budget < (U P).card)
    (P_map : K → Polynomial K) (hconst : ∀ P ∈ T, ∀ z ∈ U P, P_map z = P)
    (Az : K → Finset I)
    (pay : FamilyPayment u (fun _ => 0) 1 (T.biUnion U) P_map Az budget) :
    1048576 * T.card ≤ budget := by
  classical
  obtain ⟨E, n, parts, cost, _, cov, tickets, total⟩ := pay
  choose Q deg height hQ hdeg hH hcap hHcost hDcost using fun i : Fin n =>
    ticket_scalar_bounds (tickets i)
  have hcoverT : T ⊆ Finset.univ.biUnion (fun i : Fin n =>
      T.filter fun P => ∃ Tz : Finset K, height i < Tz.card ∧ ∀ z ∈ Tz, triEval (Q i) z P = 0) := by
    intro P hP
    have hex : ∃ i : Fin n, height i < (U P ∩ parts i).card := by
      by_contra hno
      push Not at hno
      have hsubU : U P ⊆ (U P ∩ E) ∪ Finset.univ.biUnion (fun i : Fin n => U P ∩ parts i) := by
        intro z hz
        have hzS : z ∈ T.biUnion U := Finset.mem_biUnion.mpr ⟨P, hP, hz⟩
        rcases Finset.mem_union.mp (cov hzS) with hE | hparts
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hE⟩)
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hparts
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hz, hi⟩⟩)
      have hcardU : (U P).card ≤ budget := by
        calc (U P).card
            ≤ ((U P ∩ E) ∪ Finset.univ.biUnion (fun i : Fin n => U P ∩ parts i)).card :=
              Finset.card_le_card hsubU
          _ ≤ (U P ∩ E).card + (Finset.univ.biUnion (fun i : Fin n => U P ∩ parts i)).card :=
              Finset.card_union_le _ _
          _ ≤ E.card + ∑ i : Fin n, (U P ∩ parts i).card :=
              Nat.add_le_add (Finset.card_le_card Finset.inter_subset_right) Finset.card_biUnion_le
          _ ≤ E.card + ∑ i : Fin n, height i :=
              Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hno i) _
          _ ≤ E.card + ∑ i : Fin n, cost i :=
              Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hHcost i) _
          _ ≤ budget := total
      exact (not_le_of_gt (hsize P hP)) hcardU
    obtain ⟨i, hi⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hP, U P ∩ parts i, hi, ?_⟩⟩
    intro z hz
    rw [← hconst P hP z (Finset.mem_inter.mp hz).1]
    exact hcap i z (Finset.mem_inter.mp hz).2
  have hTcard : T.card ≤ ∑ i : Fin n, deg i := by
    calc T.card
        ≤ (Finset.univ.biUnion (fun i : Fin n =>
            T.filter fun P => ∃ Tz : Finset K, height i < Tz.card ∧ ∀ z ∈ Tz, triEval (Q i) z P = 0)).card :=
          Finset.card_le_card hcoverT
      _ ≤ ∑ i : Fin n, (T.filter fun P => ∃ Tz : Finset K, height i < Tz.card ∧ ∀ z ∈ Tz, triEval (Q i) z P = 0).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i : Fin n, deg i := by
          apply Finset.sum_le_sum; intro i _
          have hHi : height i < Fintype.card K := by
            have hci : cost i ≤ budget := by
              have h1 : cost i ≤ ∑ j : Fin n, cost j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            exact (hHcost i).trans_lt (hci.trans_lt hbudget)
          exact scalar_card_of_single_Q (Q i) (deg i) (height i) (hQ i) (hdeg i) (hH i) hHi T
  calc 1048576 * T.card
      ≤ 1048576 * ∑ i : Fin n, deg i := Nat.mul_le_mul_left _ hTcard
    _ = ∑ i : Fin n, 1048576 * deg i := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin n, cost i := Finset.sum_le_sum fun i _ => hDcost i
    _ ≤ budget := by omega

theorem exists_disjoint_blocks {α : Type*} [DecidableEq α] [Nonempty α]
    (T : Finset α) (M : ℕ) (hroom : T.card * M ≤ Fintype.card K) :
    ∃ (B : α → Finset K) (inv : K → α),
      (∀ x ∈ T, (B x).card = M) ∧
      (∀ x ∈ T, ∀ z ∈ B x, inv z = x) := by
  classical
  let eT : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let idx (x : α) : ℕ := if h : x ∈ T then (eT ⟨x, h⟩).val else 0
  have hlt (x : α) (hx : x ∈ T) (j : Fin M) : idx x * M + j.val < Fintype.card K := by
    have hi : idx x < T.card := by simp only [idx, dite_eq_left hx]; exact (eT ⟨x, hx⟩).isLt
    have h1 : idx x * M + j.val < (idx x + 1) * M := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left j.isLt _
    have h2 : (idx x + 1) * M ≤ T.card * M := Nat.mul_le_mul_right M hi
    exact h1.trans_le (h2.trans hroom)
  let B (x : α) : Finset K :=
    if hx : x ∈ T then
      Finset.univ.image fun j : Fin M => eK.symm ⟨idx x * M + j.val, hlt x hx j⟩
    else ∅
  have hBcard (x : α) (hx : x ∈ T) : (B x).card = M := by
    simp only [B, dite_eq_left hx]
    rw [Finset.card_image_of_injective]
    · simp
    · intro j1 j2 heq
      have h1 := eK.symm.injective heq
      have h2 : idx x * M + j1.val = idx x * M + j2.val := congrArg Fin.val h1
      exact Fin.ext (by omega)
  by_cases hTne : T.Nonempty
  · obtain ⟨x0, _⟩ := hTne
    let inv (z : K) : α :=
      if h : (eK z).val / M < T.card then (eT.symm ⟨(eK z).val / M, h⟩).val else x0
    refine ⟨B, inv, hBcard, ?_⟩
    intro x hx z hz
    simp only [B, dite_eq_left hx, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨j, rfl⟩ := hz
    have hdiv : (eK (eK.symm ⟨idx x * M + j.val, hlt x hx j⟩)).val / M = idx x := by
      rw [eK.apply_symm_apply]; dsimp only
      have hM : 0 < M := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at j; exact Fin.elim0 j)
      rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt j.isLt, add_zero]
    have hi : idx x < T.card := by simp only [idx, dite_eq_left hx]; exact (eT ⟨x, hx⟩).isLt
    simp only [inv, hdiv, dite_eq_left hi]
    have hidx : (⟨idx x, hi⟩ : Fin T.card) = eT ⟨x, hx⟩ := by
      apply Fin.ext; simp only [idx, dite_eq_left hx]
    rw [hidx, eT.symm_apply_apply]
  · have hem : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
    subst hem
    exact ⟨fun _ => ∅, fun _ => Classical.arbitrary _, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim⟩

/-! ### Part 2: Degree-zero quotient surplus (`T1` & `T2/T3` ordinary) at `A = 1478981` -/

theorem card_le_of_degZ_zero_surplus_6410 (u : I → K)
    {d m s W_F cHiNum cHiDen δNum δDen : ℕ}
    (hchk : B6410PointSurplus.checkPrice d m s cHiNum cHiDen δNum δDen 1 = true)
    (hd1 : 1 ≤ d) (hds : d ≤ s) (hm : 0 < m)
    (hcHiD : 0 < cHiDen) (hWF_lo : d * (wY - 1) ≤ W_F)
    (hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (f_coord : KerDIdx wY W_F d → K)
    (hirr : Irreducible (liftCRat (∑ e : KerDIdx wY W_F d, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1)))
    (hFdeg : (∑ e : KerDIdx wY W_F d, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1).natDegree = d)
    (hFwdeg : wdeg wY (∑ e : KerDIdx wY W_F d, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1) = W_F)
    (k : I → ℕ)
    (hk_exact : ∀ i : I,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (Polynomial.C (f_coord e)) *
        kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1
      twOrdGE Fi (k i) ∧ (k i < m → ∃ p q, p + q = k i ∧ twCoeff Fi p q ≠ 0))
    (hsurp : (0 : ℚ) < B6410PointSurplus.vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) -
      (∑ i : I, B6407IntFarkas.rankDiffQ d m s (k i)) / (N : ℚ))
    (T : Finset (K[X]))
    (hT : ∀ P ∈ T, P.natDegree ≤ wY ∧ A ≤ (fits u P).card ∧
      evalContact (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) P = 0) :
    T.card ≤ 1_500_000_000_000 := by
  classical
  let fc : KerDIdx wY W_F d → K[X] := fun e => Polynomial.C (f_coord e)
  let Fpoly : ContactPoly (Polynomial K) := ∑ e : KerDIdx wY W_F d, cC (fc e) * kerDBasisPoly e.1
  have hFne : Fpoly ≠ 0 := fun h0 => hirr.ne_zero (by change liftCRat Fpoly = 0; rw [h0, map_zero])
  have hf_wYZ : wYZ 0 Fpoly ≤ 0 := by
    apply wYZ_sum_kerDBasisPoly_le (by decide : 0 < wY) fc
    intro e _; simp [fc]
  let W : ℕ := 2 * A * m - 1
  have hN : Fintype.card I = N := BinaryIRSProfile.card_index
  have hwYQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY]
  let k_cap : I → ℕ := fun i => min (k i) m
  have hrk_eq : ∀ i, B6407IntFarkas.rankDiffQ d m s (k_cap i) =
      B6407IntFarkas.rankDiffQ d m s (k i) := by
    intro i; unfold B6407IntFarkas.rankDiffQ k_cap
    rw [show m - min (k i) m = m - k i by omega]
  have hsurp_cap : (0 : ℚ) < B6410PointSurplus.vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) -
      (∑ i : I, B6407IntFarkas.rankDiffQ d m s (k_cap i)) / (N : ℚ) := by
    simpa only [hrk_eq] using hsurp
  have hexact := B6410PointSurplus.vquotLbQ_le_exact_any d m s W_F hm
    (c := (W_F : ℚ) / wY) (by rw [div_mul_cancel₀ _ hwYQ.ne'])
  have hposN : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by
    have : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have : (0 : ℚ) < (N : ℚ) := by decide
    positivity
  have hdiff_pos : (∑ i : I, B6407IntFarkas.rankDiffQ d m s (k_cap i)) / (N : ℚ) <
      ((varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d) : ℕ) : ℚ) / ((N : ℚ) * m * m) :=
    lt_of_lt_of_le (by linarith only [hsurp_cap]) hexact
  have hsum_lt : (∑ i : I, ((rankKerD m s - rankKerD (m - k_cap i) (s - d) : ℕ) : ℚ)) <
      ((varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d) : ℕ) : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right hdiff_pos hposN
    have h1 : (∑ i : I, B6407IntFarkas.rankDiffQ d m s (k_cap i)) / (N : ℚ) * ((N : ℚ) * m * m) =
        ∑ i : I, ((rankKerD m s - rankKerD (m - k_cap i) (s - d) : ℕ) : ℚ) := by
      unfold B6407IntFarkas.rankDiffQ
      have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      have hNne : (N : ℚ) ≠ 0 := by decide
      have hm2 : (m : ℚ) * (m : ℚ) ≠ 0 := mul_ne_zero hmne hmne
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      calc (∑ i : I, ((rankKerD m s - rankKerD (m - k_cap i) (s - d) : ℕ) : ℚ) / ((m : ℚ) * m) * ((N : ℚ) * m * m)) / (N : ℚ)
          = (∑ i : I, ((rankKerD m s - rankKerD (m - k_cap i) (s - d) : ℕ) : ℚ) * (N : ℚ)) / (N : ℚ) :=
            congrArg (fun x : ℚ => x / (N : ℚ)) (Finset.sum_congr rfl fun i _ => by
              rw [show (N : ℚ) * (m : ℚ) * (m : ℚ) = ((m : ℚ) * (m : ℚ)) * (N : ℚ) by ring,
                ← mul_assoc, div_mul_cancel₀ _ hm2])
        _ = _ := by rw [← Finset.sum_mul, mul_div_cancel_right₀ _ hNne]
    rw [h1, div_mul_cancel₀ _ hposN.ne'] at hmul
    exact hmul
  have hsum_nat : (∑ i : I, (rankKerD m s - rankKerD (m - k_cap i) (s - d))) <
      varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d) := by
    rw [← Nat.cast_sum] at hsum_lt
    exact_mod_cast hsum_lt
  have hrk_le (i : I) : rankKerD (m - k_cap i) (s - d) ≤ rankKerD m s :=
    (rankKerD_mono_left (s - d) (Nat.sub_le m (k_cap i))).trans (rankKerD_mono_right m (Nat.sub_le s d))
  have hsurp_int : Fintype.card I * rankKerD m s * (0 + 1) + 0 * (varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d)) * (W / wY) <
      (varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d)) * (0 + 1) +
        (∑ i : I, rankKerD (m - k_cap i) (s - d)) * (0 - 0 + 1) := by
    have hsplit : (∑ i : I, (rankKerD m s - rankKerD (m - k_cap i) (s - d))) +
        (∑ i : I, rankKerD (m - k_cap i) (s - d)) = Fintype.card I * rankKerD m s := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i : I, ((rankKerD m s - rankKerD (m - k_cap i) (s - d)) + rankKerD (m - k_cap i) (s - d))
          = ∑ _i : I, rankKerD m s := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hrk_le i)
        _ = Fintype.card I * rankKerD m s := by simp
    omega
  have hk_cap_ex : ∀ i : I,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (fc e) * kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1
      k_cap i ≤ m ∧ (k_cap i < m → twOrdGE Fi (k_cap i) ∧ ∃ p q, p + q = k_cap i ∧ twCoeff Fi p q ≠ 0) := by
    intro i; dsimp only [k_cap]
    refine ⟨Nat.min_le_right _ _, fun hlt => ?_⟩
    have hkm : k i < m := by omega
    rw [Nat.min_eq_left hkm.le]
    exact ⟨(hk_exact i).1, (hk_exact i).2 hkm⟩
  obtain ⟨G, hGne, _, hGdeg, hGwdeg, _, hGZ, hndvd, hGvan, _, _, _, _⟩ :=
    B6401QuotBridge.exists_quotient_contact_interpolant_wtd_any BinaryIRSProfile.domain (fun i => C (u i))
      (dy := 0) (D_ZF := 0) (D_Z' := 0) (by norm_num [wY]) hds le_rfl (by simp)
      (fun _ => by simp) fc hf_wYZ hFne hFdeg hFwdeg k_cap hk_cap_ex hsurp_int
  let Φ : BiPoly (Polynomial K) := Polynomial.resultant Fpoly G d s
  have hΦne : Φ ≠ 0 := resultant_ne_zero_of_not_dvd Fpoly G d s hirr hFdeg hd1 hGdeg hGne hndvd
  have hWF_cHi : W_F ≤ B6407IntFarkas.ceilDivNat (cHiNum * wY) cHiDen := by
    have hmulQ : (W_F : ℚ) * (cHiDen : ℚ) ≤ (cHiNum : ℚ) * (wY : ℚ) := by
      have hdpos : (0 : ℚ) < (cHiDen : ℚ) := by exact_mod_cast hcHiD
      exact (div_le_div_iff₀ hwYQ hdpos).mp hWF_hi
    have hmul : W_F * cHiDen ≤ cHiNum * wY := by exact_mod_cast hmulQ
    unfold B6407IntFarkas.ceilDivNat
    exact (Nat.le_div_iff_mul_le hcHiD).mpr (by omega)
  have hWΦ : P64Caps.Weighted.weightedSupportDegree Φ wY ≤
      d * W + s * (B6407IntFarkas.ceilDivNat (cHiNum * wY) cHiDen - d * (wY - 1)) :=
    (weightedSupportDegree_resultant_le Fpoly G wY W_F W d s hFwdeg.le hGwdeg hWF_lo).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hWF_cHi _)) _)
  have hB : Φ.natDegree ≤ B6410PointSurplus.resultantDegree d m s cHiNum cHiDen := by
    unfold B6410PointSurplus.resultantDegree B6410PointSurplus.interpolationWeight
    exact (natDegree_le_weightedSupportDegree_div Φ wY (by norm_num [wY])).trans (Nat.div_le_div_right hWΦ)
  have hHZ : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ 0 := fun j a => by
    have h := degZ_resultant_le Fpoly G d s 0 0 (natDegree_Z_le_of_wYZ hf_wYZ) hGZ j a
    omega
  have hdeg_cap : B6410PointSurplus.resultantDegree d m s cHiNum cHiDen ≤ 1_500_000_000_000 := by
    unfold B6410PointSurplus.checkPrice at hchk
    exact (of_decide_eq_true hchk).2
  have hroom : (∅ : Finset K).card + 0 < Fintype.card K := by
    rw [Finset.card_empty, BF64.card_ext3]; norm_num
  have hvan : ∀ z ∉ (∅ : Finset K), ∀ P ∈ T, triEval Φ z P = 0 := by
    intro z _ P hP
    have hFP : evalContact (evalZContact Fpoly z) P = 0 := by
      have heq : evalZContact Fpoly z = ∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1 := by
        simpa [Fpoly, fc] using B6401PointSurplus.evalZContact_sum_kerD fc z
      rw [heq]; exact (hT P hP).2.2
    have hGz : evalContact (evalZContact G z) P = 0 := by
      refine hGvan A (by unfold W A; have h1 : 1 ≤ 2 * 1478981 * m := Nat.le_trans (by decide) (Nat.mul_le_mul_left _ hm); omega)
        z P (hT P hP).1 (fits u P) (hT P hP).2.1 (fun i hi => by simpa [fits] using (Finset.mem_filter.mp hi).2) hFP
    exact triEval_resultant_eq_zero Fpoly G d s hFdeg.le hGdeg (by omega) z P hFP hGz
  exact (B6402ScalarEquation.count Φ hΦne 0 hHZ ∅ hroom T hvan).trans (hB.trans hdeg_cap)

end ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
end UnitOfScalarListCore6410

-- Source unit ScalarAlpha6412.lean
section UnitOfScalarAlpha6412
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412ScalarAlphabet

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ
  PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
  degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
  makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open B6407HardScalarResidual (fits)
open BCHKSSubstitutionVanish
open B6407LabelFibre
open B6407GradedTailBox (InBox)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! Scalar specialization of the grouped alphabet capture. -/

theorem scalar_mixed_le_five {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) :
    mixed 1 f.F ≤ 5 := by
  have zero : wYZ 0 f.F = 0 := by rw [lift]; exact B6402ScalarLift.constant_height F₀
  have coeff : ∀ k j i, (((f.F.coeff k).coeff j).coeff i).natDegree ≤ 0 :=
    natDegree_Z_le_of_wYZ zero.le
  rw [mixed_le_iff]
  intro k j i hne
  have hkj : f.F.coeff k ≠ 0 := fun h0 => hne (by simp [h0])
  have hk : k ≤ 1 := (Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
  have hja : (f.F.coeff k).coeff j ≠ 0 := fun h0 => hne (by simp [h0])
  have hj : j ≤ 5 := (Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
  have hdeg0 := coeff k j i
  have h4 : k = 1 → j ≤ 4 := by
    intro hk1; subst hk1
    exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · omega
  · have := h4 rfl; omega

theorem scalar_wYZ_le_192 {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) :
    wYZ 1 f.F ≤ 192 := by
  have h5 := scalar_mixed_le_five f lift
  rw [wYZ_le_iff]
  intro k j i hne
  have h := (mixed_le_iff 1 5 f.F).mp h5 k j i hne
  omega

theorem grouped_alphabet_scalar_6412 {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀)
    (big : 374514 ≤ B6410GroupedAlphabet.twiceCharge f)
    (S : Finset (K[X])) (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (many : ∀ P ∈ S, 1478981 ≤ (fits u P).card)
    (roots : ∀ P ∈ S, evalContact F₀ P = 0) :
    S.card ≤ 31942 := by
  classical
  have Hcap : mixed 1 f.F ≤ 114 * 1 := (scalar_mixed_le_five f lift).trans (by decide)
  obtain ⟨E, F, B, half, sE, sF, sB, cF, charge⟩ :=
    B6410GroupedAlphabet.select (B6407LabelAlphabet.exceptions f) (B6407BetaMarked.finiteOnes f)
      (B6407LabelAlphabet.forced f) big
  have two (i : I) (hi : i ∈ E) : f.k i = 2 := (Finset.mem_filter.mp (sE hi)).2.1
  have eex (i : I) (hi : i ∈ E) : exceptional f i := (Finset.mem_filter.mp (sE hi)).2.2
  have one (i : I) (hi : i ∈ F) : f.k i = 1 ∧ exceptional f i := by
    have p := sF hi
    change i ∈ Finset.univ.filter (fun j => f.k j = 1 ∧ exceptional f j) at p
    exact (Finset.mem_filter.mp p).2
  have three_mem (i : I) (hi : i ∈ B) : f.k i = 3 := (Finset.mem_filter.mp (sB hi)).2
  have bex (i : I) (hi : i ∈ B) : exceptional f i := order_three_exceptional f i (three_mem i hi)
  have ef : Disjoint E F := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (2 : ℕ) ≠ 1) ((two i e).symm.trans (one i h).1)
  have eb : Disjoint E B := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (2 : ℕ) ≠ 3) ((two i e).symm.trans (three_mem i h))
  have fb : Disjoint F B := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (1 : ℕ) ≠ 3) ((one i e).1.symm.trans (three_mem i h))
  let tails := E ∪ F
  have tex (i : I) (hi : i ∈ tails) : exceptional f i :=
    (Finset.mem_union.mp hi).elim (eex i) (fun h => (one i h).2)
  choose tail tdegree tlead tform twitness using fun i : tails => ordinate_alternative f i.1 (tex i.1 i.2)
  let Tfun (i : I) : Polynomial K[X] := if h : i ∈ tails then tail ⟨i, h⟩ else 1
  have lookup (i : I) (h : i ∈ tails) : Tfun i = tail ⟨i, h⟩ := dite_eq_left h
  have tn (i : I) (hi : i ∈ tails) : Tfun i ≠ 0 := by
    rw [lookup i hi]; apply Polynomial.leadingCoeff_ne_zero.mp
    rw [tlead ⟨i, hi⟩]; exact leading_ne f i (tex i hi)
  have tb (i : I) (hi : i ∈ tails) : InBox (Tfun i) (B6410GroupedAlphabet.degreeCap E i) (114 * 1) := by
    rw [lookup i hi]
    refine ⟨?_, tail_seed_cap f i Hcap (tex i hi) _ (tform ⟨i, hi⟩)⟩
    by_cases e : i ∈ E
    · simpa [B6410GroupedAlphabet.degreeCap, e, two i e] using tdegree ⟨i, hi⟩
    · have ff : i ∈ F := (Finset.mem_union.mp hi).resolve_left e
      simpa [B6410GroupedAlphabet.degreeCap, e, (one i ff).1] using tdegree ⟨i, hi⟩
  have seedRoom : 1 * B6410GroupedAlphabet.dG ≤ B6410GroupedAlphabet.seedG 1 := by decide
  have width (i : I) (_ : i ∈ tails) : B6410GroupedAlphabet.degreeCap E i * B6410GroupedAlphabet.tailDepth E i ≤ B6410GroupedAlphabet.dG := by
    unfold B6410GroupedAlphabet.degreeCap B6410GroupedAlphabet.tailDepth; split_ifs <;> decide
  have heightRoom (i : I) (_ : i ∈ tails) : 114 * 1 * B6410GroupedAlphabet.tailDepth E i ≤ B6410GroupedAlphabet.seedG 1 := by
    unfold B6410GroupedAlphabet.tailDepth; split_ifs <;> decide +kernel
  have fee := B6410GroupedAlphabet.dimension BinaryLargeGap.index_card 1 (Or.inl rfl) E F B ef eb fb half cF charge
  obtain ⟨G, Gn, Gd, Gz, Gspace, _, Gord, Gjet⟩ :=
    B6407GroupedTail.interpolate BinaryIRSProfile.domain (linePow u (fun _ => 0) 1)
      (B6407HybridP64.linePow_natDegree_le _ _ _) (B6410GroupedAlphabet.primary E F B) tails Tfun
      (B6410GroupedAlphabet.degreeCap E) (B6410GroupedAlphabet.tailDepth E) tn tb
      (by decide : 1048575 * B6410GroupedAlphabet.dG ≤ B6410GroupedAlphabet.WG) seedRoom width heightRoom fee
  let sites := tails ∪ B
  let Ebad := sites.biUnion fun i => (leading f i).roots.toFinset
  have hEbad : Ebad.card ≤ 374514 * (114 * 1) := by
    calc Ebad.card
        ≤ ∑ i ∈ sites, (leading f i).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ sites, (114 * 1) := by
          apply Finset.sum_le_sum; intro i hi
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (leading_seed_cap f Hcap i))
      _ = sites.card * (114 * 1) := by simp
      _ ≤ 374514 * (114 * 1) := Nat.mul_le_mul_right _
          ((Finset.card_union_le tails B).trans ((Nat.add_le_add_right (Finset.card_union_le E F) _).trans
            (by rcases charge with h | ⟨he, hh, hb⟩ <;> omega)))
  have hroom : Ebad.card + B6410GroupedAlphabet.seedG 1 < Fintype.card K := by
    rw [BF64.card_ext3]
    exact (Nat.add_le_add_right hEbad _).trans_lt (by norm_num)
  have tailLoad : 1728 * 187257 ≤ (∑ i ∈ tails, B6410GroupedAlphabet.tailDepth E i) + 5184 * B.card := by
    change 1728 * 187257 ≤ (∑ i ∈ E ∪ F, B6410GroupedAlphabet.tailDepth E i) + 5184 * B.card
    rw [Finset.sum_union ef]
    have ee : (∑ i ∈ E, B6410GroupedAlphabet.tailDepth E i) = 1728 * E.card := by
      rw [show 1728 * E.card = ∑ _i ∈ E, 1728 by simp [nsmul_eq_mul, Nat.mul_comm]]
      exact Finset.sum_congr rfl fun i h => by simp [B6410GroupedAlphabet.tailDepth, h]
    have ff : (∑ i ∈ F, B6410GroupedAlphabet.tailDepth E i) = 864 * F.card := by
      rw [show 864 * F.card = ∑ _i ∈ F, 864 by simp [nsmul_eq_mul, Nat.mul_comm]]
      apply Finset.sum_congr rfl; intro i hi
      have n : i ∉ E := fun h => Finset.disjoint_left.mp ef h hi
      simp [B6410GroupedAlphabet.tailDepth, n]
    rw [ee, ff]
    rcases charge with h | ⟨he, hh, hb⟩ <;> omega
  have hvan : ∀ z ∉ Ebad, ∀ P ∈ S, triEval G z P = 0 := by
    intro z hz P hP
    have safe (i : I) (hi : i ∈ sites) : (leading f i).eval z ≠ 0 := by
      intro h0
      have hex : exceptional f i := (Finset.mem_union.mp hi).elim (tex i) (bex i)
      exact hz (Finset.mem_biUnion.mpr ⟨i, hi,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (leading_ne f i hex)).mpr h0)⟩)
    have vanz : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, evalZContact_cLiftZ]; exact roots P hP
    have on (i : I) (hi : i ∈ fits u P) :
        P.eval (BinaryIRSProfile.domain i) = (linePow u (fun _ => 0) 1 i).eval z := by
      rw [eval_linePow]; simpa using (Finset.mem_filter.mp hi).2
    have bfit : B ⊆ fits u P := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using order_three_fits f i (three_mem i hi) z (safe i (Finset.mem_union_right _ hi)) P vanz
    have miss (i : I) (hi : i ∈ tails) (no : i ∉ fits u P) :
        ((Tfun i).map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i) - (linePow u (fun _ => 0) 1 i).eval z) = 0 := by
      rw [lookup i hi, eval_linePow]
      rcases (twitness ⟨i, hi⟩ z (safe i (Finset.mem_union_left _ hi))).2 P vanz with matchFit | bad
      · exact False.elim (no (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using matchFit⟩))
      · exact bad
    have load : B6410GroupedAlphabet.WG < B6410GroupedAlphabet.mG * (fits u P).card +
        (∑ i ∈ tails, B6410GroupedAlphabet.tailDepth E i) + 5184 * B.card := by
      rw [add_assoc]
      exact (by decide : B6410GroupedAlphabet.WG < B6410GroupedAlphabet.mG * 1478981 + 1728 * 187257).trans_le
        (Nat.add_le_add (Nat.mul_le_mul_left B6410GroupedAlphabet.mG (many P hP)) tailLoad)
    exact B6407GroupedTail.capture BinaryIRSProfile.domain (linePow u (fun _ => 0) 1) G z P
      B6410GroupedAlphabet.mG 5184 B6410GroupedAlphabet.WG (fits u P) tails B bfit Tfun
      (B6410GroupedAlphabet.tailDepth E) on Gord Gjet miss (Gspace z P (deg P hP)) load
  exact ((B6402ScalarEquation.count G Gn (B6410GroupedAlphabet.seedG 1) Gz Ebad hroom S hvan).trans Gd).trans (by decide)


end ProximityPrize.SubmissionBinaryLower.B6412ScalarAlphabet
end UnitOfScalarAlpha6412

-- Source unit ScalarListHelpers6410.lean
section UnitOfScalarListHelpers6410
/-! The constant-family scalar escape and seed-block arguments from the 64.19
scalar-list proof, using the 64.30 gate and representative interfaces. -/
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ
  PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
  degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
  makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open B6407HardScalarResidual (fits)
open B6407NativeLabelAssembly
open B6407Table4Common
open B6407TerminalResultant (planeMap planeValue)
open BCHKSSubstitutionVanish B6407TangentInterpolation
open B6407LabelFibre
open B6407GradedTailBox (InBox)
open B6412ScalarAlphabet (scalar_mixed_le_five scalar_wYZ_le_192)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private lemma syzygy_prop_of_minor_ne_zero' {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2 : R}
    (h11 : p1 * P1 + c1 * C1 + b1 * B1 = 0) (h12 : p1 * P2 + c1 * C2 + b1 * B2 = 0)
    (h21 : p2 * P1 + c2 * C1 + b2 * B1 = 0) (h22 : p2 * P2 + c2 * C2 + b2 * B2 = 0)
    (hΔ : C1 * B2 + C2 * B1 ≠ 0) :
    p1 * c2 = p2 * c1 ∧ p1 * b2 = p2 * b1 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have hc1 : c1 * (C1 * B2 + C2 * B1) = p1 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h11 + B1 * h12 - (p1 * (P1 * B2 + P2 * B1) + b1 * B1 * B2) * h2
  have hc2 : c2 * (C1 * B2 + C2 * B1) = p2 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h21 + B1 * h22 - (p2 * (P1 * B2 + P2 * B1) + b2 * B1 * B2) * h2
  have hb1 : b1 * (C1 * B2 + C2 * B1) = p1 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h11 + C1 * h12 - (p1 * (P1 * C2 + P2 * C1) + c1 * C1 * C2) * h2
  have hb2 : b2 * (C1 * B2 + C2 * B1) = p2 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h21 + C1 * h22 - (p2 * (P1 * C2 + P2 * C1) + c2 * C1 * C2) * h2
  constructor
  · apply mul_right_cancel₀ hΔ
    calc p1 * c2 * (C1 * B2 + C2 * B1) = p1 * (c2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * B2 + P2 * B1)) := by rw [hc2]
      _ = p2 * (p1 * (P1 * B2 + P2 * B1)) := by ring
      _ = p2 * (c1 * (C1 * B2 + C2 * B1)) := by rw [← hc1]
      _ = p2 * c1 * (C1 * B2 + C2 * B1) := by ring
  · apply mul_right_cancel₀ hΔ
    calc p1 * b2 * (C1 * B2 + C2 * B1) = p1 * (b2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * C2 + P2 * C1)) := by rw [hb2]
      _ = p2 * (p1 * (P1 * C2 + P2 * C1)) := by ring
      _ = p2 * (b1 * (C1 * B2 + C2 * B1)) := by rw [← hb1]
      _ = p2 * b1 * (C1 * B2 + C2 * B1) := by ring

private lemma char2_det3_cofactor_syzygy' {R : Type*} [CommRing R] [CharP R 2]
    (P0 P1 P2 C0 C1 C2 B0 B1 B2 : R)
    (hdet : P0 * C1 * B2 + C0 * B1 * P2 + B0 * P1 * C2 + P2 * C1 * B0 + C2 * B1 * P0 + B2 * P1 * C0 = 0) :
    let P : Fin 3 → R := ![P0, P1, P2]
    let C : Fin 3 → R := ![C0, C1, C2]
    let B : Fin 3 → R := ![B0, B1, B2]
    ∀ r1 r2 j : Fin 3,
      (C r1 * B r2 + C r2 * B r1) * P j +
      (P r1 * B r2 + P r2 * B r1) * C j +
      (P r1 * C r2 + P r2 * C r1) * B j = 0 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  intro P C B r1 r2 j
  by_cases h12 : r1 = r2
  · subst h12; simp only [CharTwo.add_self_eq_zero, zero_mul]
  · by_cases hj1 : j = r1
    · rw [hj1]; linear_combination (P r1 * C r1 * B r2 + P r1 * C r2 * B r1 + P r2 * C r1 * B r1) * h2
    · by_cases hj2 : j = r2
      · rw [hj2]; linear_combination (P r2 * C r1 * B r2 + P r2 * C r2 * B r1 + P r1 * C r2 * B r2) * h2
      · fin_cases r1 <;> fin_cases r2 <;> fin_cases j <;>
          try (exfalso; first | exact h12 rfl | exact hj1 rfl | exact hj2 rfl)
        all_goals (dsimp [P, C, B]; linear_combination hdet)

private lemma char2_det3_eq_sum' {R : Type*} [CommRing R] [CharP R 2] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det =
      M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 +
      M 2 0 * M 1 1 * M 0 2 + M 2 1 * M 1 2 * M 0 0 + M 2 2 * M 1 0 * M 0 1 := by
  rw [Matrix.det_fin_three]
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination -(M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 + M 0 2 * M 1 1 * M 2 0) * h2

private theorem native_minor_exists' (D : KerD45Data)
    (load : 2 * D.W_F - 6 * wY + 2 < ∑ i ∈ D.Az, 2 * D.k i) :
    ∃ j : Fin 3, D.Cj j * D.Bj 2 + D.Cj 2 * D.Bj j ≠ 0 := by
  by_contra! h
  have h2ne : D.Bj 2 ≠ 0 ∨ D.Cj 2 ≠ 0 := by
    by_contra! hall; apply D.g2_ne_zero; unfold KerD45Data.gj
    rw [hall.1, hall.2, Polynomial.zero_comp, mul_zero, add_zero]
  let g := EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
  have hg_ne : g ≠ 0 := fun hz => h2ne.elim (fun x => x (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
    (fun x => x (EuclideanDomain.gcd_eq_zero_iff.mp hz).2)
  obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
  have ne : c ≠ 0 ∨ b ≠ 0 := by
    rcases h2ne with hB | hC
    · left; intro z; exact hB (by rw [hc, z, mul_zero])
    · right; intro z; exact hC (by rw [hb, z, mul_zero])
  have cop : ∀ d : K[X], d ∣ c → d ∣ b → IsUnit d := by
    intro d dc db
    have d1 : g * d ∣ D.Bj 2 := by rw [hc]; exact mul_dvd_mul_left g dc
    have d2 : g * d ∣ D.Cj 2 := by rw [hb]; exact mul_dvd_mul_left g db
    obtain ⟨v, hv⟩ := EuclideanDomain.dvd_gcd d1 d2
    exact isUnit_iff_exists_inv.mpr ⟨v, mul_left_cancel₀ hg_ne (by
      calc g * (d * v) = g * d * v := by ring
        _ = g := hv.symm
        _ = g * 1 := (mul_one g).symm)⟩
  have syz : ∀ j : Fin 3, c * D.Cj j + b * D.Bj j = 0 := by
    intro j; apply mul_left_cancel₀ hg_ne; rw [mul_zero]
    calc _ = (g * c) * D.Cj j + (g * b) * D.Bj j := by ring
      _ = D.Cj j * D.Bj 2 + D.Cj 2 * D.Bj j := by rw [← hc, ← hb]; ring
      _ = 0 := h j
  exact B6407QuarticPencil.zero_first_impossible D load ne cop syz

private theorem escape_equation_of_large {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (seed : wYZ q f.F ≤ 1902) (upper : f.WF < 5872020)
    (S : Finset K) (hSbig : 5706 < S.card) (P : K → K[X]) (Az : K → Finset I)
    (d : ∀ z ∈ S, NativeAt f z (P z) (Az z))
    (detLoad : 3 * f.WF - 8 * wY + 1 < 2 * (∑ i : I, KerD45Data.detOrd (f.k i)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 63401) :
    ∃ (Q : BiPoly (Polynomial K)) (E₀ : Finset K),
      Q ≠ 0 ∧ Q.natDegree ≤ 1 ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 3804) ∧
      E₀.card ≤ 3804 ∧
      ∀ z (hz : z ∈ S), z ∉ E₀ → EscapeUZero (d z hz).D → triEval Q z (P z) = 0 := by
  classical
  let MZ : Matrix (Fin 3) (Fin 3) (K[X][X]) := Matrix.of fun j c =>
    match c with
    | ⟨0, _⟩ => PjZ f.fc j
    | ⟨1, _⟩ => CjZ f.fc j
    | ⟨2, _⟩ => BjZ f.fc j
  have cc : ∀ e : KerDIdx wY f.WF 1, (f.fc e).natDegree ≤ 1902 := by
    intro e
    by_cases nz : f.fc e = 0
    · simp [nz]
    have h := coord_wYZ_le_of_wYZ_ne (by decide : 0 < wY) f.fc
      (show wYZ q (∑ e, cC (f.fc e) * kerDBasisPoly e.1) ≤ 1902 by rw [← f.eq]; exact seed) e nz
    omega
  have pmap (z : K) (hz : z ∈ S) (j : Fin 3) := map_PjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have cmap (z : K) (hz : z ∈ S) (j : Fin 3) := map_CjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have bmap (z : K) (hz : z ∈ S) (j : Fin 3) := map_BjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have mmap (z : K) (hz : z ∈ S) : MZ.det.map (evalRingHom z) = (d z hz).D.detM := by
    rw [← Polynomial.coe_mapRingHom, RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
    unfold KerD45Data.detM KerD45Data.coeffMat
    congr 1; apply Matrix.ext; intro i j
    fin_cases j
    · exact pmap z hz i
    · exact cmap z hz i
    · exact bmap z hz i
  have allDet (z : K) (hz : z ∈ S) : (d z hz).D.detM = 0 := by
    apply B6407QuarticPencil.det_excess; rwa [(d z hz).weight, (d z hz).orders]
  have detZ : MZ.det = 0 := by
    by_contra det
    have cap (a : ℕ) : (MZ.det.coeff a).natDegree ≤ 3 * 1902 := by
      rw [Matrix.det_apply, finsetSum_coeff]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
      dsimp only [Function.comp_apply]
      have sm (v : ℤˣ) (p : K[X][X]) : ((v • p).coeff a).natDegree ≤ (p.coeff a).natDegree := by
        rw [Units.smul_def]; rcases Int.units_eq_one_or v with rfl | rfl <;> simp
      refine (sm _ _).trans ?_
      refine (degZ_prod_poly_le Finset.univ (fun i => MZ (σ i) i) 1902 (fun i _ b => ?_) a).trans (by simp)
      dsimp only [MZ, Matrix.of_apply]
      fin_cases i
      · exact degZ_PjZ_le f.fc cc _ b
      · exact degZ_CjZ_le f.fc cc _ b
      · exact degZ_BjZ_le f.fc cc _ b
    have cnt := card_evalZ_poly_eq_zero_le MZ.det det cap S
    have same : (S.filter fun z => MZ.det.map (evalRingHom z) = 0) = S := by
      ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hz; exact (mmap z hz).trans (allDet z hz)
    rw [same] at cnt; omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have rep : 2 * (d z₀ hz₀).D.W_F - 6 * wY + 2 < ∑ i ∈ (d z₀ hz₀).D.Az, 2 * (d z₀ hz₀).D.k i := by
    apply fit_load_of_low_gap
    · rw [(d z₀ hz₀).weight]; exact upper
    · rw [(d z₀ hz₀).weight, (d z₀ hz₀).orders, (d z₀ hz₀).fitSet]; exact gap z₀ hz₀
  obtain ⟨r₁, minor⟩ := native_minor_exists' (d z₀ hz₀).D rep
  let pZ := CjZ f.fc r₁ * BjZ f.fc 2 + CjZ f.fc 2 * BjZ f.fc r₁
  let cZ := PjZ f.fc r₁ * BjZ f.fc 2 + PjZ f.fc 2 * BjZ f.fc r₁
  let bZ := PjZ f.fc r₁ * CjZ f.fc 2 + PjZ f.fc 2 * CjZ f.fc r₁
  have map_p (z : K) (hz : z ∈ S) : pZ.map (evalRingHom z) =
      (d z hz).D.Cj r₁ * (d z hz).D.Bj 2 + (d z hz).D.Cj 2 * (d z hz).D.Bj r₁ := by
    simp only [pZ, Polynomial.map_add, Polynomial.map_mul, cmap z hz, bmap z hz]
  have pn : pZ ≠ 0 := fun z => by
    have e := map_p z₀ hz₀; rw [z, Polynomial.map_zero] at e; exact minor e.symm
  have pb (i : ℕ) : (pZ.coeff i).natDegree ≤ 2 * 1902 := by
    unfold pZ; rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_CjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_CjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
  have cb (i : ℕ) : (cZ.coeff i).natDegree ≤ 2 * 1902 := by
    unfold cZ; rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
  have bb (i : ℕ) : (bZ.coeff i).natDegree ≤ 2 * 1902 := by
    unfold bZ; rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_CjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_CjZ_le f.fc cc r₁) i))
  have syz (j : Fin 3) : pZ * PjZ f.fc j + cZ * CjZ f.fc j + bZ * BjZ f.fc j = 0 := by
    have sum := char2_det3_eq_sum' MZ; rw [detZ] at sum
    have h := char2_det3_cofactor_syzygy'
      (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
      (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
      (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [MZ] using sum.symm) r₁ 2
    have pe (i : Fin 3) : (![PjZ f.fc 0, PjZ f.fc 1, PjZ f.fc 2] : Fin 3 → _) i = PjZ f.fc i := by fin_cases i <;> rfl
    have ce (i : Fin 3) : (![CjZ f.fc 0, CjZ f.fc 1, CjZ f.fc 2] : Fin 3 → _) i = CjZ f.fc i := by fin_cases i <;> rfl
    have be (i : Fin 3) : (![BjZ f.fc 0, BjZ f.fc 1, BjZ f.fc 2] : Fin 3 → _) i = BjZ f.fc i := by fin_cases i <;> rfl
    simpa [pZ, cZ, bZ, pe, ce, be] using h j
  let Q := makeEscapeUZ pZ cZ bZ
  let E₀ := S.filter fun z => pZ.map (evalRingHom z) = 0
  have ep : E₀.card ≤ 3804 := card_evalZ_poly_eq_zero_le pZ pn pb S
  refine ⟨Q, E₀, makeEscapeUZ_ne_zero pn, makeEscapeUZ_natDegree_le pZ cZ bZ,
    makeEscapeUZ_degZ_le pb cb bb, ep, ?_⟩
  intro z hz out es
  obtain ⟨p, c, b, pne, _, s, zero⟩ := es
  have pzn : pZ.map (evalRingHom z) ≠ 0 := fun h => out (Finset.mem_filter.mpr ⟨hz, h⟩)
  change triEval (makeEscapeUZ pZ cZ bZ) z (P z) = 0
  rw [triEval_makeEscapeUZ]
  have ms (j : Fin 3) : pZ.map (evalRingHom z) * (d z hz).D.Pj j +
      cZ.map (evalRingHom z) * (d z hz).D.Cj j + bZ.map (evalRingHom z) * (d z hz).D.Bj j = 0 := by
    have h := congrArg (Polynomial.map (evalRingHom z)) (syz j)
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_zero, pmap z hz, cmap z hz, bmap z hz] using h
  have ⟨cp, bp⟩ := syzygy_prop_of_minor_ne_zero' (ms r₁) (ms 2) (s r₁) (s 2) (by rwa [map_p z hz] at pzn)
  have n : p.comp (X ^ 2) ≠ 0 := fun e => pne ((comp_X_sq_eq_zero_iff _).mp e)
  apply mul_left_cancel₀ n; rw [mul_zero]
  have c2 : (pZ.map (evalRingHom z)).comp (X ^ 2) * c.comp (X ^ 2) =
      p.comp (X ^ 2) * (cZ.map (evalRingHom z)).comp (X ^ 2) := by rw [← mul_comp, ← mul_comp, cp]
  have b2 : (pZ.map (evalRingHom z)).comp (X ^ 2) * b.comp (X ^ 2) =
      p.comp (X ^ 2) * (bZ.map (evalRingHom z)).comp (X ^ 2) := by rw [← mul_comp, ← mul_comp, bp]
  have e : p.comp (X ^ 2) * P z + b.comp (X ^ 2) + X * c.comp (X ^ 2) = 0 := by
    rw [← (d z hz).message]; exact zero
  linear_combination (pZ.map (evalRingHom z)).comp (X ^ 2) * e - b2 - X * c2

def LowFits6410 (u : I → K) (P : K[X]) : Prop := (fits u P).card < 1483000

private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner (i : α) : ∑ j ∈ s, (f i - f j) ^ 2 =
      (s.card : ℤ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
    have h1 (j : α) : (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℤ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    rw [show (∑ x ∈ s, 2 * f x) = 2 * ∑ x ∈ s, f x by rw [← Finset.mul_sum]]
    ring
  linarith

theorem high_list_johnson (u : I → K) (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY) (many : ∀ P ∈ S, 1483000 ≤ (fits u P).card) :
    S.card ≤ 3402 := by
  classical
  by_cases h0 : S.card = 0
  · omega
  have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero h0
  let m (i : I) : ℕ := (S.filter fun P => P.eval (BinaryIRSProfile.domain i) = u i).card
  have hsum_m : ∑ i : I, m i = ∑ P ∈ S, (fits u P).card := by
    simp only [m, fits, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hT_ge : 1483000 * S.card ≤ ∑ i : I, m i := by
    rw [hsum_m]
    calc 1483000 * S.card = ∑ _P ∈ S, 1483000 := by simp [Nat.mul_comm]
      _ ≤ ∑ P ∈ S, (fits u P).card := Finset.sum_le_sum many
  have hpair_each (P Q : K[X]) (hP : P ∈ S) (hQ : Q ∈ S) (hne : P ≠ Q) :
      (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i ∧
        Q.eval (BinaryIRSProfile.domain i) = u i).card ≤ wY := by
    have hDne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hDdeg : (P - Q).natDegree ≤ wY :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le (deg P hP) (deg Q hQ))
    let F := Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i ∧
      Q.eval (BinaryIRSProfile.domain i) = u i
    have himg : F.image BinaryIRSProfile.domain ⊆ (P - Q).roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have ⟨hp, hq⟩ := (Finset.mem_filter.mp hi).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hp, hq, sub_self]
    calc F.card = (F.image BinaryIRSProfile.domain).card :=
          (Finset.card_image_of_injective F BinaryIRSProfile.domain.injective).symm
      _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card himg
      _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' _
      _ ≤ wY := hDdeg
  have hpair_sum : ∑ i : I, m i * (m i - 1) ≤ S.card * (S.card - 1) * wY := by
    let offDiag := S.offDiag
    have h1 (i : I) : m i * (m i - 1) =
        (offDiag.filter fun pq => pq.1.eval (BinaryIRSProfile.domain i) = u i ∧
          pq.2.eval (BinaryIRSProfile.domain i) = u i).card := by
      let Fi := S.filter fun P => P.eval (BinaryIRSProfile.domain i) = u i
      have hcard : Fi.offDiag.card = m i * m i - m i := Finset.offDiag_card (s := Fi)
      have heq : Fi.offDiag = offDiag.filter fun pq =>
          pq.1.eval (BinaryIRSProfile.domain i) = u i ∧ pq.2.eval (BinaryIRSProfile.domain i) = u i := by
        ext ⟨P, Q⟩
        simp only [Fi, offDiag, Finset.mem_offDiag, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hP, hp⟩, ⟨hQ, hq⟩, hne⟩; exact ⟨⟨hP, hQ, hne⟩, hp, hq⟩
        · rintro ⟨⟨hP, hQ, hne⟩, hp, hq⟩; exact ⟨⟨hP, hp⟩, ⟨hQ, hq⟩, hne⟩
      rw [← heq, hcard, Nat.mul_sub_one]
    simp_rw [h1]
    have hswap : (∑ i : I, (offDiag.filter fun pq =>
          pq.1.eval (BinaryIRSProfile.domain i) = u i ∧ pq.2.eval (BinaryIRSProfile.domain i) = u i).card) =
        ∑ pq ∈ offDiag, (Finset.univ.filter fun i : I =>
          pq.1.eval (BinaryIRSProfile.domain i) = u i ∧ pq.2.eval (BinaryIRSProfile.domain i) = u i).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ pq ∈ offDiag, (Finset.univ.filter fun i : I =>
            pq.1.eval (BinaryIRSProfile.domain i) = u i ∧ pq.2.eval (BinaryIRSProfile.domain i) = u i).card
        ≤ ∑ _pq ∈ offDiag, wY := Finset.sum_le_sum fun pq hpq => by
          obtain ⟨h1', h2', hne⟩ := Finset.mem_offDiag.mp hpq
          exact hpair_each pq.1 pq.2 h1' h2' hne
      _ = offDiag.card * wY := by simp
      _ = S.card * (S.card - 1) * wY := by rw [Finset.offDiag_card (s := S), Nat.mul_sub_one]
  have hCS : ((∑ i : I, (m i : ℤ)) ^ 2) ≤ (Fintype.card I : ℤ) * ∑ i : I, (m i : ℤ) ^ 2 := by
    simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (Finset.univ : Finset I) (fun i => (m i : ℤ))
  have hsq (i : I) : (m i : ℤ) ^ 2 = ((m i * (m i - 1) : ℕ) : ℤ) + (m i : ℤ) := by
    cases hmi : m i with
    | zero => simp
    | succ k => push_cast; ring
  have hsum_sq : ∑ i : I, (m i : ℤ) ^ 2 =
      ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) + (∑ i : I, (m i : ℤ)) := by
    simp_rw [hsq, Finset.sum_add_distrib, Nat.cast_sum]
  rw [hsum_sq, BinaryIRSProfile.card_index] at hCS
  let T : ℤ := ∑ i : I, (m i : ℤ)
  let L : ℤ := (S.card : ℤ)
  have hCS' : T ^ 2 ≤ 2097152 * (((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) + T) := by
    simpa only [T, Nat.cast_ofNat] using hCS
  have hT_geZ : 1483000 * L ≤ T := by
    have h1 : ((1483000 * S.card : ℕ) : ℤ) ≤ ((∑ i : I, m i : ℕ) : ℤ) := by exact_mod_cast hT_ge
    simpa only [T, L, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using h1
  have hpairZ : ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) ≤ L * (L - 1) * 1048575 := by
    have h1 : ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) ≤ ((S.card * (S.card - 1) * wY : ℕ) : ℤ) := by
      exact_mod_cast hpair_sum
    have hsub : ((S.card - 1 : ℕ) : ℤ) = L - 1 := by dsimp [L]; omega
    have h2 : ((S.card * (S.card - 1) * wY : ℕ) : ℤ) = L * (L - 1) * 1048575 := by
      push_cast [wY]; rw [hsub]
    exact h1.trans_eq h2
  have hLZ : 1 ≤ L := by dsimp [L]; exact_mod_cast hS1
  have hmono : (1483000 * L) ^ 2 - 2097152 * (1483000 * L) ≤ T ^ 2 - 2097152 * T := by
    have hdiff : T ^ 2 - 2097152 * T - ((1483000 * L) ^ 2 - 2097152 * (1483000 * L)) =
        (T - 1483000 * L) * (T + 1483000 * L - 2097152) := by ring
    have hpos1 : 0 ≤ T - 1483000 * L := by linarith only [hT_geZ]
    have hpos2 : 0 ≤ T + 1483000 * L - 2097152 := by linarith only [hT_geZ, hLZ]
    nlinarith only [hdiff, hpos1, hpos2]
  have hquad : (1483000 * L) ^ 2 - 2097152 * (1483000 * L) ≤ 2097152 * (L * (L - 1) * 1048575) := by
    linarith only [hCS', hpairZ, hmono]
  have hfin : L ≤ 3402 := by nlinarith only [hquad, hLZ]
  dsimp [L] at hfin
  exact_mod_cast hfin

theorem small_gap_scalar_6430 (core : JetStabilizedPricing)
    {u : I → K} {F₀ : ContactPoly K} (f : Model u (fun _ => 0) 1)
    (lift : f.F = cLiftZ F₀)
    (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (charge : B6407LabelAlphabet.charge f < 187257)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (many : ∀ P ∈ S, A ≤ (fits u P).card)
    (roots : ∀ P ∈ S, evalContact F₀ P = 0)
    (gap : ∀ P ∈ S, G_val f.WF f.k (fits u P) < (if f.WF < 5534675 then 63401 else 66401))
    (gap49 : 425900 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1 → ∀ P ∈ S, G_val f.WF f.k (fits u P) < ((if 440000 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1 then 39000 else 43100) - (B6407GateOrdinary.count f.k 3 : ℤ)/3))
    (shell : ∀ P ∈ S, LowFits6410 u P) :
    S.card ≤ 5_400_000_000_000 := by
  classical
  have seed : wYZ 1 f.F ≤ 1902 := (scalar_wYZ_le_192 f lift).trans (by decide)
  have ht : mixed 1 f.F < 42 * 1 := (scalar_mixed_le_five f lift).trans_lt (by decide)
  have ht106 : mixed 1 f.F < 106 * 1 := ht.trans_le (by decide)
  by_contra hbig
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 5_400_000_000_001 ≤ S.card by omega)
  let M : ℕ := 6_000_000_000_000_000_000
  have hroomK : T.card * M ≤ Fintype.card K := by rw [hTcard, BF64.card_ext3]; norm_num [M]
  obtain ⟨B, P_map, hBcard, hBconst⟩ := exists_disjoint_blocks T M hroomK
  let Sz : Finset K := T.biUnion B
  let Az : K → Finset I := fun z => fits u (P_map z)
  have hmemT (z : K) (hz : z ∈ Sz) : P_map z ∈ T := by
    obtain ⟨P, hP, hzB⟩ := Finset.mem_biUnion.mp hz; rwa [hBconst P hP z hzB]
  have hmemS (z : K) (hz : z ∈ Sz) : P_map z ∈ S := hTsub (hmemT z hz)
  have hpd (z : K) (hz : z ∈ Sz) : (P_map z).natDegree ≤ wY := deg _ (hmemS z hz)
  have hvan (z : K) (hz : z ∈ Sz) : evalContact (evalZContact f.F z) (P_map z) = 0 := by
    rw [lift, evalZContact_cLiftZ]; exact roots _ (hmemS z hz)
  have hpa (z : K) (hz : z ∈ Sz) : A ≤ (Az z).card := many _ (hmemS z hz)
  have hagree (z : K) (_ : z ∈ Sz) (i : I) :
      i ∈ Az z ↔ (P_map z).eval (BinaryIRSProfile.domain i) = u i + z ^ 1 * 0 := by simp [Az, fits]
  have hgapz (z : K) (hz : z ∈ Sz) : G_val f.WF f.k (Az z) < (if f.WF < 5534675 then 63401 else 66401) := gap _ (hmemS z hz)
  have hlowfit (z : K) (hz : z ∈ Sz) : (Az z).card < 1483000 :=
    shell _ (hmemS z hz)
  obtain ⟨E_ret, hEret_card, hsupply⟩ :=
    retained_supply (Or.inl rfl) f lo hi.le seed (by omega) Sz P_map Az hpd hvan hpa hagree
  let B1 (P : K[X]) : Finset K := B P \ E_ret
  have hS1eq : T.biUnion B1 = Sz \ E_ret := by
    ext z; simp only [B1, Sz, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨P, hP, hzB, hzE⟩; exact ⟨⟨P, hP, hzB⟩, hzE⟩
    · rintro ⟨⟨P, hP, hzB⟩, hzE⟩; exact ⟨P, hP, hzB, hzE⟩
  let bud6410 : ℕ := 5_640_000_000_000_000_000 * 1 - 500_000_000 * 1
  have hB1size (P : K[X]) (hP : P ∈ T) : bud6410 < (B1 P).card := by
    have h1 : (B P).card ≤ (B1 P).card + E_ret.card := Finset.card_le_card_sdiff_add_card
    have h2 := hBcard P hP
    unfold bud6410 M at *; omega
  have lowGap44 (z : K) (hz : z ∈ Sz \ E_ret) : G_val f.WF f.k (Az z) < (if f.WF < 5534675 then 63401 else 66401) :=
    hgapz z (Finset.mem_sdiff.mp hz).1
  rcases gates_or_payment_6430 (Or.inl rfl) f lo hi seed ht.le charge
      (Sz \ E_ret) P_map Az hsupply lowGap44 with paid | ⟨lowGap, window, geometry, derivativeGate, plane⟩
  · rw [← hS1eq] at paid
    have hbudK : bud6410 < Fintype.card K := by rw [BF64.card_ext3]; unfold bud6410; norm_num
    have hbound := scalar_card_of_family_payment hbudK T B1 hB1size P_map
      (fun P hP z hz => hBconst P hP z (Finset.mem_sdiff.mp hz).1) Az paid
    unfold bud6410 at hbound; omega
  · let D (z : K) (hz : z ∈ Sz \ E_ret) := Classical.choice (hsupply z hz)
    obtain ⟨P1, hP1⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have dense (z : K) (hz : z ∈ Sz \ E_ret) :=
      dense_after_gates_6430 (D z hz) derivativeGate (lowGap z hz)
    have hS1big : 5706 < (Sz \ E_ret).card := by
      have hsub : B1 P1 ⊆ Sz \ E_ret := by rw [← hS1eq]; exact Finset.subset_biUnion_of_mem B1 hP1
      have := hB1size P1 hP1; have := Finset.card_le_card hsub; unfold bud6410 at *; omega
    obtain ⟨Q_esc, E₀, hQesc_ne, hQesc_deg, hQesc_H, hE0_card, hEsc_van⟩ :=
      escape_equation_of_large f seed hi (Sz \ E_ret) hS1big P_map Az D geometry.determinant
        lowGap
    obtain ⟨den, ED, red, hED_card, stays⟩ := stable_denominator_small f window.weightCap ht106
    obtain ⟨EJ, hEJ_card, cleanJet⟩ := B6407LowTangent.stable_cubic_jets f ht106.le
    obtain ⟨EM, hEM_card, cleanMid⟩ := stable_middle f ht106.le
    let E_bad : Finset K := E_ret ∪ (ED ∪ (EJ ∪ (EM ∪ E₀)))
    have hEbad_card : E_bad.card ≤ 2_100_000_000 := by
      have h1 := (Finset.card_union_le E_ret _).trans
        (Nat.add_le_add_left ((Finset.card_union_le ED _).trans
          (Nat.add_le_add_left ((Finset.card_union_le EJ _).trans
            (Nat.add_le_add_left (Finset.card_union_le EM E₀) EJ.card)) ED.card)) E_ret.card)
      change E_bad.card ≤ _ at h1; omega
    let E₁ : Finset K := (Sz \ E_ret).filter fun z => triEval Q_esc z (P_map z) = 0
    let T_esc : Finset (K[X]) := T.filter fun P => 3804 < (B P ∩ E₁).card
    have hTesc_le : T_esc.card ≤ 1 := by
      have hsub : T_esc ⊆ T.filter fun P => ∃ Tz : Finset K, 3804 < Tz.card ∧ ∀ z ∈ Tz, triEval Q_esc z P = 0 := by
        intro P hP; obtain ⟨hPT, hcnt⟩ := Finset.mem_filter.mp hP
        refine Finset.mem_filter.mpr ⟨hPT, B P ∩ E₁, hcnt, ?_⟩
        intro z hz; rw [← hBconst P hPT z (Finset.mem_inter.mp hz).1]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
      exact (Finset.card_le_card hsub).trans
        (scalar_card_of_single_Q Q_esc 1 3804 hQesc_ne hQesc_deg hQesc_H (by rw [BF64.card_ext3]; norm_num) T)
    let T' : Finset (K[X]) := T \ T_esc
    have hT'card : 5_400_000_000_000 ≤ T'.card := by
      have h1 := Finset.card_le_card_sdiff_add_card (s := T) (t := T_esc)
      change T.card ≤ T'.card + T_esc.card at h1; omega
    let U_P (P : K[X]) : Finset K := (B P \ E_bad) \ E₁
    let capJet : ℕ := 5_640_000_000_000_000_000 * 1 - 500_000_000 * 1 - escapeReserve 1 - denominatorReserve 1
    have hUP_size (P : K[X]) (hP : P ∈ T') : capJet < (U_P P).card := by
      have hPT : P ∈ T := (Finset.mem_sdiff.mp hP).1
      have hPnot : P ∉ T_esc := (Finset.mem_sdiff.mp hP).2
      have hE1le : (B P ∩ E₁).card ≤ 3804 := by
        by_contra hgt; push Not at hgt; exact hPnot (Finset.mem_filter.mpr ⟨hPT, hgt⟩)
      have hsubB : B P ⊆ U_P P ∪ (E_bad ∪ (B P ∩ E₁)) := by
        intro z hz
        by_cases h1 : z ∈ E_bad
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
        · by_cases h2 : z ∈ E₁
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, h1⟩, h2⟩)
      have hc := (Finset.card_le_card hsubB).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have hb := hBcard P hPT
      unfold capJet escapeReserve denominatorReserve M at *; omega
    let U : Finset K := T'.biUnion U_P
    have hU_sub_S1 : U ⊆ Sz \ E_ret := by
      intro z hz; obtain ⟨P, hP, hzU⟩ := Finset.mem_biUnion.mp hz
      have hPT : P ∈ T := (Finset.mem_sdiff.mp hP).1
      have hzB : z ∈ B P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).1
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPT, hzB⟩, fun h => hzNotBad (Finset.mem_union_left _ h)⟩
    have hU_not_ED (z : K) (hz : z ∈ U) : z ∉ ED := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact fun h => hzNotBad (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have hU_not_EJ (z : K) (hz : z ∈ U) : z ∉ EJ := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact fun h => hzNotBad (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
    have hU_not_EM (z : K) (hz : z ∈ U) : z ∉ EM := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact fun h => hzNotBad (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))))
    have hU_not_E0 (z : K) (hz : z ∈ U) : z ∉ E₀ := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact fun h => hzNotBad (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))))
    have hU_not_E1 (z : K) (hz : z ∈ U) : z ∉ E₁ := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_sdiff.mp hzU).2
    have paidU : FamilyPayment u (fun _ => 0) 1 U P_map Az capJet := by
      apply mergeJet47 core (Or.inl rfl) f window U P_map Az
        (fun z hz => hsupply z (hU_sub_S1 hz))
        (fun z hz => lowGap z (hU_sub_S1 hz))
        ⟨den.natDegree,fun z hz d => stays z (hU_not_ED z hz) (P_map z) (Az z) d⟩ U (Finset.Subset.refl _)
      · rw [Finset.sdiff_self, Finset.card_empty]
        exact Nat.zero_le _
      intro z2 hz2U
      have hz2S1 : z2 ∈ Sz \ E_ret := hU_sub_S1 hz2U
      have hz2Sz : z2 ∈ Sz := (Finset.mem_sdiff.mp hz2S1).1
      let r := D z2 hz2S1
      have rLow := make_low_representative window r (hlowfit z2 hz2Sz) (lowGap z2 hz2S1) (dense z2 hz2S1)
      have dt : 3 * r.D.W_F - 8 * wY + 1 < 2 * (∑ i : I, KerD45Data.detOrd (r.D.k i)) := by
        rw [r.weight, r.orders]; exact geometry.determinant
      have ft : 2 * r.D.W_F - 6 * wY + 2 < ∑ i ∈ r.D.Az, 2 * r.D.k i :=
        fit_load_of_low_gap r.D (r.weight.symm ▸ window.upper)
          (by rw [r.weight, r.orders, r.fitSet]; exact lowGap z2 hz2S1)
      have hnoEsc : ¬EscapeUZero r.D := fun hEsc =>
        hU_not_E1 z2 hz2U (Finset.mem_filter.mpr ⟨hz2S1, hEsc_van z2 hz2S1 (hU_not_E0 z2 hz2U) hEsc⟩)
      obtain ⟨s⟩ := (native_plane_or_escape r.D dt ft).resolve_left hnoEsc
      have cap (i : I) : f.k i ≤ 3 := r.orders ▸ rLow.orderCap i
      have cs := B6407GateOrdinary.same_counts r cap
      have affineLoad : r.D.W_F + 1 - 5 * wY + 2 * (r.D.n0 + r.D.n1) < 471100 := by
        rw [r.weight, cs.1, cs.2.1]; have pl := geometry.plane; norm_num [wY]; omega
      apply labelOr47 r s
      exact core.1 (Or.inl rfl) f window geometry derivativeGate plane
          U P_map Az (fun z hz => hsupply z (hU_sub_S1 hz))
          (fun z hz => lowGap z (hU_sub_S1 hz))
          (fun wide z hz => gap49 wide _ (hmemS z (Finset.mem_sdiff.mp (hU_sub_S1 hz)).1))
          (fun z hz => dense z (hU_sub_S1 hz))
          z2 hz2U r rLow s
          (fun bn => B6407NativePlace.native_wronskian_square_roots bn affineLoad)
          den red (fun z hz d => stays z (hU_not_ED z hz) (P_map z) (Az z) d)
          (cleanJet z2 (hU_not_EJ z2 hz2U)) (cleanMid z2 (hU_not_EM z2 hz2U))
    have hcapK : capJet < Fintype.card K := by
      rw [BF64.card_ext3]; unfold capJet escapeReserve denominatorReserve; norm_num
    have hbound := scalar_card_of_family_payment hcapK T' U_P hUP_size P_map
      (fun P hP z hz => hBconst P (Finset.mem_sdiff.mp hP).1 z
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1) Az paidU
    unfold capJet escapeReserve denominatorReserve at hbound
    omega

end ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
end UnitOfScalarListHelpers6410

-- Source unit ScalarListDeg23_6410.lean
section UnitOfScalarListDeg23_6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree cLiftZ_wdeg
  cLiftZ_sum_kerDBasisPoly wdegBi_ge_natDegree_mul)
open B6407HardScalarResidual (fits)
open BCHKSSubstitutionVanish
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 3: Cubic scalar factor (`d = 3`, `≤ 5_000_000_016`) -/

theorem card_roots_biPoly_le {g : BiPoly K} (hg : g ≠ 0) (T : Finset (Polynomial K))
    (hT : ∀ P ∈ T, g.eval P = 0) : T.card ≤ g.natDegree := by
  have hsub : T ⊆ g.roots.toFinset := fun P hP =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr (hT P hP))
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' g))

private lemma finset_sum_coeff_bi {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

theorem not_irred_kerD2_coeff1_zero {F0 : ContactPoly K}
    (hirr : Irreducible F0) (hD : contactDeriv F0 = 0) (hdeg : F0.natDegree = 2) (hf1 : F0.coeff 1 = 0) :
    False := by
  classical
  have ⟨hf2_d, _, _, _, hf0_d, _⟩ := B6401SmallAlg.kerD2_pde_facts hD (le_of_eq hdeg)
  have hf0_evY : ∀ j, j % 2 = 1 → (F0.coeff 0).coeff j = 0 :=
    (B6401SmallAlg.deriv_eq_zero_iff_even_coeffs (F0.coeff 0)).mp (by rw [hf0_d, hf1, B6401FactorBound.dXBi_zero])
  have hf2_evY : ∀ j, j % 2 = 1 → (F0.coeff 2).coeff j = 0 :=
    (B6401SmallAlg.deriv_eq_zero_iff_even_coeffs (F0.coeff 2)).mp hf2_d
  have hX_ev : ∀ k j i, i % 2 = 1 → (((F0.coeff k).coeff j).coeff i) = 0 := by
    intro k j i hi
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
    · have h0 := congrArg (fun Q : ContactPoly K => ((Q.coeff 0).coeff j).coeff (i - 1)) hD
      rw [coeff_contactDeriv, Polynomial.coeff_zero, Polynomial.coeff_zero, Polynomial.coeff_zero] at h0
      simp only [↓reduceIte, add_zero, coeff_dXBi, Polynomial.coeff_derivative] at h0
      have hi1 : i - 1 + 1 = i := by omega
      have hcast : ((i - 1 : ℕ) : K) + 1 = 1 := by
        have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
        have : ((i - 1 : ℕ) : K) = 0 := by
          rw [show i - 1 = 2 * ((i - 1) / 2) by omega]; push_cast; rw [h2, zero_mul]
        rw [this, zero_add]
      rw [hi1, hcast, mul_one] at h0; exact h0
    · rw [hf1]; simp
    · have h2d := congrArg (fun Q : ContactPoly K => ((Q.coeff 2).coeff j).coeff (i - 1)) hD
      simp only [coeff_contactDeriv, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, show (2 : ℕ) - 1 = 1 by rfl,
        hf1, Polynomial.derivative_zero, add_zero, Polynomial.coeff_zero, coeff_dXBi,
        Polynomial.coeff_derivative] at h2d
      have hi1 : i - 1 + 1 = i := by omega
      have hcast : ((i - 1 : ℕ) : K) + 1 = 1 := by
        have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
        have : ((i - 1 : ℕ) : K) = 0 := by
          rw [show i - 1 = 2 * ((i - 1) / 2) by omega]; push_cast; rw [h2, zero_mul]
        rw [this, zero_add]
      rw [hi1, hcast, mul_one] at h2d; exact h2d
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := F0) (by omega), Polynomial.coeff_zero, Polynomial.coeff_zero]
  have hY_ev : ∀ k j, j % 2 = 1 → (F0.coeff k).coeff j = 0 := by
    intro k j hj
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
    · exact hf0_evY j hj
    · rw [hf1]; simp
    · exact hf2_evY j hj
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := F0) (by omega), Polynomial.coeff_zero]
  have hfrob_surj : Function.Surjective (frobenius K 2) :=
    Finite.surjective_of_injective (frobenius_inj K 2)
  let sqrtF (a : K) : K := Classical.choose (hfrob_surj a)
  have hsqrtF : ∀ a : K, (sqrtF a) ^ 2 = a := fun a => Classical.choose_spec (hfrob_surj a)
  let mkBi (g : BiPoly K) : BiPoly K :=
    ∑ j ∈ Finset.range (g.natDegree / 2 + 1), Polynomial.monomial j
      (∑ i ∈ Finset.range ((g.coeff (2 * j)).natDegree / 2 + 1),
        Polynomial.monomial i (sqrtF ((g.coeff (2 * j)).coeff (2 * i))))
  have hmkBi_sq : ∀ g : BiPoly K,
      (∀ j, j % 2 = 1 → g.coeff j = 0) → (∀ j i, i % 2 = 1 → (g.coeff j).coeff i = 0) →
      (mkBi g) ^ 2 = g := by
    intro g hgY hgX
    dsimp only [mkBi]
    rw [sum_pow_char 2]
    apply Polynomial.ext; intro j; apply Polynomial.ext; intro i
    rw [finset_sum_coeff_bi, finset_sum_coeff_bi]
    by_cases hj : j % 2 = 0
    · by_cases hj_le : j / 2 < g.natDegree / 2 + 1
      · rw [Finset.sum_eq_single (j / 2)]
        · rw [sq, Polynomial.monomial_mul_monomial, ← sq, sum_pow_char 2, show j / 2 + j / 2 = j by omega,
            Polynomial.coeff_monomial_same, finset_sum_coeff_bi, show 2 * (j / 2) = j by omega]
          by_cases hi : i % 2 = 0
          · by_cases hi_le : i / 2 < (g.coeff j).natDegree / 2 + 1
            · rw [Finset.sum_eq_single (i / 2)]
              · rw [sq, Polynomial.monomial_mul_monomial, ← sq, hsqrtF, show i / 2 + i / 2 = i by omega,
                  show 2 * (i / 2) = i by omega, Polynomial.coeff_monomial_same]
              · intro i' _ hne
                rw [sq, Polynomial.monomial_mul_monomial]
                simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (show i' + i' ≠ i by omega)]
              · intro h; exact absurd (Finset.mem_range.mpr hi_le) h
            · rw [Finset.sum_eq_zero]
              · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              · intro i' hi'; rw [sq, Polynomial.monomial_mul_monomial]
                simp only [Polynomial.coeff_monomial, Finsupp.single_apply,
                  if_neg (show i' + i' ≠ i by have := Finset.mem_range.mp hi'; omega)]
          · rw [Finset.sum_eq_zero, hgX j i (by omega)]
            intro i' _; rw [sq, Polynomial.monomial_mul_monomial]
            simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (show i' + i' ≠ i by omega)]
        · intro j' _ hne
          rw [sq, Polynomial.monomial_mul_monomial]
          simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (show j' + j' ≠ j by omega), Polynomial.coeff_zero]
        · intro h; exact absurd (Finset.mem_range.mpr hj_le) h
      · rw [Finset.sum_eq_zero]
        · symm; rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), Polynomial.coeff_zero]
        · intro j' hj'; rw [sq, Polynomial.monomial_mul_monomial]
          simp only [Polynomial.coeff_monomial, Finsupp.single_apply,
            if_neg (show j' + j' ≠ j by have := Finset.mem_range.mp hj'; omega), Polynomial.coeff_zero]
    · rw [Finset.sum_eq_zero, hgY j (by omega), Polynomial.coeff_zero]
      intro j' _; rw [sq, Polynomial.monomial_mul_monomial]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (show j' + j' ≠ j by omega), Polynomial.coeff_zero]
  let H0 : ContactPoly K := Polynomial.C (mkBi (F0.coeff 0)) + Polynomial.C (mkBi (F0.coeff 2)) * Polynomial.X
  have hH0_sq : H0 ^ 2 = F0 := by
    have h2C : (2 : ContactPoly K) = 0 := CharTwo.two_eq_zero
    have hsq : H0 ^ 2 = Polynomial.C ((mkBi (F0.coeff 0)) ^ 2) + Polynomial.C ((mkBi (F0.coeff 2)) ^ 2) * Polynomial.X ^ 2 := by
      dsimp only [H0]; rw [map_pow, map_pow]
      linear_combination (Polynomial.C (mkBi (F0.coeff 0)) * Polynomial.C (mkBi (F0.coeff 2)) * Polynomial.X) * h2C
    rw [hsq, hmkBi_sq (F0.coeff 0) (hY_ev 0) (hX_ev 0), hmkBi_sq (F0.coeff 2) (hY_ev 2) (hX_ev 2)]
    apply Polynomial.ext; intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
    · simp [Polynomial.coeff_C_mul_X_pow]
    · simp [hf1, Polynomial.coeff_C_mul_X_pow]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), zero_add,
        Polynomial.coeff_C_mul_X_pow, if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (p := F0) (by omega)]
  have hH0_deg : H0.natDegree = 1 := by
    have hH0_ne : H0 ≠ 0 := fun h0 => hirr.ne_zero (by rw [← hH0_sq, h0, zero_pow (by norm_num)])
    have h1 := Polynomial.natDegree_mul hH0_ne hH0_ne
    rw [← sq, hH0_sq, hdeg] at h1; omega
  rcases hirr.isUnit_or_isUnit (by rw [← hH0_sq, sq] : F0 = H0 * H0) with hu | hu <;>
    exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by omega)

private theorem scalar_wYZ1_le_194 {W s : ℕ} (hW : W ≤ 20705733)
    (F₀ : ContactPoly K) (hD : contactDeriv F₀ = 0) (hdeg : F₀.natDegree ≤ s) (hw : wdeg wY F₀ ≤ W) :
    wYZ 1 (cLiftZ F₀) ≤ 194 := by
  obtain ⟨f_coord, hF0_eq, _⟩ :=
    (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W) (s := s) (by decide) F₀).mp ⟨hD, hdeg, hw⟩
  let fc : KerDIdx wY W s → K[X] := fun e => Polynomial.C (f_coord e)
  have hF : cLiftZ F₀ = ∑ e, cC (fc e) * kerDBasisPoly e.1 := by
    rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
  rw [hF]
  apply wYZ_sum_kerDBasisPoly_le (by decide : 0 < wY) fc
  intro e _
  have grade := B6402Moments.global_grade_le wY W s (by decide) e
  unfold B6402SeedCoordinates.grade at grade
  have room : W / (wY - 1) ≤ 194 := (Nat.div_le_div_right hW).trans (by decide : 20705733 / (wY - 1) ≤ 194)
  simp only [fc, Polynomial.natDegree_C, zero_add, one_mul]
  clear * - grade room
  omega

theorem cubic_scalar_6410 (u : I → K) (F₀ : ContactPoly K)
    (hirr : Irreducible F₀) (hD : contactDeriv F₀ = 0)
    (hdeg : F₀.natDegree = 3) (hW : wdeg wY F₀ ≤ 20705733)
    (T : Finset (K[X]))
    (hT : ∀ P ∈ T, P.natDegree ≤ wY ∧ A ≤ (fits u P).card ∧ evalContact F₀ P = 0) :
    T.card ≤ 5_000_000_016 := by
  classical
  let W := wdeg wY F₀
  let f3 := F₀.coeff 3
  have hf3 : f3 ≠ 0 := by
    have h1 : f3 = F₀.leadingCoeff := by dsimp only [f3]; rw [← hdeg, Polynomial.coeff_natDegree]
    rw [h1]; exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hf3_deriv : f3.derivative = 0 := by
    have h := congrArg (fun p : ContactPoly K => p.coeff 4) hD
    rw [coeff_contactDeriv, Polynomial.coeff_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := F₀) (by omega)] at h
    simpa [f3, B6401FactorBound.dXBi_zero] using h
  obtain ⟨b, hb⟩ := B6410KerD3Orders.even_natDegree_of_derivative_zero (R := Polynomial K) hf3 hf3_deriv
  have hdb : f3.natDegree = 2 * b := by omega
  have hweight := B6401PointSurplus.wdegBi_coeff_le_of_wdeg (W := W) (le_refl (wdeg wY F₀)) 3 hf3
  have hY := wdegBi_ge_natDegree_mul wY f3 hf3
  have hw : wY = 1048575 := rfl
  have hlo : (3 + 2 * b) * wY - 3 ≤ W := by
    dsimp only [f3] at hY hdb
    rw [hw] at hweight hY ⊢; rw [hdb] at hY; omega
  have hb8 : b ≤ 8 := by change W ≤ 20705733 at hW; rw [hw] at hlo; omega
  have hdeg3 : f3.natDegree ≤ 16 := by omega
  let Tf3 := T.filter fun P => f3.eval P = 0
  let clean := T.filter fun P => f3.eval P ≠ 0
  have hTf3 : Tf3.card ≤ 16 :=
    (card_roots_biPoly_le hf3 Tf3 (fun P hP => (Finset.mem_filter.mp hP).2)).trans hdeg3
  have hclean : clean.card ≤ 5_000_000_000 := by
    by_cases hnon : clean.Nonempty
    · obtain ⟨P₀, hP₀⟩ := hnon
      obtain ⟨hP₀T, hP₀ne⟩ := Finset.mem_filter.mp hP₀
      obtain ⟨f_coord, hF0_eq, _⟩ :=
        (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W) (s := 3) (by decide) F₀).mp ⟨hD, hdeg.le, le_rfl⟩
      let fc : KerDIdx wY W 3 → K[X] := fun e => Polynomial.C (f_coord e)
      let F : ContactPoly K[X] := cLiftZ F₀
      have hF : F = ∑ e, cC (fc e) * kerDBasisPoly e.1 := by
        rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
      have hirrF : Irreducible F := B6402ScalarLift.irreducible F₀ hirr
      have hDF : F.natDegree = 3 := (cLiftZ_natDegree F₀).trans hdeg
      have hWF : wdeg wY F = W := cLiftZ_wdeg
      have hZ : wYZ 1 F ≤ 349 := (scalar_wYZ1_le_194 hW F₀ hD hdeg.le le_rfl).trans (by decide)
      let L (i : I) := ∑ e, locC (fc e) *
        kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u (fun _ => 0) 1 i) e.1
      have hL (i : I) : L i ≠ 0 := B6401PointSurplus.localShift_ne_zero _ _ fc (hF ▸ hirrF.ne_zero)
      let k (i : I) := B6401PointSurplus.exactTwOrd (L i)
      have hk (i : I) : twOrdGE (L i) (k i) ∧ ∃ p q, p + q = k i ∧ twCoeff (L i) p q ≠ 0 :=
        ⟨B6401PointSurplus.twOrdGE_exactTwOrd (hL i), B6401PointSurplus.exists_twCoeff_exactTwOrd (hL i)⟩
      have hFz : f3 = (∑ e : KerDIdx wY W 3, cC ((fc e).eval 0) * kerDBasisPoly e.1).coeff 3 := by
        simp only [f3, fc, Polynomial.eval_C, ← hF0_eq]
      have hloc (i : I) := B6401PointSurplus.twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u (fun _ => 0) 1 i) fc 0 (hk i).1
      have hwt : wdegBi wY f3 ≤ W - 3 * (wY - 1) := Nat.le_sub_of_add_le hweight
      have hm := B6401KerD2.sum_biMultGE_eval_le BinaryIRSProfile.domain Finset.univ wY _ f3 P₀
        (fun i => if i ∈ fits u P₀ then B6410KerD3Orders.cubicMultiplicity (k i) else if b < k i then 1 else 0) (hT P₀ hP₀T).1 hwt hP₀ne (by
          intro i _
          by_cases hi : i ∈ fits u P₀
          · rw [if_pos hi, show P₀.eval (BinaryIRSProfile.domain i) = u i from (Finset.mem_filter.mp hi).2, hFz]
            exact B6410KerD3Orders.cubic_biMultGE (by decide) _ _ _ (by simpa [eval_linePow] using hloc i)
          · rw [if_neg hi]
            exact B6410KerD3Orders.cubicMiss45 (by decide) _ _ _ _ (hloc i) hFz hdb)
      have hdlc : f3.leadingCoeff.natDegree ≤ W - 3 * (wY - 1) - 2 * b * wY := by
        have hx := (wdegBi_le_iff _ _ _).mp hwt f3.natDegree f3.leadingCoeff.natDegree
          (by rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
              exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf3))
        rw [hdb] at hx; omega
      have hlead := B6401KerD2.sum_ord_univariate_le BinaryIRSProfile.domain Finset.univ f3.leadingCoeff
        (Polynomial.leadingCoeff_ne_zero.mpr hf3) (fun i => B6410KerD3Orders.leadingMultiplicity b (k i)) (by
          intro i _
          exact B6410KerD3Orders.leadingCoeff_pow_dvd (by decide) _ _ _ (by simpa [eval_linePow] using hloc i) hFz hdb)
      obtain ⟨c, hc, hcb, hcl, hcu⟩ := B6410CubicCase.interval_cover b W hb8 hlo hW
      obtain ⟨t, ht, hs⟩ := B6410CubicCase.exists_ticket c hc k (fits u P₀) BinaryIRSProfile.card_index (hT P₀ hP₀T).2.1
        (by rw [hcb]; exact hm.trans (Nat.sub_le_sub_right hcu _)) (by
          rw [hcb]
          exact hlead.trans (hdlc.trans (Nat.sub_le_sub_right (Nat.sub_le_sub_right hcu _) _)))
      have ht' := List.all_eq_true.mp hc.1 t ht
      have ht_valid := ht'
      unfold B6410CubicCase.Ticket.valid at ht_valid
      obtain ⟨hm_pos, hdeg_t, hH_t, hwidth_t, hcap_t⟩ := of_decide_eq_true ht_valid
      have hN : Fintype.card I = N := BinaryIRSProfile.card_index
      have hsur := B6410CubicCase.quotient_surplus t ht' hcl hN hs
      let k' (i : I) := min (k i) t.m
      have hex : ∀ i : I,
          let Li := ∑ e, locC (fc e) *
            kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u (fun _ => 0) 1 i) e.1
          k' i ≤ t.m ∧ (k' i < t.m → twOrdGE Li (k' i) ∧ ∃ p q, p + q = k' i ∧ twCoeff Li p q ≠ 0) := by
        intro i; refine ⟨min_le_right _ _, fun h => ?_⟩
        have he : k' i = k i := by dsimp [k'] at *; omega
        simpa only [he] using hk i
      rw [← hN] at hsur
      obtain ⟨G, hGne, _, hGdeg, hGW, _, hGZ, hndvd, hGvan, _⟩ :=
        B6401QuotBridge.exists_quotient_contact_interpolant_wtd_any
          (dy := 1) (d := 3) (D_ZF := 349) (W_F := W)
          (m := t.m) (W := t.weight) (s := t.s) (D_Z' := t.height)
          BinaryIRSProfile.domain (linePow u (fun _ => 0) 1) (by decide) hdeg_t hH_t
          (by simpa using hwidth_t) (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1)
          fc (hF ▸ hZ) (hF ▸ hirrF.ne_zero) (hF ▸ hDF) (hF ▸ hWF) k' hex (by simpa using hsur)
      let Φ := Polynomial.resultant F G 3 t.s
      have hΦ : Φ ≠ 0 := resultant_ne_zero_of_not_dvd F G 3 t.s
        (B6401Main.irreducible_liftCRat_of_irred hirrF (by omega)) hDF (by decide) hGdeg hGne
        (fun hdvd => hndvd (by rwa [← hF]))
      have hWmin : 3 * (wY - 1) ≤ W := by rw [hw] at hlo ⊢; omega
      have hΦW := weightedSupportDegree_resultant_le F G wY W t.weight 3 t.s hWF.le hGW hWmin
      have hB : Φ.natDegree ≤ t.degree c.upper := by
        apply (natDegree_le_weightedSupportDegree_div Φ wY (by decide)).trans
        apply Nat.div_le_div_right
        exact hΦW.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.s (Nat.sub_le_sub_right hcu _)) _)
      have hHZ : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ t.resultantHeight :=
        degZ_resultant_le F G 3 t.s 349 t.height (natDegree_Z_le_of_wYZ hZ) hGZ
      have hH_le : t.resultantHeight ≤ B6410CubicCase.quotCap := by
        exact_mod_cast (le_max_left (t.resultantHeight : ℚ) _).trans hcap_t
      have hdeg_le : t.degree c.upper ≤ 5_000_000_000 := by
        rcases Nat.eq_zero_or_pos (t.degree c.upper) with h0 | hpos
        · omega
        · have h1 : ((1048576 * t.degree c.upper : ℕ) : ℚ) ≤ (B6410CubicCase.quotCap : ℚ) := by
            have hge := arklibBoundPowQ_one_ge (deg := t.degree c.upper) (height := t.resultantHeight) hpos
            have heq : arklibBoundPowQ 1 (t.degree c.upper) t.resultantHeight =
                B6410CubicCase.arklibBoundPowQ 1 (t.degree c.upper) t.resultantHeight := rfl
            rw [heq] at hge
            exact hge.trans ((le_max_right _ _).trans hcap_t)
          have h2 : 1048576 * t.degree c.upper ≤ B6410CubicCase.quotCap := by exact_mod_cast h1
          unfold B6410CubicCase.quotCap at h2; omega
      have hroom : (∅ : Finset K).card + t.resultantHeight < Fintype.card K := by
        rw [Finset.card_empty, zero_add, BF64.card_ext3]
        exact hH_le.trans_lt (by unfold B6410CubicCase.quotCap; norm_num)
      have hΦvan : ∀ z ∉ (∅ : Finset K), ∀ P ∈ clean, triEval Φ z P = 0 := by
        intro z _ P hP
        have hPT := (Finset.mem_filter.mp hP).1
        have hFP : evalContact (evalZContact F z) P = 0 := by
          rw [evalZContact_cLiftZ]; exact (hT P hPT).2.2
        have onG : evalContact (evalZContact G z) P = 0 := by
          apply hGvan A
            (by unfold B6410CubicCase.Ticket.weight B6410CubicCase.A A
                have hpos : 1 ≤ 2 * 1478981 * t.m := Nat.le_trans (by decide) (Nat.mul_le_mul_left _ hm_pos)
                omega)
            z P (hT P hPT).1 (fits u P) (hT P hPT).2.1
          · intro i hi; rw [eval_linePow]; simpa using (Finset.mem_filter.mp hi).2
          · exact hF ▸ hFP
        exact triEval_resultant_eq_zero F G 3 t.s hDF.le hGdeg (by omega) z P hFP onG
      exact (B6402ScalarEquation.count Φ hΦ t.resultantHeight hHZ ∅ hroom clean hΦvan).trans (hB.trans hdeg_le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hnon, Finset.card_empty]; omega
  have hcov : T ⊆ clean ∪ Tf3 := by
    intro P hP
    by_cases h0 : f3.eval P = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, h0⟩)
  have htot := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hclean hTf3))
  omega

/-! ### Part 4: Quadratic scalar factor (`d = 2`, `≤ 1_500_000_000_050`) -/

private theorem scalar_of_recovery_equation
    {u : I → K} {F₀ : ContactPoly K} (model : B6407WeightedQuadratic.Model u (fun _ => 0))
    (lift : model.F = cLiftZ F₀) {bound H : ℕ}
    (room : H < Fintype.card K) (priced : bound ≤ 99950)
    (equation : ∃ R : BiPoly (Polynomial K), R ≠ 0 ∧ R.natDegree ≤ bound ∧
      (∀ j a, ((R.coeff j).coeff a).natDegree ≤ H) ∧
      ∀ (z : K) (P : K[X]) (U : Finset I), P.natDegree ≤ wY → A ≤ U.card →
        (∀ i ∈ U, P.eval (BinaryIRSProfile.domain i) = u i + z * 0) →
        evalContact (evalZContact model.F z) P = 0 →
        triEval (model.F.coeff 1) z P ≠ 0 → triEval R z P = 0)
    (T : Finset (K[X]))
    (hP : ∀ P ∈ T, P.natDegree ≤ wY)
    (hmany : ∀ P ∈ T, A ≤ (fits u P).card)
    (hvan : ∀ P ∈ T, evalContact F₀ P = 0)
    (hnonzero : ∀ P ∈ T, (F₀.coeff 1).eval P ≠ 0) :
    T.card ≤ 99950 := by
  obtain ⟨R, ne, rb, cap, zero⟩ := equation
  have hroom : (∅ : Finset K).card + H < Fintype.card K := by simpa using room
  have hRvan : ∀ z ∉ (∅ : Finset K), ∀ P ∈ T, triEval R z P = 0 := by
    intro z _ P hPT
    have hv : evalContact (evalZContact model.F z) P = 0 := by
      rw [lift, evalZContact_cLiftZ]; exact hvan P hPT
    have hnz : triEval (model.F.coeff 1) z P ≠ 0 := by
      rw [lift]
      have hc := congrArg (fun q : ContactPoly K => q.coeff 1) (evalZContact_cLiftZ F₀ z)
      simp only [evalZContact, Polynomial.coeff_map, Polynomial.coe_mapRingHom] at hc
      change (((cLiftZ F₀).coeff 1).map (Polynomial.mapRingHom (evalRingHom z))).eval P ≠ 0
      rw [hc]
      exact hnonzero P hPT
    exact zero z P (fits u P) (hP P hPT) (hmany P hPT)
      (fun i hi => by simpa using (Finset.mem_filter.mp hi).2) hv hnz
  exact (B6402ScalarEquation.count R ne H cap ∅ hroom T hRvan).trans (rb.trans priced)

private lemma mapC_kerDLocalPoly (x0 y0 : K) (e : ℕ × ℕ × ℕ × ℕ) :
    (kerDLocalPoly x0 y0 e).map (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C)) =
      kerDLocalPoly (Polynomial.C x0) (Polynomial.C y0) e := by
  let ψ : LocalPoly K →+* LocalPoly (Polynomial K) :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C : K →+* Polynomial K)))
  change ψ (kerDLocalPoly x0 y0 e) = kerDLocalPoly (Polynomial.C x0) (Polynomial.C y0) e
  have hC : ∀ a : K, ψ (locC a) = locC (Polynomial.C a) := fun a => by unfold ψ locC; simp [Polynomial.map_C]
  have hR : ψ locR = locR := by unfold ψ locR; simp [Polynomial.map_C, Polynomial.map_X]
  have hW : ψ locW = locW := by unfold ψ locW; simp [Polynomial.map_C, Polynomial.map_X]
  have hT : ψ locT = locT := by unfold ψ locT; simp [Polynomial.map_X]
  have hU : ψ localU = localU := by unfold localU; rw [map_add, map_pow, map_mul, map_pow, hW, hT, hR]
  unfold kerDLocalPoly
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    map_add, map_add, map_mul, map_add, map_add,
    hR, hW, hT, hU, hC, hC, hC, hC, map_pow, map_pow]

theorem htw_lift_const {W_F d : ℕ} (u : I → K) (fc : KerDIdx wY W_F d → K) (i : I) (r : ℕ) :
    (twOrdGE (∑ e : KerDIdx wY W_F d, locC (fc e) * kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1) r →
     twOrdGE (∑ e : KerDIdx wY W_F d, locC (Polynomial.C (fc e)) *
       kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1) r) ∧
    ((∃ p q, p + q = r ∧ twCoeff (∑ e : KerDIdx wY W_F d, locC (fc e) *
        kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1) p q ≠ 0) →
     (∃ p q, p + q = r ∧ twCoeff (∑ e : KerDIdx wY W_F d, locC (Polynomial.C (fc e)) *
        kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1) p q ≠ 0)) := by
  have hlocal_lift :
      (∑ e : KerDIdx wY W_F d, locC (Polynomial.C (fc e)) *
        kerDLocalPoly (Polynomial.C (BinaryIRSProfile.domain i)) (Polynomial.C (u i)) e.1) =
      (∑ e : KerDIdx wY W_F d, locC (fc e) * kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1).map
        (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C)) := by
    let ψ : LocalPoly K →+* LocalPoly (Polynomial K) :=
      Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C : K →+* Polynomial K)))
    change _ = ψ _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [map_mul]
    exact congrArg₂ (· * ·) (by unfold ψ locC; simp [Polynomial.map_C])
      (mapC_kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1).symm
  rw [hlocal_lift]
  constructor
  · intro h p q hpq
    simp only [twCoeff, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    change Polynomial.map Polynomial.C (twCoeff _ p q) = 0
    rw [h p q hpq, Polynomial.map_zero]
  · rintro ⟨p, q, hpq, hne⟩
    refine ⟨p, q, hpq, ?_⟩
    simp only [twCoeff, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    exact (Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr hne

theorem quadratic_scalar_6410 (u : I → K) (F₀ : ContactPoly K)
    (hirr : Irreducible F₀) (hD : contactDeriv F₀ = 0)
    (hdeg : F₀.natDegree = 2) (hW : wdeg wY F₀ ≤ 20705733)
    (T : Finset (K[X]))
    (hT : ∀ P ∈ T, P.natDegree ≤ wY ∧ A ≤ (fits u P).card ∧ evalContact F₀ P = 0) :
    T.card ≤ 1_500_000_000_050 := by
  classical
  let W_F := wdeg wY F₀
  have hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ B6410CertsT1T2.cMax := by
    rw [div_le_iff₀ (by decide : (0 : ℚ) < wY)]
    have h : (W_F : ℚ) ≤ 20705733 := by exact_mod_cast hW
    norm_num [wY, B6410CertsT1T2.cMax]; linarith
  by_cases hf1 : F₀.coeff 1 = 0
  · exact False.elim (not_irred_kerD2_coeff1_zero hirr hD hdeg hf1)
  · obtain ⟨f_coord, hF0_eq, _⟩ :=
      (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W_F) (s := 2) (by norm_num [wY]) F₀).mp ⟨hD, le_of_eq hdeg, le_rfl⟩
    have hf2_ne : F₀.coeff 2 ≠ 0 := by
      rw [← hdeg, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    have hWF_lo : 2 * (wY - 1) ≤ W_F :=
      (Nat.le_add_left _ _).trans (B6401PointSurplus.wdegBi_coeff_le_of_wdeg (le_rfl : wdeg wY F₀ ≤ W_F) 2 hf2_ne)
    have hd1_le25 : (F₀.coeff 1).natDegree ≤ 25 := by
      have hw1 := B6401PointSurplus.wdegBi_le_of_wdeg_coeff hW 1
      have h1 := wdegBi_ge_natDegree_mul wY (F₀.coeff 1) hf1
      have hle := h1.trans hw1
      have hw : wY = 1048575 := rfl; rw [hw] at hle; omega
    have hd2_le25 : (F₀.coeff 2).natDegree ≤ 25 := by
      have hw2 := B6401PointSurplus.wdegBi_le_of_wdeg_coeff hW 2
      have h1 := wdegBi_ge_natDegree_mul wY (F₀.coeff 2) hf2_ne
      have hle := h1.trans hw2
      have hw : wY = 1048575 := rfl; rw [hw] at hle; omega
    let TF1 := T.filter fun P => (F₀.coeff 1).eval P = 0
    let TF2 := T.filter fun P => (F₀.coeff 2).eval P = 0
    let TF_cl := T.filter fun P => (F₀.coeff 1).eval P ≠ 0 ∧ (F₀.coeff 2).eval P ≠ 0
    have hTF1 : TF1.card ≤ 25 := (card_roots_biPoly_le hf1 TF1 (fun P hP => (Finset.mem_filter.mp hP).2)).trans hd1_le25
    have hTF2 : TF2.card ≤ 25 := (card_roots_biPoly_le hf2_ne TF2 (fun P hP => (Finset.mem_filter.mp hP).2)).trans hd2_le25
    have hTF_split : T.card ≤ TF_cl.card + 50 := by
      have hsub : T ⊆ TF_cl ∪ (TF1 ∪ TF2) := by
        intro P hP; simp only [Finset.mem_union, TF_cl, TF1, TF2, Finset.mem_filter]
        by_cases h1 : (F₀.coeff 1).eval P = 0
        · exact Or.inr (Or.inl ⟨hP, h1⟩)
        · by_cases h2 : (F₀.coeff 2).eval P = 0
          · exact Or.inr (Or.inr ⟨hP, h2⟩)
          · exact Or.inl ⟨hP, h1, h2⟩
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
    have htw_lift := fun fc i r => htw_lift_const (W_F := W_F) (d := 2) u fc i r
    have hdeg_lift : (cLiftZ F₀).natDegree = F₀.natDegree := cLiftZ_natDegree F₀
    have hirr_rat := B6401Main.irreducible_liftCRat_of_irred (B6402ScalarLift.irreducible F₀ hirr) (by rw [hdeg_lift]; omega)
    have hwdeg_lift : wdeg wY (cLiftZ F₀) = W_F := cLiftZ_wdeg
    have hcl_card : TF_cl.card ≤ 1_500_000_000_000 := by
      by_cases hemp : TF_cl.Nonempty
      · obtain ⟨P₀, hP₀⟩ := hemp
        obtain ⟨hP₀T, hP₀1, hP₀2⟩ := Finset.mem_filter.mp hP₀
        let Loc (i : I) : LocalPoly K :=
          ∑ e : KerDIdx wY W_F 2, locC (f_coord e) * kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1
        have hLoc_ne : ∀ i : I, Loc i ≠ 0 := fun i =>
          B6401PointSurplus.localShift_ne_zero (BinaryIRSProfile.domain i) (u i) f_coord (hF0_eq ▸ hirr.ne_zero)
        let k : I → ℕ := fun i => B6401PointSurplus.exactTwOrd (Loc i)
        have hvan : ∀ i, twOrdGE (Loc i) (k i) := fun i => B6401PointSurplus.twOrdGE_exactTwOrd (hLoc_ne i)
        have hcop_all : ∀ p : Polynomial (RatFunc K),
            p ∣ (F₀.coeff 0).map (algebraMap (Polynomial K) (RatFunc K)) →
            p ∣ (F₀.coeff 1).map (algebraMap (Polynomial K) (RatFunc K)) →
            p ∣ (F₀.coeff 2).map (algebraMap (Polynomial K) (RatFunc K)) →
            IsUnit p := fun p hp0 hp1 hp2 =>
          B6401PointSurplus.no_common_irred_factor_of_irred hirr (by omega) p fun k' => by
            rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ 3 ≤ k' by omega) with rfl | rfl | rfl | hk3
            · exact hp0
            · exact hp1
            · exact hp2
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.map_zero]; exact dvd_zero _
        rcases B6410QuadraticCase.t23_surplus_of_point f_coord u k hvan P₀ (hT P₀ hP₀T).1 (fits u P₀)
            (hT P₀ hP₀T).2.1 (fun i hi => (Finset.mem_filter.mp hi).2)
            (by rw [← hF0_eq]; exact hf1) (by rw [← hF0_eq]; exact hf2_ne)
            (by rw [← hF0_eq]; exact hP₀1) (by rw [← hF0_eq]; exact hP₀2)
            hWF_hi (by rw [← hF0_eq]; exact hcop_all) with ordinary | recovery
        · obtain ⟨m, s, cHiNum, cHiDen, δN, δD, hm, hs, hcHiD, hδN, hδD, hc_hi, hsurp, hchk⟩ := ordinary
          have hlift_eq : ∑ e : KerDIdx wY W_F 2, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1 = cLiftZ F₀ := by
            rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
          have hpos : (0 : ℚ) < (δN : ℚ) / (δD : ℚ) := div_pos (by exact_mod_cast hδN) (by exact_mod_cast hδD)
          exact card_le_of_degZ_zero_surplus_6410 u hchk (by omega) hs hm hcHiD hWF_lo hc_hi f_coord
            (by rw [hlift_eq]; exact hirr_rat) (by rw [hlift_eq, hdeg_lift, hdeg])
            (by rw [hlift_eq, hwdeg_lift]) k
            (fun i => ⟨(htw_lift f_coord i (k i)).1 (hvan i), fun _ =>
              (htw_lift f_coord i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i))⟩)
            (hpos.trans hsurp) TF_cl (fun P hP => by
              have hPT := (Finset.mem_filter.mp hP).1
              exact ⟨(hT P hPT).1, (hT P hPT).2.1, by rw [← hF0_eq]; exact (hT P hPT).2.2⟩)
        · let F := cLiftZ F₀
          let fc (e : KerDIdx wY W_F 2) := Polynomial.C (f_coord e)
          have eq : F = ∑ e, cC (fc e) * kerDBasisPoly e.1 := by
            rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
          have inv : contactDeriv F = 0 := by
            apply ((mem_kerD_iff_exists_unique_coords (wY := wY) (W := W_F) (s := 2) (by decide) F).mpr ?_).1
            refine ⟨fc, eq, ?_⟩
            intro c hc; funext i
            rw [← B6402SeedCoordinates.coord_sum (by decide : 0 < wY) c i, ← hc, eq,
              B6402SeedCoordinates.coord_sum (by decide : 0 < wY)]
          have sd : F.natDegree = 2 := hdeg_lift.trans hdeg
          have inputSeed : wYZ 1 F ≤ 194 := scalar_wYZ1_le_194 hW F₀ hD hdeg.le le_rfl
          have seed : mixed 1 F ≤ 196 := by
            apply (B6402MixedDegree.at_most_input 1 F).trans
            rw [sd, one_mul]; omega
          have line (i : I) : linePow u (fun _ => 0) 1 i = Polynomial.C (u i) := by simp [linePow]
          let model : B6407WeightedQuadratic.Model u (fun _ => 0) := {
            WF := W_F, fc := fc, F := F, eq := eq, weight := hwdeg_lift, slope := sd, invariant := inv,
            irreducible := B6402ScalarLift.irreducible F₀ hirr, lifted := hirr_rat, k := k,
            ord := fun i => by simpa only [line, B6402PrimarySystem.localized, fc] using (htw_lift f_coord i (k i)).1 (hvan i),
            exactOrd := fun i => by simpa only [line, B6402PrimarySystem.localized, fc] using
              (htw_lift f_coord i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i)),
            lower := hWF_lo }
          have count := fun {bound H} room priced equation =>
            scalar_of_recovery_equation model rfl (bound := bound) (H := H) room priced equation
              TF_cl (fun P hP => (hT P (Finset.mem_filter.mp hP).1).1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.2)
              (fun P hP => (Finset.mem_filter.mp hP).2.1)
          have seedRoom : mixed 1 model.F ≤ 351 := seed.trans (by decide)
          have tiny : TF_cl.card ≤ 99950 := by
            rcases recovery with ⟨d2, dg, d1, ds, mode, l, uq, cover, rr, g, lo, hi, gl, gu, prof⟩ |
              ⟨lo, hi, prof⟩
            · obtain ⟨p, ok, price, rfl, rfl, rfl, rfl, rfl, low, high⟩ := cover _ lo hi
              exact count (by rw [BF64.card_ext3]; exact price.2.2) price.2.1
                (B6410TiltedT3.from_plan model seedRoom p ok rr (fits u P₀) g low high gl gu prof)
            · rcases le_total ((W_F : ℚ) / wY) (12 / 5) with cut0 | cut0
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector0.t2Priced.2.2)
                  B6410TiltedT3.Sector0.t2Priced.2.1
                  (B6410TiltedT3.Sector0.from_t2_recovery model seedRoom (fits u P₀) lo cut0 prof)
              rcases le_total ((W_F : ℚ) / wY) (97 / 40) with cut1 | cut1
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector1.t2Priced.2.2)
                  B6410TiltedT3.Sector1.t2Priced.2.1
                  (B6410TiltedT3.Sector1.from_t2_recovery model seedRoom (fits u P₀) cut0 cut1 prof)
              rcases le_total ((W_F : ℚ) / wY) (49 / 20) with cut2 | cut2
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector2.t2Priced.2.2)
                  B6410TiltedT3.Sector2.t2Priced.2.1
                  (B6410TiltedT3.Sector2.from_t2_recovery model seedRoom (fits u P₀) cut1 cut2 prof)
              rcases le_total ((W_F : ℚ) / wY) (99 / 40) with cut3 | cut3
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector3.t2Priced.2.2)
                  B6410TiltedT3.Sector3.t2Priced.2.1
                  (B6410TiltedT3.Sector3.from_t2_recovery model seedRoom (fits u P₀) cut2 cut3 prof)
              rcases le_total ((W_F : ℚ) / wY) (5 / 2) with cut4 | cut4
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector4.t2Priced.2.2)
                  B6410TiltedT3.Sector4.t2Priced.2.1
                  (B6410TiltedT3.Sector4.from_t2_recovery model seedRoom (fits u P₀) cut3 cut4 prof)
              rcases le_total ((W_F : ℚ) / wY) (101 / 40) with cut5 | cut5
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector5.t2Priced.2.2)
                  B6410TiltedT3.Sector5.t2Priced.2.1
                  (B6410TiltedT3.Sector5.from_t2_recovery model seedRoom (fits u P₀) cut4 cut5 prof)
              rcases le_total ((W_F : ℚ) / wY) (51 / 20) with cut6 | cut6
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector6.t2Priced.2.2)
                  B6410TiltedT3.Sector6.t2Priced.2.1
                  (B6410TiltedT3.Sector6.from_t2_recovery model seedRoom (fits u P₀) cut5 cut6 prof)
              rcases le_total ((W_F : ℚ) / wY) (13 / 5) with cut7 | cut7
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector7.t2Priced.2.2)
                  B6410TiltedT3.Sector7.t2Priced.2.1
                  (B6410TiltedT3.Sector7.from_t2_recovery model seedRoom (fits u P₀) cut6 cut7 prof)
              rcases le_total ((W_F : ℚ) / wY) (53 / 20) with cut8 | cut8
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector8.t2Priced.2.2)
                  B6410TiltedT3.Sector8.t2Priced.2.1
                  (B6410TiltedT3.Sector8.from_t2_recovery model seedRoom (fits u P₀) cut7 cut8 prof)
              rcases le_total ((W_F : ℚ) / wY) (27 / 10) with cut9 | cut9
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector9.t2Priced.2.2)
                  B6410TiltedT3.Sector9.t2Priced.2.1
                  (B6410TiltedT3.Sector9.from_t2_recovery model seedRoom (fits u P₀) cut8 cut9 prof)
              · exact count (by rw [BF64.card_ext3]; exact B6410TiltedT3.Sector10.t2Priced.2.2)
                  B6410TiltedT3.Sector10.t2Priced.2.1
                  (B6410TiltedT3.Sector10.from_t2_recovery model seedRoom (fits u P₀) cut9 hi prof)
          exact tiny.trans (by decide)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega
    omega

end ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
end UnitOfScalarListDeg23_6410
