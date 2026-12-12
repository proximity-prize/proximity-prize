import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
import ProximityPrize.SubmissionBinaryLower.HardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
import ProximityPrize.SubmissionBinaryLower.Binary6407FarkasVerifier
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
import ProximityPrize.SubmissionBinaryLower.ScalarLift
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
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 1: Degree/height extraction from `SliceTicket` at `q = 1`, `A = 1481627` -/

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
      set den : ℕ := 1481627 - 1048575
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

/-! ### Part 2: Degree-zero quotient surplus (`T1` & `T2/T3` ordinary) at `A = 1481627` -/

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
    have hle := of_decide_eq_true hchk
    rcases Nat.eq_zero_or_pos (B6410PointSurplus.resultantDegree d m s cHiNum cHiDen) with h0 | hpos
    · omega
    · have h1 := arklibBoundPowQ_one_ge
        (deg := B6410PointSurplus.resultantDegree d m s cHiNum cHiDen)
        (height := d * B6410PointSurplus.auxiliaryHeight d m s cHiNum cHiDen δNum δDen 1 + s * 208) hpos
      have heq : arklibBoundPowQ 1 (B6410PointSurplus.resultantDegree d m s cHiNum cHiDen)
          (d * B6410PointSurplus.auxiliaryHeight d m s cHiNum cHiDen δNum δDen 1 + s * 208) =
          B6410ArkLib.arklibBoundPowQ 1 (B6410PointSurplus.resultantDegree d m s cHiNum cHiDen)
            (d * B6410PointSurplus.auxiliaryHeight d m s cHiNum cHiDen δNum δDen 1 + s * 208) := rfl
      rw [heq] at h1
      have h2 : ((1048576 * B6410PointSurplus.resultantDegree d m s cHiNum cHiDen : ℕ) : ℚ) ≤
          (B6410PointSurplus.priceLimit d : ℚ) :=
        h1.trans ((le_max_right _ _).trans hle)
      have h3 : 1048576 * B6410PointSurplus.resultantDegree d m s cHiNum cHiDen ≤ B6410PointSurplus.priceLimit d := by
        exact_mod_cast h2
      unfold B6410PointSurplus.priceLimit at h3
      split_ifs at h3 <;> omega
  have hroom : (∅ : Finset K).card + 0 < Fintype.card K := by
    rw [Finset.card_empty, BF64.card_ext3]; norm_num
  have hvan : ∀ z ∉ (∅ : Finset K), ∀ P ∈ T, triEval Φ z P = 0 := by
    intro z _ P hP
    have hFP : evalContact (evalZContact Fpoly z) P = 0 := by
      have heq : evalZContact Fpoly z = ∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1 := by
        simpa [Fpoly, fc] using B6401PointSurplus.evalZContact_sum_kerD fc z
      rw [heq]; exact (hT P hP).2.2
    have hGz : evalContact (evalZContact G z) P = 0 := by
      refine hGvan A (by unfold W A; have h1 : 1 ≤ 2 * 1481627 * m := Nat.le_trans (by decide) (Nat.mul_le_mul_left _ hm); omega)
        z P (hT P hP).1 (fits u P) (hT P hP).2.1 (fun i hi => by simpa [fits] using (Finset.mem_filter.mp hi).2) hFP
    exact triEval_resultant_eq_zero Fpoly G d s hFdeg.le hGdeg (by omega) z P hFP hGz
  exact (B6402ScalarEquation.count Φ hΦne 0 hHZ ∅ hroom T hvan).trans (hB.trans hdeg_cap)

end ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
