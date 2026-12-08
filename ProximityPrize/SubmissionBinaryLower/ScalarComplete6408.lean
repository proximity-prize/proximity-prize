import ProximityPrize.SubmissionBinaryLower.BetaKernelProtocol6407
import ProximityPrize.SubmissionBinaryLower.Band1bComplement6408
import ProximityPrize.SubmissionBinaryLower.ScalarCases6407
import ProximityPrize.SubmissionBinaryLower.ScalarShell6407
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6408ScalarComplete

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree
  PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
  degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
  makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open B6407HardScalarResidual (fits)
open B6407NativeLabelAssembly
open B6407Table4Common
open B6407TerminalResultant (planeMap planeValue)
open BCHKSSubstitutionVanish B6401PointSurplus B6407TangentInterpolation
open B6407LabelFibre
open B6407GradedTailInterpolation B6407GradedTailPrice B6407GradedTailSource
open B6407GradedTailBox (InBox)
open B6407H16Total
open B6407MixedTotal (regular three)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 1: Extracting degree/height bounds from any `SliceTicket` at `q = 1` -/

private theorem arklibBoundPowQ_one_ge {deg height : ℕ} (hdeg : 1 ≤ deg) :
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
    rw [hval]
    push_cast
    ring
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
      set den : ℕ := 1482269 - 1048575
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

/-! ### Part 2: Polynomial root counting for `triEval` and `FamilyPayment` -/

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
    have hid : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id K := by
      ext c; simp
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

private theorem scalar_card_of_single_Q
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

private theorem scalar_card_of_family_payment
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
    have hzU := (Finset.mem_inter.mp hz).1
    have hzPart := (Finset.mem_inter.mp hz).2
    rw [← hconst P hP z hzU]
    exact hcap i z hzPart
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

/-! ### Part 3: Scalar helpers (Stationary, Mixed height, Large charge, Band 1b) -/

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
    intro hk1
    subst hk1
    exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · omega
  · have := h4 rfl; omega

private theorem scalar_wYZ_le_1902 {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) :
    wYZ 1 f.F ≤ 1902 := by
  have h5 := scalar_mixed_le_five f lift
  rw [wYZ_le_iff]
  intro k j i hne
  have h := (mixed_le_iff 1 5 f.F).mp h5 k j i hne
  omega

private theorem stationary_of_cLiftZ {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) :
    B6407StationaryQuartic.Stationary f := by
  have zero : wYZ 0 f.F = 0 := by rw [lift]; exact B6402ScalarLift.constant_height F₀
  have hconst : ∀ j a, (((f.F.coeff 1).coeff j).coeff a).natDegree = 0 := fun j a =>
    Nat.eq_zero_of_le_zero (natDegree_Z_le_of_wYZ zero.le 1 j a)
  have hsp1 (j : ℕ) : B6407SeedResidue.spatial 2 1 ((f.F.coeff 1).coeff j) = 0 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro a
    change (B6407SeedResidue.spatial 2 1 ((f.F.coeff 1).coeff j)).coeff a = (0 : Polynomial K[X]).coeff a
    rw [B6407SeedResidue.coeff_spatial, Polynomial.coeff_zero]
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    change (B6407SeedResidue.residue 2 1 (((f.F.coeff 1).coeff j).coeff a)).coeff m = (0 : K[X]).coeff m
    rw [B6407SeedResidue.coeff_residue, Polynomial.coeff_zero]
    split_ifs with hm
    · have hm_pos : 0 < m := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hconst j a]; exact hm_pos)
    · rfl
  intro r s
  change B6407QuarticResidue.minor 2 r.val s.val (f.F.coeff 1) = 0
  unfold B6407QuarticResidue.minor B6407QuarticResidue.minorCoeff B6407QuarticResidue.quadratic
  fin_cases r <;> fin_cases s <;> simp [hsp1]

private theorem select_alphabet {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (big : 33000 ≤ B6407LabelAlphabet.charge f) :
    ∃ E B : Finset I, E ⊆ B6407LabelAlphabet.exceptions f ∧ B ⊆ B6407LabelAlphabet.forced f ∧
      Disjoint E B ∧ E.card + 3 * B.card = 33000 := by
  let n := min (B6407LabelAlphabet.forced f).card 11000
  obtain ⟨B, sB, cB⟩ := Finset.exists_subset_card_eq (min_le_left (B6407LabelAlphabet.forced f).card 11000)
  have ecap : 33000 - 3 * n ≤ (B6407LabelAlphabet.exceptions f).card := by
    unfold B6407LabelAlphabet.charge at big
    unfold n
    rcases le_or_gt (B6407LabelAlphabet.forced f).card 11000 with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h.le]; simp
  obtain ⟨E, sE, cE⟩ := Finset.exists_subset_card_eq ecap
  have disj : Disjoint E B := by
    apply Finset.disjoint_left.mpr
    intro i hE hB
    have two := (Finset.mem_filter.mp (sE hE)).2.1
    have three' := (Finset.mem_filter.mp (sB hB)).2
    omega
  refine ⟨E, B, sE, sB, disj, ?_⟩
  rw [cE, cB]
  have h : n ≤ 11000 := min_le_right _ _
  omega

private def atOrderGT {D : Type*} [DecidableEq D] (E B : Finset D) (i : D) : ℕ :=
  B6407GradedTailPrice.m + (if i ∈ E then B6407GradedTailPrice.s else 0) +
    (if i ∈ B then 3 * B6407GradedTailPrice.s else 0)

private theorem source_size_one :
    Fintype.card (Columns 1048575 1 B6407GradedTailPrice.W (B6407GradedTailPrice.seed 1) B6407GradedTailPrice.d) =
      B6407GradedTailPrice.cols 1 := by
  rw [column_count, B6407GradedTailPrice.cols]
  apply Finset.sum_congr rfl
  intro j hj
  have jcap : j ≤ 12761 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a : 1048575 * j ≤ B6407GradedTailPrice.W := by
    change 1048575 * j ≤ 13381670999; omega
  have b : 1 * j ≤ B6407GradedTailPrice.seed 1 := by
    unfold B6407GradedTailPrice.seed; omega
  rw [show B6407GradedTailPrice.W - 1048575 * j + 1 = B6407GradedTailPrice.W + 1 - 1048575 * j by omega,
      show B6407GradedTailPrice.seed 1 - 1 * j + 1 = B6407GradedTailPrice.seed 1 + 1 - 1 * j by omega]

private theorem primary_size_one (E B : Finset I) (disj : Disjoint E B) :
    Fintype.card (OrdRows (atOrderGT E B) 1 (B6407GradedTailPrice.seed 1)) =
      (2097152 - E.card - B.card) * B6407GradedTailPrice.ordinary 1 B6407GradedTailPrice.m +
        E.card * B6407GradedTailPrice.ordinary 1 (B6407GradedTailPrice.m + B6407GradedTailPrice.s) +
        B.card * B6407GradedTailPrice.ordinary 1 (B6407GradedTailPrice.m + 3 * B6407GradedTailPrice.s) := by
  rw [ord_row_count]
  have rows (i : I) :
      (∑ j ∈ Finset.range (atOrderGT E B i), (atOrderGT E B i - j) * (B6407GradedTailPrice.seed 1 - 1 * j + 1)) =
        B6407GradedTailPrice.ordinary 1 (atOrderGT E B i) := by
    unfold B6407GradedTailPrice.ordinary
    apply Finset.sum_congr rfl
    intro j hj
    have h : j < 12751 := by
      have jh := Finset.mem_range.mp hj
      simp only [atOrderGT, B6407GradedTailPrice.m, B6407GradedTailPrice.s] at jh
      by_cases e : i ∈ E
      · have b : i ∉ B := fun h => Finset.disjoint_left.mp disj e h
        simp only [ite_eq_left e, ite_eq_right b] at jh; omega
      · rw [ite_eq_right e] at jh; split_ifs at jh <;> omega
    have b : 1 * j ≤ B6407GradedTailPrice.seed 1 := by unfold B6407GradedTailPrice.seed; omega
    rw [show B6407GradedTailPrice.seed 1 - 1 * j + 1 = B6407GradedTailPrice.seed 1 + 1 - 1 * j by omega]
  simp only [rows]
  let R := (Finset.univ : Finset I) \ (E ∪ B)
  have part : (Finset.univ : Finset I) = R ∪ (E ∪ B) := by simp [R]
  have separation : Disjoint R (E ∪ B) := Finset.sdiff_disjoint
  have rcard : R.card = 2097152 - E.card - B.card := by
    rw [show R = (Finset.univ : Finset I) \ (E ∪ B) by rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      BinaryLargeGap.index_card, Finset.card_union_of_disjoint disj, Nat.sub_sub]
    rfl
  rw [part, Finset.sum_union separation, Finset.sum_union disj]
  have cr : (∑ i ∈ R, B6407GradedTailPrice.ordinary 1 (atOrderGT E B i)) =
      R.card * B6407GradedTailPrice.ordinary 1 B6407GradedTailPrice.m := by
    rw [show R.card * B6407GradedTailPrice.ordinary 1 B6407GradedTailPrice.m =
      ∑ _i ∈ R, B6407GradedTailPrice.ordinary 1 B6407GradedTailPrice.m by simp]
    apply Finset.sum_congr rfl; intro i hi
    have none := (Finset.mem_sdiff.mp hi).2
    have e : i ∉ E := fun h => none (Finset.mem_union_left _ h)
    have b : i ∉ B := fun h => none (Finset.mem_union_right _ h)
    simp only [atOrderGT, ite_eq_right e, ite_eq_right b, add_zero]
  have ce : (∑ i ∈ E, B6407GradedTailPrice.ordinary 1 (atOrderGT E B i)) =
      E.card * B6407GradedTailPrice.ordinary 1 (B6407GradedTailPrice.m + B6407GradedTailPrice.s) := by
    rw [show E.card * B6407GradedTailPrice.ordinary 1 (B6407GradedTailPrice.m + B6407GradedTailPrice.s) =
      ∑ _i ∈ E, B6407GradedTailPrice.ordinary 1 (B6407GradedTailPrice.m + B6407GradedTailPrice.s) by simp]
    apply Finset.sum_congr rfl; intro i hi
    have b : i ∉ B := fun z => Finset.disjoint_left.mp disj hi z
    simp only [atOrderGT, ite_eq_left hi, ite_eq_right b, add_zero]
  have cb : (∑ i ∈ B, B6407GradedTailPrice.ordinary 1 (atOrderGT E B i)) =
      B.card * B6407GradedTailPrice.ordinary 1 (B6407GradedTailPrice.m + 3 * B6407GradedTailPrice.s) := by
    rw [show B.card * B6407GradedTailPrice.ordinary 1 (B6407GradedTailPrice.m + 3 * B6407GradedTailPrice.s) =
      ∑ _i ∈ B, B6407GradedTailPrice.ordinary 1 (B6407GradedTailPrice.m + 3 * B6407GradedTailPrice.s) by simp]
    apply Finset.sum_congr rfl; intro i hi
    have e : i ∉ E := fun z => Finset.disjoint_left.mp disj z hi
    simp only [atOrderGT, ite_eq_right e, ite_eq_left hi, add_zero]
  rw [cr, ce, cb, rcard]; ring

private theorem scalar_large_charge {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀)
    (big : 33000 ≤ B6407LabelAlphabet.charge f)
    (S : Finset (K[X])) (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (many : ∀ P ∈ S, A ≤ (fits u P).card)
    (roots : ∀ P ∈ S, evalContact F₀ P = 0) :
    S.card ≤ 12761 := by
  classical
  have Hcap : mixed 1 f.F ≤ 120 * 1 := (scalar_mixed_le_five f lift).trans (by decide)
  obtain ⟨E, B, sE, sB, disj, count⟩ := select_alphabet f big
  have two (i : I) (h : i ∈ E) : f.k i = 2 := (Finset.mem_filter.mp (sE h)).2.1
  have ex (i : I) (h : i ∈ E) : exceptional f i := (Finset.mem_filter.mp (sE h)).2.2
  have three' (i : I) (h : i ∈ B) : f.k i = 3 := (Finset.mem_filter.mp (sB h)).2
  have bx (i : I) (h : i ∈ B) : exceptional f i := order_three_exceptional f i (three' i h)
  choose tails td tl te alt using fun j : E => ordinate_alternative f j.1 (ex j.1 j.2)
  let T (i : I) : Polynomial K[X] := if h : i ∈ E then tails ⟨i, h⟩ else 1
  have tc (i : I) (hi : i ∈ E) : T i = tails ⟨i, hi⟩ := dite_eq_left hi
  have tn (i : I) (hi : i ∈ E) : T i ≠ 0 := by
    rw [tc i hi]
    apply leadingCoeff_ne_zero.mp
    rw [tl ⟨i, hi⟩]
    exact leading_ne f i (ex i hi)
  have tb (i : I) (hi : i ∈ E) : InBox (T i) 2 (120 * 1) := by
    rw [tc i hi]
    refine ⟨?_, tail_seed_cap f i Hcap (ex i hi) _ (te ⟨i, hi⟩)⟩
    simpa [two i hi] using td ⟨i, hi⟩
  have cardBoth : E.card + B.card ≤ 2097152 := by omega
  have fee : Fintype.card (OrdRows (atOrderGT E B) 1 (B6407GradedTailPrice.seed 1)) +
        E.card * (∑ l : Fin B6407GradedTailPrice.s, (B6407GradedTailPrice.s - l.val)) *
          (2 * (B6407GradedTailPrice.seed 1 + 1) + 120 * 1 * (B6407GradedTailPrice.d + 1)) <
      Fintype.card (Columns 1048575 1 B6407GradedTailPrice.W (B6407GradedTailPrice.seed 1) B6407GradedTailPrice.d) := by
    rw [source_size_one, primary_size_one E B disj, B6407GradedTailPrice.tail_sum]
    simpa only [B6407GradedTailPrice.tailFee, Nat.mul_assoc] using
      B6407GradedTailPrice.surplus 1 E.card B.card (Or.inl rfl) cardBoth count
  obtain ⟨G, Gn, Gd, Gz, Gspace, _, Gord, Gjet⟩ :=
    interpolate BinaryIRSProfile.domain (linePow u (fun _ => 0) 1)
      (B6407HybridP64.linePow_natDegree_le _ _ _) (atOrderGT E B) E T tn tb
      (by decide) (by decide) (by decide) (by decide) fee
  let Ebad := (E ∪ B).biUnion fun i => (leading f i).roots.toFinset
  have hEbad : Ebad.card ≤ 33000 * (120 * 1) := by
    calc Ebad.card
        ≤ ∑ i ∈ E ∪ B, (leading f i).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ E ∪ B, (120 * 1) := by
          apply Finset.sum_le_sum; intro i hi
          have hex : exceptional f i := (Finset.mem_union.mp hi).elim (ex i) (bx i)
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (leading_seed_cap f Hcap i))
      _ = (E ∪ B).card * (120 * 1) := by simp
      _ ≤ 33000 * (120 * 1) := Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans (by omega))
  have hroom : Ebad.card + B6407GradedTailPrice.seed 1 < Fintype.card K := by
    rw [BF64.card_ext3]
    exact (Nat.add_le_add_right hEbad _).trans_lt (by decide)
  have hvan : ∀ z ∉ Ebad, ∀ P ∈ S, triEval G z P = 0 := by
    intro z hz P hP
    have safe (i : I) (hi : i ∈ E ∪ B) : (leading f i).eval z ≠ 0 := by
      intro h0
      have hex : exceptional f i := (Finset.mem_union.mp hi).elim (ex i) (bx i)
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
      simpa using order_three_fits f i (three' i hi) z (safe i (Finset.mem_union_right _ hi)) P vanz
    have miss (i : I) (hi : i ∈ E) (no : i ∉ fits u P) :
        ((T i).map (evalRingHom z)).eval
          (P.eval (BinaryIRSProfile.domain i) - (linePow u (fun _ => 0) 1 i).eval z) = 0 := by
      rw [tc i hi, eval_linePow]
      rcases (alt ⟨i, hi⟩ z (safe i (Finset.mem_union_left _ hi))).2 P vanz with fit | root
      · exact False.elim (no (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using fit⟩))
      · exact root
    have load : B6407GradedTailPrice.W <
        B6407GradedTailPrice.m * (fits u P).card + B6407GradedTailPrice.s * (E.card + 3 * B.card) := by
      rw [count]
      exact (by decide : B6407GradedTailPrice.W <
          B6407GradedTailPrice.m * A + B6407GradedTailPrice.s * 33000).trans_le
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (many P hP)) _)
    exact B6407GradedTailRoot.capture BinaryIRSProfile.domain (linePow u (fun _ => 0) 1) G z P
      B6407GradedTailPrice.m B6407GradedTailPrice.s B6407GradedTailPrice.W (fits u P) E B
      bfit T on Gord Gjet miss (Gspace z P (deg P hP)) load
  exact (B6402ScalarEquation.count G Gn (B6407GradedTailPrice.seed 1) Gz Ebad hroom S hvan).trans Gd

private theorem gap_forces_counts_scalar {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az)
    (gapLo : 20972 ≤ G_val f.WF f.k Az) (gapHi : G_val f.WF f.k Az ≤ 26999) :
    (5516353 - (f.WF : ℤ) ≤ 4 * (B6407GateOrdinary.count f.k 0 : ℤ) +
      2 * (B6407GateOrdinary.count f.k 1 : ℤ) - 2 * (B6407GateOrdinary.count f.k 3 : ℤ)) ∧
    ((f.WF : ℤ) - 1075573 ≤ (B6407GateOrdinary.count f.k 1 : ℤ) +
      3 * (B6407GateOrdinary.count f.k 2 : ℤ) + 5 * (B6407GateOrdinary.count f.k 3 : ℤ)) := by
  have ch_eq : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6402ProfileMatch.charge_gap f.WF f.k Az).symm
  let c0 := (Az.filter fun i => f.k i = 0).card
  let c1 := (Az.filter fun i => f.k i = 1).card
  let c2 := (Az.filter fun i => f.k i = 2).card
  let c3 := (Az.filter fun i => f.k i = 3).card
  have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Az j = (Az.filter fun i => f.k i = j).card := by
    unfold BinaryLargeGap.fittedCount
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter, min_eq_left (kcap i)]
  have hpart : c0 + c1 + c2 + c3 = Az.card := by
    have h := BinaryLargeGap.weighted_partition f.k Az (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [fc 0, fc 1, fc 2, fc 3] at h; omega
  have hch : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = -(c0 : ℤ) + (c1 : ℤ) + 3 * (c2 : ℤ) + 5 * (c3 : ℤ) := by
    have hmin : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) =
        ∑ i ∈ Az, B6402ResidualGap.charge (min (f.k i) 3) :=
      Finset.sum_congr rfl fun i _ => by rw [min_eq_left (kcap i)]
    have h := BinaryLargeGap.weighted_partition f.k Az B6402ResidualGap.charge
    rw [← hmin, fc 0, fc 1, fc 2, fc 3] at h
    rw [h]; norm_num [B6402ResidualGap.charge]; ring
  have le0 : c0 ≤ B6407GateOrdinary.count f.k 0 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have le1 : c1 ≤ B6407GateOrdinary.count f.k 1 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have le2 : c2 ≤ B6407GateOrdinary.count f.k 2 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have le3 : c3 ≤ B6407GateOrdinary.count f.k 3 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have ge3 : B6407GateOrdinary.count f.k 3 ≤ c3 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨forced hi, (Finset.mem_filter.mp hi).2⟩
  have hA : (1482269 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [ch_eq, hch, hw] at gapLo gapHi
  constructor <;> omega

theorem band1b_scalar_6408 : B6407HardScalarResidual.Band1bScalar := by
  classical
  intro u F₀ f lift lo hiRat _ _ S deg many roots gap
  by_cases big : 33000 ≤ B6407LabelAlphabet.charge f
  · exact (scalar_large_charge f lift big S deg many roots).trans (by decide)
  have lowCharge : B6407LabelAlphabet.charge f < 33000 := Nat.lt_of_not_ge big
  have hi : f.WF < 5872020 := by
    have hwQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY]
    have hmul : (f.WF : ℚ) * 5 < 28 * (wY : ℚ) := by
      have := (div_lt_div_iff₀ hwQ (by norm_num : (0 : ℚ) < 5)).mp hiRat; linarith
    have hnat : f.WF * 5 < 28 * wY := by exact_mod_cast hmul
    have hw : wY = 1048575 := rfl; omega
  have ht : mixed 1 f.F ≤ 106 * 1 := (scalar_mixed_le_five f lift).trans (by decide)
  by_cases hemp : S.Nonempty
  · obtain ⟨P₀, hP₀⟩ := hemp
    have kcap (i : I) : f.k i ≤ 3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have hforced (P : K[X]) (hP : P ∈ S) : three f ⊆ fits u P := by
      intro i hi3
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact B6407ScalarFibre.order_three_fits f lift i (Finset.mem_filter.mp hi3).2 P (roots P hP)
    obtain ⟨hLowOrd, hHighOrd⟩ := gap_forces_counts_scalar f kcap (fits u P₀) (many P₀ hP₀)
      (hforced P₀ hP₀) (gap P₀ hP₀).1 (gap P₀ hP₀).2
    have hN : B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1 +
        B6407GateOrdinary.count f.k 2 + B6407GateOrdinary.count f.k 3 = 2097152 := by
      have h := BinaryLargeGap.weighted_partition f.k Finset.univ (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_univ, BinaryLargeGap.index_card, nsmul_eq_mul, mul_one] at h
      have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Finset.univ j = B6407GateOrdinary.count f.k j := by
        unfold BinaryLargeGap.fittedCount B6407GateOrdinary.count
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_left (kcap i)]
      rw [fc 0, fc 1, fc 2, fc 3] at h
      change (2097152 : ℤ) = _ at h; omega
    have regs : (regular f).card ≤ B6407GateOrdinary.count f.k 2 := by
      unfold regular B6407GateOrdinary.count
      apply Finset.card_le_card; intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    have part : B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1 +
        B6407GateOrdinary.count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
      unfold exceptionalCount; omega
    have exc_eq : exceptionalCount f = (B6407LabelAlphabet.exceptions f).card := by
      have hdisj : Disjoint (regular f) (B6407LabelAlphabet.exceptions f) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        exact (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
      have hcard : (regular f).card + (B6407LabelAlphabet.exceptions f).card = B6407GateOrdinary.count f.k 2 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        unfold B6407GateOrdinary.count
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_union, regular, B6407LabelAlphabet.exceptions,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hx : exceptional f i
          · exact Or.inr ⟨h, hx⟩
          · exact Or.inl ⟨h, hx⟩
      unfold exceptionalCount; omega
    have regLo : 1136638 ≤ (regular f).card := by
      have hch : exceptionalCount f + 3 * B6407GateOrdinary.count f.k 3 < 33000 := by
        rw [exc_eq]; exact lowCharge
      omega
    have pass_end (upper : Bool) :
        0 < encodedMargin 1 upper f.WF (B6407GateOrdinary.count f.k 0) (B6407GateOrdinary.count f.k 1)
          (B6407GateOrdinary.count f.k 3) (exceptionalCount f) := by
      have hWF : (5512001 : ℤ) ≤ f.WF := by omega
      have z0 : (0 : ℤ) ≤ B6407GateOrdinary.count f.k 0 := by positivity
      have z1 : (0 : ℤ) ≤ B6407GateOrdinary.count f.k 1 := by positivity
      have z3 : (0 : ℤ) ≤ B6407GateOrdinary.count f.k 3 := by positivity
      have ze : (0 : ℤ) ≤ exceptionalCount f := by positivity
      cases upper <;> simp only [encodedMargin, ite_true, Bool.false_eq_true, ite_false] <;>
        linarith only [hWF, hLowOrd, z0, z1, z3, ze]
    have rooms : 1048575 * 8600 ≤ 2 * (3000 * 1482269 + 80 * (regular f).card + 1050 * (three f).card) - 1 ∧
        1048575 * 8595 ≤ 2 * (3000 * 1482269 + 80 * (regular f).card + 1050 * (three f).card) - 1 - f.WF := by
      clear * - regLo hi
      omega
    have srcRoom : wY * 8600 ≤ B6407H16Total.weight f := rooms.1
    have cofRoom : wY * 8595 ≤ B6407H16Total.weight f - f.WF := rooms.2
    have surp : Surplus f := surplus_of_exact_margin (Or.inl rfl) f ht kcap srcRoom cofRoom
      (endpoint_bridge 1 (B6407H16Total.weight f) f.WF (mixed 1 f.F)
        (B6407GateOrdinary.count f.k 0) (B6407GateOrdinary.count f.k 1) (B6407GateOrdinary.count f.k 3)
        (regular f).card (exceptionalCount f) (Or.inl rfl) (mixed_lower f) ht part (weight_int f) pass_end)
    obtain ⟨Q, E, proper, qcap, exc, upper, _, _, cap⟩ :=
      capturing_equation_cleared (Or.inl rfl) f ht surp
    have hroom : E.card + 1000055120 * 1 < Fintype.card K := by
      rw [BF64.card_ext3]
      exact (Nat.add_le_add_right exc _).trans_lt (by decide)
    have hvan : ∀ z ∉ E, ∀ P ∈ S, triEval Q z P = 0 := by
      intro z hz P hP
      have vanz : evalContact (evalZContact f.F z) P = 0 := by
        rw [lift, evalZContact_cLiftZ]; exact roots P hP
      have fit (i : I) : i ∈ fits u P ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u (fun _ => 0) 1 i).eval z := by
        rw [eval_linePow]; simp [fits]
      exact cap z P (fits u P) hz (deg P hP) vanz fit (many P hP) (hforced P hP)
    exact (B6402ScalarEquation.count Q proper (1000055120 * 1) upper E hroom S hvan).trans
      (qcap.trans (by decide))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega

/-! ### Part 4: Escape polynomial without `BadOn6407` -/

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
    · rw [hj1]
      linear_combination (P r1 * C r1 * B r2 + P r1 * C r2 * B r1 + P r2 * C r1 * B r1) * h2
    · by_cases hj2 : j = r2
      · rw [hj2]
        linear_combination (P r2 * C r1 * B r2 + P r2 * C r2 * B r1 + P r1 * C r2 * B r2) * h2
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
    by_contra! hall
    apply D.g2_ne_zero
    unfold KerD45Data.gj
    rw [hall.1, hall.2, Polynomial.zero_comp, mul_zero, add_zero]
  let g := EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
  have hg_ne : g ≠ 0 := by
    intro hz
    have e := EuclideanDomain.gcd_eq_zero_iff.mp hz
    exact h2ne.elim (fun x => x e.1) (fun x => x e.2)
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
    intro j
    apply mul_left_cancel₀ hg_ne
    rw [mul_zero]
    calc _ = (g * c) * D.Cj j + (g * b) * D.Bj j := by ring
      _ = D.Cj j * D.Bj 2 + D.Cj 2 * D.Bj j := by rw [← hc, ← hb]; ring
      _ = 0 := h j
  exact B6407QuarticPencil.zero_first_impossible D load ne cop syz

private theorem escape_equation_of_large {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (seed : wYZ q f.F ≤ 1902) (upper : f.WF < 5872020)
    (S : Finset K) (hSbig : 5706 < S.card) (P : K → K[X]) (Az : K → Finset I)
    (d : ∀ z ∈ S, NativeAt f z (P z) (Az z))
    (detLoad : 3 * f.WF - 8 * wY + 1 < 2 * (∑ i : I, KerD45Data.detOrd (f.k i)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972) :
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
  have pmap (z : K) (hz : z ∈ S) (j : Fin 3) :=
    map_PjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have cmap (z : K) (hz : z ∈ S) (j : Fin 3) :=
    map_CjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have bmap (z : K) (hz : z ∈ S) (j : Fin 3) :=
    map_BjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have mmap (z : K) (hz : z ∈ S) : MZ.det.map (evalRingHom z) = (d z hz).D.detM := by
    rw [← Polynomial.coe_mapRingHom, RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
    unfold KerD45Data.detM KerD45Data.coeffMat
    congr 1; apply Matrix.ext; intro i j
    fin_cases j
    · exact pmap z hz i
    · exact cmap z hz i
    · exact bmap z hz i
  have allDet (z : K) (hz : z ∈ S) : (d z hz).D.detM = 0 := by
    apply B6407QuarticPencil.det_excess
    rwa [(d z hz).weight, (d z hz).orders]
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
  have pn : pZ ≠ 0 := by
    intro z; have e := map_p z₀ hz₀; rw [z, Polynomial.map_zero] at e; exact minor e.symm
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
    have pe (i : Fin 3) : (![PjZ f.fc 0, PjZ f.fc 1, PjZ f.fc 2] : Fin 3 → _) i = PjZ f.fc i := by
      fin_cases i <;> rfl
    have ce (i : Fin 3) : (![CjZ f.fc 0, CjZ f.fc 1, CjZ f.fc 2] : Fin 3 → _) i = CjZ f.fc i := by
      fin_cases i <;> rfl
    have be (i : Fin 3) : (![BjZ f.fc 0, BjZ f.fc 1, BjZ f.fc 2] : Fin 3 → _) i = BjZ f.fc i := by
      fin_cases i <;> rfl
    simpa [pZ, cZ, bZ, pe, ce, be] using h j
  let Q := makeEscapeUZ pZ cZ bZ
  let E₀ := S.filter fun z => pZ.map (evalRingHom z) = 0
  have ep : E₀.card ≤ 3804 := card_evalZ_poly_eq_zero_le pZ pn pb S
  refine ⟨Q, E₀, makeEscapeUZ_ne_zero pn, makeEscapeUZ_natDegree_le pZ cZ bZ,
    makeEscapeUZ_degZ_le pb cb bb, ep, ?_⟩
  intro z hz out es
  obtain ⟨p, c, b, pne, _, s, zero⟩ := es
  have pzn : pZ.map (evalRingHom z) ≠ 0 := fun h =>
    out (Finset.mem_filter.mpr ⟨hz, h⟩)
  change triEval (makeEscapeUZ pZ cZ bZ) z (P z) = 0
  rw [triEval_makeEscapeUZ]
  have ms (j : Fin 3) : pZ.map (evalRingHom z) * (d z hz).D.Pj j +
      cZ.map (evalRingHom z) * (d z hz).D.Cj j + bZ.map (evalRingHom z) * (d z hz).D.Bj j = 0 := by
    have h := congrArg (Polynomial.map (evalRingHom z)) (syz j)
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_zero, pmap z hz, cmap z hz, bmap z hz] using h
  have ⟨cp, bp⟩ := syzygy_prop_of_minor_ne_zero' (ms r₁) (ms 2) (s r₁) (s 2)
    (by rwa [map_p z hz] at pzn)
  have n : p.comp (X ^ 2) ≠ 0 := fun e => pne ((comp_X_sq_eq_zero_iff _).mp e)
  apply mul_left_cancel₀ n
  rw [mul_zero]
  have c2 : (pZ.map (evalRingHom z)).comp (X ^ 2) * c.comp (X ^ 2) =
      p.comp (X ^ 2) * (cZ.map (evalRingHom z)).comp (X ^ 2) := by
    rw [← mul_comp, ← mul_comp, cp]
  have b2 : (pZ.map (evalRingHom z)).comp (X ^ 2) * b.comp (X ^ 2) =
      p.comp (X ^ 2) * (bZ.map (evalRingHom z)).comp (X ^ 2) := by
    rw [← mul_comp, ← mul_comp, bp]
  have e : p.comp (X ^ 2) * P z + b.comp (X ^ 2) + X * c.comp (X ^ 2) = 0 := by
    rw [← (d z hz).message]; exact zero
  linear_combination (pZ.map (evalRingHom z)).comp (X ^ 2) * e - b2 - X * c2

/-! ### Part 5: Disjoint blocks in `K` and `strict_scalar_6408` -/

private theorem exists_disjoint_blocks {α : Type*} [DecidableEq α] [Nonempty α]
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
      rw [eK.apply_symm_apply]
      dsimp only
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

theorem strict_scalar_6408 :
    B6407Density.StrictScalarOnAt 6000000000000 B6407ScalarShell.LowFits := by
  classical
  intro u F₀ f lift lo hiRat res S deg many roots gap dense shell
  by_cases profile : f.WF = 5504986 ∧ ∀ i, f.k i = 2
  · rw [B6407UniformFamily.scalar_empty_at_weight F₀ f lift profile.2 profile.1 res S deg many roots,
      Finset.card_empty]
    omega
  by_cases spatial : B6407SpatialStationary.SpatialStationary f
  · rw [B6407SpatialStationary.spatial_scalar_empty u F₀ f lift lo hiRat res spatial S deg many roots gap,
      Finset.card_empty]
    omega
  by_cases bigCharge : 33000 ≤ B6407LabelAlphabet.charge f
  · exact (scalar_large_charge f lift bigCharge S deg many roots).trans (by decide)
  have hi : f.WF < 5872020 := by
    have hwQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY]
    have hmul : (f.WF : ℚ) * 5 < 28 * (wY : ℚ) := by
      have := (div_lt_div_iff₀ hwQ (by norm_num : (0 : ℚ) < 5)).mp hiRat; linarith
    have hnat : f.WF * 5 < 28 * wY := by exact_mod_cast hmul
    have hw : wY = 1048575 := rfl; omega
  have seed : wYZ 1 f.F ≤ 1902 := scalar_wYZ_le_1902 f lift
  have ht : mixed 1 f.F < 106 * 1 := (scalar_mixed_le_five f lift).trans_lt (by decide)
  have window : ResidualWindow f :=
    ⟨lo, hi, seed, ht, profile, stationary_of_cLiftZ f lift, spatial, Nat.lt_of_not_ge bigCharge⟩
  by_contra hbig
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 6000000000001 ≤ S.card by omega)
  let M : ℕ := 15000000000000000000
  have hroomK : T.card * M ≤ Fintype.card K := by
    rw [hTcard, BF64.card_ext3]; decide
  obtain ⟨B, P_map, hBcard, hBconst⟩ := exists_disjoint_blocks T M hroomK
  let Sz : Finset K := T.biUnion B
  let Az : K → Finset I := fun z => fits u (P_map z)
  have hmemT (z : K) (hz : z ∈ Sz) : P_map z ∈ T := by
    obtain ⟨P, hP, hzB⟩ := Finset.mem_biUnion.mp hz
    rwa [hBconst P hP z hzB]
  have hmemS (z : K) (hz : z ∈ Sz) : P_map z ∈ S := hTsub (hmemT z hz)
  have hpd (z : K) (hz : z ∈ Sz) : (P_map z).natDegree ≤ wY := deg _ (hmemS z hz)
  have hvan (z : K) (hz : z ∈ Sz) : evalContact (evalZContact f.F z) (P_map z) = 0 := by
    rw [lift, evalZContact_cLiftZ]; exact roots _ (hmemS z hz)
  have hpa (z : K) (hz : z ∈ Sz) : A ≤ (Az z).card := many _ (hmemS z hz)
  have hagree (z : K) (_ : z ∈ Sz) (i : I) :
      i ∈ Az z ↔ (P_map z).eval (BinaryIRSProfile.domain i) = u i + z ^ 1 * 0 := by
    simp [Az, fits]
  have hgapz (z : K) (hz : z ∈ Sz) : G_val f.WF f.k (Az z) < 20972 := gap _ (hmemS z hz)
  have hdensez (z : K) (hz : z ∈ Sz) : 2 * (f.WF : ℤ) - 6 * wY + 2 < B6407Density.density f.k (Az z) :=
    dense _ (hmemS z hz)
  have hlowfit (z : K) (hz : z ∈ Sz) : (Az z).card < 1483000 :=
    (shell _ (hmemS z hz)).trans (by decide)
  obtain ⟨E_ret, hEret_card, hsupply⟩ :=
    retained_supply (Or.inl rfl) f lo hi.le seed ht.le Sz P_map Az hpd hvan hpa hagree
  let B1 (P : K[X]) : Finset K := B P \ E_ret
  have hS1eq : T.biUnion B1 = Sz \ E_ret := by
    ext z; simp only [B1, Sz, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨P, hP, hzB, hzE⟩; exact ⟨⟨P, hP, hzB⟩, hzE⟩
    · rintro ⟨⟨P, hP, hzB⟩, hzE⟩; exact ⟨P, hP, hzB, hzE⟩
  have hB1size (P : K[X]) (hP : P ∈ T) : available f - 500000000 * 1 < (B1 P).card := by
    have h1 : (B P).card ≤ (B1 P).card + E_ret.card := Finset.card_le_card_sdiff_add_card
    have h2 := hBcard P hP
    unfold available M at *; omega
  obtain ⟨P1, hP1⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨z1, hz1B1⟩ := Finset.card_pos.mp (by have := hB1size P1 hP1; omega : 0 < (B1 P1).card)
  have hz1S1 : z1 ∈ Sz \ E_ret := hS1eq ▸ Finset.mem_biUnion.mpr ⟨P1, hP1, hz1B1⟩
  have hz1Sz : z1 ∈ Sz := (Finset.mem_sdiff.mp hz1S1).1
  let d1 : NativeAt f z1 (P_map z1) (Az z1) := Classical.choice (hsupply z1 hz1S1)
  have low1 : LowRepresentative d1 :=
    make_low_representative window d1 (hlowfit z1 hz1Sz) (hgapz z1 hz1Sz) (hdensez z1 hz1Sz)
  rcases B6407SmallGateOrdinary.strong_gates_or_payment (Or.inl rfl) f window (Sz \ E_ret) P_map Az
      hsupply (fun z hz => hgapz z (Finset.mem_sdiff.mp hz).1) z1 d1 low1 with paid | ⟨geometry, derivativeGate⟩
  · rw [← hS1eq] at paid
    have hbudK : available f - 500000000 * 1 < Fintype.card K := by
      rw [BF64.card_ext3]; unfold available; decide
    have hbound := scalar_card_of_family_payment hbudK T B1 hB1size P_map
      (fun P hP z hz => hBconst P hP z (Finset.mem_sdiff.mp hz).1) Az paid
    unfold available at hbound; omega
  · let D (z : K) (hz : z ∈ Sz \ E_ret) := Classical.choice (hsupply z hz)
    have hS1big : 5706 < (Sz \ E_ret).card := by
      have hsub : B1 P1 ⊆ Sz \ E_ret := by
        rw [← hS1eq]; exact Finset.subset_biUnion_of_mem B1 hP1
      have := hB1size P1 hP1
      have := Finset.card_le_card hsub
      unfold available at *; omega
    obtain ⟨Q_esc, E₀, hQesc_ne, hQesc_deg, hQesc_H, hE0_card, hEsc_van⟩ :=
      escape_equation_of_large f seed hi (Sz \ E_ret) hS1big P_map Az D geometry.determinant
        (fun z hz => hgapz z (Finset.mem_sdiff.mp hz).1)
    have WFhi : f.WF ≤ 5540540 := d1.weight ▸ low1.degreeHi
    obtain ⟨den, ED, red, hED_card, stays⟩ := stable_denominator_small f WFhi ht
    obtain ⟨EJ, hEJ_card, cleanJet⟩ := B6407LowTangent.stable_lower_jets f ht.le
    obtain ⟨EM, hEM_card, cleanMid⟩ := stable_middle f ht.le
    let E_bad : Finset K := E_ret ∪ (ED ∪ (EJ ∪ (EM ∪ E₀)))
    have hEbad_card : E_bad.card ≤ 2100000000 := by
      have h1 := (Finset.card_union_le E_ret _).trans
        (Nat.add_le_add_left ((Finset.card_union_le ED _).trans
          (Nat.add_le_add_left ((Finset.card_union_le EJ _).trans
            (Nat.add_le_add_left (Finset.card_union_le EM E₀) EJ.card)) ED.card)) E_ret.card)
      change E_bad.card ≤ _ at h1; omega
    let E₁ : Finset K := (Sz \ E_ret).filter fun z => triEval Q_esc z (P_map z) = 0
    let T_esc : Finset (K[X]) := T.filter fun P => 3804 < (B P ∩ E₁).card
    have hTesc_le : T_esc.card ≤ 1 := by
      have hsub : T_esc ⊆ T.filter fun P => ∃ Tz : Finset K, 3804 < Tz.card ∧ ∀ z ∈ Tz, triEval Q_esc z P = 0 := by
        intro P hP
        obtain ⟨hPT, hcnt⟩ := Finset.mem_filter.mp hP
        refine Finset.mem_filter.mpr ⟨hPT, B P ∩ E₁, hcnt, ?_⟩
        intro z hz
        rw [← hBconst P hPT z (Finset.mem_inter.mp hz).1]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
      exact (Finset.card_le_card hsub).trans
        (scalar_card_of_single_Q Q_esc 1 3804 hQesc_ne hQesc_deg hQesc_H
          (by rw [BF64.card_ext3]; decide) T)
    let T' : Finset (K[X]) := T \ T_esc
    have hT'card : 6000000000000 ≤ T'.card := by
      have h1 := Finset.card_le_card_sdiff_add_card (s := T) (t := T_esc)
      change T.card ≤ T'.card + T_esc.card at h1
      omega
    let U_P (P : K[X]) : Finset K := (B P \ E_bad) \ E₁
    let capJet : ℕ := available f - 500000000 * 1 - escapeReserve 1 - denominatorReserve 1
    have hUP_size (P : K[X]) (hP : P ∈ T') : capJet < (U_P P).card := by
      have hPT : P ∈ T := (Finset.mem_sdiff.mp hP).1
      have hPnot : P ∉ T_esc := (Finset.mem_sdiff.mp hP).2
      have hE1le : (B P ∩ E₁).card ≤ 3804 := by
        by_contra hgt; push Not at hgt
        exact hPnot (Finset.mem_filter.mpr ⟨hPT, hgt⟩)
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
      unfold capJet available escapeReserve denominatorReserve M at *; omega
    let U : Finset K := T'.biUnion U_P
    have hU_sub_S1 : U ⊆ Sz \ E_ret := by
      intro z hz
      obtain ⟨P, hP, hzU⟩ := Finset.mem_biUnion.mp hz
      have hPT : P ∈ T := (Finset.mem_sdiff.mp hP).1
      have hzB : z ∈ B P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).1
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPT, hzB⟩,
        fun h => hzNotBad (Finset.mem_union_left _ h)⟩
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
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_sdiff.mp hzU).2
    obtain ⟨P2, hP2⟩ := Finset.card_pos.mp (by omega : 0 < T'.card)
    obtain ⟨z2, hz2U_P⟩ := Finset.card_pos.mp (by have := hUP_size P2 hP2; omega : 0 < (U_P P2).card)
    have hz2U : z2 ∈ U := Finset.mem_biUnion.mpr ⟨P2, hP2, hz2U_P⟩
    have hz2S1 : z2 ∈ Sz \ E_ret := hU_sub_S1 hz2U
    have hz2Sz : z2 ∈ Sz := (Finset.mem_sdiff.mp hz2S1).1
    let r := D z2 hz2S1
    have rLow := make_low_representative window r (hlowfit z2 hz2Sz) (hgapz z2 hz2Sz) (hdensez z2 hz2Sz)
    have dt : 3 * r.D.W_F - 8 * wY + 1 < 2 * (∑ i : I, KerD45Data.detOrd (r.D.k i)) := by
      rw [r.weight, r.orders]; exact geometry.determinant
    have ft : 2 * r.D.W_F - 6 * wY + 2 < ∑ i ∈ r.D.Az, 2 * r.D.k i :=
      fit_load_of_low_gap r.D (r.weight.symm ▸ window.upper)
        (by rw [r.weight, r.orders, r.fitSet]; exact hgapz z2 hz2Sz)
    have hnoEsc : ¬EscapeUZero r.D := fun hEsc =>
      hU_not_E1 z2 hz2U (Finset.mem_filter.mpr ⟨hz2S1, hEsc_van z2 hz2S1 (hU_not_E0 z2 hz2U) hEsc⟩)
    obtain ⟨s⟩ := (native_plane_or_escape r.D dt ft).resolve_left hnoEsc
    have cap (i : I) : f.k i ≤ 3 := r.orders ▸ rLow.orderCap i
    have cs := B6407GateOrdinary.same_counts r cap
    have ft₄ : 7 * r.D.W_F + 2097152 + 8 < 8 * (r.D.n2 + r.D.n3) + 23 * wY := by
      rw [r.weight, cs.2.2.1, cs.2.2.2]; exact geometry.fourth
    obtain ⟨R, T_nf, normal⟩ := B6407NativePlace.native_fourth_normal_form_of_profile s ft₄
    have affineLoad : r.D.W_F + 1 - 5 * wY + 2 * (r.D.n0 + r.D.n1) < 433774 := by
      rw [r.weight, cs.1, cs.2.1]
      have pl := geometry.plane
      norm_num [wY]; omega
    have paidU : FamilyPayment u (fun _ => 0) 1 U P_map Az capJet :=
      B6407NativeLabelAssembly.native_jet_pricing (Or.inl rfl) f window geometry derivativeGate
        U P_map Az (fun z hz => hsupply z (hU_sub_S1 hz))
        (fun z hz => hgapz z (Finset.mem_sdiff.mp (hU_sub_S1 hz)).1)
        (fun z hz => hdensez z (Finset.mem_sdiff.mp (hU_sub_S1 hz)).1)
        z2 hz2U r rLow s R T_nf normal
        (fun bn => B6407NativePlace.native_wronskian_square_roots bn affineLoad)
        den red (fun z hz d => stays z (hU_not_ED z hz) (P_map z) (Az z) d)
        (cleanJet z2 (hU_not_EJ z2 hz2U)) (cleanMid z2 (hU_not_EM z2 hz2U))
    have hcapK : capJet < Fintype.card K := by
      rw [BF64.card_ext3]; unfold capJet available escapeReserve denominatorReserve; decide
    have hbound := scalar_card_of_family_payment hcapK T' U_P hUP_size P_map
      (fun P hP z hz => hBconst P (Finset.mem_sdiff.mp hP).1 z
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1) Az paidU
    unfold capJet available escapeReserve denominatorReserve at hbound
    omega

/-! ### Part 6: Final Scalar List Bound & `ProtocolClaim 6408 78705137 268435456` -/

theorem scalar_list_6408 : B6407Protocol.ScalarListBound 13000000000000 := by
  intro u S agrees
  classical
  let low := S.filter (fun P => B6407ScalarShell.LowFits u P)
  let high := S.filter (fun P => ¬B6407ScalarShell.LowFits u P)
  have upper : high.card ≤ 10000000 := B6407ScalarShell.high_list u high
    (fun P hP => (agrees P (Finset.mem_filter.mp hP).1).1)
    (fun P hP => Nat.le_of_not_gt (Finset.mem_filter.mp hP).2)
  have hardLow : B6407ScalarCases.HardListOnAt (6000000000000 + 60000) B6407ScalarShell.LowFits :=
    B6407HardScalarResidual.of_remainingOn_at
      (B6407Density.scalar_reductionOn_at (by decide) strict_scalar_6408)
      band1b_scalar_6408
  have lower : low.card ≤ 2 * (6000000000000 + 60000) + 25 :=
    B6407ScalarCases.scalar_of_hardOn_at (by decide) hardLow u low
      (fun P hP => agrees P (Finset.mem_filter.mp hP).1)
      (fun P hP => (Finset.mem_filter.mp hP).2)
  have cover : S ⊆ low ∪ high := by
    intro P hP
    by_cases h : B6407ScalarShell.LowFits u P
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h⟩)
  have tot := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add lower upper))
  omega

theorem protocol_6408 : ProtocolClaim 6408 78705137 268435456 := by
  have strict : B6407Density.StrictLabels := B6407UniformProtocol.labels_reduction
    (B6407StationaryQuartic.labels_reduction
      (B6407SpatialStationary.labels_reduction
        (B6407LabelAlphabet.labels_reduction B6407NativeLabelAssembly.native_protocol_6407)))
  have linear : B6407LinearSplit.HardLinear :=
    B6407HardFactorResidual.of_remaining (B6407Density.labels_reduction strict) B6408Band1b.band1b_labels
  have factors : B6407FactorAssembly.PositiveFactorCount := B6407FactorCases.positive
    (B6407LinearSplit.linear_of_hard linear) B6407QuadraticCase.quadratic
  exact B6407Protocol.protocolClaim6407_of_lineAndList
    (mcaCap := 18400000000000000000) (listCap := 13000000000000)
    (by decide) (by decide) (B6407FactorAssembly.line_bound_of_factors factors) scalar_list_6408

end ProximityPrize.SubmissionBinaryLower.B6408ScalarComplete
