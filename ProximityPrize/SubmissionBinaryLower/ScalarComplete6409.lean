import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.P64Charging

namespace ProximityPrize.SubmissionBinaryLower.B6409ScalarComplete

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp BCHKSSubstitutionVanish
open scoped Classical BigOperators

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

abbrev agreement : ℕ := 1482188
abbrev weight : ℕ := 20750631

def Agrees (u : I → K) (P : K[X]) : Prop :=
  P.natDegree ≤ wY ∧
    agreement ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card

def ScalarListBound (cap : ℕ) : Prop :=
  ∀ (u : I → K) (T : Finset (K[X])), (∀ P ∈ T, Agrees u P) → T.card ≤ cap

/-- The information used by the scalar specialization of a priced family.
An equation consumes at least its seed height and (2^{20}) times its degree. -/
def ScalarPayment (S : Finset K) (P : K → K[X]) (budget : ℕ) : Prop :=
  ∃ (E : Finset K) (n : ℕ) (parts : Fin n → Finset K)
      (Q : Fin n → BiPoly (Polynomial K)) (deg height cost : Fin n → ℕ),
    S ⊆ E ∪ Finset.univ.biUnion parts ∧
    (∀ i, Q i ≠ 0) ∧
    (∀ i, (Q i).natDegree ≤ deg i) ∧
    (∀ i j a, (((Q i).coeff j).coeff a).natDegree ≤ height i) ∧
    (∀ i z, z ∈ parts i → triEval (Q i) z (P z) = 0) ∧
    (∀ i, height i ≤ cost i) ∧
    (∀ i, 1048576 * deg i ≤ cost i) ∧
    E.card + (∑ i, cost i) ≤ budget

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
    {budget : ℕ} (hbudget : budget < Fintype.card K)
    (T : Finset (Polynomial K)) (U : Polynomial K → Finset K)
    (hsize : ∀ P ∈ T, budget < (U P).card)
    (P_map : K → Polynomial K) (hconst : ∀ P ∈ T, ∀ z ∈ U P, P_map z = P)
    (pay : ScalarPayment (T.biUnion U) P_map budget) :
    1048576 * T.card ≤ budget := by
  classical
  obtain ⟨E, n, parts, Q, deg, height, cost, cov, hQ, hdeg, hH, hcap, hHcost, hDcost, total⟩ := pay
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

/-- A factor payer constructs equations for an arbitrary finite seed family with
the constant received word. The factor and the possible messages are fixed. -/
def FactorPayment (budget : ℕ) (u : I → K) (F : ContactPoly K) : Prop :=
  ∀ (S : Finset K) (P : K → K[X]),
    (∀ z ∈ S, Agrees u (P z) ∧ evalContact F (P z) = 0) →
    ScalarPayment S P budget

theorem factor_card_of_payment {budget cap : ℕ}
    (charge : budget < 1048576 * (cap + 1))
    (room : (cap + 1) * (budget + 1) ≤ Fintype.card K)
    {u : I → K} {F : ContactPoly K} (pay : FactorPayment budget u F)
    (T : Finset (K[X])) (fits : ∀ P ∈ T, Agrees u P ∧ evalContact F P = 0) :
    T.card ≤ cap := by
  classical
  by_contra hlarge
  obtain ⟨T', hsub, hcard⟩ := Finset.exists_subset_card_eq (show cap + 1 ≤ T.card by omega)
  obtain ⟨B, P, blocks, inv⟩ := exists_disjoint_blocks T' (budget + 1) (by rwa [hcard])
  have paid := pay (T'.biUnion B) P (by
    intro z hz
    obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.mp hz
    rw [inv p hp z hz]
    exact fits p (hsub hp))
  have fieldRoom : budget < Fintype.card K := by
    calc
      budget < budget + 1 := Nat.lt_succ_self _
      _ ≤ (cap + 1) * (budget + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      _ ≤ Fintype.card K := room
  have bound := scalar_card_of_family_payment fieldRoom T' B
    (fun p hp => by rw [blocks p hp]; omega) P inv paid
  rw [hcard] at bound
  exact (not_le_of_gt charge) bound

/-- Cubic factor cap from the height-zero resultant payment receipt. -/
theorem scalar_cubic_of_payment {u : I → K} {F : ContactPoly K}
    (pay : FactorPayment 104857600000 u F) (T : Finset (K[X]))
    (fits : ∀ P ∈ T, Agrees u P ∧ evalContact F P = 0) : T.card ≤ 100000 := by
  apply factor_card_of_payment (by norm_num) ?_ pay T fits
  rw [BF64.card_ext3]
  norm_num

theorem scalar_first_surplus :
    2097152 * rankKerD 7 3 < varsKerDExact wY weight 3 := by
  have hr : rankKerD 7 3 = 158 := by
    unfold rankKerD
    rw [show min (3 + 1) 7 = 4 by rfl]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hv : varsKerDExact wY weight 3 = 334546861 := by
    unfold varsKerDExact wY weight
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, show (2 : ℕ) = 1 + 1 by rfl]
    norm_num
  rw [hr, hv]
  norm_num

theorem scalar_first (u : I → K) :
    ∃ Q : ContactPoly K, Q ≠ 0 ∧ contactDeriv Q = 0 ∧ Q.natDegree ≤ 3 ∧ wdeg wY Q ≤ weight ∧
      ∀ P : K[X], Agrees u P → evalContact Q P = 0 := by
  classical
  have hsurp : Fintype.card I * rankKerD 7 3 * (0 + 1) + 0 * yWeightSum wY weight 3 <
      varsKerDExact wY weight 3 * (0 + 1) := by
    have hcard : Fintype.card I = 2097152 := BinaryIRSProfile.card_index
    have h0 : 0 * yWeightSum wY weight 3 = 0 := Nat.zero_mul _
    have h1 : (0 : ℕ) + 1 = 1 := rfl
    rw [hcard, h0, h1, Nat.add_zero, Nat.mul_one, Nat.mul_one]
    exact scalar_first_surplus
  obtain ⟨Qz, q_coord, hQz_eq, hQz_ne, _, hQz_deg, hQz_wdeg, hQz_wYZ, _, hQz_van⟩ :=
    exists_global_contact_interpolant_wtd BinaryIRSProfile.domain (fun i => Polynomial.C (u i))
      (dy := 0) (wY := wY) (W0 := weight) (s0 := 3) (m0 := 7) (D_ZF := 0)
      (by norm_num [wY]) (fun _ => by simp) (by simp) hsurp
  let Q0 : ContactPoly K := evalZContact Qz 0
  have hQ0_ne : Q0 ≠ 0 := by
    intro h0; apply hQz_ne
    apply Polynomial.ext; intro k; apply Polynomial.ext; intro j; apply Polynomial.ext; intro i
    have hdeg0 : (((Qz.coeff k).coeff j).coeff i).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_Z_le_of_wYZ hQz_wYZ k j i)
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hev0 : (((Qz.coeff k).coeff j).coeff i).eval 0 = 0 := by
      have h1 := congrArg (fun Q : ContactPoly K => ((Q.coeff k).coeff j).coeff i) h0
      simpa [Q0, evalZContact] using h1
    rw [hC, Polynomial.eval_C] at hev0
    rw [hC, hev0, map_zero, Polynomial.coeff_zero, Polynomial.coeff_zero, Polynomial.coeff_zero]
  have hQ0_deg : Q0.natDegree ≤ 3 := Polynomial.natDegree_map_le.trans hQz_deg
  have hQ0_wdeg : wdeg wY Q0 ≤ weight := by
    rw [wdeg_le_iff]
    intro k j i hnz
    have hnz' : ((Qz.coeff k).coeff j).coeff i ≠ 0 :=
      fun h => hnz (by simp [Q0, evalZContact, h])
    exact (wdeg_le_iff wY weight Qz).mp hQz_wdeg k j i hnz'
  let term (e : KerDIdx wY weight 3) : ContactPoly K :=
    cC ((q_coord e).eval 0) * kerDBasisPoly e.1
  have hsum : Q0 = ∑ e, term e := by
    dsimp only [Q0]
    rw [hQz_eq]
    unfold evalZContact
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Polynomial.map_mul]
    exact congrArg₂ (· * ·) (evalZContact_cC (q_coord e) 0)
      (evalZContact_kerDBasisPoly e.1 0)
  have hQ0_deriv : contactDeriv Q0 = 0 := by
    have hz (U : Finset (KerDIdx wY weight 3)) : contactDeriv (∑ e ∈ U, term e) = 0 := by
      induction U using Finset.induction_on with
      | empty => ext k j i; simp [coeff_contactDeriv, coeff_dXBi]
      | insert e U he ih =>
        rw [Finset.sum_insert he, contactDeriv_add, ih]
        simp [term, contactDeriv_mul, contactDeriv_cC, contactDeriv_kerDBasisPoly]
    rw [hsum]
    exact hz Finset.univ
  refine ⟨Q0, hQ0_ne, hQ0_deriv, hQ0_deg, hQ0_wdeg, ?_⟩
  intro P hP
  obtain ⟨hPdeg, hPcard⟩ := hP
  dsimp only [Q0]
  rw [hQz_eq]
  refine evalContact_eq_zero_of_global_coords BinaryIRSProfile.domain (fun i => Polynomial.C (u i))
    (A := agreement)
    (by norm_num [wY]) (by norm_num [weight, agreement]) q_coord hQz_van 0 P hPdeg
    (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) hPcard ?_
  intro i hi
  simpa [Polynomial.eval_C] using (Finset.mem_filter.mp hi).2

/-- The payment input is indexed by the degree of the irreducible scalar
factor. It may use the first interpolant and its divisibility receipt. -/
def PayDegree (d budget : ℕ) : Prop :=
  ∀ (u : I → K) (Q F : ContactPoly K), Q ≠ 0 → contactDeriv Q = 0 → Q.natDegree ≤ 3 →
    wdeg wY Q ≤ weight → Irreducible F → F ∣ Q → F.natDegree = d →
    FactorPayment budget u F

theorem scalar_list_6409
    (linear : PayDegree 1 3500000000000000000)
    (quadratic : PayDegree 2 7000000000000000000)
    (cubic : PayDegree 3 104857600000) :
    ScalarListBound 15000000000000 := by
  classical
  intro u T hT
  obtain ⟨Q0, hQ0_ne, hQ0_deriv, hQ0_deg, hQ0_wdeg, interpolate⟩ := scalar_first u
  have hQ0_van : ∀ P ∈ T, evalContact Q0 P = 0 := fun P hP => interpolate P (hT P hP)
  let W0 := weight
  let facs := UniqueFactorizationMonoid.normalizedFactors Q0
  let facs0 := facs.filter fun F => F.natDegree = 0
  let facs1 := facs.filter fun F => 1 ≤ F.natDegree
  have hfacs_split : facs = facs0 + facs1 := by
    ext F
    simp only [facs0, facs1, Multiset.count_add, Multiset.count_filter]
    by_cases h0 : F.natDegree = 0
    · simp [h0]
    · simp [h0, show 1 ≤ F.natDegree by omega]
  obtain ⟨uQ, huQ⟩ := UniqueFactorizationMonoid.prod_normalizedFactors (a := Q0) hQ0_ne
  have hQ0_fac : facs0.prod * facs1.prod * (uQ : ContactPoly K) = Q0 := by
    rw [← Multiset.prod_add, ← hfacs_split]; exact huQ
  have hfacs0_deg0 : facs0.prod.natDegree = 0 := by
    have hgen : ∀ m : Multiset (ContactPoly K), (∀ F ∈ m, F.natDegree = 0) → m.prod.natDegree = 0 := by
      intro m; induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
          intro h
          rw [Multiset.prod_cons]
          exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
            (by rw [h a (Multiset.mem_cons_self a s), ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))]))
    exact hgen facs0 fun F hF => (Multiset.mem_filter.mp hF).2
  let G0 : BiPoly K := facs0.prod.coeff 0
  have hfacs0_eq : facs0.prod = Polynomial.C G0 := Polynomial.eq_C_of_natDegree_eq_zero hfacs0_deg0
  have hG0_ne : G0 ≠ 0 := by
    intro h0; apply hQ0_ne
    rw [← hQ0_fac, hfacs0_eq, h0, map_zero, zero_mul, zero_mul]
  have hG0_deg : G0.natDegree ≤ 19 := by
    have hdvd0 : Polynomial.C G0 ∣ Q0 := ⟨facs1.prod * (uQ : ContactPoly K), by rw [← hQ0_fac, hfacs0_eq]; ring⟩
    rcases hdvd0 with ⟨R0, hR0⟩
    have hR0_ne : R0 ≠ 0 := fun h0 => hQ0_ne (by rw [hR0, h0, mul_zero])
    have hwG : wdeg wY (Polynomial.C G0) ≤ W0 := by
      have h1 := wdeg_mul wY (Polynomial.C_ne_zero.mpr hG0_ne) hR0_ne
      rw [← hR0] at h1; omega
    have hlead : G0.coeff G0.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hG0_ne
    let i := (G0.coeff G0.natDegree).natDegree
    have hmon : (((Polynomial.C G0 : ContactPoly K).coeff 0).coeff G0.natDegree).coeff i ≠ 0 := by
      simpa only [Polynomial.coeff_C_zero, i, Polynomial.coeff_natDegree] using
        Polynomial.leadingCoeff_ne_zero.mpr hlead
    have hle := (wdeg_le_iff wY W0 (Polynomial.C G0)).mp hwG 0 G0.natDegree i hmon
    change i + G0.natDegree * 1048575 + 0 * (1048575 - 1) ≤ 20750631 at hle
    omega
  have hdegrees : ∑ F ∈ facs1.toFinset, F.natDegree ≤ 3 := by
    have hsum : ∀ m : Multiset (ContactPoly K), (∀ F ∈ m, Irreducible F) →
        (∑ F ∈ m.toFinset, F.natDegree) ≤ m.prod.natDegree := by
      intro m; induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
          intro h
          have ha := h a (Multiset.mem_cons_self a s)
          have hs : ∀ x ∈ s, Irreducible x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
          have hs_ne : s.prod ≠ 0 := Multiset.prod_ne_zero (s := s) fun h0 => (hs 0 h0).ne_zero rfl
          rw [Multiset.toFinset_cons, Multiset.prod_cons, Polynomial.natDegree_mul ha.ne_zero hs_ne]
          have bound := ih hs
          by_cases hm : a ∈ s.toFinset
          · rw [Finset.insert_eq_of_mem hm]
            omega
          · rw [Finset.sum_insert hm]
            omega
    have h1 := hsum facs1 fun F hF => UniqueFactorizationMonoid.irreducible_of_normalized_factor F
      (Multiset.mem_filter.mp hF).1
    have hf1_ne : facs1.prod ≠ 0 := fun h0 => hQ0_ne (by rw [← hQ0_fac, h0, mul_zero, zero_mul])
    have hf0_ne : facs0.prod ≠ 0 := fun h0 => hQ0_ne (by rw [← hQ0_fac, h0, zero_mul, zero_mul])
    have hprod_deg : facs1.prod.natDegree ≤ Q0.natDegree := by
      rw [← hQ0_fac, Polynomial.natDegree_mul (mul_ne_zero hf0_ne hf1_ne) uQ.ne_zero,
        Polynomial.natDegree_mul hf0_ne hf1_ne]
      omega
    omega
  -- Every `P ∈ T` vanishes on either `G0` or some `F0 ∈ facs1.toFinset`!
  have hT_cover : T ⊆ (T.filter fun P => G0.eval P = 0) ∪
      facs1.toFinset.biUnion (fun F0 => T.filter fun P => evalContact F0 P = 0) := by
    intro P hP
    have h0 := hQ0_van P hP
    rw [← hQ0_fac, evalContact_mul, evalContact_mul, hfacs0_eq] at h0
    have hu_ne : evalContact (uQ : ContactPoly K) P ≠ 0 := by
      rcases uQ.isUnit with ⟨v, hv⟩
      intro h0'
      have h1 : evalContact (1 : ContactPoly K) P = 0 := by
        have hv1 := congrArg (fun q => evalContact q P) v.mul_inv
        rw [evalContact_mul, hv, h0', zero_mul] at hv1; exact hv1.symm
      have : evalContact (1 : ContactPoly K) P = 1 := by unfold evalContact; simp
      rw [this] at h1; exact one_ne_zero h1
    have h01 := (mul_eq_zero.mp h0).resolve_right hu_ne
    rcases mul_eq_zero.mp h01 with hG | hFprod
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by simpa [evalContact] using hG⟩)
    · have hex : ∃ F0 ∈ facs1, evalContact F0 P = 0 := by
        have hgen : ∀ m : Multiset (ContactPoly K), evalContact m.prod P = 0 → ∃ F0 ∈ m, evalContact F0 P = 0 := by
          intro m; induction m using Multiset.induction_on with
          | empty => intro h; unfold evalContact at h; simp at h
          | cons a s ih =>
              intro h; rw [Multiset.prod_cons, evalContact_mul] at h
              rcases mul_eq_zero.mp h with ha | hs
              · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
              · obtain ⟨F0, hF0, hev⟩ := ih hs; exact ⟨F0, Multiset.mem_cons_of_mem hF0, hev⟩
        exact hgen facs1 hFprod
      obtain ⟨F0, hF0, hev⟩ := hex
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F0, Multiset.mem_toFinset.mpr hF0,
        Finset.mem_filter.mpr ⟨hP, hev⟩⟩)

  have hfac_bound : ∀ F0 ∈ facs1.toFinset,
      (T.filter fun P => evalContact F0 P = 0).card ≤ 3340000000000 * F0.natDegree := by
    intro F0 hF0
    have hF0_mem : F0 ∈ facs1 := Multiset.mem_toFinset.mp hF0
    have hirr : Irreducible F0 := UniqueFactorizationMonoid.irreducible_of_normalized_factor F0 (Multiset.mem_filter.mp hF0_mem).1
    have hd1 : 1 ≤ F0.natDegree := (Multiset.mem_filter.mp hF0_mem).2
    have hdvd : F0 ∣ Q0 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_filter.mp hF0_mem).1
    rcases hdvd with ⟨Q', hQ'⟩
    have hQ'_ne : Q' ≠ 0 := fun h0 => hQ0_ne (by rw [hQ', h0, mul_zero])
    have hd2 : F0.natDegree ≤ 3 := by
      have h := Polynomial.natDegree_mul hirr.ne_zero hQ'_ne
      rw [← hQ'] at h
      omega
    let U := T.filter fun P => evalContact F0 P = 0
    have hu : ∀ P ∈ U, Agrees u P ∧ evalContact F0 P = 0 := fun P hP =>
      ⟨hT P (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩
    rcases (show F0.natDegree = 1 ∨ F0.natDegree = 2 ∨ F0.natDegree = 3 by omega) with h | h | h
    · rw [h]
      exact factor_card_of_payment (by norm_num) (by rw [BF64.card_ext3]; norm_num)
        (linear u Q0 F0 hQ0_ne hQ0_deriv hQ0_deg hQ0_wdeg hirr ⟨Q', hQ'⟩ h) U hu
    · rw [h]
      exact factor_card_of_payment (by norm_num) (by rw [BF64.card_ext3]; norm_num)
        (quadratic u Q0 F0 hQ0_ne hQ0_deriv hQ0_deg hQ0_wdeg hirr ⟨Q', hQ'⟩ h) U hu
    · rw [h]
      exact (scalar_cubic_of_payment
        (cubic u Q0 F0 hQ0_ne hQ0_deriv hQ0_deg hQ0_wdeg hirr ⟨Q', hQ'⟩ h) U hu).trans (by norm_num)
  have hconst : (T.filter fun P => G0.eval P = 0).card ≤ 19 := by
    have hsub : (T.filter fun P => G0.eval P = 0) ⊆ G0.roots.toFinset := by
      intro P hP
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG0_ne).mpr (Finset.mem_filter.mp hP).2)
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hG0_deg))
  have hpositive :
      (facs1.toFinset.biUnion fun F => T.filter fun P => evalContact F P = 0).card ≤
        3340000000000 * 3 := by
    calc
      _ ≤ ∑ F ∈ facs1.toFinset, (T.filter fun P => evalContact F P = 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ F ∈ facs1.toFinset, 3340000000000 * F.natDegree := Finset.sum_le_sum hfac_bound
      _ = 3340000000000 * (∑ F ∈ facs1.toFinset, F.natDegree) := (Finset.mul_sum _ _ _).symm
      _ ≤ 3340000000000 * 3 := Nat.mul_le_mul_left _ hdegrees
  exact (Finset.card_le_card hT_cover).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add hconst hpositive).trans (by norm_num)))

end ProximityPrize.SubmissionBinaryLower.B6409ScalarComplete
