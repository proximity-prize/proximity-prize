import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLeadDefs
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRow4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Koala6978.Jet4.Subcase2bAncLead

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (K I node)
open K1_13 (Geom Row Shape shape InBox embed extend atJet jet OnFactor OrderAt indexDegree
  chart ceilDiv taylorLength topLead TrueWeightLE)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GeoJets GeoField GenericField toGeneric genericCoeffs evalGeneric separant partialFlow
  flowNumerator intersectionIdeal divisorIdeal cycleLength CanonicalChart Invariant markIdeal)
open K1_13_7_2 (LiftedSurface liftLower lowerFlow eval_liftLower eval_lowerFlow)
open K1_13_7_2_1 (liftLower_ne_zero degreeOf_liftLower)
open Koala6978.Jet4.Descent (agreement6977 bankDegree6977 Messages6977 errors6977 incidenceGap6977)
open Koala6978.Jet4.Row4Bank24000 (cutoff24000 layerWidth24000
  maxOrder24000 layerNeed24000 symCount24000 primaryBox24000 sourceRank24000
  TrueWeightLE24000 JetsBounded24000 Contact24000 BankRow24000
  jetExponents24000 jetExponents24000_finite jetColumns24000 jetColumns24000_card
  row4_24000_primary_rank_77)
open Koala6978.Jet4.Subcase2bCore (linWeight shape4 shape4_mul_eq
  Box4Submodule quotientSubmodule quotientSubmodule_le_box4_sub)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT capW8000 chShape g0Box)
open Koala6978.Jet4.Subcase2bPers24Base (S4_24000 ambCount24000_ub_shift
  jetSubmodule24000 jetSubmodule24000_finite jetSubmodule24000_finrank
  jetSubmoduleShift24 jetSubmoduleShift24_finite jetSubmoduleShift24_finrank_le
  quotientSubmodule_le_jetSubmoduleShift24)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b needL24K pow24K pers_ba_24k_le
  boxKillBlock24K boxKillBlock_68_chk boxKillBlock_160_chk
  t2qCostFormula t2qCostFormula_mono_b21 t2qCostFormula_mono_j21 t2qCostFormula_superadd21
  t2qCostFormula_top_le t2qCostFormula_p382_pair)
export Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b needL24K pow24K pers_ba_24k_le)
open Koala6978.Jet4.Case2C (maxPersistentB liftLower_box_78)
open Koala6978.Jet4.Subcase2b (GenJets toGen genToGeo toGen_injective genToGeo_injective
  genToGeo_comp_toGen support_toGen support_genToGeo shape4_toGen
  GoodSurface2b isPersPR714Shape2b
  orderAtPrimeGen orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_pos_of_mem
  orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mul orderAtPrimeGen_pderiv_ge
  bent_mixed_weighted_77 finset_sum_union_le_nat height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (exists_pow_mul_not_dvd_row4)
open Koala6978.Jet4.Subcase2bRow4 (firstMixedBudget77 row2_count_77_gen
  invariant_of_dvd_flowNumerator
  leadRow3 leadRow3_ne_zero leadRow3_totalDegree_le leadRow3_indexDegree_le
  atJet_leadRow3_eq_topLead topLead_eq_zero_of_associated
  resRow3 resRow3_ne_zero resRow3_eval resRow3_totalDegree_le resRow3_indexDegree_le
  t2qCost lowerFlow_box_77 continued_marks_bound_gen_77)
open scoped BigOperators Polynomial WithZero Classical

/-! ## Section 1: `m = 24000` Basis Layers with Explicit `Q_24K ∈ U r₀` (`r₀ ≥ 366`) -/

private def bankSub24000 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := { P | BankRow24000 w T P }
  zero_mem' := by
    refine ⟨⟨by simp [shape], by simp [shape, K1_13.indexDegree], by simp [shape]⟩,
      fun m hm => by simp at hm, fun m hm => by simp at hm,
      fun i S _ => by simp [atJet]⟩
  add_mem' := by
    intro P Q hP hQ
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_add P Q).trans (max_le hP.1.1 hQ.1.1)
    · exact Finset.sup_le fun m hm =>
        (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
          (fun hp => (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) hp).trans hP.1.2.1)
          (fun hq => (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) hq).trans hQ.1.2.1)
    · exact (MvPolynomial.degreeOf_add_le 3 P Q).trans (max_le hP.1.2.2 hQ.1.2.2)
    · intro m hm
      change (P.coeff m + Q.coeff m).natDegree + _ ≤ T
      have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
      have hdeg := Polynomial.natDegree_add_le (P.coeff m) (Q.coeff m)
      have hP' : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T := by
        by_cases hp : m ∈ P.support
        · exact hP.2.1 m hp
        · rw [MvPolynomial.notMem_support_iff.mp hp, Polynomial.natDegree_zero, zero_add]
          rcases Finset.mem_union.mp (hsub hm) with h1 | h2
          · exact (hp h1).elim
          · exact (Nat.le_add_left _ _).trans (hQ.2.1 m h2)
      have hQ' : (Q.coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T := by
        by_cases hq : m ∈ Q.support
        · exact hQ.2.1 m hq
        · rw [MvPolynomial.notMem_support_iff.mp hq, Polynomial.natDegree_zero, zero_add]
          rcases Finset.mem_union.mp (hsub hm) with h1 | h2
          · exact (Nat.le_add_left _ _).trans (hP.2.1 m h1)
          · exact (hq h2).elim
      omega
    · intro m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP.2.2.1 m) (hQ.2.2.1 m)
    · intro i S hS; rw [atJet, map_add]; exact dvd_add (hP.2.2.2 i S hS) (hQ.2.2.2 i S hS)
  smul_mem' := by
    intro c P hP
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_smul_le c P).trans hP.1.1
    · exact Finset.sup_le fun m hm =>
        (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) (MvPolynomial.support_smul hm)).trans hP.1.2.1
    · exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
        (MvPolynomial.le_degreeOf_of_mem_support 3 (MvPolynomial.support_smul hm)).trans hP.1.2.2
    · intro m hm
      have hmP : m ∈ P.support := MvPolynomial.support_smul hm
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff m)) _).trans (hP.2.1 m hmP)
    · intro m hm; exact hP.2.2.1 m (MvPolynomial.support_smul hm)
    · intro i S hS
      have hsmul : c • P = MvPolynomial.C (Polynomial.C c) * P := by
        ext m; simp [MvPolynomial.coeff_C_mul, Polynomial.smul_eq_C_mul]
      rw [atJet, hsmul, map_mul, MvPolynomial.eval_C]
      exact dvd_mul_of_dvd_right (hP.2.2.2 i S hS) _

private instance bankSub24000_finite (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub24000 w T) := by
  let idx := (Fin 4 → Fin 32161) × Fin (T + 1)
  let phi : bankSub24000 w T →ₗ[Geom] (idx → Geom) :=
    { toFun := fun P p => (P.val.coeff (Finsupp.equivFunOnFinite.symm (fun i => (p.1 i).val))).coeff p.2.val
      map_add' := fun P Q => by ext p; simp
      map_smul' := fun c P => by ext p; simp }
  apply Module.Finite.of_injective phi
  intro P Q hPQ
  have hz : phi (P - Q) = 0 := by
    ext p; have hp := congrFun hPQ p
    change ((P.val - Q.val).coeff _).coeff _ = 0
    rw [MvPolynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero]; exact hp
  apply Subtype.ext; apply sub_eq_zero.mp; apply MvPolynomial.ext; intro m
  change ((P - Q).val).coeff m = 0
  by_contra hnz
  have hm := MvPolynomial.mem_support_iff.mpr hnz
  have hT : (((P - Q).val).coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans ((P - Q).property.2.1 m hm)
  let u : Fin 4 → Fin 32161 := fun i => ⟨m i, Nat.lt_succ_of_le <|
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
      (((P - Q).val).degreeOf_le_totalDegree i).trans (P - Q).property.1.1⟩
  apply hnz; ext k; rw [Polynomial.coeff_zero]
  by_cases hk : k < T + 1
  · have hval := congrFun hz (u, ⟨k, hk⟩)
    change (((P - Q).val).coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
    have hum : (fun i => (u i).val) = Finsupp.equivFunOnFinite m := rfl
    rw [hum, Finsupp.equivFunOnFinite.symm_apply_apply m] at hval; exact hval
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private def RequiredOrder24000 (T : ℕ) : ℕ := (cutoff24000 - T) / layerWidth24000 + 1

private theorem order_of_contact_24000 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ cutoff24000)
    (hw : TrueWeightLE24000 bankDegree6977 P T) (hc : Contact24000 w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6977)
    {H : Finset I} (hH : agreement6977 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (RequiredOrder24000 T) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  let L : Polynomial Geom := ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i))
  have hLmonic : L.Monic := Polynomial.monic_prod_of_monic A _ fun i _ => Polynomial.monic_X_sub_C (x i)
  have hLdeg : L.natDegree = A.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)]
    simp
  apply K1_13_3_1.order_of_locator_lines P S L hLmonic.ne_zero
  intro V hV j hj
  let U := L * V
  have hU : U.natDegree ≤ agreement6977 + 3 :=
    Polynomial.natDegree_mul_le.trans (by rw [hLdeg, hA]; exact Nat.add_le_add_left hV _)
  let Q := K1_13_3_1.line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ 24000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = K1_13_3_1.line P S U from rfl, K1_13_3_1.eval_line]
    apply hc
    have hL0 : L.eval (x i) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have hU0 : U.eval (x i) = 0 := by simp [U, hL0]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hj' : j ≤ (cutoff24000 - T) / layerWidth24000 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (cutoff24000 - T) layerWidth24000
  rw [Nat.mul_comm _ layerWidth24000] at hq
  have hjle : T + layerWidth24000 * j ≤ cutoff24000 := by
    calc T + layerWidth24000 * j ≤ T + layerWidth24000 * ((cutoff24000 - T) / layerWidth24000) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth24000 hj') T
      _ ≤ T + (cutoff24000 - T) := Nat.add_le_add_left hq T
      _ = cutoff24000 := Nat.add_sub_of_le hT
  have hline : (Q.coeff j).natDegree ≤ T + layerWidth24000 * j := by
    dsimp only [Q]; unfold K1_13_3_1.line
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hprod_deg : ((∏ i : Fin 4, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
        Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff j).natDegree ≤
        m.sum (fun i a => (bankDegree6977 - i.val) * a) + layerWidth24000 * j := by
      have hgen : ∀ (s : Finset (Fin 4)) (k : ℕ),
          ((∏ i ∈ s, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
            Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff k).natDegree ≤
            (∑ i ∈ s, (bankDegree6977 - i.val) * m i) + layerWidth24000 * k := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro k; by_cases hk : k = 0
          · subst hk; simp
          · simp [Polynomial.coeff_one, hk]
        | insert a s ha ih =>
          intro k
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul]
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro p hp
          have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
          have hpow : ∀ (e r : ℕ),
              (((Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X) ^ e).coeff r).natDegree ≤
                (bankDegree6977 - a.val) * e + layerWidth24000 * r := by
            intro e
            induction e with
            | zero =>
              intro r; by_cases hr : r = 0
              · subst hr; simp
              · simp [Polynomial.coeff_one, hr]
            | succ e ihe =>
              intro r
              set base := Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X
              have hS' : (Polynomial.hasseDeriv a.val S).natDegree ≤ bankDegree6977 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le S a.val).trans (Nat.sub_le_sub_right hS a.val)
              have hU' : (Polynomial.hasseDeriv a.val U).natDegree ≤ agreement6977 + 3 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le U a.val).trans (Nat.sub_le_sub_right hU a.val)
              have hsplit : base ^ (e + 1) =
                  base ^ e * Polynomial.C (Polynomial.hasseDeriv a.val S) +
                  (base ^ e * Polynomial.X) * Polynomial.C (Polynomial.hasseDeriv a.val U) := by
                rw [pow_succ]; dsimp only [base]; ring
              rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · refine Polynomial.natDegree_mul_le.trans ?_
                have := ihe r; rw [Nat.mul_succ]; omega
              · cases r with
                | zero => simp
                | succ r' =>
                  rw [Polynomial.coeff_mul_X]
                  refine Polynomial.natDegree_mul_le.trans ?_
                  have := ihe r'
                  have hwa : agreement6977 + 3 - a.val ≤ (bankDegree6977 - a.val) + layerWidth24000 := by
                    have : a.val < 4 := a.isLt; unfold layerWidth24000 agreement6977 bankDegree6977; omega
                  rw [Nat.mul_succ, Nat.mul_succ]; omega
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := hpow (m a) p.1; have h2 := ih p.2
          calc _ ≤ ((bankDegree6977 - a.val) * m a + layerWidth24000 * p.1) +
                ((∑ i ∈ s, (bankDegree6977 - i.val) * m i) + layerWidth24000 * p.2) := Nat.add_le_add h1 h2
            _ = ((bankDegree6977 - a.val) * m a + ∑ i ∈ s, (bankDegree6977 - i.val) * m i) +
                layerWidth24000 * (p.1 + p.2) := by ring
            _ = _ := by rw [hp_eq]
      have hfin := hgen Finset.univ j
      have hsum_eq : ∑ i : Fin 4, (bankDegree6977 - i.val) * m i =
          m.sum (fun i a => (bankDegree6977 - i.val) * a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rwa [hsum_eq] at hfin
    refine Polynomial.natDegree_mul_le.trans ?_
    have hwm : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T := hw m hm
    exact (Nat.add_le_add_left hprod_deg (P.coeff m).natDegree).trans (by omega)
  have hdegree : (Q.coeff j).natDegree < 24000 * A.card := by
    rw [hA]
    exact (hline.trans hjle).trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact K1_13_3_1.line_contacts_zero Q A x hx 24000 hcontact j hdegree

private theorem symbol_families_24000 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank24000 ≤ ∑ T ∈ Finset.range (cutoff24000 + 1), r T ∧
      ∀ T ≤ cutoff24000, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow24000 w T (e i)) ∧
        LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i)) := by
  classical
  let symLin : Row 4 →ₗ[Geom] K1_13_3.Symbol :=
    { toFun := K1_13_3.symbolAt x
      map_add' := map_add (K1_13_3.symbolAt x)
      map_smul' := fun c P => by
        change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
          c • MvPolynomial.map (Polynomial.evalRingHom x) P
        ext m; simp [MvPolynomial.coeff_map, Polynomial.eval_smul] }
  let bankEval (T : ℕ) : bankSub24000 w T →ₗ[Geom] K1_13_3.Symbol := symLin.comp (bankSub24000 w T).subtype
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  have hlinDeg : linF.natDegree = 1 := Polynomial.natDegree_X_sub_C x
  have hsupp (P : Row 4) : (MvPolynomial.C linF * P).support = P.support := by
    ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero, hlinNe, false_or]
  have hdiv (P : Row 4) (h0 : K1_13_3.symbolAt x P = 0) : ∃ Q : Row 4, MvPolynomial.C linF * Q = P := by
    have hdvd (m : JetExp) : linF ∣ P.coeff m := by
      rw [show linF = Polynomial.X - Polynomial.C x from rfl, Polynomial.dvd_iff_isRoot]
      simpa [K1_13_3.symbolAt, MvPolynomial.coeff_map] using congrArg (fun R : K1_13_3.Symbol => R.coeff m) h0
    choose q hq using hdvd
    refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (q m), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp [hq m]
      · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
      · intro h'; exact (h' hm).elim
    · rw [Finset.sum_eq_zero (fun n hn => by
        have hnm : n ≠ m := fun e => hm (e ▸ hn); simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
      exact (MvPolynomial.notMem_support_iff.mp hm).symm
  have hmul_iff (T : ℕ) (P : Row 4) :
      BankRow24000 w (T + 1) (MvPolynomial.C linF * P) ↔ BankRow24000 w T P := by
    have hshape : shape (MvPolynomial.C linF * P) = shape P := by
      unfold shape K1_13.indexDegree
      simp only [MvPolynomial.totalDegree_eq, MvPolynomial.degreeOf_eq_sup, hsupp]
    constructor
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape ▸ hb, ?_, fun m hm => hj m ((hsupp P).symm ▸ hm), ?_⟩
      · intro m hm
        have h := hw m ((hsupp P).symm ▸ hm)
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm), hlinDeg] at h
        omega
      · intro i S hS
        have hci := hc i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C] at hci
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C (embed (node i))) ^ 24000) linF := by
          apply IsCoprime.pow_left
          have hne : x - embed (node i) ≠ 0 := sub_ne_zero.mpr (hx i)
          refine ⟨Polynomial.C (x - embed (node i))⁻¹, -Polynomial.C (x - embed (node i))⁻¹, ?_⟩
          have h1 : (Polynomial.X - Polynomial.C (embed (node i))) - linF =
              Polynomial.C (x - embed (node i)) := by dsimp [linF]; rw [map_sub]; ring
          calc Polynomial.C (x - embed (node i))⁻¹ * (Polynomial.X - Polynomial.C (embed (node i))) +
                -Polynomial.C (x - embed (node i))⁻¹ * linF
              = Polynomial.C (x - embed (node i))⁻¹ * ((Polynomial.X - Polynomial.C (embed (node i))) - linF) := by ring
            _ = Polynomial.C (x - embed (node i))⁻¹ * Polynomial.C (x - embed (node i)) := by rw [h1]
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
        exact hcop.dvd_of_dvd_mul_left hci
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape.symm ▸ hb, ?_, fun m hm => hj m ((hsupp P) ▸ hm), ?_⟩
      · intro m hm
        have hm' : m ∈ P.support := (hsupp P) ▸ hm
        have h := hw m hm'
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm'), hlinDeg]
        omega
      · intro i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C]
        exact dvd_mul_of_dvd_right (hc i S hS) _
  have hker0 : LinearMap.ker (bankEval 0) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro P hP
    obtain ⟨Q, hQ⟩ := hdiv P.val hP
    apply Subtype.ext; change P.val = 0; rw [← hQ]
    suffices Q = 0 by simp [this]
    apply MvPolynomial.ext; intro m; by_contra hnz
    have hm : m ∈ P.val.support := by rw [← hQ, hsupp]; exact MvPolynomial.mem_support_iff.mpr hnz
    have h := P.property.2.1 m hm
    rw [← hQ, MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe hnz, hlinDeg] at h; omega
  have hkerS (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval (T + 1))) =
      Module.finrank Geom (bankSub24000 w T) := by
    have h0 : K1_13_3.symbolAt x (MvPolynomial.C linF) = 0 := by
      simp only [K1_13_3.symbolAt, linF, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    let mulR : Row 4 →ₗ[Geom] Row 4 :=
      { toFun := fun P => MvPolynomial.C linF * P
        map_add' := fun P Q => mul_add _ _ _
        map_smul' := fun c P => by
          simp only [RingHom.id_apply]; apply MvPolynomial.ext; intro m
          simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Polynomial.smul_eq_C_mul]; ring }
    have hker_mem (P : bankSub24000 w T) :
        (⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩ : bankSub24000 w (T + 1)) ∈
          LinearMap.ker (bankEval (T + 1)) := by
      rw [LinearMap.mem_ker]
      dsimp only [bankEval, symLin, mulR, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, h0, zero_mul]
    let L : bankSub24000 w T →ₗ[Geom] LinearMap.ker (bankEval (T + 1)) :=
      { toFun := fun P => ⟨⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩, hker_mem P⟩
        map_add' := fun P Q => Subtype.ext (Subtype.ext (mulR.map_add P.val Q.val))
        map_smul' := fun c P => Subtype.ext (Subtype.ext (mulR.map_smul c P.val)) }
    have hL : Function.Bijective L := by
      have hnz : (MvPolynomial.C linF : Row 4) ≠ 0 := by simpa [MvPolynomial.C_eq_zero] using hlinNe
      constructor
      · intro P Q h; apply Subtype.ext
        have heq := congrArg (fun V : LinearMap.ker (bankEval (T + 1)) => V.val.val) h
        change MvPolynomial.C linF * P.val = MvPolynomial.C linF * Q.val at heq
        exact mul_left_cancel₀ hnz heq
      · intro P
        obtain ⟨Q, hQ⟩ := hdiv P.val.val (LinearMap.mem_ker.mp P.property)
        have hmem : BankRow24000 w (T + 1) (MvPolynomial.C linF * Q) := by rw [hQ]; exact P.val.property
        refine ⟨⟨Q, (hmul_iff T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
    exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub24000 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000 w 0) (V₂ := K1_13_3.Symbol) (bankEval 0)
        rw [hker0, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000 w (T + 1)) (V₂ := K1_13_3.Symbol) (bankEval (T + 1))
        rw [hkerS, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := row4_24000_primary_rank_77 w
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub24000 w cutoff24000)) :=
      LinearIndependent.of_comp (bankSub24000 w cutoff24000).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => K1_13_3.symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

private theorem orderAt_C_mul24000 {n : ℕ} (c : Polynomial Geom) (P : Row n) (S : Polynomial Geom) {r : ℕ}
    (h : OrderAt P S r) : OrderAt (MvPolynomial.C c * P) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (MvPolynomial.C c * P) S = MvPolynomial.C c * K1_13.shiftJet P S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [hsh] at hm
  have hm' : m ∈ (K1_13.shiftJet P S).support := by
    apply MvPolynomial.mem_support_iff.mpr; intro h0
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact h m hm'

private theorem orderAt_add24000 {n : ℕ} {P Q : Row n} {S : Polynomial Geom} {r : ℕ}
    (hP : OrderAt P S r) (hQ : OrderAt Q S r) : OrderAt (P + Q) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (P + Q) S = K1_13.shiftJet P S + K1_13.shiftJet Q S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_add]
  rw [hsh] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private theorem orderAt_sum24000 {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Row n) (S : Polynomial Geom) {r : ℕ}
    (h : ∀ i ∈ s, OrderAt (f i) S r) : OrderAt (∑ i ∈ s, f i) S r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp [K1_13.shiftJet] at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderAt_add24000 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem linearIndependent_generic_of_symbolAt24000 {r : ℕ} (x : Geom) (e : Fin r → Row 4)
    (hli : LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i))) :
    LinearIndependent GenericField
      (fun i => MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₁, hi₁⟩ := hne
  have hex_frac (i : Fin r) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
      c i = IsLocalization.mk' GenericField num den := by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
    exact ⟨num, den, h.symm⟩
  choose num den hden using hex_frac
  let D : Polynomial Geom := ∏ i : Fin r, (den i).1
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
  let p (i : Fin r) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
  have hp_eq (i : Fin r) : algebraMap (Polynomial Geom) GenericField (p i) =
      algebraMap (Polynomial Geom) GenericField D * c i := by
    rw [hden i]
    have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
      (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
    have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
        (nonZeroDivisors.ne_zero (den i).2)
    apply mul_right_cancel₀ hden_ne
    calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
        = algebraMap (Polynomial Geom) GenericField (num i) *
            (algebraMap (Polynomial Geom) GenericField (den i).1 *
              algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
          simp only [p, map_mul]; ring
      _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
          rw [← map_mul, ← hD_split]
      _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
            IsLocalization.mk' GenericField (num i) (den i)) := by
          rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
      _ = _ := by ring
  have hp1_ne : p i₁ ≠ 0 := by
    intro hp0
    have hDgen_ne : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
    have : algebraMap (Polynomial Geom) GenericField D * c i₁ = 0 := by rw [← hp_eq i₁, hp0, map_zero]
    exact hi₁ ((mul_eq_zero.mp this).resolve_left hDgen_ne)
  have hsum_row : ∑ i : Fin r, MvPolynomial.C (p i) * e i = 0 := by
    apply MvPolynomial.map_injective (algebraMap (Polynomial Geom) GenericField)
      (IsFractionRing.injective (Polynomial Geom) GenericField)
    rw [map_zero, map_sum]
    calc ∑ i : Fin r, MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (MvPolynomial.C (p i) * e i)
        = ∑ i : Fin r, MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) *
            (c i • MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, MvPolynomial.map_C, hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
      _ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) *
            ∑ i : Fin r, c i • MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hc, mul_zero]
  let S : Finset (Fin r) := Finset.univ.filter (fun i => p i ≠ 0)
  have hS : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_ne⟩⟩
  let mult (i : Fin r) : ℕ := (p i).rootMultiplicity x
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S mult hS
  let k := mult i₀
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  have hdvd (i : Fin r) : linF ^ k ∣ p i := by
    by_cases h0 : p i = 0
    · rw [h0]; exact dvd_zero _
    · have hk : k ≤ (p i).rootMultiplicity x := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      exact (pow_dvd_pow linF hk).trans (Polynomial.pow_rootMultiplicity_dvd (p i) x)
  choose q hq using hdvd
  have hsum_q : ∑ i : Fin r, MvPolynomial.C (q i) * e i = 0 := by
    have hpow_ne : (MvPolynomial.C (linF ^ k) : Row 4) ≠ 0 := by
      simpa [MvPolynomial.C_eq_zero] using pow_ne_zero k hlinNe
    apply mul_left_cancel₀ hpow_ne
    rw [mul_zero, Finset.mul_sum]
    convert hsum_row using 2 with i
    rw [← mul_assoc, ← MvPolynomial.C_mul, ← hq i]
  have hqi0 : (q i₀).eval x ≠ 0 := by
    intro hroot
    have hlin_dvd : linF ∣ q i₀ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hpow1 : linF ^ (k + 1) ∣ p i₀ := by rw [hq i₀, pow_succ]; exact mul_dvd_mul_left (linF ^ k) hlin_dvd
    have hp0 : p i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    have hle := (Polynomial.le_rootMultiplicity_iff hp0).mpr hpow1
    dsimp [k, mult] at hle; omega
  have hsym0 : ∑ i : Fin r, ((q i).eval x) • K1_13_3.symbolAt x (e i) = 0 := by
    have h0 := congrArg (K1_13_3.symbolAt x) hsum_q
    rw [map_zero, map_sum] at h0
    convert h0 using 2 with i
    rw [map_mul, MvPolynomial.smul_eq_C_mul]
    congr 1; simp [K1_13_3.symbolAt, MvPolynomial.map_C]
  exact hqi0 (Fintype.linearIndependent_iff.mp hli (fun i => (q i).eval x) hsym0 i₀)


/-- Basis-aware `m = 24000` `Row 4` Generic-Field layer filtration at `69.77`:
    returns `(d, U, r₀, Q_24K)` where `(d, U)` satisfies all `row4_24000_generic_layers_77`
    properties AND `Q_24K : Row 4` is a nonzero basis generator in `U r₀` (`r₀ ≥ 366`)
    with `BankRow24000 w cutoff24000 Q_24K` (hence `natDegree ≤ cutoff24000`) and
    `∀ γ ∈ Γ, OrderAt Q_24K (extend (s γ)) r₀`. -/
theorem row4_24000_basis_layers_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) :
    ∃ (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
      (r₀ : ℕ) (Q_24K : Row 4),
      layerNeed24000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r ∧
      (∀ r, d r ≤ symCount24000) ∧
      (∀ r ∈ Finset.Icc 1 maxOrder24000,
        Module.finrank GenericField (U r) = d r ∧
        (∀ P ∈ U r, P.support ⊆ jetColumns24000) ∧
        ∀ P ∈ U r, P ≠ 0 →
          ∃ Q : Row 4, Q ≠ 0 ∧ Q.support = P.support ∧
            (∃ c : Polynomial Geom, c ≠ 0 ∧
              MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) Q =
                MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) ∧
            (∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r)) ∧
      366 ≤ r₀ ∧ r₀ ≤ maxOrder24000 ∧
      Q_24K ≠ 0 ∧
      BankRow24000 w cutoff24000 Q_24K ∧
      toGen Q_24K ∈ U r₀ ∧
      (∀ γ ∈ Γ, OrderAt Q_24K (extend (s γ)) r₀) := by
  classical
  let used : Finset Geom := Finset.univ.image fun i : I => embed (node i)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset used
  have hx' : ∀ i : I, x ≠ embed (node i) := fun i h =>
    hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  obtain ⟨rT, hsumT, heT⟩ := symbol_families_24000 w x hx'
  have hpart_gen : ∀ (N W R : ℕ), 0 < W → N / W + 1 ≤ R →
      ∑ T ∈ Finset.range (N + 1), rT T ≤
      ∑ u ∈ Finset.range W, ∑ r ∈ Finset.Icc 1 R,
        (if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0) := by
    intro N W R hW hR
    let phi (T : ℕ) : ℕ × ℕ := ((N - T) % W, (N - T) / W + 1)
    let valG (u r : ℕ) : ℕ := if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0
    have hmaps : ∀ T ∈ Finset.range (N + 1), phi T ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R) := by
      intro T hT
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [phi]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW),
        Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩⟩
      have : (N - T) / W ≤ N / W := Nat.div_le_div_right (by omega); omega
    have hinj : Set.InjOn phi (Finset.range (N + 1) : Set ℕ) := by
      intro T1 h1 T2 h2 heq
      have h1le : T1 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h1); omega
      have h2le : T2 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h2); omega
      have hmod : (N - T1) % W = (N - T2) % W := congrArg Prod.fst heq
      have hdiv : (N - T1) / W = (N - T2) / W := Nat.succ.inj (congrArg Prod.snd heq)
      have hsub : N - T1 = N - T2 := by
        rw [← Nat.div_add_mod (N - T1) W, ← Nat.div_add_mod (N - T2) W, hdiv, hmod]
      omega
    have hval_phi : ∀ T ∈ Finset.range (N + 1), valG (phi T).1 (phi T).2 = rT T := by
      intro T hT
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [valG, phi]
      have hrec : ((N - T) / W + 1 - 1) * W + (N - T) % W = N - T := by
        rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.div_add_mod]
      rw [hrec, if_pos (Nat.sub_le N T), Nat.sub_sub_self hTle]
    rw [← Finset.sum_product']
    calc ∑ T ∈ Finset.range (N + 1), rT T
        = ∑ T ∈ Finset.range (N + 1), valG (phi T).1 (phi T).2 :=
            Finset.sum_congr rfl fun T hT => (hval_phi T hT).symm
      _ = ∑ p ∈ (Finset.range (N + 1)).image phi, valG p.1 p.2 :=
            (Finset.sum_image (f := fun p : ℕ × ℕ => valG p.1 p.2) hinj).symm
      _ ≤ ∑ p ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R), valG p.1 p.2 :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
  let Tof (u r : ℕ) : ℕ := cutoff24000 - ((r - 1) * layerWidth24000 + u)
  let val (u r : ℕ) : ℕ :=
    if (r - 1) * layerWidth24000 + u ≤ cutoff24000 then rT (Tof u r) else 0
  have hpart : ∑ T ∈ Finset.range (cutoff24000 + 1), rT T ≤
      ∑ u ∈ Finset.range layerWidth24000, ∑ r ∈ Finset.Icc 1 maxOrder24000, val u r :=
    hpart_gen cutoff24000 layerWidth24000 maxOrder24000 (by decide) (by decide)
  have hex_u : ∃ u ∈ Finset.range layerWidth24000,
      layerNeed24000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, val u r := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ Finset.range layerWidth24000, ∑ r ∈ Finset.Icc 1 maxOrder24000, val u r ≤
        layerWidth24000 * (layerNeed24000 - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range layerWidth24000, (layerNeed24000 - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = layerWidth24000 * (layerNeed24000 - 1) := by simp
    have hgt : layerWidth24000 * (layerNeed24000 - 1) < sourceRank24000 := by decide
    exact not_lt_of_ge ((hsumT.trans hpart).trans hlt) hgt
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < layerWidth24000 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 maxOrder24000 then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000)
      (hle : (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; simp only [hr, hle, ite_true]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 maxOrder24000 then
      if hle : (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000 then
        Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; simp only [hr, ite_false]); omega)
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let U (r : ℕ) : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    Submodule.span GenericField (Set.range (fun i : Fin (d r) => toG (rowGen r i)))
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) (i : Fin (d r)) :
      BankRow24000 w (Tof u₀ r) (rowGen r i) ∧ (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000 := by
    have hle : (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000 := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, h, ite_true, ite_false]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; simp only [hr, hle, dite_true]
    exact (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) :
      LinearIndependent GenericField (fun i : Fin (d r) => toG (rowGen r i)) := by
    by_cases hle : (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000
    · apply linearIndependent_generic_of_symbolAt24000 x
      have hspec := (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).2
      have heq : (fun i : Fin (d r) => K1_13_3.symbolAt x (rowGen r i)) =
          (fun j => K1_13_3.symbolAt x (Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) j)) ∘
            (Fin.cast (hd_eq r hr hle)) := by
        funext i; dsimp only [rowGen, Function.comp]; simp only [hr, hle, dite_true]
      rw [heq]; exact hspec.comp _ (Fin.cast_injective _)
    · have hd0 : d r = 0 := by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]
      rw [Fintype.linearIndependent_iff]; intro g _ i; exfalso; have := i.isLt; omega
  have hsupp_gen (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) (P : MvPolynomial (Fin 4) GenericField)
      (hP : P ∈ U r) : P.support ⊆ jetColumns24000 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨i, rfl⟩ m hm
      have hm' : m ∈ (rowGen r i).support := MvPolynomial.support_map_subset _ _ hm
      exact jetExponents24000_finite.mem_toFinset.mpr ((hrow_props r hr i).1.2.2.1 m hm')
    · intro m hm; simp at hm
    · intro a b _ _ ha hb m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha ·) (hb ·)
    · intro c a _ ha m hm
      exact ha (MvPolynomial.support_smul hm)
  have hsum_d : layerNeed24000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r := by
    refine hsum_u₀.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r hr => by dsimp only [d]; simp only [hr, ite_true]
  have hd_le (r : ℕ) : d r ≤ symCount24000 := by
    by_cases hr : r ∈ Finset.Icc 1 maxOrder24000
    · let W := MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp)
      have hleW : U r ≤ W := fun P hP => (MvPolynomial.mem_restrictSupport_iff GenericField).mpr
        fun m hm => hsupp_gen r hr P hP hm
      let : Module.Finite GenericField W := MvPolynomial.restrictSupport_finite jetColumns24000.finite_toSet
      have hfin : Module.finrank GenericField (U r) ≤ Module.finrank GenericField W := Submodule.finrank_mono hleW
      rw [MvPolynomial.finrank_restrictSupport_finset, jetColumns24000_card] at hfin
      have hdim : Module.finrank GenericField (U r) = d r := by
        rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin]
      exact hdim ▸ hfin
    · dsimp only [d]; simp only [hr, ite_false]; exact Nat.zero_le _
  have hrow_ord (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) (i : Fin (d r)) :
      ∀ γ ∈ Γ, OrderAt (rowGen r i) (extend (s γ)) r := by
    intro γ hγ
    obtain ⟨hbank, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hm.hits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6977 :=
      Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := order_of_contact_24000 w (rowGen r i) (by dsimp [Tof]; omega)
      hbank.2.1 hbank.2.2.2 hSdeg hTγ_card hhits'
    have hreq : RequiredOrder24000 (Tof u₀ r) = r := by
      unfold RequiredOrder24000; dsimp only [Tof]
      have hsub : cutoff24000 - (cutoff24000 - ((r - 1) * layerWidth24000 + u₀)) =
          (r - 1) * layerWidth24000 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left layerWidth24000 (r - 1)),
        Nat.mul_div_cancel _ (by decide : 0 < layerWidth24000), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord
  have hex_r0 : ∃ r₀ ∈ Finset.Icc 366 maxOrder24000, 0 < d r₀ := by
    by_contra hno; push Not at hno
    have hsplit : Finset.Icc 1 maxOrder24000 = Finset.Icc 1 365 ∪ Finset.Icc 366 maxOrder24000 := by
      have hmax : 366 ≤ maxOrder24000 := by decide
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 365) (Finset.Icc 366 maxOrder24000) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
    have hsum_hi : ∑ r ∈ Finset.Icc 366 maxOrder24000, d r = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
    have hsum_lo : ∑ r ∈ Finset.Icc 1 365, d r ≤ 365 * symCount24000 := by
      calc _ ≤ ∑ _ ∈ Finset.Icc 1 365, symCount24000 := Finset.sum_le_sum fun r _ => hd_le r
        _ = 365 * symCount24000 := by simp
    rw [hsplit, Finset.sum_union hdisj, hsum_hi, add_zero] at hsum_d
    have hlt : 365 * symCount24000 < layerNeed24000 := by decide
    omega
  obtain ⟨r₀, hr₀_mem, hr₀_pos⟩ := hex_r0
  have hr₀_ge : 366 ≤ r₀ := (Finset.mem_Icc.mp hr₀_mem).1
  have hr₀_le : r₀ ≤ maxOrder24000 := (Finset.mem_Icc.mp hr₀_mem).2
  have hr₀_icc : r₀ ∈ Finset.Icc 1 maxOrder24000 := Finset.mem_Icc.mpr ⟨by omega, hr₀_le⟩
  let i₀ : Fin (d r₀) := ⟨0, hr₀_pos⟩
  let Q_24K : Row 4 := rowGen r₀ i₀
  have hQ_ne : Q_24K ≠ 0 := by
    have hneG : toG Q_24K ≠ 0 := (hrow_li r₀ hr₀_icc).ne_zero i₀
    intro h0; exact hneG (by rw [h0, map_zero])
  have hQ_bank : BankRow24000 w cutoff24000 Q_24K := by
    have hb := (hrow_props r₀ hr₀_icc i₀).1
    refine ⟨hb.1, fun m hm => (hb.2.1 m hm).trans (Nat.sub_le _ _), hb.2.2.1, hb.2.2.2⟩
  have hQ_mem : toGen Q_24K ∈ U r₀ := Submodule.subset_span ⟨i₀, rfl⟩
  refine ⟨d, U, r₀, Q_24K, hsum_d, hd_le, ?_, hr₀_ge, hr₀_le, hQ_ne, hQ_bank, hQ_mem, hrow_ord r₀ hr₀_icc i₀⟩
  intro r hr
  refine ⟨by rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin], hsupp_gen r hr, ?_⟩
  intro P hP hPne
  rw [Submodule.mem_span_range_iff_exists_fun] at hP
  obtain ⟨c, hc⟩ := hP
  have hex_frac (i : Fin (d r)) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
      c i = IsLocalization.mk' GenericField num den := by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
    exact ⟨num, den, h.symm⟩
  choose num den hden using hex_frac
  let D : Polynomial Geom := ∏ i : Fin (d r), (den i).1
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
  let p (i : Fin (d r)) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
  have hp_eq (i : Fin (d r)) : algebraMap (Polynomial Geom) GenericField (p i) =
      algebraMap (Polynomial Geom) GenericField D * c i := by
    rw [hden i]
    have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
      (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
    have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
        (nonZeroDivisors.ne_zero (den i).2)
    apply mul_right_cancel₀ hden_ne
    calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
        = algebraMap (Polynomial Geom) GenericField (num i) *
            (algebraMap (Polynomial Geom) GenericField (den i).1 *
              algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
          simp only [p, map_mul]; ring
      _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
          rw [← map_mul, ← hD_split]
      _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
            IsLocalization.mk' GenericField (num i) (den i)) := by
          rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
      _ = _ := by ring
  let Q : Row 4 := ∑ i : Fin (d r), MvPolynomial.C (p i) * rowGen r i
  have hQmap : toG Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) * P := by
    simp only [Q, toG, map_sum, map_mul, MvPolynomial.map_C]
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
  have hDgen_ne : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
  have hQne : Q ≠ 0 := by
    intro h0; dsimp only [toG] at hQmap; rw [h0, map_zero] at hQmap
    exact mul_ne_zero (by simpa [MvPolynomial.C_eq_zero] using hDgen_ne) hPne hQmap.symm
  have hQsupp : Q.support = P.support := by
    ext m
    have hinj := IsFractionRing.injective (Polynomial Geom) GenericField
    simp only [MvPolynomial.mem_support_iff, ne_eq]
    have hc' := congrArg (fun R => R.coeff m) hQmap
    simp only [toG, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at hc'
    constructor
    · intro hqm hpm; apply hqm
      have : algebraMap (Polynomial Geom) GenericField (Q.coeff m) = 0 := by rw [hc', hpm, mul_zero]
      exact hinj (this.trans (map_zero _).symm)
    · intro hpm hqm; apply hpm
      rw [hqm, map_zero] at hc'
      exact (mul_eq_zero.mp hc'.symm).resolve_left hDgen_ne
  refine ⟨Q, hQne, hQsupp, ⟨D, hDne, hQmap⟩, ?_⟩
  intro γ hγ
  apply orderAt_sum24000
  intro i _
  apply orderAt_C_mul24000
  exact hrow_ord r hr i γ hγ

/-! ## Section 2: 316-Shape `isPers24BShape2b`, Power `x`-Degree & `Row 4` Divisibility -/

theorem isPersPR714_imp_24B {b j t : ℕ}
    (h : isPersPR714Shape2b b j t = true) : isPers24BShape2b b j t = true := by
  unfold isPersPR714Shape2b at h
  unfold isPers24BShape2b
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hle : ∀ j', j' ≤ 10 → maxPersistentB j' ≤ maxPersistentB24B j' := by decide
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2.trans (hle j h.1.2)⟩

private def row4ToPolyX : Row 4 →+* Polynomial (MvPolynomial (Fin 4) Geom) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))

private theorem coeff_coeff_row4ToPolyX (P : Row 4) (d : ℕ) (m : Fin 4 →₀ ℕ) :
    ((row4ToPolyX P).coeff d).coeff m = (P.coeff m).coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [row4ToPolyX, MvPolynomial.eval₂Hom_monomial]
    have hprod : (u.prod fun i k => (Polynomial.C (MvPolynomial.X i) : Polynomial (MvPolynomial (Fin 4) Geom)) ^ k) =
        Polynomial.C (MvPolynomial.monomial u (1 : Geom)) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => by rw [map_pow]
    rw [hprod, Polynomial.coeff_mul_C]
    change ((Polynomial.map MvPolynomial.C a).coeff d * MvPolynomial.monomial u (1 : Geom)).coeff m = _
    rw [Polynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : u = m
    · subst h; simp
    · simp [h]
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]

private theorem row4ToPolyX_injective : Function.Injective row4ToPolyX := by
  intro p q h
  apply MvPolynomial.ext; intro m
  apply Polynomial.ext; intro d
  rw [← coeff_coeff_row4ToPolyX, ← coeff_coeff_row4ToPolyX, h]

/-- **`x`-Degree Division under Power Divisibility in `Row 4`:**
    if `R_row ^ k ∣ Q` (`0 < k`, `Q ≠ 0`) and every coefficient of `Q` has `natDegree ≤ D_x`,
    then every coefficient of `R_row` has `natDegree ≤ D_x / k`! -/
theorem natDegree_pow_dvd_row4 {R_row Q : Row 4} {k D_x : ℕ}
    (hk : 0 < k) (hQ0 : Q ≠ 0) (hdvd : R_row ^ k ∣ Q)
    (hQdeg : ∀ m ∈ Q.support, (Q.coeff m).natDegree ≤ D_x) :
    ∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ D_x / k := by
  obtain ⟨H, rfl⟩ := hdvd
  have hRk0 : R_row ^ k ≠ 0 := left_ne_zero_of_mul hQ0
  have hR0 : R_row ≠ 0 := fun h0 => hRk0 (by rw [h0, zero_pow hk.ne'])
  have hH0 : H ≠ 0 := right_ne_zero_of_mul hQ0
  have hR_ne : row4ToPolyX R_row ≠ 0 := fun h => hR0 (row4ToPolyX_injective (h.trans (map_zero _).symm))
  have hH_ne : row4ToPolyX H ≠ 0 := fun h => hH0 (row4ToPolyX_injective (h.trans (map_zero _).symm))
  have hQ_natDeg : (row4ToPolyX (R_row ^ k * H)).natDegree ≤ D_x := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    apply MvPolynomial.ext; intro m
    rw [coeff_coeff_row4ToPolyX, MvPolynomial.coeff_zero]
    by_cases hm : m ∈ (R_row ^ k * H).support
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hQdeg m hm).trans_lt hd)
    · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero]; rfl
  have hR_natDeg : (row4ToPolyX R_row).natDegree ≤ D_x / k := by
    rw [map_mul, map_pow, Polynomial.natDegree_mul (pow_ne_zero k hR_ne) hH_ne,
      Polynomial.natDegree_pow'] at hQ_natDeg
    · exact (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
    · exact pow_ne_zero k (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
  intro m _
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [← coeff_coeff_row4ToPolyX, Polynomial.coeff_eq_zero_of_natDegree_lt (hR_natDeg.trans_lt hd)]
  simp

theorem trueWeight_of_pow76_24k {R_row Q_24K : Row 4}
    (hQ0 : Q_24K ≠ 0) (hdvd : R_row ^ 76 ∣ Q_24K)
    (hQdeg : ∀ m ∈ Q_24K.support, (Q_24K.coeff m).natDegree ≤ cutoff24000)
    (hb38 : (shape R_row).b ≤ 38) :
    (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 56735368) ∧
    K1_13.TrueWeightLE R_row 544035498 := by
  have hx := natDegree_pow_dvd_row4 (by decide : 0 < 76) hQ0 hdvd hQdeg
  have hdiv : cutoff24000 / 76 = 56735368 := by decide
  rw [hdiv] at hx
  refine ⟨hx, fun m hm => ?_⟩
  have hmdeg : (R_row.coeff m).natDegree ≤ 56735368 := hx m hm
  have hmsum : m.sum (fun _ a => a) ≤ 38 :=
    (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) hm).trans hb38
  have hwt : m.sum (fun i a => (133671 - i.val) * a) ≤ 38 * 133671 := by
    calc m.sum (fun i a => (133671 - i.val) * a)
        ≤ m.sum (fun _ a => 133671 * a) := by
          unfold Finsupp.sum
          exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 133671 * m.sum (fun _ a => a) := by
          unfold Finsupp.sum; rw [Finset.mul_sum]
      _ ≤ 133671 * 38 := Nat.mul_le_mul_left _ hmsum
      _ = 38 * 133671 := mul_comm _ _
  have hnum : 56735368 + 38 * 133671 ≤ 544035498 := by decide
  exact (Nat.add_le_add hmdeg hwt).trans hnum

theorem trueWeight_of_pow75_24k {R_row Q_24K : Row 4}
    (hQ0 : Q_24K ≠ 0) (hdvd : R_row ^ 75 ∣ Q_24K)
    (hQdeg : ∀ m ∈ Q_24K.support, (Q_24K.coeff m).natDegree ≤ cutoff24000)
    (hb38 : (shape R_row).b ≤ 38) :
    (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 57491839) ∧
    K1_13.TrueWeightLE R_row 544035498 := by
  have hx := natDegree_pow_dvd_row4 (by decide : 0 < 75) hQ0 hdvd hQdeg
  have hdiv : cutoff24000 / 75 = 57491839 := by decide
  rw [hdiv] at hx
  refine ⟨hx, fun m hm => ?_⟩
  have hmdeg : (R_row.coeff m).natDegree ≤ 57491839 := hx m hm
  have hmsum : m.sum (fun _ a => a) ≤ 38 :=
    (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) hm).trans hb38
  have hwt : m.sum (fun i a => (133671 - i.val) * a) ≤ 38 * 133671 := by
    calc m.sum (fun i a => (133671 - i.val) * a)
        ≤ m.sum (fun _ a => 133671 * a) := by
          unfold Finsupp.sum
          exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 133671 * m.sum (fun _ a => a) := by
          unfold Finsupp.sum; rw [Finset.mul_sum]
      _ ≤ 133671 * 38 := Nat.mul_le_mul_left _ hmsum
      _ = 38 * 133671 := mul_comm _ _
  have hnum : 57491839 + 38 * 133671 ≤ 544035498 := by decide
  exact (Nat.add_le_add hmdeg hwt).trans hnum

/-- Pull back divisibility by a `t ≥ 1` irreducible `R_row : Row 4` from `GenJets` to `Row 4`. -/
theorem dvd_row4_of_toGen_dvd {R_row H : Row 4}
    (hR_irr : Irreducible R_row) (hRt : 1 ≤ (shape R_row).t)
    (hd : toGen R_row ∣ toGen H) : R_row ∣ H := by
  classical
  obtain ⟨G, hG⟩ := hd
  obtain ⟨G_row, c, hc0, hGmap⟩ : ∃ (G_row : Row 4) (c : Polynomial Geom), c ≠ 0 ∧
      MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * G = toGen G_row := by
    let denOf (u : Fin 4 →₀ ℕ) : Polynomial Geom :=
      (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.1
    have hden0 (u : Fin 4 →₀ ℕ) : denOf u ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
        (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.2
    let c : Polynomial Geom := ∏ u ∈ G.support, denOf u
    have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden0 u
    have hnum (u : Fin 4 →₀ ℕ) (hu : u ∈ G.support) :
        ∃ a : Polynomial Geom, algebraMap (Polynomial Geom) GenericField a =
          algebraMap (Polynomial Geom) GenericField c * G.coeff u := by
      let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
      have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
      have hd_spec : algebraMap (Polynomial Geom) GenericField (denOf u) * G.coeff u =
          algebraMap (Polynomial Geom) GenericField pr.1 := by
        rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem denOf hu
      refine ⟨q * pr.1, ?_⟩
      dsimp only [c]
      rw [map_mul, hq, map_mul, mul_comm (algebraMap (Polynomial Geom) GenericField (denOf u)),
        mul_assoc, hd_spec]
    choose a ha using hnum
    let G_row : Row 4 := ∑ u ∈ G.support, MvPolynomial.monomial u (if h : u ∈ G.support then a u h else 0)
    refine ⟨G_row, c, hc0, ?_⟩
    apply MvPolynomial.ext; intro u
    rw [MvPolynomial.coeff_C_mul]
    change algebraMap (Polynomial Geom) GenericField c * G.coeff u =
      algebraMap (Polynomial Geom) GenericField (G_row.coeff u)
    by_cases hu : u ∈ G.support
    · have hGu : G_row.coeff u = a u hu := by
        dsimp only [G_row]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, dif_pos hu]
        · intro b _ hbu; rw [MvPolynomial.coeff_monomial, ite_eq_right hbu]
        · intro h; exact (h hu).elim
      rw [hGu, ha u hu]
    · have hGu : G_row.coeff u = 0 := by
        dsimp only [G_row]; rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : b = u) => hu (h ▸ hb))]
      rw [hGu, map_zero, MvPolynomial.notMem_support_iff.mp hu, mul_zero]
  have hmul_row : MvPolynomial.C c * H = R_row * G_row := by
    apply toGen_injective
    rw [map_mul, map_mul, ← hGmap, hG]
    have hC : toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) :=
      MvPolynomial.map_C _ _
    rw [hC]; ring
  have hRprime : Prime R_row := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR_irr
  have hRgen0 : toGen R_row ≠ 0 := fun h0 => hR_irr.ne_zero (toGen_injective (h0.trans (map_zero _).symm))
  have hR_not_C : ¬ (R_row ∣ MvPolynomial.C c) := by
    intro ⟨D, hD⟩
    have hD0 : D ≠ 0 := fun h0 => hc0 (MvPolynomial.C_injective (Fin 4) (Polynomial Geom) (by rw [hD, h0, mul_zero, map_zero]))
    have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) hRgen0
      (show toGen D ≠ 0 from fun h0 => hD0 (toGen_injective (h0.trans (map_zero _).symm)))
    have hshR : (shape4 (toGen R_row)).t = (shape R_row).t := by rw [shape4_toGen]
    have hshC : (shape4 (toGen (MvPolynomial.C c))).t = 0 := by
      have hcMap : toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) :=
        MvPolynomial.map_C _ _
      rw [hcMap]; change (MvPolynomial.C _ : GenJets).degreeOf 3 = 0
      exact MvPolynomial.degreeOf_C _ _
    rw [hD, map_mul] at hshC
    omega
  exact (hRprime.dvd_or_dvd ⟨G_row, hmul_row⟩).resolve_left hR_not_C

theorem pow_dvd_row4_of_toGen_pow_dvd {R_row Q : Row 4} {k : ℕ}
    (hR_irr : Irreducible R_row) (hRt : 1 ≤ (shape R_row).t)
    (hd : (toGen R_row) ^ k ∣ toGen Q) : R_row ^ k ∣ Q := by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    have h1 : toGen R_row ∣ toGen Q := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hd
    obtain ⟨Q', rfl⟩ := dvd_row4_of_toGen_dvd hR_irr hRt h1
    have hRgen0 : toGen R_row ≠ 0 := fun h0 => hR_irr.ne_zero (toGen_injective (h0.trans (map_zero _).symm))
    have hk : (toGen R_row) ^ k ∣ toGen Q' := by
      obtain ⟨U, hU⟩ := hd
      refine ⟨U, mul_left_cancel₀ hRgen0 ?_⟩
      rw [← map_mul, hU, pow_succ', mul_assoc]
    obtain ⟨V, hV⟩ := ih hk
    exact ⟨V, by rw [hV, pow_succ', mul_assoc]⟩

/-! ## Section 3: Exact `needL24K` & `bad_pers_pow_24k_dvd` on `primaryBox24000` -/

/-- **`IsBadPers` Divisibility Theorem on `primaryBox24000` (`bad_pers_pow_24k_dvd`):**
    If `Q : Row 4` is nonzero in `primaryBox24000` and vanishes to symbolic order `≥ r`
    on every `ZP ∈ T2`, then every bad persistent irreducible `R_row`
    (`capW8000 (W R_row) * CAP_UNIT < ∑_{ZP ∈ T2, R ∈ ZP} (Γ₂ ZP).card`) satisfies
    `R_row ^ (r - needL24K b j t) ∣ Q`! -/
theorem bad_pers_pow_24k_dvd
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    {r : ℕ}
    (Q : Row 4) (hQ0 : Q ≠ 0) (hQbox : InBox (shape Q) primaryBox24000)
    (hQ_T2 : ∀ ZP (hZP : ZP ∈ T2),
      letI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
      Koala6978.Jet4.Subcase2bCore.MemSymbolicPower (ZP.comap genToGeo) r (toGen Q))
    {R_row : Row 4} (hR_irr : Irreducible R_row) (hR_gen_irr : Irreducible (toGen R_row))
    (hpers : isPersPR714Shape2b (shape R_row).b (shape R_row).j (shape R_row).t = true)
    (hgt : capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT <
      ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card) :
    R_row ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) ∣ Q := by
  classical
  set L := needL24K (shape R_row).b (shape R_row).j (shape R_row).t
  by_cases hrL : r ≤ L
  · have h0 : r - L = 0 := by omega
    rw [h0, pow_zero]; exact one_dvd Q
  · have hp_parts : 1 ≤ (shape R_row).t ∧ (shape R_row).t ≤ 3 ∧
        3 * (shape R_row).t ≤ (shape R_row).j ∧ (shape R_row).j ≤ 10 ∧
        (shape R_row).b ≤ maxPersistentB (shape R_row).j := by
      unfold isPersPR714Shape2b at hpers
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpers
      exact ⟨hpers.1.1.1.1, hpers.1.1.1.2, hpers.1.1.2, hpers.1.2, hpers.2⟩
    obtain ⟨m, H, hQeq, hndvd⟩ := exists_pow_mul_not_dvd_row4 hR_irr hp_parts.1 hQ0
    by_cases hmk : r - L ≤ m
    · exact ⟨R_row ^ (m - (r - L)) * H, by rw [hQeq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hmk]⟩
    · exfalso
      have hH0 : H ≠ 0 := fun h0 => hQ0 (by rw [hQeq, h0, mul_zero])
      have hRgen0 : toGen R_row ≠ 0 := hR_gen_irr.ne_zero
      have hHgen0 : toGen H ≠ 0 := fun h0 => hH0 (toGen_injective (h0.trans (map_zero _).symm))
      have hndvd_gen : ¬ (toGen R_row ∣ toGen H) := fun hd => hndvd (dvd_row4_of_toGen_dvd hR_irr hp_parts.1 hd)
      have hrel_RH : IsRelPrime (toGen R_row) (toGen H) :=
        hR_gen_irr.isRelPrime_iff_not_dvd.mpr hndvd_gen
      let S2 : Finset (Ideal GeoJets) := T2.filter fun ZP => toGen R_row ∈ ZP.comap genToGeo
      let S2_1 := S2.filter fun ZP => orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) = 1
      let S2_ge2 := S2.filter fun ZP => 2 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row)
      have hS2_cov : S2 ⊆ S2_1 ∪ S2_ge2 := by
        intro ZP hZP
        have hZf := Finset.mem_filter.mp hZP
        haveI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZf.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
        have hpos : 1 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) := by
          rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hZf.2 hRgen0
        by_cases h1 : orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) = 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hZP, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hZP, by omega⟩)
      have hshR : shape4 (toGen R_row) = shape R_row := shape4_toGen R_row
      have hR_b1 : 1 ≤ (shape R_row).b := by
        have := Koala6978.Jet4.Subcase2bSound.shape4_three_t_le_j (toGen R_row)
        have hjt := Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t (toGen R_row)
        rw [hshR] at this hjt; omega
      have hR_jt : (shape R_row).j - (shape R_row).t ≤ 2 * (shape R_row).b := by
        have := Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t (toGen R_row); rw [hshR] at this; omega
      let g0B : Shape := g0Box (shape R_row).b (shape R_row).j (shape R_row).t
      have hbox_g0 : InBox (shape4 (toGen R_row)) g0B := by
        rw [hshR]; unfold g0B g0Box InBox; exact ⟨le_max_left _ _, le_max_left _ _, le_rfl⟩
      have hg0_jb : g0B.j ≤ g0B.b := le_max_right _ _
      have hg0_t1 : 1 ≤ g0B.t := hp_parts.1
      have hg0_3t : 3 * g0B.t + 3 ≤ g0B.j := le_max_right _ _
      have hS2_1_le : 1920 * (L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card) ≤
          Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (shape R_row)) primaryBox24000 := by
        have hbent := bent_mixed_weighted_77 hm S2_1 Γ₂
          (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hZ)))
          g0B (toGen R_row) hR_gen_irr (by rw [hshR]; exact hp_parts.1)
          (by rw [hshR]; exact hp_parts.2.1.trans_lt (by decide))
          (fun ZP hZ => (Finset.mem_filter.mp (Finset.filter_subset _ _ hZ)).2)
          hbox_g0 hg0_jb hg0_t1 hg0_3t (toGen R_row) (toGen H) hRgen0 hHgen0 hrel_RH
        have hH_box : InBox (chShape (shape4 (toGen H))) primaryBox24000 := by
          have hHb : (shape4 (toGen H)).b ≤ (shape4 (toGen Q)).b := by
            by_cases hm0 : m = 0
            · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
            · have hm_ne : (toGen R_row) ^ m ≠ 0 := pow_ne_zero m hRgen0
              have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) hm_ne hHgen0
              rw [hQeq, map_mul, map_pow]; omega
          have hHj : (shape4 (toGen H)).j ≤ (shape4 (toGen Q)).j := by
            by_cases hm0 : m = 0
            · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
            · have hm_ne : (toGen R_row) ^ m ≠ 0 := pow_ne_zero m hRgen0
              have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) hm_ne hHgen0
              rw [hQeq, map_mul, map_pow]; omega
          have hHt : (shape4 (toGen H)).t ≤ (shape4 (toGen Q)).t := by
            by_cases hm0 : m = 0
            · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
            · have hm_ne : (toGen R_row) ^ m ≠ 0 := pow_ne_zero m hRgen0
              have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) hm_ne hHgen0
              rw [hQeq, map_mul, map_pow]; omega
          have hHb' : (shape4 (toGen H)).b ≤ 32160 := by rw [shape4_toGen Q] at hHb; exact hHb.trans hQbox.1
          have hHj' : (shape4 (toGen H)).j ≤ 13920 := by rw [shape4_toGen Q] at hHj; exact hHj.trans hQbox.2.1
          have hHt' : (shape4 (toGen H)).t ≤ 4320 := by rw [shape4_toGen Q] at hHt; exact hHt.trans hQbox.2.2
          unfold chShape primaryBox24000 InBox
          exact ⟨max_le hHb' (hHj'.trans (by decide)), hHj', hHt'⟩
        have hchR_ok : (chShape (shape4 (toGen R_row))).j ≤ (chShape (shape4 (toGen R_row))).b ∧
            3 * (chShape (shape4 (toGen R_row))).t ≤ (chShape (shape4 (toGen R_row))).j := by
          unfold chShape; exact ⟨le_max_right _ _, by rw [hshR]; exact hp_parts.2.2.1⟩
        have hba_mono := Koala6978.Jet4.Subcase2bCore.B_A_mono_right hg0_jb hg0_t1 hg0_3t hchR_ok hH_box
        rw [hshR] at hba_mono
        have hsum_ge : (L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card) ≤
            ∑ ZP ∈ S2_1, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
              orderAtPrimeGen0 (ZP.comap genToGeo) (toGen H) * (Γ₂ ZP).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ZP hZP => ?_
          have hZ1 := Finset.mem_filter.mp hZP
          have hZ2 := Finset.mem_filter.mp hZ1.1
          haveI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZ2.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
          have hht2 : (ZP.comap genToGeo).height = 2 :=
            (height_comap_genToGeo_eq (hgood ZP hZ2.1).hZ_prime).trans (hgood ZP hZ2.1).hZ_ht
          have hr_ord : r ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen Q) :=
            orderAtPrimeGen_ge_of_mem_symPow _ r (toGen Q)
              (fun h0 => hQ0 (toGen_injective (h0.trans (map_zero _).symm))) (hQ_T2 ZP hZ2.1)
          have hmul_pow : ∀ k : ℕ, orderAtPrimeGen (ZP.comap genToGeo) ((toGen R_row) ^ k) =
              k * orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) := by
            intro k; induction k with
            | zero => simp [orderAtPrimeGen_zero_of_not_mem _ (Ideal.IsPrime.one_notMem _)]
            | succ k ih =>
              rw [pow_succ, orderAtPrimeGen_mul _ hht2 (pow_ne_zero k hRgen0) hRgen0, ih, Nat.succ_mul]
          have hvQ : orderAtPrimeGen (ZP.comap genToGeo) (toGen Q) =
              m * orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) + orderAtPrimeGen (ZP.comap genToGeo) (toGen H) := by
            rw [hQeq, map_mul, map_pow, orderAtPrimeGen_mul _ hht2 (pow_ne_zero m hRgen0) hHgen0, hmul_pow]
          have hvR1 : orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) = 1 := by
            have := hZ1.2; rwa [orderAtPrimeGen0_of_isPrime] at this
          rw [hvR1, mul_one] at hvQ
          have hvH : L + 1 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen H) := by omega
          rw [hZ1.2, one_mul, orderAtPrimeGen0_of_isPrime]
          exact Nat.mul_le_mul_right _ hvH
        calc 1920 * (L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)
            = 1920 * ((L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)) := by ring
          _ ≤ 1920 * (∑ ZP ∈ S2_1, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
                orderAtPrimeGen0 (ZP.comap genToGeo) (toGen H) * (Γ₂ ZP).card) := Nat.mul_le_mul_left 1920 hsum_ge
          _ ≤ Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (shape4 (toGen R_row)))
                (chShape (shape4 (toGen H))) := hbent
          _ ≤ _ := by rw [hshR]; exact hba_mono
      have hpd_shape : InBox (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)))
          ⟨(shape R_row).b - 1, (shape R_row).j - 3, (shape R_row).t - 1⟩ := by
        have hsupp : ∀ m ∈ (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).support,
            m + Finsupp.single (3 : Fin 4) 1 ∈ (toGen R_row).support := by
          intro m hm
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rw [MvPolynomial.coeff_pderiv] at hm
          intro h0; apply hm; rw [h0, zero_mul]
        have hsub_le (m : Fin 4 →₀ ℕ) (hm : m ∈ (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).support) :
            m.sum (fun _ a => a) ≤ (shape4 (toGen R_row)).b - 1 ∧
            (Finsupp.weight (fun i : Fin 4 => i.val)) m ≤ (shape4 (toGen R_row)).j - 3 ∧
            m 3 ≤ (shape4 (toGen R_row)).t - 1 := by
          have hm' := hsupp m hm
          have hb' : (m + Finsupp.single (3 : Fin 4) 1).sum (fun _ a => a) ≤ (shape4 (toGen R_row)).b :=
            Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) hm'
          have hj' : (Finsupp.weight (fun i : Fin 4 => i.val)) (m + Finsupp.single (3 : Fin 4) 1) ≤ (shape4 (toGen R_row)).j := by
            unfold shape4 MvPolynomial.weightedTotalDegree
            exact Finset.le_sup (f := Finsupp.weight (fun i : Fin 4 => i.val)) hm'
          have ht' : (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (shape4 (toGen R_row)).t := by
            change (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (toGen R_row).degreeOf 3
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm'
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hb'
          rw [map_add] at hj'
          have hsing3 : (Finsupp.weight (fun i : Fin 4 => i.val)) (Finsupp.single (3 : Fin 4) 1) = 3 := by
            rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_mul _)]; decide
          rw [hsing3] at hj'
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at ht'
          omega
        refine ⟨?_, ?_, ?_⟩
        · change (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).totalDegree ≤ (shape R_row).b - 1
          rw [MvPolynomial.totalDegree, ← hshR]
          exact Finset.sup_le fun m hm => (hsub_le m hm).1
        · change (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))).j ≤ (shape R_row).j - 3
          rw [← hshR]; unfold shape4 MvPolynomial.weightedTotalDegree
          exact Finset.sup_le fun m hm => (hsub_le m hm).2.1
        · change (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).degreeOf 3 ≤ (shape R_row).t - 1
          rw [← hshR, MvPolynomial.degreeOf_eq_sup]
          exact Finset.sup_le fun m hm => (hsub_le m hm).2.2
      have hpd_ne : MvPolynomial.pderiv (3 : Fin 4) (toGen R_row) ≠ 0 := by
        have ht_pos : 1 ≤ (toGen R_row).degreeOf 3 := by
          have := hp_parts.1; rw [← hshR] at this; exact this
        have ht_lt : (toGen R_row).degreeOf 3 < K1.p := by
          have := hp_parts.2.1; rw [← hshR] at this; exact this.trans_lt (by decide)
        have hne_supp : (toGen R_row).support.Nonempty := MvPolynomial.support_nonempty.mpr hRgen0
        obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_sup (toGen R_row).support hne_supp (fun s : Fin 4 →₀ ℕ => s 3)
        rw [← MvPolynomial.degreeOf_eq_sup] at hm₀_eq
        let m₁ : Fin 4 →₀ ℕ := m₀ - Finsupp.single 3 1
        have hm₁_add : m₁ + Finsupp.single 3 1 = m₀ := by
          ext i; simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply]
          by_cases hi : i = 3
          · subst hi; simp only [Finsupp.single_eq_same]; omega
          · simp [Finsupp.single_eq_of_ne hi]
        intro h0
        have hc : (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).coeff m₁ = 0 := by rw [h0]; rfl
        rw [MvPolynomial.coeff_pderiv, hm₁_add] at hc
        have hm1_val : m₁ 3 + 1 = m₀ 3 := by
          have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hm₁_add
          simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using this
        have hcast_eq : ((m₁ 3 : ℕ) : GenericField) + 1 = ((m₀ 3 : ℕ) : GenericField) := by
          rw [← Nat.cast_add_one, hm1_val]
        rw [hcast_eq] at hc
        have hcast_ne : ((m₀ 3 : ℕ) : GenericField) ≠ 0 := by
          intro hz
          have hgeom : ((m₀ 3 : ℕ) : Geom) = 0 := by
            have hinj : Function.Injective (algebraMap Geom GenericField) :=
              (IsFractionRing.injective (Polynomial Geom) GenericField).comp Polynomial.C_injective
            exact hinj (by simpa only [map_natCast, map_zero] using hz)
          have hdvd : K1.p ∣ m₀ 3 := (CharP.cast_eq_zero_iff Geom K1.p (m₀ 3)).mp hgeom
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀) hcast_ne hc
      have hrel_sep : IsRelPrime (toGen R_row) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) := by
        refine hR_gen_irr.isRelPrime_iff_not_dvd.mpr fun ⟨U, hU⟩ => ?_
        have hU0 : U ≠ 0 := fun h0 => hpd_ne (by rw [hU, h0, mul_zero])
        have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) hRgen0 hU0
        have hpd_t : (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))).t ≤ (shape R_row).t - 1 :=
          hpd_shape.2.2
        rw [hU, hmul.2.2, hshR] at hpd_t
        have ht1 : 1 ≤ (shape R_row).t := hp_parts.1
        omega
      have hS2_ge2_le : 1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) ≤
          Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (shape R_row))
            (chShape ⟨(shape R_row).b - 1, (shape R_row).j - 3, (shape R_row).t - 1⟩) := by
        have hbent := bent_mixed_weighted_77 hm S2_ge2 Γ₂
          (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hZ)))
          g0B (toGen R_row) hR_gen_irr (by rw [hshR]; exact hp_parts.1)
          (by rw [hshR]; exact hp_parts.2.1.trans_lt (by decide))
          (fun ZP hZ => (Finset.mem_filter.mp (Finset.filter_subset _ _ hZ)).2)
          hbox_g0 hg0_jb hg0_t1 hg0_3t (toGen R_row) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))
          hRgen0 hpd_ne hrel_sep
        have hpd_box : InBox (chShape (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))))
            (chShape ⟨(shape R_row).b - 1, (shape R_row).j - 3, (shape R_row).t - 1⟩) := by
          unfold chShape InBox
          exact ⟨max_le (hpd_shape.1.trans (le_max_left _ _)) (hpd_shape.2.1.trans (le_max_right _ _)),
            hpd_shape.2.1, hpd_shape.2.2⟩
        have hchR_ok : (chShape (shape4 (toGen R_row))).j ≤ (chShape (shape4 (toGen R_row))).b ∧
            3 * (chShape (shape4 (toGen R_row))).t ≤ (chShape (shape4 (toGen R_row))).j := by
          unfold chShape; exact ⟨le_max_right _ _, by rw [hshR]; exact hp_parts.2.2.1⟩
        have hba_mono := Koala6978.Jet4.Subcase2bCore.B_A_mono_right hg0_jb hg0_t1 hg0_3t hchR_ok hpd_box
        rw [hshR] at hba_mono
        have hsum_ge : 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) ≤
            ∑ ZP ∈ S2_ge2, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
              orderAtPrimeGen0 (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) * (Γ₂ ZP).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ZP hZP => ?_
          have hZ1 := Finset.mem_filter.mp hZP
          have hZ2 := Finset.mem_filter.mp hZ1.1
          haveI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZ2.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
          have hv2 : 2 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) := by
            have := hZ1.2; rwa [orderAtPrimeGen0_of_isPrime] at this
          have hvpd : orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) - 1 ≤
              orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) :=
            orderAtPrimeGen_pderiv_ge _ 3 hRgen0 hpd_ne
          rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
          have hm2 : 2 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) *
              orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) := by
            calc 2 = 2 * 1 := (mul_one 2).symm
              _ ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) *
                  orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) :=
                  Nat.mul_le_mul hv2 (by omega)
          exact Nat.mul_le_mul_right _ hm2
        calc 1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)
            = 1920 * (2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)) := by ring
          _ ≤ 1920 * (∑ ZP ∈ S2_ge2, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
                orderAtPrimeGen0 (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) * (Γ₂ ZP).card) :=
              Nat.mul_le_mul_left 1920 hsum_ge
          _ ≤ _ := hbent.trans (by rw [hshR]; exact hba_mono)
      have hsplit : (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤ (∑ ZP ∈ S2_1, (Γ₂ ZP).card) + ∑ ZP ∈ S2_ge2, (Γ₂ ZP).card :=
        (Finset.sum_le_sum_of_subset hS2_cov).trans (finset_sum_union_le_nat _ _ _)
      have hcomb : 1920 * (2 * (L + 1)) * (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤
          1920 * (2 * (L + 1)) * capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT := by
        have hba := pers_ba_24k_le hp_parts.1 hp_parts.2.1 hp_parts.2.2.1 hp_parts.2.2.2.1
          hR_b1 hp_parts.2.2.2.2 hR_jt
        have h1 : 2 * (1920 * (L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)) +
            (L + 1) * (1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)) =
            1920 * (2 * (L + 1)) * ((∑ ZP ∈ S2_1, (Γ₂ ZP).card) + ∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) := by ring
        have h2 := Nat.add_le_add (Nat.mul_le_mul_left 2 hS2_1_le) (Nat.mul_le_mul_left (L + 1) hS2_ge2_le)
        rw [h1] at h2
        exact ((Nat.mul_le_mul_left (1920 * (2 * (L + 1))) hsplit).trans h2).trans hba
      have hfin : (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤ capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT := by
        have hpos : 0 < 1920 * (2 * (L + 1)) := by omega
        rw [Nat.mul_assoc (1920 * (2 * (L + 1)))] at hcomb
        exact Nat.le_of_mul_le_mul_left hcomb hpos
      have hgt' : capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT < ∑ ZP ∈ S2, (Γ₂ ZP).card := by
        convert hgt using 2
      omega

/-! ## Section 4: Box-Shrink Kills on `U_24K` (`≤ 1` of `t=2,j≥8,b≥4` and `≤ 2` of `(3,8,2)`) -/

private theorem foldl_range_add (f : ℕ → ℕ) (init n : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, Nat.add_assoc]

private theorem boxKillBlock_68_chk_sh1 : boxKillBlock24K 68 8 16 4 870 < 697598338040624532 := by decide +kernel
private theorem boxKillBlock_160_chk_sh1 : boxKillBlock24K 160 9 24 6 580 < 697598338040624532 := by decide +kernel

private theorem box_shrink_kill_24k
    (need : ℕ)
    (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (hsum_d : need ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r)
    (hd_le : ∀ r, d r ≤ symCount24000)
    (hU_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (U r) = d r)
    (hU_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P.support ⊆ jetColumns24000)
    (sh db dj dt K_max : ℕ)
    (hK_le : sh + K_max ≤ maxOrder24000)
    (hK_hi : 32160 < (K_max + 1) * db ∨ 13920 < (K_max + 1) * dj ∨ 4320 < (K_max + 1) * dt)
    (hkill : boxKillBlock24K sh db dj dt K_max < need)
    (H : GenJets) (hH0 : H ≠ 0)
    (hHb : db ≤ (shape4 H).b) (hHj : dj ≤ (shape4 H).j) (hHt : dt ≤ (shape4 H).t)
    (hH_dvd : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, H ^ (r - sh) ∣ P) :
    False := by
  have hU_jet (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) : U r ≤ jetSubmodule24000 GenericField := by
    intro P hP
    rw [jetSubmodule24000, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    exact jetExponents24000_finite.mem_toFinset.mp (hU_supp r hr P hP hm)
  have hU_box (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) : U r ≤ Box4Submodule GenericField 32160 13920 4320 := by
    intro P hP
    rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    obtain ⟨h1, h2, h3, _⟩ := jetExponents24000_finite.mem_toFinset.mp (hU_supp r hr P hP hm)
    have hg : m.sum (fun _ c => c) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    have ho : m.sum (fun i c => i.val * c) = m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    exact ⟨hg ▸ h1, ho ▸ h2, h3⟩
  have hshape_pow (k : ℕ) :
      k * (shape4 H).b ≤ (shape4 (H ^ k)).b ∧
      k * (shape4 H).j ≤ (shape4 (H ^ k)).j ∧
      k * (shape4 H).t ≤ (shape4 (H ^ k)).t := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) (pow_ne_zero k hH0) hH0
      rw [← pow_succ] at hm
      exact ⟨by rw [hm.1, Nat.succ_mul]; omega, by rw [hm.2.1, Nat.succ_mul]; omega,
        by rw [hm.2.2, Nat.succ_mul]; omega⟩
  have hd_zero_of_gt (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) (hgt : sh + K_max < r) : d r = 0 := by
    have hk : K_max + 1 ≤ r - sh := by omega
    have hbot : U r = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro P hP
      by_contra hP0
      obtain ⟨Q, hQ⟩ := hH_dvd r hr P hP
      have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hQ, h0, mul_zero])
      have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) (pow_ne_zero (r - sh) hH0) hQ0
      have hsp := hshape_pow (r - sh)
      have hPbox : (shape4 P).b ≤ 32160 ∧ (shape4 P).j ≤ 13920 ∧ (shape4 P).t ≤ 4320 := by
        have hPb := hU_box r hr hP
        rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff] at hPb
        refine ⟨Finset.sup_le fun m hm => (hPb hm).1, ?_, ?_⟩
        · unfold shape4 MvPolynomial.weightedTotalDegree
          refine Finset.sup_le fun m hm => ?_
          have h2 := (hPb hm).2.1
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, mul_comm] using h2
        · change P.degreeOf 3 ≤ 4320; rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.sup_le fun m hm => (hPb hm).2.2
      rw [← hQ] at hm
      have hb_le : (K_max + 1) * db ≤ (shape4 P).b := by
        calc (K_max + 1) * db ≤ (r - sh) * db := Nat.mul_le_mul_right db hk
          _ ≤ (r - sh) * (shape4 H).b := Nat.mul_le_mul_left _ hHb
          _ ≤ (shape4 (H ^ (r - sh))).b := hsp.1
          _ ≤ (shape4 P).b := by omega
      have hj_le : (K_max + 1) * dj ≤ (shape4 P).j := by
        calc (K_max + 1) * dj ≤ (r - sh) * dj := Nat.mul_le_mul_right dj hk
          _ ≤ (r - sh) * (shape4 H).j := Nat.mul_le_mul_left _ hHj
          _ ≤ (shape4 (H ^ (r - sh))).j := hsp.2.1
          _ ≤ (shape4 P).j := by omega
      have ht_le : (K_max + 1) * dt ≤ (shape4 P).t := by
        calc (K_max + 1) * dt ≤ (r - sh) * dt := Nat.mul_le_mul_right dt hk
          _ ≤ (r - sh) * (shape4 H).t := Nat.mul_le_mul_left _ hHt
          _ ≤ (shape4 (H ^ (r - sh))).t := hsp.2.2
          _ ≤ (shape4 P).t := by omega
      omega
    rw [← hU_dim r hr, hbot, finrank_bot]
  have hd_mid_lo (r k_lo : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) (hkle : k_lo ≤ r - sh) :
      d r ≤ ambCount24000_ub_shift (32160 - k_lo * db) (13920 - k_lo * dj)
        (4320 - k_lo * dt) (k_lo * db) := by
    let k := r - sh
    have hHk0 : H ^ k ≠ 0 := pow_ne_zero k hH0
    have hsp := hshape_pow k
    have hq_le := quotientSubmodule_le_jetSubmoduleShift24 (hU_jet r hr) (hU_box r hr) hHk0
      ((Nat.mul_le_mul_right db hkle).trans ((Nat.mul_le_mul_left k hHb).trans hsp.1))
      ((Nat.mul_le_mul_right dj hkle).trans ((Nat.mul_le_mul_left k hHj).trans hsp.2.1))
      ((Nat.mul_le_mul_right dt hkle).trans ((Nat.mul_le_mul_left k hHt).trans hsp.2.2))
    have hfin_sh := jetSubmoduleShift24_finite (k := GenericField)
      (32160 - k_lo * db) (13920 - k_lo * dj) (4320 - k_lo * dt) (k_lo * db)
    have hmul_eq : U r ≤ (quotientSubmodule (U r) (H ^ k)).map
        (LinearMap.mulLeft GenericField (H ^ k)) := by
      intro f hf
      obtain ⟨q, hq⟩ := hH_dvd r hr f hf
      refine ⟨q, ?_, by simp [LinearMap.mulLeft_apply]; exact hq.symm⟩
      change H ^ k * q ∈ U r; rwa [← hq]
    have hfin_q : Module.Finite GenericField (quotientSubmodule (U r) (H ^ k)) :=
      Module.Finite.of_injective (Submodule.inclusion hq_le) (Submodule.inclusion_injective hq_le)
    have hfin_map : Module.Finite GenericField
        ((quotientSubmodule (U r) (H ^ k)).map (LinearMap.mulLeft GenericField (H ^ k))) :=
      Module.Finite.map _ _
    have hfr_le : Module.finrank GenericField (U r) ≤
        Module.finrank GenericField (quotientSubmodule (U r) (H ^ k)) :=
      (Submodule.finrank_mono hmul_eq).trans (Submodule.finrank_map_le _ _)
    rw [← hU_dim r hr]
    exact hfr_le.trans ((Submodule.finrank_mono hq_le).trans
      (jetSubmoduleShift24_finrank_le (k := GenericField) _ _ _ _))
  have hsum_le : ∑ r ∈ Finset.Icc 1 maxOrder24000, d r ≤ boxKillBlock24K sh db dj dt K_max := by
    have hsub1 : Finset.Icc 1 maxOrder24000 ⊆
        Finset.Icc 1 sh ∪ Finset.Icc (sh + 1) (sh + K_max) ∪ Finset.Icc (sh + K_max + 1) maxOrder24000 := by
      intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset (f := d) hsub1
    have h2 := (finset_sum_union_le_nat (Finset.Icc 1 sh ∪ Finset.Icc (sh + 1) (sh + K_max))
      (Finset.Icc (sh + K_max + 1) maxOrder24000) d).trans
      (Nat.add_le_add_right (finset_sum_union_le_nat (Finset.Icc 1 sh) (Finset.Icc (sh + 1) (sh + K_max)) d) _)
    have hlo : ∑ r ∈ Finset.Icc 1 sh, d r ≤ sh * S4_24000 := by
      calc _ ≤ ∑ _ ∈ Finset.Icc 1 sh, S4_24000 := Finset.sum_le_sum fun r _ => hd_le r
        _ = sh * S4_24000 := by simp
    have hhi : ∑ r ∈ Finset.Icc (sh + K_max + 1) maxOrder24000, d r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrf := Finset.mem_Icc.mp hr
      exact hd_zero_of_gt r (Finset.mem_Icc.mpr ⟨by omega, hrf.2⟩) (by omega)
    let blkTerm (i : ℕ) : ℕ :=
      let lo := (K_max * i) / 32
      let hi := (K_max * (i + 1)) / 32
      if lo < hi then
        let k := lo + 1
        (hi - lo) * ambCount24000_ub_shift (32160 - k * db) (13920 - k * dj) (4320 - k * dt) (k * db)
      else 0
    have hblk_cov : ∀ n ≤ 32,
        ∑ r ∈ Finset.Icc (sh + 1) (sh + (K_max * n) / 32), d r ≤ ∑ i ∈ Finset.range n, blkTerm i := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ]
        set lo := (K_max * n) / 32
        set hi := (K_max * (n + 1)) / 32
        have hle_lh : lo ≤ hi := Nat.div_le_div_right (Nat.mul_le_mul_left K_max (Nat.le_succ n))
        have hhi_le : hi ≤ K_max := by
          have : K_max * (n + 1) ≤ K_max * 32 := Nat.mul_le_mul_left K_max hn
          exact (Nat.div_le_div_right this).trans (by rw [Nat.mul_div_cancel _ (by decide : 0 < 32)])
        have hsub_n : Finset.Icc (sh + 1) (sh + hi) ⊆
            Finset.Icc (sh + 1) (sh + lo) ∪ Finset.Icc (sh + lo + 1) (sh + hi) := by
          intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
        have hsp := (Finset.sum_le_sum_of_subset (f := d) hsub_n).trans
          (finset_sum_union_le_nat (Finset.Icc (sh + 1) (sh + lo)) (Finset.Icc (sh + lo + 1) (sh + hi)) d)
        have hpiece : ∑ r ∈ Finset.Icc (sh + lo + 1) (sh + hi), d r ≤ blkTerm n := by
          dsimp only [blkTerm]
          change ∑ r ∈ Finset.Icc (sh + lo + 1) (sh + hi), d r ≤
            if lo < hi then (hi - lo) * ambCount24000_ub_shift (32160 - (lo + 1) * db)
              (13920 - (lo + 1) * dj) (4320 - (lo + 1) * dt) ((lo + 1) * db) else 0
          split_ifs with hlt
          · calc ∑ r ∈ Finset.Icc (sh + lo + 1) (sh + hi), d r
                ≤ ∑ _ ∈ Finset.Icc (sh + lo + 1) (sh + hi),
                    ambCount24000_ub_shift (32160 - (lo + 1) * db) (13920 - (lo + 1) * dj)
                      (4320 - (lo + 1) * dt) ((lo + 1) * db) := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  have hrf := Finset.mem_Icc.mp hr
                  exact hd_mid_lo r (lo + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
              _ = (Finset.Icc (sh + lo + 1) (sh + hi)).card *
                    ambCount24000_ub_shift (32160 - (lo + 1) * db) (13920 - (lo + 1) * dj)
                      (4320 - (lo + 1) * dt) ((lo + 1) * db) := by rw [Finset.sum_const, smul_eq_mul]
              _ = (hi - lo) *
                    ambCount24000_ub_shift (32160 - (lo + 1) * db) (13920 - (lo + 1) * dj)
                      (4320 - (lo + 1) * dt) ((lo + 1) * db) := by rw [Nat.card_Icc]; congr 1; omega
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have hih := ih (by omega)
        omega
    have hmid := hblk_cov 32 le_rfl
    rw [Nat.mul_div_cancel _ (by decide : 0 < 32)] at hmid
    have hfold : boxKillBlock24K sh db dj dt K_max = sh * S4_24000 + ∑ i ∈ Finset.range 32, blkTerm i := by
      unfold boxKillBlock24K
      have hfn : (fun acc i =>
        let lo := (K_max * i) / 32
        let hi := (K_max * (i + 1)) / 32
        if lo < hi then
          let k := lo + 1
          acc + (hi - lo) * ambCount24000_ub_shift (32160 - k * db) (13920 - k * dj) (4320 - k * dt) (k * db)
        else acc) = (fun acc i => acc + blkTerm i) := by
        funext acc i; dsimp only [blkTerm]; split_ifs <;> omega
      rw [hfn, foldl_range_add]
    omega
  omega

private theorem coprime_pow_prod_dvd {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {a b f : R} {k : ℕ} (ha : Irreducible a) (hb : Irreducible b) (hna : ¬ Associated a b)
    (hda : a ^ k ∣ f) (hdb : b ^ k ∣ f) : (a * b) ^ k ∣ f := by
  rw [mul_pow]
  have hcop : IsRelPrime (a ^ k) (b ^ k) :=
    IsRelPrime.pow_left (IsRelPrime.pow_right (ha.isRelPrime_iff_not_dvd.mpr fun hd =>
      hna (associated_of_dvd_dvd hd (ha.dvd_symm hb hd))))
  exact hcop.mul_dvd hda hdb

private theorem dvd_of_C_mul_dvd {H P : GenJets} {c : Polynomial Geom} (hc0 : c ≠ 0)
    (hd : H ∣ MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) : H ∣ P := by
  obtain ⟨U, hU⟩ := hd
  have hcG : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc0
  refine ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * U, ?_⟩
  calc P = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ *
            (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcG, map_one, one_mul]
    _ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * (H * U) := by rw [hU]
    _ = H * (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * U) := by ring

private theorem card_row4_t2_ge4_le_one
    (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (hsum_d : 697598338040624532 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r)
    (hd_le : ∀ r, d r ≤ symCount24000)
    (hU_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (U r) = d r)
    (hU_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P.support ⊆ jetColumns24000)
    (hU_clear : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P ≠ 0 →
      ∃ Q : Row 4, ∃ c : Polynomial Geom, c ≠ 0 ∧
        toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P)
    (S : Finset (Row 4))
    (hS_irr : ∀ R ∈ S, Irreducible R)
    (hS_pw : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁ ≠ R₂ → ¬ Associated R₁ R₂)
    (hS_sh : ∀ R ∈ S, 4 ≤ (shape R).b ∧ 8 ≤ (shape R).j ∧ 2 ≤ (shape R).t)
    (hS_dvd : ∀ R ∈ S, ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, (toGen R) ^ (r - 68) ∣ P) :
    S.card ≤ 1 := by
  by_contra hgt
  obtain ⟨R₁, hR₁, R₂, hR₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have h10 : toGen R₁ ≠ 0 := fun h => (hS_irr R₁ hR₁).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have h20 : toGen R₂ ≠ 0 := fun h => (hS_irr R₂ hR₂).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) h10 h20
  rw [shape4_toGen, shape4_toGen] at hm
  have hs1 := hS_sh R₁ hR₁
  have hs2 := hS_sh R₂ hR₂
  refine box_shrink_kill_24k 697598338040624532 d U hsum_d hd_le hU_dim hU_supp 68 8 16 4 870 (by decide) (by decide)
    boxKillBlock_68_chk_sh1 (toGen (R₁ * R₂)) (by rw [map_mul]; exact mul_ne_zero h10 h20)
    (by rw [map_mul]; omega) (by rw [map_mul]; omega) (by rw [map_mul]; omega) (fun r hr P hP => ?_)
  by_cases hP0 : P = 0
  · subst hP0; exact dvd_zero _
  · obtain ⟨Q, c, hc0, hQc⟩ := hU_clear r hr P hP hP0
    have hd1 : R₁ ^ (r - 68) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₁ hR₁) (by omega)
        ((hS_dvd R₁ hR₁ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd2 : R₂ ^ (r - 68) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₂ hR₂) (by omega)
        ((hS_dvd R₂ hR₂ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd12 : (R₁ * R₂) ^ (r - 68) ∣ Q :=
      coprime_pow_prod_dvd (hS_irr R₁ hR₁) (hS_irr R₂ hR₂) (hS_pw R₁ hR₁ R₂ hR₂ hne) hd1 hd2
    have hdg : (toGen (R₁ * R₂)) ^ (r - 68) ∣ toGen Q := by
      rw [← map_pow]; exact map_dvd toGen hd12
    rw [hQc] at hdg
    exact dvd_of_C_mul_dvd hc0 hdg

private theorem card_row4_p382_le_two
    (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (hsum_d : 697598338040624532 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r)
    (hd_le : ∀ r, d r ≤ symCount24000)
    (hU_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (U r) = d r)
    (hU_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P.support ⊆ jetColumns24000)
    (hU_clear : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P ≠ 0 →
      ∃ Q : Row 4, ∃ c : Polynomial Geom, c ≠ 0 ∧
        toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P)
    (S : Finset (Row 4))
    (hS_irr : ∀ R ∈ S, Irreducible R)
    (hS_pw : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁ ≠ R₂ → ¬ Associated R₁ R₂)
    (hS_sh : ∀ R ∈ S, 3 ≤ (shape R).b ∧ 8 ≤ (shape R).j ∧ 2 ≤ (shape R).t)
    (hS_dvd : ∀ R ∈ S, ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, (toGen R) ^ (r - 160) ∣ P) :
    S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨R₁, hR₁, R₂, hR₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hne3 : (S.erase R₁ |>.erase R₂).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_erase_of_mem hR₁
    have h2 : R₂ ∈ S.erase R₁ := Finset.mem_erase.mpr ⟨hne12.symm, hR₂⟩
    have h2c := Finset.card_erase_of_mem h2
    omega
  obtain ⟨R₃, hR₃e⟩ := hne3
  have hne32 : R₃ ≠ R₂ := (Finset.mem_erase.mp hR₃e).1
  have hR₃1 := Finset.mem_erase.mp (Finset.mem_erase.mp hR₃e).2
  have hne31 : R₃ ≠ R₁ := hR₃1.1
  have hR₃ : R₃ ∈ S := hR₃1.2
  have h10 : toGen R₁ ≠ 0 := fun h => (hS_irr R₁ hR₁).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have h20 : toGen R₂ ≠ 0 := fun h => (hS_irr R₂ hR₂).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have h30 : toGen R₃ ≠ 0 := fun h => (hS_irr R₃ hR₃).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have hm12 := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) h10 h20
  have hm123 := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) (mul_ne_zero h10 h20) h30
  rw [shape4_toGen, shape4_toGen] at hm12
  rw [shape4_toGen] at hm123
  have hs1 := hS_sh R₁ hR₁
  have hs2 := hS_sh R₂ hR₂
  have hs3 := hS_sh R₃ hR₃
  refine box_shrink_kill_24k 697598338040624532 d U hsum_d hd_le hU_dim hU_supp 160 9 24 6 580 (by decide) (by decide)
    boxKillBlock_160_chk_sh1 (toGen (R₁ * R₂ * R₃))
    (by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h10 h20) h30)
    (by rw [map_mul, map_mul]; omega) (by rw [map_mul, map_mul]; omega) (by rw [map_mul, map_mul]; omega)
    (fun r hr P hP => ?_)
  by_cases hP0 : P = 0
  · subst hP0; exact dvd_zero _
  · obtain ⟨Q, c, hc0, hQc⟩ := hU_clear r hr P hP hP0
    have hd1 : R₁ ^ (r - 160) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₁ hR₁) (by omega)
        ((hS_dvd R₁ hR₁ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd2 : R₂ ^ (r - 160) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₂ hR₂) (by omega)
        ((hS_dvd R₂ hR₂ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd3 : R₃ ^ (r - 160) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₃ hR₃) (by omega)
        ((hS_dvd R₃ hR₃ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd12 : (R₁ * R₂) ^ (r - 160) ∣ Q :=
      coprime_pow_prod_dvd (hS_irr R₁ hR₁) (hS_irr R₂ hR₂) (hS_pw R₁ hR₁ R₂ hR₂ hne12) hd1 hd2
    have hcop3 : IsRelPrime ((R₁ * R₂) ^ (r - 160)) (R₃ ^ (r - 160)) := by
      refine IsRelPrime.pow_left (IsRelPrime.pow_right (IsRelPrime.mul_left ?_ ?_))
      · exact (hS_irr R₁ hR₁).isRelPrime_iff_not_dvd.mpr fun hd =>
          hS_pw R₁ hR₁ R₃ hR₃ hne31.symm (associated_of_dvd_dvd hd ((hS_irr R₁ hR₁).dvd_symm (hS_irr R₃ hR₃) hd))
      · exact (hS_irr R₂ hR₂).isRelPrime_iff_not_dvd.mpr fun hd =>
          hS_pw R₂ hR₂ R₃ hR₃ hne32.symm (associated_of_dvd_dvd hd ((hS_irr R₂ hR₂).dvd_symm (hS_irr R₃ hR₃) hd))
    have hd123 : (R₁ * R₂ * R₃) ^ (r - 160) ∣ Q := by
      rw [mul_pow]; exact hcop3.mul_dvd hd12 hd3
    have hdg : (toGen (R₁ * R₂ * R₃)) ^ (r - 160) ∣ toGen Q := by
      rw [← map_pow]; exact map_dvd toGen hd123
    rw [hQc] at hdg
    exact dvd_of_C_mul_dvd hc0 hdg

/-! ## Section 5: `t2_lead_reg_bound_24b` (`bq ≤ 21`) & `gamma_lead_24k_bound_77` (`≤ 20.0 T`) -/

private theorem pderiv_castSucc_liftLower (i : Fin 3) (R : Row 3) :
    MvPolynomial.pderiv i.castSucc (liftLower R) = liftLower (MvPolynomial.pderiv i R) := by
  unfold liftLower
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add,
      map_mul, map_mul, MvPolynomial.rename_X, ha]
    simp only [MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji; simp [Pi.single_eq_same]
    · have hne : j.castSucc ≠ i.castSucc := mt (Fin.castSucc_injective 3).eq_iff.mp hji
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]

/-- Helper: `MvPolynomial.pderiv 3 (liftLower R) = 0`. -/
private theorem pderiv3_liftLower (R : Row 3) : MvPolynomial.pderiv (3 : Fin 4) (liftLower R) = 0 := by
  apply MvPolynomial.ext; intro m
  rw [MvPolynomial.coeff_pderiv]
  have hnot : m + Finsupp.single (3 : Fin 4) 1 ∉ (liftLower R).support := by
    intro hm
    have hle : (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (liftLower R).degreeOf 3 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
    rw [degreeOf_liftLower, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]; rfl

/-- Helper: `separant (lowerFlow q) = C 3 * liftLower (pderiv 2 q)`. -/
private theorem separant_lowerFlow (q : Row 3) :
    separant (lowerFlow q) =
      MvPolynomial.C ((3 : ℕ) : Polynomial Geom) * liftLower (MvPolynomial.pderiv 2 q) := by
  unfold separant lowerFlow K1_13_6.partialFlow
  have hcd0 : MvPolynomial.pderiv (3 : Fin 4) (K1_13_6.coefficientDerivative (liftLower q)) = 0 := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_pderiv]
    have hnot : m + Finsupp.single (3 : Fin 4) 1 ∉ (liftLower q).support := by
      intro hm
      have hle : (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (liftLower q).degreeOf 3 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
      rw [degreeOf_liftLower, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    have hcoeff : (K1_13_6.coefficientDerivative (liftLower q)).coeff (m + Finsupp.single (3 : Fin 4) 1) = 0 := by
      unfold K1_13_6.coefficientDerivative
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_zero (fun s hs => ite_eq_right (by rintro rfl; exact hnot hs))]
    rw [hcoeff, zero_mul]; rfl
  rw [map_add, hcd0, zero_add, map_sum, Finset.sum_eq_single (2 : Fin 3)]
  · rw [pderiv_castSucc_liftLower, MvPolynomial.pderiv_mul, pderiv3_liftLower, mul_zero, add_zero,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      show (2 : Fin 3).succ = (3 : Fin 4) by decide, MvPolynomial.pderiv_X_self, mul_one,
      Polynomial.C_eq_natCast]
    rfl
  · intro i _ hi
    have hne : i.succ ≠ (3 : Fin 4) := by fin_cases i <;> simp at hi ⊢ <;> decide
    have hp0 : MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv i.castSucc (liftLower q)) = 0 := by
      rw [pderiv_castSucc_liftLower, pderiv3_liftLower]
    rw [MvPolynomial.pderiv_mul, hp0, mul_zero, add_zero, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne,
      zero_mul, mul_zero, add_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Helper: `((3 : ℕ) : Polynomial Geom) ≠ 0`. -/
private theorem three_poly_ne_zero : ((3 : ℕ) : Polynomial Geom) ≠ 0 := by
  intro h3p
  have h3g : ((3 : ℕ) : Geom) = 0 :=
    Polynomial.C_injective (by simpa only [Polynomial.C_eq_natCast, map_zero] using h3p)
  have hdvd : K1.p ∣ 3 := (CharP.cast_eq_zero_iff Geom K1.p 3).mp h3g
  have hle := Nat.le_of_dvd (by decide) hdvd
  have : 3 < K1.p := by decide
  omega

/-- Helper: `pderiv 2 q ≠ 0` whenever `0 < q.degreeOf 2 < K1.p`. -/
private theorem pderiv2_row3_ne_zero {q : Row 3} (hq : q ≠ 0)
    (hpos : 0 < q.degreeOf 2) (hlt : q.degreeOf 2 < K1.p) :
    MvPolynomial.pderiv (2 : Fin 3) q ≠ 0 := by
  have hne_q : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_sup q.support hne_q (fun s : Fin 3 →₀ ℕ => s 2)
  rw [← MvPolynomial.degreeOf_eq_sup] at hm₀_eq
  let m₁ : Fin 3 →₀ ℕ := m₀ - Finsupp.single 2 1
  have hm₁_add : m₁ + Finsupp.single 2 1 = m₀ := by
    ext i; simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hi : i = 2
    · subst hi; simp only [Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hi]
  intro hp0
  have hc : (MvPolynomial.pderiv (2 : Fin 3) q).coeff m₁ = 0 := by rw [hp0]; rfl
  rw [MvPolynomial.coeff_pderiv, hm₁_add] at hc
  have hm1_val : m₁ 2 + 1 = m₀ 2 := by
    have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hm₁_add
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using this
  have hcast_eq : ((m₁ 2 : ℕ) : Polynomial Geom) + 1 = ((m₀ 2 : ℕ) : Polynomial Geom) := by
    rw [← Nat.cast_add_one, hm1_val]
  rw [hcast_eq] at hc
  have hcast_ne : ((m₀ 2 : ℕ) : Polynomial Geom) ≠ 0 := by
    intro hcz
    have hg : ((m₀ 2 : ℕ) : Geom) = 0 :=
      Polynomial.C_injective (by simpa only [Polynomial.C_eq_natCast, map_zero] using hcz)
    have hdvd : K1.p ∣ m₀ 2 := (CharP.cast_eq_zero_iff Geom K1.p (m₀ 2)).mp hg
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀) hcast_ne hc


private theorem coeff_optionEquivLeft_eq {r : ℕ} (P : MvPolynomial (Option (Fin r)) (Polynomial Geom))
    (k : ℕ) (e : Fin r →₀ ℕ) :
    ((MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin r) P).coeff k).coeff e =
      P.coeff (Finsupp.optionElim k e) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.optionEquivLeft_monomial, Polynomial.coeff_monomial]
    by_cases hk : m none = k
    · rw [hk, Finsupp.single_eq_same, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.some m = e ↔ m = Finsupp.optionElim k e := by
        constructor
        · intro h; ext o; cases o with
          | none => simp [Finsupp.optionElim, hk]
          | some i => simpa [Finsupp.optionElim] using congrArg (fun f : Fin r →₀ ℕ => f i) h
        · intro h; ext i; simpa [Finsupp.optionElim] using congrArg (fun f : Option (Fin r) →₀ ℕ => f (some i)) h
      by_cases he : Finsupp.some m = e
      · rw [ite_eq_left he, ite_eq_left (hiff.mp he)]
      · rw [ite_eq_right he, ite_eq_right (fun h => he (hiff.mpr h))]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hk), MvPolynomial.coeff_monomial]
      have hne : m ≠ Finsupp.optionElim k e := fun h => hk (by
        have := congrArg (fun f : Option (Fin r) →₀ ℕ => f none) h; simpa [Finsupp.optionElim] using this)
      rw [ite_eq_right hne]; rfl
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add]
    change ((MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin r) p).coeff k).coeff e +
        ((MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin r) q).coeff k).coeff e =
      p.coeff (Finsupp.optionElim k e) + q.coeff (Finsupp.optionElim k e)
    rw [ihp, ihq]

private theorem natDegree_coeff_view_le {r : ℕ} {R : Row (r + 1)} {D_x : ℕ}
    (hdeg : ∀ e ∈ R.support, (R.coeff e).natDegree ≤ D_x) (k : ℕ) :
    ∀ e ∈ ((K1_13_5_1.view (r := r) R).coeff k).support,
      (((K1_13_5_1.view (r := r) R).coeff k).coeff e).natDegree ≤ D_x := by
  intro e he
  have hs := (MvPolynomial.mem_support_coeff_optionEquivLeft _).mp he
  have hcoeff : ((K1_13_5_1.view (r := r) R).coeff k).coeff e =
      (MvPolynomial.rename finSuccEquivLast R).coeff (Finsupp.optionElim k e) :=
    coeff_optionEquivLeft_eq (MvPolynomial.rename finSuccEquivLast R) k e
  rw [hcoeff]
  have hr_supp : Finsupp.optionElim k e ∈ (MvPolynomial.rename finSuccEquivLast R).support := hs
  rw [MvPolynomial.support_rename_of_injective finSuccEquivLast.injective, Finset.mem_image] at hr_supp
  obtain ⟨m, hm, hm_eq⟩ := hr_supp
  rw [← hm_eq, MvPolynomial.coeff_rename_mapDomain _ finSuccEquivLast.injective]
  exact hdeg m hm

private theorem natDegree_coeff_dvd_row3 {q P : Row 3} {D_x : ℕ}
    (hP0 : P ≠ 0) (hdvd : q ∣ P)
    (hPdeg : ∀ e ∈ P.support, (P.coeff e).natDegree ≤ D_x) :
    ∀ e ∈ q.support, (q.coeff e).natDegree ≤ D_x := by
  have hdvd4 : liftLower q ∣ liftLower P := by
    obtain ⟨u, rfl⟩ := hdvd; exact ⟨liftLower u, by simp [liftLower]⟩
  have hP40 : liftLower P ≠ 0 := liftLower_ne_zero hP0
  have hP4deg : ∀ e ∈ (liftLower P).support, ((liftLower P).coeff e).natDegree ≤ D_x := by
    intro e he
    rw [liftLower, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3), Finset.mem_image] at he
    obtain ⟨m, hm, rfl⟩ := he
    rw [liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
    exact hPdeg m hm
  have hq4 := Koala6978.Jet4.Subcase2bRoute.natDegree_le_of_dvd_row4 hP40 hdvd4 hP4deg
  intro e he
  have he4 : Finsupp.mapDomain Fin.castSucc e ∈ (liftLower q).support := by
    rw [liftLower, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)]
    exact Finset.mem_image_of_mem _ he
  have h := hq4 _ he4
  rwa [liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)] at h

private theorem natDegree_coeff_lowerFlow_le {q : Row 3} {D_x : ℕ}
    (hq : ∀ e ∈ q.support, (q.coeff e).natDegree ≤ D_x) :
    ∀ e ∈ (lowerFlow q).support, ((lowerFlow q).coeff e).natDegree ≤ D_x := by
  have hl_deg : ∀ e : JetExp, ((liftLower q).coeff e).natDegree ≤ D_x := by
    intro e
    by_cases he : e ∈ (liftLower q).support
    · rw [liftLower, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3), Finset.mem_image] at he
      obtain ⟨m, hm, rfl⟩ := he
      rw [liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
      exact hq m hm
    · rw [MvPolynomial.notMem_support_iff.mp he]; simp
  have hderiv_deg (p : Polynomial Geom) : p.derivative.natDegree ≤ p.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hcd_deg (e : JetExp) : ((K1_13_6.coefficientDerivative (liftLower q)).coeff e).natDegree ≤ D_x := by
    unfold K1_13_6.coefficientDerivative
    rw [MvPolynomial.coeff_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m _ => ?_)
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact (hderiv_deg _).trans (hl_deg m)
    · simp
  have hX_mul (p : Row 4) (j : Fin 4) (e : JetExp) :
      ((MvPolynomial.X j * p).coeff e).natDegree ≤ (p.coeff (e - Finsupp.single j 1)).natDegree := by
    rw [MvPolynomial.coeff_mul]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab hab => ?_)
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.coeff_X']
    split_ifs with h1
    · have hab' : Finsupp.single j 1 + ab.2 = e := by simpa [h1] using Finset.mem_antidiagonal.mp hab
      rw [one_mul, ← hab', add_tsub_cancel_left]
    · simp
  have hterm_deg (i : Fin 3) (e : JetExp) :
      ((MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc (liftLower q)).coeff e).natDegree ≤ D_x := by
    rw [mul_assoc, MvPolynomial.coeff_C_mul]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((hX_mul _ _ _).trans ?_)
    rw [MvPolynomial.coeff_pderiv]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, Polynomial.natDegree_natCast, add_zero]
    exact hl_deg _
  intro e _
  unfold lowerFlow K1_13_6.partialFlow
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (hcd_deg e) ?_)
  exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => hterm_deg i e)


theorem t2_lead_reg_bound_24b {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (q₀ : Row 3) (hq : Irreducible q₀) (hpos : 0 < q₀.degreeOf 2)
    (hb1 : 1 ≤ q₀.totalDegree) (hb21 : q₀.totalDegree ≤ 21)
    (hj2 : 2 ≤ indexDegree q₀) (hj4 : indexDegree q₀ ≤ 4)
    (hq_xdeg : ∀ e ∈ q₀.support, (q₀.coeff e).natDegree ≤ 538956000)
    (hreg : ∀ γ ∈ Γ, atJet q₀ (extend (s γ)) = 0 ∧ atJet (MvPolynomial.pderiv 2 q₀) (extend (s γ)) ≠ 0) :
    Γ.card ≤ t2qCost q₀.totalDegree (indexDegree q₀) := by
  classical
  set bq := q₀.totalDegree
  set jq := indexDegree q₀
  have hsep_lf := separant_lowerFlow q₀
  have hlf_box : InBox (shape (lowerFlow q₀)) ⟨bq, jq + 1, 1⟩ :=
    lowerFlow_box_77 hb1 hj2 le_rfl le_rfl
  have hp21 : 21 < K1.p := by decide
  have hp2_ne : MvPolynomial.pderiv (2 : Fin 3) q₀ ≠ 0 :=
    pderiv2_row3_ne_zero hq.ne_zero hpos ((q₀.degreeOf_le_totalDegree 2).trans_lt (by omega))
  have hsep_lf_ne : separant (lowerFlow q₀) ≠ 0 := by
    rw [hsep_lf]
    have h3 : MvPolynomial.C ((3 : ℕ) : Polynomial Geom) ≠ (0 : Row 4) := fun h => by
      have h0 := congrArg (fun P : Row 4 => P.coeff 0) h
      simp only [MvPolynomial.coeff_C, ite_true] at h0; exact three_poly_ne_zero h0
    exact mul_ne_zero h3 (liftLower_ne_zero hp2_ne)
  have hlf_ne : lowerFlow q₀ ≠ 0 := fun h0 => hsep_lf_ne (by rw [h0]; simp [separant])
  have hlf_t1 : (lowerFlow q₀).degreeOf 3 = 1 := by
    have hle1 : (lowerFlow q₀).degreeOf 3 ≤ 1 := hlf_box.2.2
    have hpos1 : 1 ≤ (lowerFlow q₀).degreeOf 3 := by
      by_contra h0; have hd0 : (lowerFlow q₀).degreeOf 3 = 0 := by omega
      apply hsep_lf_ne; unfold separant; apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_pderiv]
      have hnot : m + Finsupp.single (3 : Fin 4) 1 ∉ (lowerFlow q₀).support := by
        intro hms
        have hle : ((m + Finsupp.single (3 : Fin 4) 1 : JetExp) (3 : Fin 4)) ≤ (lowerFlow q₀).degreeOf 3 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : JetExp => s 3) hms
        rw [hd0, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]; rfl
    omega
  -- Extract unique irreducible `t = 1` factor `f₀ ∣ lowerFlow q₀`
  letI : StrongNormalizationMonoid (Row 4) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let M := UniqueFactorizationMonoid.normalizedFactors (lowerFlow q₀)
  have hM_prod : Associated M.prod (lowerFlow q₀) := UniqueFactorizationMonoid.prod_normalizedFactors hlf_ne
  have hM_sum : (M.map fun g => g.degreeOf 3).sum = 1 := by
    have hdeg_assoc : M.prod.degreeOf 3 = (lowerFlow q₀).degreeOf 3 := by
      obtain ⟨u, hu⟩ := hM_prod
      have hMp0 : M.prod ≠ 0 := fun h0 => hlf_ne (by rw [← hu, h0, zero_mul])
      rw [← hu, MvPolynomial.degreeOf_mul_eq hMp0 u.ne_zero]
      have hu_deg : (u : Row 4).degreeOf 3 = 0 := by
        have hmul := MvPolynomial.degreeOf_mul_eq (n := 3) u.ne_zero u⁻¹.ne_zero
        have h1 : (u : Row 4) * (u⁻¹ : (Row 4)ˣ) = 1 := Units.mul_inv u
        rw [h1, MvPolynomial.degreeOf_one] at hmul; omega
      omega
    rw [← hlf_t1, ← hdeg_assoc]
    have hsum_deg : ∀ Ms : Multiset (Row 4), (∀ g ∈ Ms, g ≠ 0) →
        (Ms.map fun g => g.degreeOf 3).sum = Ms.prod.degreeOf 3 := by
      intro Ms; induction Ms using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hne
        simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
        have ha0 := hne a (Multiset.mem_cons_self _ _)
        have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hne 0 (Multiset.mem_cons_of_mem h) rfl
        rw [MvPolynomial.degreeOf_mul_eq ha0 hs0, ih (fun g hg => hne g (Multiset.mem_cons_of_mem hg))]
    exact hsum_deg M (fun g hg => (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).ne_zero)
  have hex_f0 : ∃ f₀ ∈ M, f₀.degreeOf 3 = 1 := by
    by_contra hno; push Not at hno
    have h0 : ∀ g ∈ M, g.degreeOf 3 = 0 := fun g hg => by
      have hle : g.degreeOf 3 ≤ (M.map fun x => x.degreeOf 3).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hg)
      have := hno g hg; omega
    have hsum0 : (M.map fun g => g.degreeOf 3).sum = 0 :=
      Multiset.sum_eq_zero fun x hx => by obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx; exact h0 g hg
    omega
  obtain ⟨f₀, hf₀M, hf₀_t1⟩ := hex_f0
  have hf₀_irr : Irreducible f₀ := UniqueFactorizationMonoid.irreducible_of_normalized_factor f₀ hf₀M
  have hf₀_dvd : f₀ ∣ lowerFlow q₀ := (Multiset.dvd_prod hf₀M).trans hM_prod.dvd
  obtain ⟨c₀, hc₀_eq⟩ := hf₀_dvd
  have hc₀_ne : c₀ ≠ 0 := fun h0 => hlf_ne (by rw [hc₀_eq, h0, mul_zero])
  have hc₀_t0 : c₀.degreeOf 3 = 0 := by
    have hmul := MvPolynomial.degreeOf_mul_eq (n := 3) hf₀_irr.ne_zero hc₀_ne
    rw [← hc₀_eq, hlf_t1, hf₀_t1] at hmul; omega
  have hf₀_box : InBox (shape f₀) ⟨bq, jq + 1, 1⟩ := by
    have hmul := shape4_mul_eq (k := GenericField)
      (fun h0 => hf₀_irr.ne_zero (toGen_injective (h0.trans (map_zero _).symm)))
      (fun h0 => hc₀_ne (toGen_injective (h0.trans (map_zero _).symm)))
    rw [← map_mul, ← hc₀_eq, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
    exact ⟨by have := hlf_box.1; omega, by have := hlf_box.2.1; omega, hf₀_t1.le⟩
  have hsep_eq : separant (lowerFlow q₀) = c₀ * separant f₀ := by
    have hc₀_sep : separant c₀ = 0 := by
      unfold separant; apply MvPolynomial.ext; intro m; rw [MvPolynomial.coeff_pderiv]
      have hnot : m + Finsupp.single (3 : Fin 4) 1 ∉ c₀.support := by
        intro hms
        have hle : ((m + Finsupp.single (3 : Fin 4) 1 : JetExp) (3 : Fin 4)) ≤ c₀.degreeOf 3 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : JetExp => s 3) hms
        rw [hc₀_t0, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]; rfl
    rw [hc₀_eq]; unfold separant; rw [MvPolynomial.pderiv_mul]
    change separant f₀ * c₀ + f₀ * separant c₀ = _
    rw [hc₀_sep, mul_zero, add_zero, mul_comm]; rfl
  have hf₀_on : ∀ γ ∈ Γ, atJet f₀ (extend (s γ)) = 0 ∧ atJet (separant f₀) (extend (s γ)) ≠ 0 := by
    intro γ hγ
    have hlf_zero : atJet (lowerFlow q₀) (extend (s γ)) = 0 := by
      let f_aux : Row 4 := MvPolynomial.X 3 - MvPolynomial.C (Polynomial.hasseDeriv 3 (extend (s γ)))
      have haux0 : atJet f_aux (extend (s γ)) = 0 := by simp [f_aux, atJet, K1_13.jet]
      have haux_reg : K1_13_7.RegularAt f_aux (extend (s γ)) := by
        unfold K1_13_7.RegularAt; rw [show MvPolynomial.pderiv (3 : Fin 4) f_aux = 1 by simp [f_aux, MvPolynomial.pderiv_X]]
        simp [atJet]
      exact eval_lowerFlow (f := f_aux) haux0 haux_reg (hreg γ hγ).1
    have hsep_ne : atJet (separant (lowerFlow q₀)) (extend (s γ)) ≠ 0 := by
      rw [hsep_lf, atJet, map_mul, MvPolynomial.eval_C, ← atJet, eval_liftLower]
      exact mul_ne_zero three_poly_ne_zero (hreg γ hγ).2
    rw [hsep_eq, atJet, map_mul] at hsep_ne
    have hc₀_ne_S := left_ne_zero_of_mul hsep_ne
    have hsf₀_ne_S := right_ne_zero_of_mul hsep_ne
    rw [hc₀_eq, atJet, map_mul] at hlf_zero
    exact ⟨(mul_eq_zero.mp hlf_zero).resolve_right hc₀_ne_S, hsf₀_ne_S⟩
  have hQ1_ne : liftLower q₀ ≠ 0 := liftLower_ne_zero hq.ne_zero
  have hf₀_ndvd : ¬ f₀ ∣ liftLower q₀ := by
    rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := fun h0 => hQ1_ne (by rw [hu, h0, mul_zero])
    have hmul := MvPolynomial.degreeOf_mul_eq (n := 3) hf₀_irr.ne_zero hu0
    rw [← hu, degreeOf_liftLower, hf₀_t1] at hmul; omega
  have hrel_f0 : IsRelPrime (toGeneric f₀) (toGeneric (liftLower q₀)) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hf₀_irr.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hf₀_irr.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    obtain ⟨k, hk⟩ := had hrf
    rcases hf₀_irr.isUnit_or_isUnit hk with hu | hu
    · exact ha.not_isUnit hu
    · obtain ⟨w, hw⟩ := had hrq
      obtain ⟨k_inv, hk_inv⟩ := isUnit_iff_exists_inv.mp hu
      exact hf₀_ndvd ⟨k_inv * w, by
        calc liftLower q₀ = a * w := hw
          _ = (a * 1) * w := by rw [mul_one]
          _ = (a * (k * k_inv)) * w := by rw [hk_inv]
          _ = (a * k) * (k_inv * w) := by ring
          _ = f₀ * (k_inv * w) := by rw [← hk]⟩
  -- Prove `Irreducible (toGen f₀)` directly via denominator clearing (reused across `GammaLead77`):
  have hclear (G : GenJets) : ∃ (G_row : Row 4) (c : Polynomial Geom), c ≠ 0 ∧
      MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * G = toGen G_row := by
    let denOf (u : JetExp) : Polynomial Geom :=
      (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.1
    have hden0 (u : JetExp) : denOf u ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
        (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.2
    let c : Polynomial Geom := ∏ u ∈ G.support, denOf u
    have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden0 u
    have hnum (u : JetExp) (hu : u ∈ G.support) :
        ∃ a : Polynomial Geom, algebraMap (Polynomial Geom) GenericField a =
          algebraMap (Polynomial Geom) GenericField c * G.coeff u := by
      let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
      have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
      have hd_spec : algebraMap (Polynomial Geom) GenericField (denOf u) * G.coeff u =
          algebraMap (Polynomial Geom) GenericField pr.1 := by
        rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
      have hdiv : denOf u ∣ c := Finset.dvd_prod_of_mem denOf hu
      obtain ⟨q, hq'⟩ := hdiv
      refine ⟨q * pr.1, ?_⟩
      rw [map_mul, hq', map_mul, mul_comm (algebraMap (Polynomial Geom) GenericField (denOf u)), mul_assoc, hd_spec]
    choose a ha using hnum
    let G_row : Row 4 := ∑ u ∈ G.support, MvPolynomial.monomial u (if h : u ∈ G.support then a u h else 0)
    refine ⟨G_row, c, hc0, ?_⟩
    apply MvPolynomial.ext; intro u
    rw [MvPolynomial.coeff_C_mul]
    change algebraMap (Polynomial Geom) GenericField c * G.coeff u =
      algebraMap (Polynomial Geom) GenericField (G_row.coeff u)
    by_cases hu : u ∈ G.support
    · have hGu : G_row.coeff u = a u hu := by
        dsimp only [G_row]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, dite_eq_left hu]
        · intro b _ hbu; rw [MvPolynomial.coeff_monomial, ite_eq_right hbu]
        · intro h; exact (h hu).elim
      rw [hGu, ha u hu]
    · have hGu : G_row.coeff u = 0 := by
        dsimp only [G_row]; rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : b = u) => hu (h ▸ hb))]
      rw [hGu, map_zero, MvPolynomial.notMem_support_iff.mp hu, mul_zero]
  have hf₀_gen_irr : Irreducible (toGen f₀) := by
    have hf₀_gen0 : toGen f₀ ≠ 0 := fun h0 => hf₀_irr.ne_zero (toGen_injective (h0.trans (map_zero _).symm))
    have hnot_u : ¬ IsUnit (toGen f₀) := by
      intro hu
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      have hv0 : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hv, h0, mul_zero])
      have hmul := shape4_mul_eq (k := GenericField) hf₀_gen0 hv0
      rw [hv] at hmul
      have h1t : (shape4 (1 : GenJets)).t = 0 := by simp [shape4]
      have hsh : (shape4 (toGen f₀)).t = (shape f₀).t := by rw [shape4_toGen]
      change (shape4 (toGen f₀)).t = f₀.degreeOf 3 at hsh; omega
    refine ⟨hnot_u, fun A B hab => ?_⟩
    obtain ⟨A₀, c₁, hc₁0, hA⟩ := hclear A
    obtain ⟨B₀, c₂, hc₂0, hB⟩ := hclear B
    have hmul_row : MvPolynomial.C (c₁ * c₂) * f₀ = A₀ * B₀ := by
      apply toGen_injective
      have hC1 : toGen (MvPolynomial.C (c₁ * c₂)) =
          MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c₁) *
          MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c₂) := by
        rw [show toGen (MvPolynomial.C (c₁ * c₂)) =
          MvPolynomial.C (algebraMap (Polynomial Geom) GenericField (c₁ * c₂)) from MvPolynomial.map_C _ _,
          map_mul, MvPolynomial.C_mul]
      have h1 := map_mul toGen (MvPolynomial.C (c₁ * c₂)) f₀
      have h2 := map_mul toGen A₀ B₀
      rw [h1, h2, hC1, ← hA, ← hB, hab]
      exact mul_mul_mul_comm _ _ _ _
    have hprime : Prime f₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf₀_irr
    have hc12 : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁0 hc₂0
    have hunit_of_mul_C (Y₀ : Row 4) (Yg : GenJets) (c : Polynomial Geom) (hc : c ≠ 0)
        (hY : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * Yg = toGen Y₀)
        (hdvdC : Y₀ ∣ MvPolynomial.C (c₁ * c₂)) : IsUnit Yg := by
      obtain ⟨V, hV⟩ := hdvdC
      have hY0_ne : Y₀ ≠ 0 := fun h0 => hc12 (MvPolynomial.C_injective (Fin 4) (Polynomial Geom)
        (by rw [hV, h0, zero_mul, map_zero]))
      have hV_ne : V ≠ 0 := fun h0 => hc12 (MvPolynomial.C_injective (Fin 4) (Polynomial Geom)
        (by rw [hV, h0, mul_zero, map_zero]))
      have htd0 : Y₀.totalDegree = 0 := by
        have hm := MvPolynomial.totalDegree_mul_of_isDomain hY0_ne hV_ne
        rw [← hV, MvPolynomial.totalDegree_C] at hm; omega
      have hY0_C : Y₀ = MvPolynomial.C (Y₀.coeff 0) := by
        apply MvPolynomial.ext; intro m
        by_cases hm0 : m = 0
        · subst hm0; simp [MvPolynomial.coeff_C]
        · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          have hpos' : 0 < m.sum (fun _ v => v) := by
            obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
            exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
              (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi))
          omega
      have hc0_ne : Y₀.coeff 0 ≠ 0 := fun h0 => hY0_ne (by rw [hY0_C, h0, map_zero])
      have hc_gen : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc
      have hy_gen : algebraMap (Polynomial Geom) GenericField (Y₀.coeff 0) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc0_ne
      rw [hY0_C, show toGen (MvPolynomial.C (Y₀.coeff 0)) =
        MvPolynomial.C (algebraMap (Polynomial Geom) GenericField (Y₀.coeff 0)) from MvPolynomial.map_C _ _] at hY
      have hY_eq : Yg = MvPolynomial.C ((algebraMap (Polynomial Geom) GenericField c)⁻¹ *
          algebraMap (Polynomial Geom) GenericField (Y₀.coeff 0)) := by
        apply mul_left_cancel₀ (show (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) ≠ 0 by
          simpa [MvPolynomial.C_eq_zero] using hc_gen)
        rw [hY, ← MvPolynomial.C_mul, ← mul_assoc, mul_inv_cancel₀ hc_gen, one_mul]
      refine isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C ((algebraMap (Polynomial Geom) GenericField (Y₀.coeff 0))⁻¹ *
          algebraMap (Polynomial Geom) GenericField c), ?_⟩
      rw [hY_eq, ← MvPolynomial.C_mul]
      have h1 : (algebraMap (Polynomial Geom) GenericField c)⁻¹ *
          algebraMap (Polynomial Geom) GenericField (Y₀.coeff 0) *
          ((algebraMap (Polynomial Geom) GenericField (Y₀.coeff 0))⁻¹ *
          algebraMap (Polynomial Geom) GenericField c) = 1 := by field_simp [hc_gen, hy_gen]
      rw [h1, map_one]
    rcases hprime.dvd_or_dvd ⟨MvPolynomial.C (c₁ * c₂), hmul_row.symm.trans (mul_comm _ _)⟩ with ⟨U, hU⟩ | ⟨U, hU⟩
    · right
      have hBC : B₀ ∣ MvPolynomial.C (c₁ * c₂) := ⟨U, mul_left_cancel₀ hf₀_irr.ne_zero (by
        calc f₀ * MvPolynomial.C (c₁ * c₂) = MvPolynomial.C (c₁ * c₂) * f₀ := mul_comm _ _
          _ = A₀ * B₀ := hmul_row
          _ = (f₀ * U) * B₀ := by rw [hU]
          _ = f₀ * (U * B₀) := mul_assoc _ _ _
          _ = f₀ * (B₀ * U) := by rw [mul_comm U B₀])⟩
      exact hunit_of_mul_C B₀ B c₂ hc₂0 hB hBC
    · left
      have hAC : A₀ ∣ MvPolynomial.C (c₁ * c₂) := ⟨U, mul_left_cancel₀ hf₀_irr.ne_zero (by
        calc f₀ * MvPolynomial.C (c₁ * c₂) = MvPolynomial.C (c₁ * c₂) * f₀ := mul_comm _ _
          _ = A₀ * B₀ := hmul_row
          _ = A₀ * (f₀ * U) := by rw [hU]
          _ = f₀ * (A₀ * U) := mul_left_comm _ _ _)⟩
      exact hunit_of_mul_C A₀ A c₁ hc₁0 hA hAC
  have hrel_gen : IsRelPrime (toGen f₀) (toGen (liftLower q₀)) := by
    refine hf₀_gen_irr.isRelPrime_iff_not_dvd.mpr fun ⟨G, hG⟩ => ?_
    have hG0 : G ≠ 0 := fun h0 => liftLower_ne_zero hq.ne_zero
      (toGen_injective (by rw [hG, h0, mul_zero, map_zero]))
    have hmul := shape4_mul_eq (k := GenericField) hf₀_gen_irr.ne_zero hG0
    rw [← hG, shape4_toGen, shape4_toGen] at hmul
    have hq_t : (shape (liftLower q₀)).t = 0 := degreeOf_liftLower q₀
    have hf_t : (shape f₀).t = 1 := hf₀_t1
    omega
  -- Split `Γ` into `Γ_cont` (continued marks on `(f₀, liftLower q₀)`) and `Γ_nc` (non-continued marks)!
  have hp441 : 21 * 21 < K1.p := by decide
  have hf₀_t_pos : 0 < (shape f₀).t := by change 0 < f₀.degreeOf 3; omega
  obtain ⟨hloc, _⟩ := Koala6978.Jet4.Descent.cutCycle_bounds_77 hf₀_irr hf₀_t_pos hf₀_ndvd
  have hq_box_4 : InBox (shape (liftLower q₀)) ⟨bq, jq, 0⟩ :=
    liftLower_box_78 (db := ⟨bq, jq, 0⟩) ⟨le_rfl, le_rfl⟩
  have hprod_lt : (shape f₀).b * (shape (liftLower q₀)).b < K1.p :=
    (Nat.mul_le_mul hf₀_box.1 hq_box_4.1).trans_lt (by nlinarith)
  have hZ_ht_len (ZP : Ideal GeoJets) (hz : (intersectionIdeal f₀ (liftLower q₀)).IsMinimalPrime ZP) :
      ZP.height = 2 ∧ cycleLength (intersectionIdeal f₀ (liftLower q₀)) ZP hz.isPrime < (K1.p : ℕ∞) := by
    refine ⟨?_, lt_of_le_of_lt (hloc ZP hz).2.2 (ENat.natCast_lt_natCast.mpr hprod_lt)⟩
    exact K1_13_6_1_2.pair_height
      (fun hz0 => hf₀_irr.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel_f0 hz
  have hinv_all : ∀ ZP ∈ (intersectionIdeal f₀ (liftLower q₀)).minimalPrimesFinset,
      toGeneric (separant f₀) ∉ ZP → Invariant f₀ ZP := by
    intro ZP hZP hsepZ
    have hz : (intersectionIdeal f₀ (liftLower q₀)).IsMinimalPrime ZP := Ideal.mem_minimalPrimesFinset.mp hZP
    have hFP : toGeneric f₀ ∈ ZP := hz.le (Ideal.subset_span (Or.inl rfl))
    have hdvd_fn : f₀ ∣ K1_13_6.flowNumerator f₀ (liftLower q₀) := by
      refine ⟨separant f₀ * c₀, ?_⟩
      unfold K1_13_6.flowNumerator
      have hsp0 : separant (liftLower q₀) = 0 := pderiv3_liftLower q₀
      rw [hsp0, mul_zero, sub_zero]
      change separant f₀ * lowerFlow q₀ = f₀ * (separant f₀ * c₀)
      rw [hc₀_eq]
      exact mul_left_comm (separant f₀) f₀ c₀
    exact invariant_of_dvd_flowNumerator hz.isPrime hrel_f0 hFP hsepZ hz (hZ_ht_len ZP hz).2 hdvd_fn
  have hγ_prime (γ : K) (hγ : γ ∈ Γ) :
      ∃ ZP ∈ (intersectionIdeal f₀ (liftLower q₀)).minimalPrimesFinset,
        ZP ≤ markIdeal (extend (s γ)) ∧ toGeneric (separant f₀) ∉ ZP := by
    haveI : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
    have hle : intersectionIdeal f₀ (liftLower q₀) ≤ markIdeal (extend (s γ)) := by
      rw [intersectionIdeal, Ideal.span_le]
      rintro x (rfl | rfl)
      · exact K1_13_6_1.mem_markIdeal.mpr (hf₀_on γ hγ).1
      · exact K1_13_6_1.mem_markIdeal.mpr (by rw [eval_liftLower]; exact (hreg γ hγ).1)
    obtain ⟨ZP, hZP, hZle⟩ := Ideal.exists_minimalPrimes_le hle
    exact ⟨ZP, Ideal.mem_minimalPrimesFinset.mpr hZP, hZle, fun h =>
      (hf₀_on γ hγ).2 (K1_13_6_1.mem_markIdeal.mp (hZle h))⟩
  let isCont (γ : K) : Prop :=
    ∃ ZP ∈ (intersectionIdeal f₀ (liftLower q₀)).minimalPrimesFinset,
      ZP ≤ markIdeal (extend (s γ)) ∧
      (toGeneric (K1_13_6.membershipTest f₀) ∈ ZP ∨
        ∃ C : K1_13_6_3.JetIdeal, K1_13_6_3.SimpleCut f₀ ZP C ∧ C ≤ markIdeal (extend (s γ)))
  let Γ_cont := Γ.filter isCont
  let Γ_nc := Γ.filter fun γ => ¬ isCont γ
  have hsplit_card : Γ.card ≤ Γ_cont.card + Γ_nc.card := by
    have hu : Γ ⊆ Γ_cont ∪ Γ_nc := fun γ hγ => by
      by_cases hc : isCont γ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hc⟩)
    exact (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  -- Bound 1: `Γ_cont.card` via `continued_marks_bound_gen_77` (`l₁ = 1`, `bF = bq`, `bQ1 = bq`)!
  have hcont_le : Γ_cont.card ≤
      2 * ((1 + 2 * K1_13.taylorLength * (bq - 1)) * (bq * bq)) + 2 * (133671 * (bq * bq)) := by
    have hf₀_xdeg : ∀ e ∈ f₀.support, (f₀.coeff e).natDegree ≤ 538956000 :=
      Koala6978.Jet4.Subcase2bRoute.natDegree_le_of_dvd_row4 hlf_ne ⟨c₀, hc₀_eq⟩ (natDegree_coeff_lowerFlow_le hq_xdeg)
    have hf₀_tw : TrueWeightLE f₀ 1500000000 := by
      intro e he
      have h1 := hf₀_xdeg e he
      have h2 : e.sum (fun i a => (133671 - i.val) * a) ≤ 133671 * bq := by
        have htot : e.sum (fun _ a => a) ≤ bq := (MvPolynomial.le_totalDegree he).trans hf₀_box.1
        calc e.sum (fun i a => (133671 - i.val) * a)
            ≤ e.sum (fun _ a => 133671 * a) := Finsupp.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = 133671 * e.sum (fun _ a => a) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
          _ ≤ 133671 * bq := Nat.mul_le_mul_left _ htot
      omega
    have hq_tw : TrueWeightLE (liftLower q₀) 1500000000 := by
      intro e he
      have h1 : ((liftLower q₀).coeff e).natDegree ≤ 538956000 := by
        rw [liftLower, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3), Finset.mem_image] at he
        obtain ⟨m, hm, rfl⟩ := he
        rw [liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
        exact hq_xdeg m hm
      have h2 : e.sum (fun i a => (133671 - i.val) * a) ≤ 133671 * bq := by
        have htot : e.sum (fun _ a => a) ≤ bq := (MvPolynomial.le_totalDegree he).trans hq_box_4.1
        calc e.sum (fun i a => (133671 - i.val) * a)
            ≤ e.sum (fun _ a => 133671 * a) := Finsupp.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = 133671 * e.sum (fun _ a => a) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
          _ ≤ 133671 * bq := Nat.mul_le_mul_left _ htot
      omega
    have hcb := continued_marks_bound_gen_77 hm f₀ (liftLower q₀) hf₀_irr
      hf₀_t_pos (bF := bq) (bQ1 := bq) (l1 := 1)
      hf₀_box.1 hf₀_ndvd hq_box_4.1 (by nlinarith) le_rfl hf₀_tw hq_tw
      Γ_cont (Finset.filter_subset _ _) (fun γ hγ => by
        have hγf := Finset.mem_filter.mp hγ
        obtain ⟨ZP, hZP, hZle, hcase⟩ := hγf.2
        have hz := Ideal.mem_minimalPrimesFinset.mp hZP
        have hsepS := (hf₀_on γ hγf.1).2
        have hsepZ : toGeneric (separant f₀) ∉ ZP := fun h => hsepS (K1_13_6_1.mem_markIdeal.mp (hZle h))
        exact ⟨ZP, hz, K1_13_6_3_6.length_pos hz.isPrime hz.le, hinv_all ZP hZP hsepZ, hZle, hsepS, hcase⟩)
    simpa only [one_mul] using hcb
  -- Bound 2: `Γ_nc.card` via `bent_mixed_weighted_77` on `S_nc`!
  have hnc_le : Γ_nc.card ≤
      Koala6978.Jet4.Subcase2bCore.B_A (g0Box bq (jq + 1) 1) (chShape ⟨bq, jq + 1, 1⟩) (chShape ⟨bq, jq, 0⟩) / 1920 + 1 := by
    have hassign : ∀ γ : Γ_nc, ∃ ZP ∈ (intersectionIdeal f₀ (liftLower q₀)).minimalPrimesFinset,
        ZP ≤ markIdeal (extend (s γ.val)) ∧ toGeneric (separant f₀) ∉ ZP ∧
        toGeneric (K1_13_6.membershipTest f₀) ∉ ZP := by
      intro ⟨γ, hγ⟩
      have hγf := Finset.mem_filter.mp hγ
      obtain ⟨ZP, hZP, hZle, hsepZ⟩ := hγ_prime γ hγf.1
      have hmem_not : toGeneric (K1_13_6.membershipTest f₀) ∉ ZP := fun h =>
        hγf.2 ⟨ZP, hZP, hZle, Or.inl h⟩
      exact ⟨ZP, hZP, hZle, hsepZ, hmem_not⟩
    choose zOf hzMem hzLe hzSep hzMemNot using hassign
    let S_nc : Finset (Ideal GeoJets) := Γ_nc.attach.image zOf
    let Γ_of (ZP : Ideal GeoJets) : Finset K :=
      (Γ_nc.attach.filter fun γ => zOf γ = ZP).image Subtype.val
    have hsum_eq : ∑ ZP ∈ S_nc, (Γ_of ZP).card = Γ_nc.card := by
      have hcard_f (ZP : Ideal GeoJets) : (Γ_of ZP).card = (Γ_nc.attach.filter fun γ => zOf γ = ZP).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      simp_rw [hcard_f]
      rw [← Finset.card_biUnion]
      · have heq : S_nc.biUnion (fun ZP => Γ_nc.attach.filter fun γ => zOf γ = ZP) = Γ_nc.attach := by
          ext γ; simp only [Finset.mem_biUnion, Finset.mem_filter, S_nc, Finset.mem_image, Finset.mem_attach, true_and]
          exact ⟨fun _ => trivial, fun _ => ⟨zOf γ, ⟨γ, rfl⟩, rfl⟩⟩
        rw [heq, Finset.card_attach]
      · intro A _ B _ hne; exact Finset.disjoint_left.mpr fun γ hA hB =>
          hne ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
    have hgood_nc : ∀ ZP ∈ S_nc, GoodSurface2b hm ZP (Γ_of ZP) := by
      intro ZP hZP
      let γ₀ : Γ_nc := Classical.choose (Finset.mem_image.mp hZP)
      have hγ₀_eq : zOf γ₀ = ZP := (Classical.choose_spec (Finset.mem_image.mp hZP)).2
      have hz := Ideal.mem_minimalPrimesFinset.mp (hzMem γ₀)
      exact {
        hZ_prime := hγ₀_eq ▸ hz.isPrime
        hZ_ht := hγ₀_eq ▸ (hZ_ht_len _ hz).1
        hΓ_sub := fun γ hγ => by
          obtain ⟨γ', _, rfl⟩ := Finset.mem_image.mp hγ
          exact (Finset.mem_filter.mp γ'.property).1
        hΓ_on := fun γ hγ => by
          obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
          rw [← (Finset.mem_filter.mp hγ').2]; exact hzLe γ'
        F := f₀
        hF_irred := hf₀_irr
        hF_t := by change 1 ≤ f₀.degreeOf 3; omega
        hF_box := ⟨hf₀_box.1.trans (by dsimp only; omega),
          hf₀_box.2.1.trans (by dsimp only; omega), hf₀_box.2.2.trans (by dsimp only; omega)⟩
        hF_mem := hγ₀_eq ▸ hz.le (Ideal.subset_span (Or.inl rfl))
        hF_sep := hγ₀_eq ▸ hzSep γ₀
        hF_inv := hγ₀_eq ▸ hinv_all _ (hzMem γ₀) (hzSep γ₀)
        hF_noncont := hγ₀_eq ▸ hzMemNot γ₀
        hF_reg := fun γ hγ => by
          obtain ⟨γ', _, rfl⟩ := Finset.mem_image.mp hγ
          exact (hf₀_on γ'.val (Finset.mem_filter.mp γ'.property).1).2
        hF_noSimple := fun γ hγ C hC hCle => by
          obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
          have hZeq := (Finset.mem_filter.mp hγ').2
          exact (Finset.mem_filter.mp γ'.property).2 ⟨ZP, hγ₀_eq ▸ hzMem γ₀, hZeq ▸ hzLe γ',
            Or.inr ⟨C, hC, hCle⟩⟩
      }
    have hZ_mem (ZP : Ideal GeoJets) (hZP : ZP ∈ S_nc) :
        toGen f₀ ∈ ZP.comap genToGeo ∧ toGen (liftLower q₀) ∈ ZP.comap genToGeo := by
      obtain ⟨γ₀, _, rfl⟩ := Finset.mem_image.mp hZP
      have hz := Ideal.mem_minimalPrimesFinset.mp (hzMem γ₀)
      have hcomp (R : Row 4) : genToGeo (toGen R) = toGeneric R := by
        change MvPolynomial.map (algebraMap GenericField GeoField) (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) R) =
          MvPolynomial.map K1_13_6.genericCoeffs R
        rw [MvPolynomial.map_map]; rfl
      exact ⟨by change genToGeo (toGen f₀) ∈ zOf γ₀; rw [hcomp]; exact hz.le (Ideal.subset_span (Or.inl rfl)),
        by change genToGeo (toGen (liftLower q₀)) ∈ zOf γ₀; rw [hcomp]; exact hz.le (Ideal.subset_span (Or.inr rfl))⟩
    let g0B : Shape := g0Box bq (jq + 1) 1
    have hg0_jb : g0B.j ≤ g0B.b := le_max_right _ _
    have hg0_t1 : 1 ≤ g0B.t := le_rfl
    have hg0_3t : 3 * g0B.t + 3 ≤ g0B.j := le_max_right _ _
    have hbox_f0 : InBox (shape4 (toGen f₀)) g0B := by
      rw [shape4_toGen]; exact ⟨hf₀_box.1.trans (le_max_left _ _), hf₀_box.2.1.trans (le_max_left _ _), hf₀_t1.le⟩
    have hbent := bent_mixed_weighted_77 hm S_nc Γ_of hgood_nc g0B (toGen f₀) hf₀_gen_irr
      (by rw [shape4_toGen]; exact hf₀_t1.ge)
      (by rw [shape4_toGen]; change f₀.degreeOf 3 < K1.p; omega)
      (fun ZP hZP => (hZ_mem ZP hZP).1) hbox_f0 hg0_jb hg0_t1 hg0_3t
      (toGen f₀) (toGen (liftLower q₀)) hf₀_gen_irr.ne_zero
      (fun h0 => hQ1_ne (toGen_injective (h0.trans (map_zero _).symm))) hrel_gen
    have hch1 : InBox (chShape (shape4 (toGen f₀))) (chShape ⟨bq, jq + 1, 1⟩) := by
      rw [shape4_toGen]; unfold chShape InBox
      exact ⟨max_le (hf₀_box.1.trans (le_max_left _ _)) (hf₀_box.2.1.trans (le_max_right _ _)),
        hf₀_box.2.1, hf₀_box.2.2⟩
    have hch2 : InBox (chShape (shape4 (toGen (liftLower q₀)))) (chShape ⟨bq, jq, 0⟩) := by
      rw [shape4_toGen]; unfold chShape InBox
      exact ⟨max_le (hq_box_4.1.trans (le_max_left _ _)) (hq_box_4.2.1.trans (le_max_right _ _)),
        hq_box_4.2.1, hq_box_4.2.2⟩
    have hba_mono := Koala6978.Jet4.Subcase2bCore.B_A_mono hg0_jb hg0_t1 hg0_3t
      ⟨le_max_right _ _, by rw [shape4_toGen]; change 3 * (liftLower q₀).degreeOf 3 ≤ _; rw [degreeOf_liftLower]; simp⟩
      ⟨le_max_right _ _, by change 3 * 1 ≤ jq + 1; omega⟩ hch1 hch2
    have hsum_ge : Γ_nc.card ≤ ∑ ZP ∈ S_nc,
        orderAtPrimeGen0 (ZP.comap genToGeo) (toGen f₀) *
          orderAtPrimeGen0 (ZP.comap genToGeo) (toGen (liftLower q₀)) * (Γ_of ZP).card := by
      rw [← hsum_eq]
      refine Finset.sum_le_sum fun ZP hZP => ?_
      haveI : (ZP.comap genToGeo).IsPrime := by have := (hgood_nc ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
      have h1 : 1 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen f₀) := by
        rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ (hZ_mem ZP hZP).1 hf₀_gen_irr.ne_zero
      have h2 : 1 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen (liftLower q₀)) := by
        rw [orderAtPrimeGen0_of_isPrime]
        exact orderAtPrimeGen_pos_of_mem _ (hZ_mem ZP hZP).2 (fun h0 => hQ1_ne (toGen_injective (h0.trans (map_zero _).symm)))
      have hm1 : 1 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen f₀) *
          orderAtPrimeGen0 (ZP.comap genToGeo) (toGen (liftLower q₀)) := Nat.mul_le_mul h1 h2
      simpa only [one_mul] using Nat.mul_le_mul_right (Γ_of ZP).card hm1
    have h1920 : 1920 * Γ_nc.card ≤
        Koala6978.Jet4.Subcase2bCore.B_A (g0Box bq (jq + 1) 1) (chShape ⟨bq, jq + 1, 1⟩) (chShape ⟨bq, jq, 0⟩) :=
      (Nat.mul_le_mul_left 1920 hsum_ge).trans (hbent.trans hba_mono)
    omega
  unfold t2qCost; omega


private theorem totalDegree_finset_prod_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem weightedTotalDegree_one_zero {σ R : Type*} [CommSemiring R] (w : σ → ℕ) :
    (1 : MvPolynomial σ R).weightedTotalDegree w = 0 := by
  classical
  rw [MvPolynomial.weightedTotalDegree, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    have hc : (1 : MvPolynomial σ R).coeff m = 0 := by
      rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm hc
  subst hm0; simp

private theorem weightedTotalDegree_finset_prod_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (w : σ → ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).weightedTotalDegree w ≤ ∑ i ∈ s, (f i).weightedTotalDegree w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedTotalDegree_one_zero]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.weightedTotalDegree_mul_le w _ _).trans (Nat.add_le_add_left ih _)

private theorem normalizedFactors_toFinset_prod_dvd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]
    {L : R} (hL0 : L ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors L).toFinset.prod id ∣ L := by
  let MF := UniqueFactorizationMonoid.normalizedFactors L
  have hsub : MF.toFinset.val ≤ MF := Multiset.dedup_le MF
  have h1 := (Multiset.prod_dvd_prod_of_le hsub).trans (UniqueFactorizationMonoid.prod_normalizedFactors hL0).dvd
  change (MF.toFinset.val.map id).prod ∣ L
  rwa [Multiset.map_id]

private theorem indexDegree_mul_row3 {a b : Row 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    indexDegree (a * b) = indexDegree a + indexDegree b := by
  let f : Row 3 →+* MvPolynomial (Fin 3) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  have hinj : Function.Injective f := MvPolynomial.map_injective _ (IsFractionRing.injective _ _)
  have hsupp (p : Row 3) : (f p).support = p.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff, ne_eq, f, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _))
  have hw (p : Row 3) : (f p).weightedTotalDegree (fun i : Fin 3 => i.val) = indexDegree p := by
    rw [K1_13_1.indexDegree_eq, MvPolynomial.weightedTotalDegree, MvPolynomial.weightedTotalDegree, hsupp]
  rw [← hw (a * b), ← hw a, ← hw b, map_mul]
  exact Koala6978.Jet4.Subcase2bCore.weightedTotalDegree_mul_eq (fun i : Fin 3 => i.val)
    (fun h => ha (hinj (h.trans (map_zero _).symm)))
    (fun h => hb (hinj (h.trans (map_zero _).symm)))

open scoped Classical in
private noncomputable def leadElimOf (inst : StrongNormalizationMonoid (Row 3)) (R : Row 4) : Row 2 :=
  letI := inst
  let L := leadRow3 R
  let t := (shape R).t
  let j := (shape R).j
  if t = 1 ∧ 5 ≤ j then
    let r₀ := (K1_13_5_1.view (r := 3) R).coeff 0
    if r₀ = 0 then 1
    else ∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors L).toFinset,
      if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀
  else if t = 2 ∧ 8 ≤ j then
    ∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors L).toFinset, K1_13_5_1.elimination q₀
  else
    (K1_13_5_1.view (r := 2) L).coeff 0

open scoped Classical in
private theorem normalizedFactors_sum_deg_row3 (inst : StrongNormalizationMonoid (Row 3))
    {L : Row 3} (hL0 : L ≠ 0) :
    letI := inst
    (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors L).toFinset, q₀.totalDegree) ≤ L.totalDegree ∧
    (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors L).toFinset, indexDegree q₀) ≤ indexDegree L := by
  letI := inst
  let MF := UniqueFactorizationMonoid.normalizedFactors L
  obtain ⟨V, hV⟩ := normalizedFactors_toFinset_prod_dvd hL0
  have hfp0 : MF.toFinset.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq)).ne_zero
  have hV0 : V ≠ 0 := fun h0 => hL0 (by rw [hV, h0, mul_zero])
  have htd_mul : (MF.toFinset.prod id).totalDegree + V.totalDegree = L.totalDegree := by
    rw [hV, MvPolynomial.totalDegree_mul_of_isDomain hfp0 hV0]
  have hjd_mul : indexDegree (MF.toFinset.prod id) + indexDegree V = indexDegree L := by
    rw [hV, indexDegree_mul_row3 hfp0 hV0]
  have hsum_fin : ∀ S : Finset (Row 3), (∀ q ∈ S, q ≠ 0) →
      (S.prod id).totalDegree = ∑ q ∈ S, q.totalDegree ∧
      indexDegree (S.prod id) = ∑ q ∈ S, indexDegree q := by
    intro S; refine Finset.induction_on S (fun _ => by simp [indexDegree]) ?_
    intro a s has ih hne
    have ha0 := hne a (Finset.mem_insert_self a s)
    have hs0 : s.prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => hne q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.sum_insert has, id_eq,
      MvPolynomial.totalDegree_mul_of_isDomain ha0 hs0,
      indexDegree_mul_row3 ha0 hs0,
      (ih (fun q hq => hne q (Finset.mem_insert_of_mem hq))).1,
      (ih (fun q hq => hne q (Finset.mem_insert_of_mem hq))).2]
    exact ⟨rfl, rfl⟩
  have hsf := hsum_fin MF.toFinset (fun q hq =>
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq)).ne_zero)
  rw [hsf.1] at htd_mul
  rw [hsf.2] at hjd_mul
  change (∑ q₀ ∈ MF.toFinset, q₀.totalDegree) ≤ L.totalDegree ∧
    (∑ q₀ ∈ MF.toFinset, indexDegree q₀) ≤ indexDegree L
  exact ⟨by omega, by omega⟩



private theorem t2qCost_mono_b21 {b₁ b₂ j : ℕ} (hb1 : 1 ≤ b₁) (hb : b₁ ≤ b₂) (hb2 : b₂ ≤ 21)
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) : t2qCost b₁ j ≤ t2qCost b₂ j :=
  t2qCostFormula_mono_b21 hb1 hb hb2 hj2 hj4

private theorem t2qCost_mono_j21 {b j₁ j₂ : ℕ} (hb1 : 1 ≤ b) (hb21 : b ≤ 21)
    (hj1 : 2 ≤ j₁) (hj : j₁ ≤ j₂) (hj2 : j₂ ≤ 4) : t2qCost b j₁ ≤ t2qCost b j₂ :=
  t2qCostFormula_mono_j21 hb1 hb21 hj1 hj hj2

private theorem t2qCost_superadd21 {b₁ b₂ : ℕ} (hb1 : 1 ≤ b₁) (hb2 : 1 ≤ b₂) (hsum : b₁ + b₂ ≤ 21) :
    t2qCost b₁ 2 + t2qCost b₂ 2 ≤ t2qCost (b₁ + b₂) 4 :=
  t2qCostFormula_superadd21 hb1 hb2 hsum

private theorem t2qCost_top_le {bR jR : ℕ} (hj8 : 8 ≤ jR) (hj10 : jR ≤ 10)
    (hb3 : 3 ≤ bR) (hbM : bR ≤ maxPersistentB24B jR) :
    t2qCost (bR - 2) (jR - 6) ≤ 12600000000000 :=
  t2qCostFormula_top_le hj8 hj10 hb3 hbM

private theorem t2qCost_p382_pair : 2 * t2qCost 1 2 ≤ 2600000000000 :=
  t2qCostFormula_p382_pair

private def pow24K75 (b j t : ℕ) : ℕ := 365 - needL24K b j t

open scoped Classical in
private theorem leadElimOf_props_24k (inst : StrongNormalizationMonoid (Row 3))
    {R : Row 4} (hRi : Irreducible R)
    (hp : 1 ≤ (shape R).t ∧ (shape R).t ≤ 3 ∧ 3 * (shape R).t ≤ (shape R).j ∧
      (shape R).j ≤ 10 ∧ (shape R).b ≤ maxPersistentB24B (shape R).j ∧
      1 ≤ (shape R).b ∧ (shape R).j - (shape R).t ≤ 2 * (shape R).b) :
    leadElimOf inst R ≠ 0 ∧
    5 * (leadElimOf inst R).totalDegree ≤ pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).b ∧
    20 * indexDegree (leadElimOf inst R) ≤ pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).j := by
  letI := inst
  have hL0 := leadRow3_ne_zero hRi.ne_zero
  have hLb := leadRow3_totalDegree_le R
  have hLj := leadRow3_indexDegree_le R
  have hfs := normalizedFactors_sum_deg_row3 inst hL0
  unfold leadElimOf; dsimp only
  split_ifs with h1 h2 h3
  · exact ⟨one_ne_zero, by simp, by simp [indexDegree]⟩
  · set r₀ := (K1_13_5_1.view (r := 3) R).coeff 0
    have hr0_b : r₀.totalDegree ≤ (shape R).b := by
      have h := K1_13_5_1.view_coeff_weight (r := 3) (fun _ : Fin 4 => 1) R 0 (Nat.zero_le _)
      rwa [show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 4 => (1 : ℕ)) = 1 from rfl,
        MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, mul_zero, add_zero] at h
    have hr0_j : indexDegree r₀ ≤ (shape R).j := by
      have h := K1_13_5_1.view_coeff_weight (r := 3) (fun i : Fin 4 => i.val) R 0 (Nat.zero_le _)
      have h1' : (r₀.weightedTotalDegree (fun i : Fin 3 => (i.castSucc : Fin 4).val)) = indexDegree r₀ := by
        rw [K1_13_1.indexDegree_eq]; rfl
      rw [h1', ← K1_13_1.indexDegree_eq, mul_zero, add_zero] at h; exact h
    have hq_ndvd (q₀ : Row 3) (hqM : q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset) :
        ¬ (q₀ ∣ r₀) := by
      intro hqr
      have hq_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₀ (Multiset.mem_toFinset.mp hqM)
      have hq_dvd_L : q₀ ∣ leadRow3 R :=
        (Multiset.dvd_prod (Multiset.mem_toFinset.mp hqM)).trans (UniqueFactorizationMonoid.prod_normalizedFactors hL0).dvd
      have hR_eq : K1_13_5_1.view (r := 3) R = Polynomial.C (leadRow3 R) * Polynomial.X + Polynomial.C r₀ := by
        apply Polynomial.ext; intro k
        have hdeg1 : (K1_13_5_1.view (r := 3) R).natDegree = 1 := by rw [K1_13_5_1.view_degree]; exact h1.1
        match k with
        | 0 => simp [r₀]
        | 1 => simp [leadRow3, Polynomial.leadingCoeff, hdeg1]
        | k + 2 =>
          rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (K1_13_5_1.view (r := 3) R).natDegree < k + 2)]
      obtain ⟨uL, huL⟩ := hq_dvd_L; obtain ⟨ur, hur⟩ := hqr
      have hW : K1_13_5_1.view (r := 3) R = Polynomial.C q₀ * (Polynomial.C uL * Polynomial.X + Polynomial.C ur) := by
        rw [hR_eq, huL, hur, map_mul, map_mul]; ring
      have hR_v_irr : Irreducible (K1_13_5_1.view (r := 3) R) :=
        (MulEquiv.irreducible_iff (K1_13_5_1.view (r := 3)).toMulEquiv).mpr hRi
      rcases hR_v_irr.isUnit_or_isUnit hW with hu | hu
      · exact hq_irr.not_isUnit (Polynomial.isUnit_C.mp hu)
      · have hWu : (Polynomial.C uL * Polynomial.X + Polynomial.C ur).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit hu
        have hW0 : (K1_13_5_1.view (r := 3) R).natDegree = 0 := by
          rw [hW, Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hq_irr.ne_zero) hu.ne_zero,
            Polynomial.natDegree_C, hWu]
        rw [K1_13_5_1.view_degree] at hW0; change (shape R).t = 0 at hW0; omega
    have hterm_ok (q₀ : Row 3) (hqM : q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset) :
        let f := if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀
        f ≠ 0 ∧ f.totalDegree ≤ q₀.totalDegree * (shape R).b ∧ indexDegree f ≤ indexDegree q₀ * (shape R).j := by
      have hq_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₀ (Multiset.mem_toFinset.mp hqM)
      dsimp only
      split_ifs with hd0
      · have hvd0 : (K1_13_5_1.view (r := 2) q₀).natDegree = 0 := by rw [K1_13_5_1.view_degree]; exact hd0
        have hnz : (K1_13_5_1.view (r := 2) q₀).coeff 0 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr (fun h => hq_irr.ne_zero (K1_13_5_1.view.injective (h.trans (map_zero _).symm)))
          rwa [Polynomial.leadingCoeff, hvd0] at this
        have htb : ((K1_13_5_1.view (r := 2) q₀).coeff 0).totalDegree ≤ q₀.totalDegree := by
          have h := K1_13_5_1.view_coeff_weight (r := 2) (fun _ : Fin 3 => 1) q₀ 0 (Nat.zero_le _)
          rwa [show (fun _ : Fin 2 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl,
            MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, mul_zero, add_zero] at h
        have htj : indexDegree ((K1_13_5_1.view (r := 2) q₀).coeff 0) ≤ indexDegree q₀ := by
          have h := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q₀ 0 (Nat.zero_le _)
          have h1' : (((K1_13_5_1.view (r := 2) q₀).coeff 0).weightedTotalDegree
              (fun i : Fin 2 => (i.castSucc : Fin 3).val)) = indexDegree ((K1_13_5_1.view (r := 2) q₀).coeff 0) := by
            rw [K1_13_1.indexDegree_eq]; rfl
          rw [h1', ← K1_13_1.indexDegree_eq, mul_zero, add_zero] at h; exact h
        exact ⟨hnz, htb.trans (Nat.le_mul_of_pos_right _ (by omega)),
          htj.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
      · exact ⟨resRow3_ne_zero hq_irr (Nat.pos_of_ne_zero hd0) h2 (hq_ndvd q₀ hqM),
          (resRow3_totalDegree_le q₀ r₀).trans (Nat.mul_le_mul_left _ hr0_b),
          (resRow3_indexDegree_le q₀ r₀).trans (Nat.mul_le_mul_left _ hr0_j)⟩
    have hne : (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hterm_ok q hq).1
    have htd : (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀).totalDegree ≤
        (shape R).b * ((shape R).b - 1) := by
      calc _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            (if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀).totalDegree :=
            totalDegree_finset_prod_le _ _
        _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, q₀.totalDegree * (shape R).b :=
            Finset.sum_le_sum fun q hq => (hterm_ok q hq).2.1
        _ = (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, q₀.totalDegree) * (shape R).b :=
            (Finset.sum_mul ..).symm
        _ ≤ ((shape R).b - 1) * (shape R).b := Nat.mul_le_mul_right _ (by omega)
        _ = (shape R).b * ((shape R).b - 1) := mul_comm _ _
    have hjd : indexDegree (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀) ≤
        (shape R).j * ((shape R).j - 3) := by
      rw [K1_13_1.indexDegree_eq]
      calc _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            indexDegree (if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀) := by
            simpa only [K1_13_1.indexDegree_eq] using weightedTotalDegree_finset_prod_le _ _ _
        _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, indexDegree q₀ * (shape R).j :=
            Finset.sum_le_sum fun q hq => (hterm_ok q hq).2.2
        _ = (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, indexDegree q₀) * (shape R).j :=
            (Finset.sum_mul ..).symm
        _ ≤ ((shape R).j - 3) * (shape R).j := Nat.mul_le_mul_right _ (by omega)
        _ = (shape R).j * ((shape R).j - 3) := mul_comm _ _
    have hpow182 : 182 ≤ pow24K75 (shape R).b (shape R).j (shape R).t := by
      unfold pow24K75 needL24K; split_ifs <;> omega
    have hb_le31 : (shape R).b - 1 ≤ 31 := by
      have hM : ∀ j, 5 ≤ j → j ≤ 10 → maxPersistentB24B j ≤ 32 := by decide
      have := hM (shape R).j h1.2 hp.2.2.2.1; omega
    have hj_le7 : (shape R).j - 3 ≤ 7 := by omega
    refine ⟨hne, ?_, ?_⟩
    · calc 5 * _ ≤ 5 * ((shape R).b * ((shape R).b - 1)) := Nat.mul_le_mul_left 5 htd
        _ ≤ 5 * ((shape R).b * 31) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hb_le31)
        _ ≤ 182 * (shape R).b := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow182
    · calc 20 * _ ≤ 20 * ((shape R).j * ((shape R).j - 3)) := Nat.mul_le_mul_left 20 hjd
        _ ≤ 20 * ((shape R).j * 7) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left _ hj_le7)
        _ ≤ 182 * (shape R).j := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow182
  · have hterm_ok (q₀ : Row 3) (hqM : q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset) :
        K1_13_5_1.elimination q₀ ≠ 0 ∧
        (K1_13_5_1.elimination q₀).totalDegree ≤ q₀.totalDegree * ((shape R).b - 2) ∧
        indexDegree (K1_13_5_1.elimination q₀) ≤ indexDegree q₀ * ((shape R).j - 6) := by
      have hq_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₀ (Multiset.mem_toFinset.mp hqM)
      have hqb_le : q₀.totalDegree ≤ (shape R).b - 2 := by
        have := Finset.single_le_sum (f := fun q : Row 3 => q.totalDegree) (fun _ _ => Nat.zero_le _) hqM
        omega
      have hqj_le : indexDegree q₀ ≤ (shape R).j - 6 := by
        have := Finset.single_le_sum (f := fun q : Row 3 => indexDegree q) (fun _ _ => Nat.zero_le _) hqM
        omega
      have hdeg_lt : (K1_13_5_1.view (r := 2) q₀).natDegree < K1.p := by
        rw [K1_13_5_1.view_degree]
        have hM : ∀ j, 8 ≤ j → j ≤ 10 → maxPersistentB24B j ≤ 23 := by decide
        have := hM (shape R).j h3.2 hp.2.2.2.1
        have h23 : 23 < K1.p := by decide
        exact (q₀.degreeOf_le_totalDegree 2).trans_lt (by omega)
      refine ⟨K1_13_5_1.elimination_ne_zero hq_irr hdeg_lt, ?_, ?_⟩
      · by_cases h0 : (K1_13_5_1.view (r := 2) q₀).natDegree = 0
        · have h := K1_13_5_1.elimination_weight_zero (r := 2) (fun _ : Fin 3 => 1) q₀ h0
          rw [show (fun _ : Fin 2 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl,
            MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one] at h
          by_cases hbq0 : q₀.totalDegree = 0
          · omega
          · exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
        · have h := K1_13_5_1.elimination_weight_positive (r := 2) (fun _ : Fin 3 => 1) q₀ (Nat.pos_of_ne_zero h0)
          rw [show (fun _ : Fin 2 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl,
            MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one] at h
          dsimp only at h
          have hc_le : (K1_13_5_1.view (r := 2) q₀).natDegree ≤ q₀.totalDegree := by
            rw [K1_13_5_1.view_degree]; exact q₀.degreeOf_le_totalDegree 2
          have hd2 : 1 ≤ 2 * (K1_13_5_1.view (r := 2) q₀).natDegree := by
            have := Nat.pos_of_ne_zero h0; omega
          have h1 : (K1_13_5_1.elimination q₀).totalDegree ≤ q₀.totalDegree * q₀.totalDegree := by
            zify [hd2] at h hc_le ⊢; nlinarith
          exact h1.trans (Nat.mul_le_mul_left _ hqb_le)
      · by_cases h0 : (K1_13_5_1.view (r := 2) q₀).natDegree = 0
        · have h := K1_13_5_1.elimination_weight_zero (r := 2) (fun i : Fin 3 => i.val) q₀ h0
          have h1' : ((K1_13_5_1.elimination q₀).weightedTotalDegree
              (fun i : Fin 2 => (i.castSucc : Fin 3).val)) = indexDegree (K1_13_5_1.elimination q₀) := by
            rw [K1_13_1.indexDegree_eq]; rfl
          rw [h1', ← K1_13_1.indexDegree_eq] at h
          exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
        · have h := K1_13_5_1.elimination_weight_positive (r := 2) (fun i : Fin 3 => i.val) q₀ (Nat.pos_of_ne_zero h0)
          have h1' : ((K1_13_5_1.elimination q₀).weightedTotalDegree
              (fun i : Fin 2 => (i.castSucc : Fin 3).val)) = indexDegree (K1_13_5_1.elimination q₀) := by
            rw [K1_13_1.indexDegree_eq]; rfl
          rw [h1', ← K1_13_1.indexDegree_eq] at h
          have hc_le : 2 * (K1_13_5_1.view (r := 2) q₀).natDegree ≤ indexDegree q₀ := by
            have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q₀ _ le_rfl
            rw [← K1_13_1.indexDegree_eq] at hw; exact (Nat.le_add_left _ _).trans hw
          have h1 : indexDegree (K1_13_5_1.elimination q₀) ≤ indexDegree q₀ * indexDegree q₀ :=
            ((Nat.le_add_right _ _).trans h).trans (Nat.mul_le_mul_right _ (by omega))
          exact h1.trans (Nat.mul_le_mul_left _ hqj_le)
    have hne : (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        K1_13_5_1.elimination q₀) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hterm_ok q hq).1
    have htd : (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        K1_13_5_1.elimination q₀).totalDegree ≤ ((shape R).b - 2) * ((shape R).b - 2) := by
      calc _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            (K1_13_5_1.elimination q₀).totalDegree := totalDegree_finset_prod_le _ _
        _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            q₀.totalDegree * ((shape R).b - 2) := Finset.sum_le_sum fun q hq => (hterm_ok q hq).2.1
        _ = (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, q₀.totalDegree) *
            ((shape R).b - 2) := (Finset.sum_mul ..).symm
        _ ≤ ((shape R).b - 2) * ((shape R).b - 2) := Nat.mul_le_mul_right _ (by omega)
    have hjd : indexDegree (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        K1_13_5_1.elimination q₀) ≤ ((shape R).j - 6) * ((shape R).j - 6) := by
      rw [K1_13_1.indexDegree_eq]
      calc _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            indexDegree (K1_13_5_1.elimination q₀) := by
            simpa only [K1_13_1.indexDegree_eq] using weightedTotalDegree_finset_prod_le _ _ _
        _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            indexDegree q₀ * ((shape R).j - 6) := Finset.sum_le_sum fun q hq => (hterm_ok q hq).2.2
        _ = (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, indexDegree q₀) *
            ((shape R).j - 6) := (Finset.sum_mul ..).symm
        _ ≤ ((shape R).j - 6) * ((shape R).j - 6) := Nat.mul_le_mul_right _ (by omega)
    have hpow205 : 205 ≤ pow24K75 (shape R).b (shape R).j (shape R).t := by
      have hb3 : 3 ≤ (shape R).b := by omega
      unfold pow24K75 needL24K
      by_cases hb4 : 4 ≤ (shape R).b
      · rw [ite_eq_left ⟨h3.1, h3.2, hb4⟩]; omega
      · have hbe3 : (shape R).b = 3 := by omega
        have hje8 : (shape R).j = 8 := by omega
        rw [ite_eq_right (by omega), ite_eq_left ⟨hbe3, hje8, h3.1⟩]
    have hb_le23 : (shape R).b ≤ 23 := by
      have hM : ∀ j, 8 ≤ j → j ≤ 10 → maxPersistentB24B j ≤ 23 := by decide
      have := hM (shape R).j h3.2 hp.2.2.2.1; omega
    have hb21 : (shape R).b - 2 ≤ 21 := by omega
    have hj4 : (shape R).j - 6 ≤ 4 := by omega
    refine ⟨hne, ?_, ?_⟩
    · calc 5 * _ ≤ 5 * (((shape R).b - 2) * ((shape R).b - 2)) := Nat.mul_le_mul_left 5 htd
        _ ≤ 5 * (21 * (shape R).b) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hb21 (Nat.sub_le _ _))
        _ ≤ 205 * (shape R).b := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow205
    · calc 20 * _ ≤ 20 * (((shape R).j - 6) * ((shape R).j - 6)) := Nat.mul_le_mul_left 20 hjd
        _ ≤ 20 * (4 * (shape R).j) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul hj4 (Nat.sub_le _ _))
        _ ≤ 205 * (shape R).j := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow205
  · have hj_le1 : indexDegree (leadRow3 R) ≤ 1 := by omega
    have hd0 : (K1_13_5_1.view (r := 2) (leadRow3 R)).natDegree = 0 := by
      have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) (leadRow3 R) _ le_rfl
      rw [← K1_13_1.indexDegree_eq] at hw
      have hlast2 : (Fin.last 2 : Fin 3).val = 2 := rfl
      rw [hlast2] at hw; omega
    have hnz : (K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr (fun h => hL0 (K1_13_5_1.view.injective (h.trans (map_zero _).symm)))
      rwa [Polynomial.leadingCoeff, hd0] at this
    have htb : ((K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0).totalDegree ≤ (shape R).b := by
      have h := K1_13_5_1.view_coeff_weight (r := 2) (fun _ : Fin 3 => 1) (leadRow3 R) 0 (Nat.zero_le _)
      rw [show (fun _ : Fin 2 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl,
        MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, mul_zero, add_zero] at h
      omega
    have htj : indexDegree ((K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0) ≤ 1 := by
      have h := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) (leadRow3 R) 0 (Nat.zero_le _)
      have h1' : (((K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0).weightedTotalDegree
          (fun i : Fin 2 => (i.castSucc : Fin 3).val)) = indexDegree ((K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0) := by
        rw [K1_13_1.indexDegree_eq]; rfl
      rw [h1', ← K1_13_1.indexDegree_eq, mul_zero, add_zero] at h; omega
    have hpow75 : 75 ≤ pow24K75 (shape R).b (shape R).j (shape R).t := by
      unfold pow24K75 needL24K; split_ifs <;> omega
    refine ⟨hnz, ?_, ?_⟩
    · calc 5 * _ ≤ 5 * (shape R).b := Nat.mul_le_mul_left 5 htb
        _ ≤ 75 * (shape R).b := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow75
    · calc 20 * _ ≤ 20 * 1 := Nat.mul_le_mul_left 20 htj
        _ ≤ 75 * (shape R).j := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow75

/-- **Unconditional `m = 24000` Leading-Coefficient Strip (`gamma_lead_24k_bound_77`, `≤ 20.000 T`):**
    Strips `Γ_lead ⊆ Γ` with `Γ_lead.card ≤ 20,000,000,000,000` (`4.8 T + 12.6 T + 2.6 T`)
    using ONLY `(d, U, r₀, Q_24K)` from `row4_24000_basis_layers_77`!
    Covers EVERY irreducible `R_row : Row 4` with `isPers24BShape2b` (all 316 shapes!) that
    divides every `P ∈ U r` to power `r - needL24K` (in particular EVERY `F ∈ T1` AND EVERY `R ∈ badR2`!),
    giving `x`-deg `≤ 56,735,368`, `TrueWeightLE R_row 544035498`, AND `OnFactor R_row (extend (s γ))`
    on `Γ \ Γ_lead`! -/
theorem gamma_lead_24k_bound_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (r₀ : ℕ) (Q_24K : Row 4)
    (hsum_d : 697598338040624532 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r)
    (hd_le : ∀ r, d r ≤ symCount24000)
    (hU_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (U r) = d r)
    (hU_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P.support ⊆ jetColumns24000)
    (hU_clear : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P ≠ 0 →
      ∃ Q : Row 4, ∃ c : Polynomial Geom, c ≠ 0 ∧
        toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P)
    (hr₀_ge : 365 ≤ r₀) (hr₀_le : r₀ ≤ maxOrder24000)
    (hQ0 : Q_24K ≠ 0) (hQbank : BankRow24000 w cutoff24000 Q_24K)
    (hQmem : toGen Q_24K ∈ U r₀) :
    ∃ Γ_lead : Finset K, Γ_lead ⊆ Γ ∧ Γ_lead.card ≤ 20000000000000 ∧
      ∀ R_row : Row 4, Irreducible R_row →
        isPers24BShape2b (shape R_row).b (shape R_row).j (shape R_row).t = true →
        (∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r,
          (toGen R_row) ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) ∣ P) →
        (∀ e ∈ R_row.support, (R_row.coeff e).natDegree ≤ 57491839) ∧
        K1_13.TrueWeightLE R_row 544035498 ∧
        ∀ γ ∈ Γ \ Γ_lead, atJet R_row (extend (s γ)) = 0 → OnFactor R_row (extend (s γ)) := by
  classical
  letI inst4 : StrongNormalizationMonoid (Row 4) := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI inst3 : StrongNormalizationMonoid (Row 3) := UniqueFactorizationMonoid.strongNormalizationMonoid
  have hQbox : InBox (shape Q_24K) primaryBox24000 := hQbank.1
  have hQxdeg : ∀ m ∈ Q_24K.support, (Q_24K.coeff m).natDegree ≤ cutoff24000 := fun m hm =>
    (Nat.le_add_right _ _).trans (hQbank.2.1 m hm)
  let M4 := UniqueFactorizationMonoid.normalizedFactors Q_24K
  let P_div : Finset (Row 4) := M4.toFinset.filter fun R =>
    isPers24BShape2b (shape R).b (shape R).j (shape R).t = true ∧
    ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r,
      (toGen R) ^ (r - needL24K (shape R).b (shape R).j (shape R).t) ∣ P
  have hP_irr (R : Row 4) (hR : R ∈ P_div) : Irreducible R :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor R (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hR).1)
  have hP_pers (R : Row 4) (hR : R ∈ P_div) :
      1 ≤ (shape R).t ∧ (shape R).t ≤ 3 ∧ 3 * (shape R).t ≤ (shape R).j ∧
      (shape R).j ≤ 10 ∧ (shape R).b ≤ maxPersistentB24B (shape R).j ∧
      1 ≤ (shape R).b ∧ (shape R).j - (shape R).t ≤ 2 * (shape R).b := by
    have hp := (Finset.mem_filter.mp hR).2.1
    unfold isPers24BShape2b at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hjt := Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t (toGen R)
    rw [shape4_toGen] at hjt
    exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2, by omega, by omega⟩
  have hP_dvdU (R : Row 4) (hR : R ∈ P_div) :
      ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r,
        (toGen R) ^ (r - needL24K (shape R).b (shape R).j (shape R).t) ∣ P :=
    (Finset.mem_filter.mp hR).2.2
  have hP_pow (R : Row 4) (hR : R ∈ P_div) :
      R ^ pow24K75 (shape R).b (shape R).j (shape R).t ∣ Q_24K := by
    have h1 := hP_dvdU R hR r₀ (Finset.mem_Icc.mpr ⟨by omega, hr₀_le⟩) (toGen Q_24K) hQmem
    have hle : pow24K75 (shape R).b (shape R).j (shape R).t ≤ r₀ - needL24K (shape R).b (shape R).j (shape R).t := by
      unfold pow24K75; omega
    exact pow_dvd_row4_of_toGen_pow_dvd (hP_irr R hR) (hP_pers R hR).1 ((pow_dvd_pow _ hle).trans h1)
  have hP_xdeg (R : Row 4) (hR : R ∈ P_div) : ∀ e ∈ R.support, (R.coeff e).natDegree ≤ 538956000 := by
    have h75 : 75 ≤ pow24K75 (shape R).b (shape R).j (shape R).t := by
      unfold pow24K75 needL24K; split_ifs <;> omega
    have htw := trueWeight_of_pow75_24k hQ0 ((pow_dvd_pow R h75).trans (hP_pow R hR)) hQxdeg (by
      have hM : ∀ j, j ≤ 10 → maxPersistentB24B j ≤ 38 := by decide
      exact (hP_pers R hR).2.2.2.2.1.trans (hM _ (hP_pers R hR).2.2.2.1))
    intro e he; exact (htw.1 e he).trans (by decide)
  have hP_pw (R₁ R₂ : Row 4) (h1 : R₁ ∈ P_div) (h2 : R₂ ∈ P_div) (hne : R₁ ≠ R₂) : ¬ Associated R₁ R₂ := by
    intro hass
    have hn1 := UniqueFactorizationMonoid.normalize_normalized_factor R₁ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h1).1)
    have hn2 := UniqueFactorizationMonoid.normalize_normalized_factor R₂ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h2).1)
    exact hne (by rw [← hn1, ← hn2]; exact normalize_eq_normalize_iff.mpr hass.dvd_dvd)
  -- Pairwise non-associated normalized factors ⇒ `∏ R ∈ P_div, R ^ pow24K75 ∣ Q_24K`!
  have hprod_dvd : (∏ R ∈ P_div, R ^ pow24K75 (shape R).b (shape R).j (shape R).t) ∣ Q_24K := by
    have hpair : ∀ S : Finset (Row 4), S ⊆ P_div →
        (∏ R ∈ S, R ^ pow24K75 (shape R).b (shape R).j (shape R).t) ∣ Q_24K := by
      intro S; refine Finset.induction_on S (fun _ => by simp) ?_
      intro a s has ih hsub
      rw [Finset.prod_insert has]
      have haP : a ∈ P_div := hsub (Finset.mem_insert_self a s)
      have hsP : s ⊆ P_div := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hcop : IsRelPrime (a ^ pow24K75 (shape a).b (shape a).j (shape a).t)
          (∏ R ∈ s, R ^ pow24K75 (shape R).b (shape R).j (shape R).t) := by
        refine IsRelPrime.pow_left (IsRelPrime.prod_right fun R hR => IsRelPrime.pow_right ?_)
        refine (hP_irr a haP).isRelPrime_iff_not_dvd.mpr fun hdvd => has ?_
        have hEq : a = R := by
          have hdvd2 : R ∣ a := (hP_irr a haP).dvd_symm (hP_irr R (hsP hR)) hdvd
          have hna := UniqueFactorizationMonoid.normalize_normalized_factor a (Multiset.mem_toFinset.mp (Finset.mem_filter.mp haP).1)
          have hnr := UniqueFactorizationMonoid.normalize_normalized_factor R (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hsP hR)).1)
          rw [← hna, ← hnr]; exact normalize_eq_normalize_iff.mpr ⟨hdvd, hdvd2⟩
        rwa [hEq]
      exact hcop.mul_dvd (hP_pow a haP) (ih hsP)
    exact hpair P_div (Finset.Subset.refl _)
  -- Hence `∑ pow24K75 * b ≤ 32160` and `∑ pow24K75 * j ≤ 13920`!
  have hsum_bj : (∑ R ∈ P_div, pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).b) ≤ 32160 ∧
      (∑ R ∈ P_div, pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).j) ≤ 13920 := by
    obtain ⟨V, hV⟩ := hprod_dvd
    have hPprod_ne : (∏ R ∈ P_div, R ^ pow24K75 (shape R).b (shape R).j (shape R).t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun R hR => pow_ne_zero _ (hP_irr R hR).ne_zero
    have hV0 : V ≠ 0 := fun h0 => hQ0 (by rw [hV, h0, mul_zero])
    have hmul_Q := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
      (fun h0 => hPprod_ne (toGen_injective (h0.trans (map_zero _).symm)))
      (fun h0 => hV0 (toGen_injective (h0.trans (map_zero _).symm)))
    rw [← map_mul, ← hV, shape4_toGen, shape4_toGen] at hmul_Q
    have hshape_prod : ∀ S : Finset (Row 4), (∀ R ∈ S, R ≠ 0) →
        (shape (∏ R ∈ S, R ^ pow24K75 (shape R).b (shape R).j (shape R).t)).b =
          ∑ R ∈ S, pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).b ∧
        (shape (∏ R ∈ S, R ^ pow24K75 (shape R).b (shape R).j (shape R).t)).j =
          ∑ R ∈ S, pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).j := by
      intro S; refine Finset.induction_on S (fun _ => by simp [shape, indexDegree]) ?_
      intro a s has ih hne
      have ha0 := hne a (Finset.mem_insert_self a s)
      have hs0 : (∏ R ∈ s, R ^ pow24K75 (shape R).b (shape R).j (shape R).t) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun R hR => pow_ne_zero _ (hne R (Finset.mem_insert_of_mem hR))
      have hpow_sh : ∀ k : ℕ, (shape (a ^ k)).b = k * (shape a).b ∧ (shape (a ^ k)).j = k * (shape a).j := by
        intro k; induction k with
        | zero => simp [shape, indexDegree]
        | succ k ihk =>
          have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
            (fun h0 => pow_ne_zero k ha0 (toGen_injective (h0.trans (map_zero _).symm)))
            (fun h0 => ha0 (toGen_injective (h0.trans (map_zero _).symm)))
          rw [← map_mul, ← pow_succ, shape4_toGen, shape4_toGen, shape4_toGen] at hm
          exact ⟨by rw [hm.1, ihk.1, Nat.succ_mul], by rw [hm.2.1, ihk.2, Nat.succ_mul]⟩
      have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
        (fun h0 => pow_ne_zero (pow24K75 (shape a).b (shape a).j (shape a).t) ha0 (toGen_injective (h0.trans (map_zero _).symm)))
        (fun h0 => hs0 (toGen_injective (h0.trans (map_zero _).symm)))
      rw [← map_mul, shape4_toGen, shape4_toGen, shape4_toGen] at hm
      rw [Finset.prod_insert has, Finset.sum_insert has, Finset.sum_insert has, hm.1, hm.2.1,
        (hpow_sh _).1, (hpow_sh _).2, (ih (fun R hR => hne R (Finset.mem_insert_of_mem hR))).1,
        (ih (fun R hR => hne R (Finset.mem_insert_of_mem hR))).2]
      exact ⟨rfl, rfl⟩
    have hsp := hshape_prod P_div (fun R hR => (hP_irr R hR).ne_zero)
    have hbQ : (shape Q_24K).b ≤ 32160 := hQbox.1
    have hjQ : (shape Q_24K).j ≤ 13920 := hQbox.2.1
    exact ⟨by omega, by omega⟩
  -- Define `Γ_lead` directly over `P_div`!
  let Γ_lead := Γ.filter fun γ => ∃ R ∈ P_div, atJet R (extend (s γ)) = 0 ∧ topLead R (extend (s γ)) = 0
  let eOf : Row 4 → Row 2 := leadElimOf inst3
  have heOf_props (R : Row 4) (hR : R ∈ P_div) :
      eOf R ≠ 0 ∧
      5 * (eOf R).totalDegree ≤ pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).b ∧
      20 * indexDegree (eOf R) ≤ pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).j :=
    leadElimOf_props_24k inst3 (hP_irr R hR) (hP_pers R hR)
  let E_lead : Row 2 := ∏ R ∈ P_div, eOf R
  have hE0 : E_lead ≠ 0 := Finset.prod_ne_zero_iff.mpr fun R hR => (heOf_props R hR).1
  have hEb : E_lead.totalDegree ≤ 6432 := by
    have h5 : 5 * E_lead.totalDegree ≤ 32160 := by
      calc 5 * E_lead.totalDegree ≤ 5 * ∑ R ∈ P_div, (eOf R).totalDegree :=
            Nat.mul_le_mul_left 5 (totalDegree_finset_prod_le _ _)
        _ = ∑ R ∈ P_div, 5 * (eOf R).totalDegree := Finset.mul_sum ..
        _ ≤ ∑ R ∈ P_div, pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).b :=
            Finset.sum_le_sum fun R hR => (heOf_props R hR).2.1
        _ ≤ 32160 := hsum_bj.1
    omega
  have hEj : indexDegree E_lead ≤ 696 := by
    have h20 : 20 * indexDegree E_lead ≤ 13920 := by
      rw [K1_13_1.indexDegree_eq]
      calc 20 * MvPolynomial.weightedTotalDegree (fun i : Fin 2 => i.val) E_lead
          ≤ 20 * ∑ R ∈ P_div, indexDegree (eOf R) := Nat.mul_le_mul_left 20 (by
              simpa only [K1_13_1.indexDegree_eq] using weightedTotalDegree_finset_prod_le _ _ _)
        _ = ∑ R ∈ P_div, 20 * indexDegree (eOf R) := Finset.mul_sum ..
        _ ≤ ∑ R ∈ P_div, pow24K75 (shape R).b (shape R).j (shape R).t * (shape R).j :=
            Finset.sum_le_sum fun R hR => (heOf_props R hR).2.2
        _ ≤ 13920 := hsum_bj.2
    omega
  let Γ_E := Γ_lead.filter fun γ => atJet E_lead (extend (s γ)) = 0
  let P_t2_ge4 := P_div.filter fun R => (shape R).t = 2 ∧ 8 ≤ (shape R).j ∧ 4 ≤ (shape R).b
  let P_t2_382 := P_div.filter fun R => (shape R).t = 2 ∧ 8 ≤ (shape R).j ∧ (shape R).b = 3
  let Γ_t2 (R : Row 4) := Γ_lead.filter fun γ =>
    ∃ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
      0 < q₀.degreeOf 2 ∧ atJet q₀ (extend (s γ)) = 0 ∧ atJet (MvPolynomial.pderiv 2 q₀) (extend (s γ)) ≠ 0
  have hcov : Γ_lead ⊆ Γ_E ∪ (P_t2_ge4.biUnion Γ_t2 ∪ P_t2_382.biUnion Γ_t2) := by
    intro γ hγ
    by_cases hEγ : atJet E_lead (extend (s γ)) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hEγ⟩)
    · apply Finset.mem_union_right
      obtain ⟨R, hRP, hR0, htl0⟩ := (Finset.mem_filter.mp hγ).2
      have hL0γ : atJet (leadRow3 R) (extend (s γ)) = 0 := by rw [atJet_leadRow3_eq_topLead]; exact htl0
      have heγ_ne : atJet (eOf R) (extend (s γ)) ≠ 0 := by
        intro h0; apply hEγ
        change MvPolynomial.eval (K1_13.jet (extend (s γ))) (∏ R' ∈ P_div, eOf R') = 0
        rw [map_prod]; exact Finset.prod_eq_zero hRP h0
      have hp := hP_pers R hRP
      have hRi := hP_irr R hRP
      have hLne : leadRow3 R ≠ 0 := leadRow3_ne_zero hRi.ne_zero
      by_cases h1 : (shape R).t = 1 ∧ 5 ≤ (shape R).j
      · exfalso; apply heγ_ne
        dsimp only [eOf]; unfold leadElimOf; dsimp only; rw [ite_eq_left h1]
        set r0 := (K1_13_5_1.view (r := 3) R).coeff 0
        have hr0_val : atJet r0 (extend (s γ)) = 0 := by
          have hR_eq : K1_13_5_1.view (r := 3) R = Polynomial.C (leadRow3 R) * Polynomial.X + Polynomial.C r0 := by
            apply Polynomial.ext; intro k
            have hdeg1 : (K1_13_5_1.view (r := 3) R).natDegree = 1 := by rw [K1_13_5_1.view_degree]; exact h1.1
            match k with
            | 0 => simp [r0]
            | 1 => simp [leadRow3, Polynomial.leadingCoeff, hdeg1]
            | k + 2 =>
              rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (K1_13_5_1.view (r := 3) R).natDegree < k + 2)]
          rw [K1_13_5_1.view_eval, hR_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
            Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C] at hR0
          change atJet (leadRow3 R) (extend (s γ)) * _ + atJet r0 (extend (s γ)) = 0 at hR0
          rw [hL0γ, zero_mul, zero_add] at hR0; exact hR0
        split_ifs with hr0z
        · have hR_eq : K1_13_5_1.view (r := 3) R = Polynomial.C (leadRow3 R) * Polynomial.X := by
            apply Polynomial.ext; intro k
            have hdeg1 : (K1_13_5_1.view (r := 3) R).natDegree = 1 := by rw [K1_13_5_1.view_degree]; exact h1.1
            match k with
            | 0 => simp [r0] at hr0z; simp [hr0z]
            | 1 => simp [leadRow3, Polynomial.leadingCoeff, hdeg1]
            | k + 2 =>
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (K1_13_5_1.view (r := 3) R).natDegree < k + 2)]
          have hR_v_irr : Irreducible (K1_13_5_1.view (r := 3) R) :=
            (MulEquiv.irreducible_iff (K1_13_5_1.view (r := 3)).toMulEquiv).mpr hRi
          rcases hR_v_irr.isUnit_or_isUnit hR_eq with hu | hu
          · have huL : IsUnit (leadRow3 R) := Polynomial.isUnit_C.mp hu
            have h1u : IsUnit (atJet (leadRow3 R) (extend (s γ))) := huL.map (MvPolynomial.eval (K1_13.jet (extend (s γ))))
            exact absurd hL0γ h1u.ne_zero
          · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
        · have hprod_z : atJet (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).prod (extend (s γ)) = 0 := by
            have hd := (UniqueFactorizationMonoid.prod_normalizedFactors hLne).symm.dvd
            exact zero_dvd_iff.mp (hL0γ ▸ map_dvd (MvPolynomial.eval (K1_13.jet (extend (s γ)))) hd)
          rw [atJet, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod_z
          obtain ⟨q₀, hqM, hq0⟩ := hprod_z
          change atJet q₀ (extend (s γ)) = 0 at hq0
          rw [atJet, map_prod]
          refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hqM) ?_
          split_ifs with hd0
          · have hvd0 : (K1_13_5_1.view (r := 2) q₀).natDegree = 0 := by rw [K1_13_5_1.view_degree]; exact hd0
            rw [K1_13_5_1.view_eval, Polynomial.eq_C_of_natDegree_eq_zero hvd0, Polynomial.map_C, Polynomial.eval_C] at hq0
            exact hq0
          · exact resRow3_eval (Nat.pos_of_ne_zero hd0) (extend (s γ)) hq0 hr0_val
      · by_cases h2 : (shape R).t = 2 ∧ 8 ≤ (shape R).j
        · have hγ_t2 : γ ∈ Γ_t2 R := by
            refine Finset.mem_filter.mpr ⟨hγ, ?_⟩
            have hprod_z : atJet (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).prod (extend (s γ)) = 0 := by
              have hd := (UniqueFactorizationMonoid.prod_normalizedFactors hLne).symm.dvd
              exact zero_dvd_iff.mp (hL0γ ▸ map_dvd (MvPolynomial.eval (K1_13.jet (extend (s γ)))) hd)
            rw [atJet, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod_z
            obtain ⟨q₀, hqM, hq0⟩ := hprod_z
            change atJet q₀ (extend (s γ)) = 0 at hq0
            rcases K1_13_5_1.elimination_eval q₀ (extend (s γ)) hq0 with helim | ⟨hpos, hreg⟩
            · exfalso; apply heγ_ne
              dsimp only [eOf]; unfold leadElimOf; dsimp only; rw [ite_eq_right h1, ite_eq_left h2, atJet, map_prod]
              exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hqM) helim
            · rw [K1_13_5_1.view_degree] at hpos
              exact ⟨q₀, Multiset.mem_toFinset.mpr hqM, hpos, hq0, hreg.2⟩
          by_cases hb4 : 4 ≤ (shape R).b
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨R, Finset.mem_filter.mpr ⟨hRP, h2.1, h2.2, hb4⟩, hγ_t2⟩)
          · have hb3 : (shape R).b = 3 := by omega
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨R, Finset.mem_filter.mpr ⟨hRP, h2.1, h2.2, hb3⟩, hγ_t2⟩)
        · exfalso; apply heγ_ne
          dsimp only [eOf]; unfold leadElimOf; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]
          have hLj := leadRow3_indexDegree_le R
          have hj_le1 : indexDegree (leadRow3 R) ≤ 1 := by omega
          have hd0 : (K1_13_5_1.view (r := 2) (leadRow3 R)).natDegree = 0 := by
            have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) (leadRow3 R) _ le_rfl
            rw [← K1_13_1.indexDegree_eq] at hw
            have hlast2 : (Fin.last 2 : Fin 3).val = 2 := rfl
            rw [hlast2] at hw; omega
          rw [K1_13_5_1.view_eval, Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.map_C, Polynomial.eval_C] at hL0γ
          exact hL0γ
  -- Bound 1: `Γ_E.card ≤ 4,800,000,000,000` (`4.8 T`) via `row2_count_77_gen` at `(6432, 696)`!
  have hΓE_le : Γ_E.card ≤ 4800000000000 := by
    have hΓE_sub : Γ_E ⊆ Γ := (Finset.filter_subset _ Γ_lead).trans (Finset.filter_subset _ Γ)
    have hE_cnt := row2_count_77_gen (B := 6432) (J := 696) (by decide) (by decide)
      (hm.mono hΓE_sub) E_lead hE0 hEb hEj (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hnum : errors6977 * firstMixedBudget77 6432 696 + incidenceGap6977 * (6432 * 6432) ≤
        incidenceGap6977 * 4800000000000 := by decide
    exact Nat.le_of_mul_le_mul_left (hE_cnt.trans hnum) (by decide : 0 < incidenceGap6977)
  -- Per-factor bound on `Γ_t2 R` (`t = 2, 8 ≤ j ≤ 10, 3 ≤ b ≤ maxPersistentB24B j`)!
  have hR_t2_cost (R : Row 4) (hRP : R ∈ P_div) (ht2 : (shape R).t = 2) (hj8 : 8 ≤ (shape R).j) :
      (Γ_t2 R).card ≤ t2qCost ((shape R).b - 2) ((shape R).j - 6) := by
    have hp := hP_pers R hRP
    have hL0 := leadRow3_ne_zero (hP_irr R hRP).ne_zero
    have hLb := leadRow3_totalDegree_le R
    have hLj := leadRow3_indexDegree_le R
    let Qs := (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset.filter fun q₀ => 0 < q₀.degreeOf 2
    have hsum_q : (∑ q₀ ∈ Qs, q₀.totalDegree) ≤ (shape R).b - 2 ∧
        (∑ q₀ ∈ Qs, indexDegree q₀) ≤ (shape R).j - 6 := by
      have hfs := normalizedFactors_sum_deg_row3 inst3 hL0
      have h1 : (∑ q₀ ∈ Qs, q₀.totalDegree) ≤
          ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, q₀.totalDegree :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 : (∑ q₀ ∈ Qs, indexDegree q₀) ≤
          ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, indexDegree q₀ :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact ⟨by omega, by omega⟩
    have hq_info (q₀ : Row 3) (hq : q₀ ∈ Qs) :
        Irreducible q₀ ∧ 0 < q₀.degreeOf 2 ∧ 1 ≤ q₀.totalDegree ∧ q₀.totalDegree ≤ (shape R).b - 2 ∧
        2 ≤ indexDegree q₀ ∧ indexDegree q₀ ≤ (shape R).j - 6 ∧
        (∀ e ∈ q₀.support, (q₀.coeff e).natDegree ≤ 538956000) := by
      have hqf := Finset.mem_filter.mp hq
      have hqi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₀ (Multiset.mem_toFinset.mp hqf.1)
      have hq_j2 : 2 ≤ indexDegree q₀ := by
        have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q₀ _ le_rfl
        rw [← K1_13_1.indexDegree_eq, K1_13_5_1.view_degree] at hw
        have hlast2 : (Fin.last 2 : Fin 3).val = 2 := rfl
        have h2eq : (Fin.last 2 : Fin 3) = 2 := rfl
        rw [hlast2, h2eq] at hw; omega
      have hq_b1 : 1 ≤ q₀.totalDegree := (hqf.2).trans_le (q₀.degreeOf_le_totalDegree 2)
      have hq_ble : q₀.totalDegree ≤ (shape R).b - 2 :=
        (Finset.single_le_sum (f := fun q : Row 3 => q.totalDegree) (fun _ _ => Nat.zero_le _) hq).trans hsum_q.1
      have hq_jle : indexDegree q₀ ≤ (shape R).j - 6 :=
        (Finset.single_le_sum (f := fun q : Row 3 => indexDegree q) (fun _ _ => Nat.zero_le _) hq).trans hsum_q.2
      have hq_dvd : q₀ ∣ leadRow3 R :=
        (Multiset.dvd_prod (Multiset.mem_toFinset.mp hqf.1)).trans (UniqueFactorizationMonoid.prod_normalizedFactors hL0).dvd
      have hLxdeg := natDegree_coeff_view_le (hP_xdeg R hRP) (K1_13_5_1.view (r := 3) R).natDegree
      exact ⟨hqi, hqf.2, hq_b1, hq_ble, hq_j2, hq_jle, natDegree_coeff_dvd_row3 hL0 hq_dvd hLxdeg⟩
    have hbM23 : (shape R).b ≤ 23 := by
      have hM : ∀ j, 8 ≤ j → j ≤ 10 → maxPersistentB24B j ≤ 23 := by decide
      have := hM (shape R).j hj8 hp.2.2.2.1; omega
    have hcard_le : (Γ_t2 R).card ≤ ∑ q₀ ∈ Qs, t2qCost q₀.totalDegree (indexDegree q₀) := by
      have hsub : Γ_t2 R ⊆ Qs.biUnion fun q₀ =>
          Γ.filter fun γ => atJet q₀ (extend (s γ)) = 0 ∧ atJet (MvPolynomial.pderiv 2 q₀) (extend (s γ)) ≠ 0 := by
        intro γ hγ
        have hγf := Finset.mem_filter.mp hγ
        obtain ⟨q₀, hqM, hpos, hq0, hsep⟩ := hγf.2
        exact Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hqM, hpos⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγf.1).1, hq0, hsep⟩⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun q₀ hq => ?_))
      have hi := hq_info q₀ hq
      exact t2_lead_reg_bound_24b (hm.mono (Finset.filter_subset _ _)) q₀ hi.1 hi.2.1
        hi.2.2.1 (by omega) hi.2.2.2.2.1 (by omega) hi.2.2.2.2.2.2
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hQs_card : Qs.card ≤ 2 := by
      have h2c : 2 * Qs.card ≤ ∑ q₀ ∈ Qs, indexDegree q₀ := by
        calc 2 * Qs.card = ∑ _ ∈ Qs, 2 := by simp [mul_comm]
          _ ≤ ∑ q₀ ∈ Qs, indexDegree q₀ := Finset.sum_le_sum fun q hq => (hq_info q hq).2.2.2.2.1
      omega
    have hcost_le : (∑ q₀ ∈ Qs, t2qCost q₀.totalDegree (indexDegree q₀)) ≤
        t2qCost ((shape R).b - 2) ((shape R).j - 6) := by
      match hQc : Qs.card with
      | 0 => rw [Finset.card_eq_zero.mp hQc, Finset.sum_empty]; exact Nat.zero_le _
      | 1 =>
        obtain ⟨q₀, hqeq⟩ := Finset.card_eq_one.mp hQc
        rw [hqeq, Finset.sum_singleton]
        have hi := hq_info q₀ (hqeq ▸ Finset.mem_singleton_self q₀)
        exact (t2qCost_mono_b21 hi.2.2.1 hi.2.2.2.1 (by omega) hi.2.2.2.2.1 (by omega)).trans
          (t2qCost_mono_j21 (by omega) (by omega) hi.2.2.2.2.1 hi.2.2.2.2.2.1 (by omega))
      | 2 =>
        obtain ⟨q₁, q₂, hne, hqeq⟩ := Finset.card_eq_two.mp hQc
        rw [hqeq, Finset.sum_pair hne]
        have h1 := hq_info q₁ (hqeq ▸ Finset.mem_insert_self _ _)
        have h2 := hq_info q₂ (hqeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hsum_j2 : indexDegree q₁ + indexDegree q₂ ≤ (shape R).j - 6 := by
          simpa only [hqeq, Finset.sum_pair hne] using hsum_q.2
        have hsum_b2 : q₁.totalDegree + q₂.totalDegree ≤ (shape R).b - 2 := by
          simpa only [hqeq, Finset.sum_pair hne] using hsum_q.1
        have hj1 : indexDegree q₁ = 2 := by omega
        have hj2 : indexDegree q₂ = 2 := by omega
        have hjR10 : (shape R).j - 6 = 4 := by omega
        rw [hj1, hj2, hjR10]
        exact (t2qCost_superadd21 h1.2.2.1 h2.2.2.1 (by omega)).trans
          (t2qCost_mono_b21 (by omega) hsum_b2 (by omega) (by decide) le_rfl)
      | k + 3 => omega
    exact hcard_le.trans hcost_le
  -- Bound 2: `P_t2_ge4.card ≤ 1` ⇒ `(P_t2_ge4.biUnion Γ_t2).card ≤ 12.6 T`!
  have hge4_card : P_t2_ge4.card ≤ 1 := by
    refine card_row4_t2_ge4_le_one d U hsum_d hd_le hU_dim hU_supp hU_clear P_t2_ge4
      (fun R hR => hP_irr R (Finset.filter_subset _ _ hR))
      (fun R₁ h1 R₂ h2 hne => hP_pw R₁ R₂ (Finset.filter_subset _ _ h1) (Finset.filter_subset _ _ h2) hne)
      (fun R hR => let hf := (Finset.mem_filter.mp hR).2; ⟨hf.2.2, hf.2.1, by omega⟩)
      (fun R hR r hr P hP => ?_)
    have hRf := Finset.mem_filter.mp hR
    have hnd : needL24K (shape R).b (shape R).j (shape R).t = 68 := by
      unfold needL24K; rw [ite_eq_left hRf.2]
    have h1 := hP_dvdU R hRf.1 r hr P hP
    rwa [hnd] at h1
  have hΓge4_le : (P_t2_ge4.biUnion Γ_t2).card ≤ 12600000000000 := by
    calc (P_t2_ge4.biUnion Γ_t2).card ≤ ∑ R ∈ P_t2_ge4, (Γ_t2 R).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ P_t2_ge4, 12600000000000 := by
          refine Finset.sum_le_sum fun R hR => ?_
          have hRf := Finset.mem_filter.mp hR
          have hp := hP_pers R hRf.1
          exact (hR_t2_cost R hRf.1 hRf.2.1 hRf.2.2.1).trans
            (t2qCost_top_le hRf.2.2.1 hp.2.2.2.1 (by omega) hp.2.2.2.2.1)
      _ = P_t2_ge4.card * 12600000000000 := by simp
      _ ≤ 1 * 12600000000000 := Nat.mul_le_mul_right _ hge4_card
      _ = 12600000000000 := one_mul _
  -- Bound 3: `P_t2_382.card ≤ 2` ⇒ `(P_t2_382.biUnion Γ_t2).card ≤ 2.6 T`!
  have h382_card : P_t2_382.card ≤ 2 := by
    refine card_row4_p382_le_two d U hsum_d hd_le hU_dim hU_supp hU_clear P_t2_382
      (fun R hR => hP_irr R (Finset.filter_subset _ _ hR))
      (fun R₁ h1 R₂ h2 hne => hP_pw R₁ R₂ (Finset.filter_subset _ _ h1) (Finset.filter_subset _ _ h2) hne)
      (fun R hR => let hf := (Finset.mem_filter.mp hR).2; ⟨by omega, hf.2.1, by omega⟩)
      (fun R hR r hr P hP => ?_)
    have hRf := Finset.mem_filter.mp hR
    have hp := hP_pers R hRf.1
    have hj8eq : (shape R).j = 8 := by omega
    have hnd : needL24K (shape R).b (shape R).j (shape R).t = 160 := by
      unfold needL24K
      rw [ite_eq_right (by omega), ite_eq_left ⟨hRf.2.2.2, hj8eq, hRf.2.1⟩]
    have h1 := hP_dvdU R hRf.1 r hr P hP
    rwa [hnd] at h1
  have hΓ382_le : (P_t2_382.biUnion Γ_t2).card ≤ 2600000000000 := by
    calc (P_t2_382.biUnion Γ_t2).card ≤ ∑ R ∈ P_t2_382, (Γ_t2 R).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ P_t2_382, t2qCost 1 2 := by
          refine Finset.sum_le_sum fun R hR => ?_
          have hRf := Finset.mem_filter.mp hR
          have hp := hP_pers R hRf.1
          have hj8eq : (shape R).j = 8 := by omega
          have h1 := hR_t2_cost R hRf.1 hRf.2.1 hRf.2.2.1
          rwa [hRf.2.2.2, hj8eq] at h1
      _ = P_t2_382.card * t2qCost 1 2 := by simp
      _ ≤ 2 * t2qCost 1 2 := Nat.mul_le_mul_right _ h382_card
      _ ≤ 2600000000000 := t2qCost_p382_pair
  -- Assemble final `Γ_lead.card ≤ 4.8T + 12.6T + 2.6T = 20.0T`!
  refine ⟨Γ_lead, Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (P_t2_ge4.biUnion Γ_t2) (P_t2_382.biUnion Γ_t2)
    omega
  · intro R_row hR_irr hR_pers hR_dvdU
    have hpR : 1 ≤ (shape R_row).t ∧ (shape R_row).t ≤ 3 ∧ 3 * (shape R_row).t ≤ (shape R_row).j ∧
        (shape R_row).j ≤ 10 ∧ (shape R_row).b ≤ maxPersistentB24B (shape R_row).j := by
      unfold isPers24BShape2b at hR_pers
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_pers
      exact ⟨hR_pers.1.1.1.1, hR_pers.1.1.1.2, hR_pers.1.1.2, hR_pers.1.2, hR_pers.2⟩
    have hR_pow_Q : R_row ^ pow24K75 (shape R_row).b (shape R_row).j (shape R_row).t ∣ Q_24K := by
      have h1 := hR_dvdU r₀ (Finset.mem_Icc.mpr ⟨by omega, hr₀_le⟩) (toGen Q_24K) hQmem
      have hle : pow24K75 (shape R_row).b (shape R_row).j (shape R_row).t ≤
          r₀ - needL24K (shape R_row).b (shape R_row).j (shape R_row).t := by
        unfold pow24K75; omega
      exact pow_dvd_row4_of_toGen_pow_dvd hR_irr hpR.1 ((pow_dvd_pow _ hle).trans h1)
    have h75 : 75 ≤ pow24K75 (shape R_row).b (shape R_row).j (shape R_row).t := by
      unfold pow24K75 needL24K; split_ifs <;> omega
    have htw := trueWeight_of_pow75_24k hQ0 ((pow_dvd_pow R_row h75).trans hR_pow_Q) hQxdeg (by
      have hM : ∀ j, j ≤ 10 → maxPersistentB24B j ≤ 38 := by decide
      exact hpR.2.2.2.2.trans (hM _ hpR.2.2.2.1))
    refine ⟨htw.1, htw.2, fun γ hγ hR0 => ⟨hR0, fun htl0 => ?_⟩⟩
    have hγm := Finset.mem_sdiff.mp hγ
    apply hγm.2
    refine Finset.mem_filter.mpr ⟨hγm.1, ?_⟩
    have hR_dvd_Q : R_row ∣ Q_24K := (dvd_pow_self R_row (by omega)).trans ((pow_dvd_pow R_row h75).trans hR_pow_Q)
    obtain ⟨R, hRM, hR_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hQ0 hR_irr hR_dvd_Q
    have hsh_eq : shape R = shape R_row := by
      obtain ⟨u, hu⟩ := hR_assoc
      have hu0 : (u : Row 4) ≠ 0 := u.ne_zero
      have h1 := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
        (fun h0 => hR_irr.ne_zero (toGen_injective (h0.trans (map_zero _).symm)))
        (fun h0 => hu0 (toGen_injective (h0.trans (map_zero _).symm)))
      have hu_sh : shape4 (toGen (u : Row 4)) = ⟨0, 0, 0⟩ := by
        have hinv := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
          (fun h0 => hu0 (toGen_injective (h0.trans (map_zero _).symm)))
          (fun h0 => u⁻¹.ne_zero (toGen_injective (h0.trans (map_zero _).symm)))
        have h1u : (u : Row 4) * (u⁻¹ : (Row 4)ˣ) = 1 := Units.mul_inv u
        rw [← map_mul, h1u, map_one] at hinv
        have h1sh : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
          simp only [shape4, MvPolynomial.totalDegree_one, MvPolynomial.degreeOf_one, weightedTotalDegree_one_zero]
        rw [h1sh] at hinv
        rcases ha : shape4 (toGen (u : Row 4)) with ⟨ub, uj, ut⟩
        rw [ha] at hinv; dsimp only at hinv
        have hb0 : ub = 0 := by omega
        have hj0 : uj = 0 := by omega
        have ht0 : ut = 0 := by omega
        subst hb0 hj0 ht0; rfl
      rw [← map_mul, hu, shape4_toGen, shape4_toGen, hu_sh] at h1
      rcases ha : shape R with ⟨rb, rj, rt⟩
      rcases hb : shape R_row with ⟨r2b, r2j, r2t⟩
      rw [ha, hb] at h1; dsimp only at h1
      have : rb = r2b := by omega
      have : rj = r2j := by omega
      have : rt = r2t := by omega
      subst_vars; rfl
    have hRP : R ∈ P_div := by
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hRM, hsh_eq ▸ hR_pers, fun r hr P hP => ?_⟩
      rw [hsh_eq]
      exact (pow_dvd_pow_of_dvd (map_dvd toGen hR_assoc.symm.dvd) _).trans (hR_dvdU r hr P hP)
    refine ⟨R, hRP, ?_, ?_⟩
    · exact zero_dvd_iff.mp (hR0 ▸ map_dvd (MvPolynomial.eval (K1_13.jet (extend (s γ)))) hR_assoc.dvd)
    · exact (topLead_eq_zero_of_associated hR_assoc (extend (s γ))).mp htl0

end
end Koala6978.Jet4.Subcase2bAncLead
