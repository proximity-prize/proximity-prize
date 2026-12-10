import ProximityPrize.SubmissionLower.Low6974Below2255Anchor
import ProximityPrize.SubmissionLower.Low6974Below2255Base
import ProximityPrize.SubmissionLower.Low6974Below2255Lower
import ProximityPrize.SubmissionLower.Low6974Below2255Fat
import ProximityPrize.SubmissionLower.Low6974Below2255Prices
import ProximityPrize.SubmissionLower.Low6974Below2255Gate
import ProximityPrize.SubmissionLower.Z6970H2307OrderPackedTools
import ProximityPrize.SubmissionLower.Z6970H2307PointOrderBuckets
import ProximityPrize.SubmissionLower.Low6973CompanionSound
import ProximityPrize.SubmissionLower.Low6973T2270Bands

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

/-!
# Complete Low-Window Bound for `A = 179,691`, `1 ≤ M.overhead ≤ 2255`

Assembles:
- `Low2255Anchor.anchor_of_family` (pure 69.74 `m = 107` Euler anchor at `(A = 179,691, D = 133,326)`
  with `c = 0` weight cap giving `+37.66M` dimension slack),
- `Low2255Base` (`Messages2255`, exact `scaleDen/scaleNum` incidence transfer, `SmallFactor74`,
  `lower_of_anchor_2255` producing PR #714's exact `LowerRow`, `fat_smallFactor_of_div`,
  `bank_layers_2255`),
- `Low2255Lower.lower_count_2255`,
- `Low2255Fat.fat_of_family_2308_74` + `Low2255Fat.fat_price_2255`,
- `Low2255Prices` (`price_of_witness_floor_2255` uniformly for Case A & B + `shared_price_2255`),
- `Low2255Gate.gate_price_2255` (all 93 packets for Case A),
- Case B vacuity (`(shape f).b ≤ 62 ∧ (shape f).j ≤ 23`),
- C7: `C7Low2270.total` (fork of PR #714's `Height2307Allocation.total` at the reduced budget
  `274753381265980820` with the un-scaled gate quote `scaleDen * G / scaleNum`) applied to
  `(scaleDen * card) / scaleNum`,
  unscaled with `n ≤ 16` rounding loss (`≤ 17`) to give
  `Γ.card ≤ 274806327334863067` (slack vs. the 69.74 `lowBudget`: see `research/WS3-low.md`).
-/

namespace Koala6974.LowBelow2255

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Finset.sum_range_succ, ih]

private theorem caseB_upper_b :
    sumRange (fun k => if k = 0 then Height2307Orders.upperRemaining 128 0 0
      else Height2307Orders.upperRemaining 128 ((k + 1) * 63) 0) 64 ≤
      Low6969Prices.layerNeed - 1 := by
  decide

private theorem caseB_upper_j :
    sumRange (fun k => if k = 0 then Height2307Orders.upperRemaining 128 0 0
      else Height2307Orders.upperRemaining 128 0 ((k + 1) * 24)) 70 ≤
      Low6969Prices.layerNeed - 1 := by
  decide

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt OnFactor indexDegree)
open K1_13_1 (indexDegree_eq index_bounds)
open K1_13_2_2 (JetExp oldWeight)
open K1_13_3 (symbolAt)
open Final50GeoCover (activeDegree activeFits_iff)
open Low6969Prices (ActiveFits Fits Holds FatEquations ProperCut lowerCap fullCap
  TrueWeightLE primaryBox primaryCutoff)
open KoalaRetainedCut (anchor_factors priority_pieces)
open Low6969RetainedCut (sumShape shape_of_product contractedPrice retained_power_dvd)
open P0_9_3 (exists_fresh sum_by_layer)
open Koala6974.Low2255Base (BankRow74 requiredOrder74 primaryCutoff74 layerWidth74
  layerCount74 sourceRank74 hceil_74 availability74 available74 extremal74 trueWeight74_to_cut ProperCut74
  cap_active_74 order_of_contact_74 symbol_families_74 primary_rank_74 layer_budget_74
  Messages2255 SmallFactor74 weightCutoff74 scaleDen scaleNum
  messages_of_family factor_small_74 lower_of_anchor_2255 fat_smallFactor_of_div)
open scoped BigOperators Polynomial

/-! ### Case B vacuity -/

private theorem caseB_cost_bound_b :
    (∑ k ∈ Finset.range 64,
      if k = 0 then Height2307Cofactor.remaining 0 0
      else Height2307Cofactor.remaining ((k + 1) * 63) 0) ≤ Low6969Prices.layerNeed - 1 := by
  refine (Finset.sum_le_sum fun k _ => ?_).trans ((sumRange_eq _ 64).symm.le.trans caseB_upper_b)
  split_ifs <;> exact Height2307Orders.remaining_le_upper (stride := 128) (by decide)

private theorem caseB_cost_bound_j :
    (∑ k ∈ Finset.range 70,
      if k = 0 then Height2307Cofactor.remaining 0 0
      else Height2307Cofactor.remaining 0 ((k + 1) * 24)) ≤ Low6969Prices.layerNeed - 1 := by
  refine (Finset.sum_le_sum fun k _ => ?_).trans ((sumRange_eq _ 70).symm.le.trans caseB_upper_j)
  split_ifs <;> exact Height2307Orders.remaining_le_upper (stride := 128) (by decide)

private theorem caseB_impossible {w : I → K} {f : Row 4} (hf : Irreducible f)
    (hB : ∀ T ≤ 539026631, ∀ P, BankRow74 w T P → f ^ requiredOrder74 T ∣ P)
    (db dj N : ℕ) (hdb : db ≤ (shape f).b) (hdj : dj ≤ (shape f).j)
    (hNpos : 0 < N) (hN : N ≤ layerCount74)
    (hzero : ∀ k, N ≤ k → Height2307Cofactor.remaining ((k + 1) * db) ((k + 1) * dj) = 0)
    (hsmall : (∑ k ∈ Finset.range N,
      if k = 0 then Height2307Cofactor.remaining 0 0
      else Height2307Cofactor.remaining ((k + 1) * db) ((k + 1) * dj)) ≤
      Low6969Prices.layerNeed - 1) : False := by
  classical
  obtain ⟨x, hx, hsup⟩ := exists_fresh (![f] : Fin 1 → Row 4)
  obtain ⟨r, hrank, hfamilies⟩ := symbol_families_74 w x (primary_rank_74 w) hx
  have hsup0 : (symbolAt x f).support = f.support := hsup 0
  have hnz : symbolAt x f ≠ 0 := by
    intro hz
    have h0 := hsup0
    rw [hz, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at h0
    exact hf.ne_zero h0
  let cost (k : ℕ) :=
    if k = 0 then Height2307Cofactor.remaining 0 0
    else Height2307Cofactor.remaining ((k + 1) * db) ((k + 1) * dj)
  have hcost (T : ℕ) (hT : T ≤ primaryCutoff74) :
      r T ≤ cost ((primaryCutoff74 - T) / layerWidth74) := by
    obtain ⟨e, he, hei⟩ := hfamilies T hT
    have hsupport (i : Fin (r T)) (m : JetExp) (hm : m ∈ (symbolAt x (e i)).support) :
        m ∈ ExpandedColumns6970.jetExponents := (he i).2.2.1 m (MvPolynomial.support_map_subset _ _ hm)
    by_cases hk0 : (primaryCutoff74 - T) / layerWidth74 = 0
    · simp only [cost, hk0, ↓reduceIte]
      have h1 : (1 : MvPolynomial (Fin 4) Geom) ≠ 0 := one_ne_zero
      have h1b : (1 : MvPolynomial (Fin 4) Geom).totalDegree = 0 := MvPolynomial.totalDegree_one
      have h1j : MvPolynomial.weightedTotalDegree oldWeight (1 : MvPolynomial (Fin 4) Geom) = 0 := by
        rw [← MvPolynomial.C_1, MvPolynomial.weightedTotalDegree_C]
      exact Height2307Cofactor.rank 1 h1 h1b h1j (fun i => symbolAt x (e i)) hei hsupport
        (fun _ => one_dvd _)
    · simp only [cost, hk0, ↓reduceIte]
      have hTsmall : T ≤ 539026631 := by
        change T ≤ 539072999 at hT
        change (539072999 - T) / 46368 ≠ 0 at hk0
        omega
      let k := requiredOrder74 T
      have hk_eq : k = (primaryCutoff74 - T) / layerWidth74 + 1 := rfl
      let prod := symbolAt x f ^ k
      have hprod : prod ≠ 0 := pow_ne_zero k hnz
      have weight_pow (wgt : Fin 4 → ℕ) (m : ℕ) :
          MvPolynomial.weightedTotalDegree wgt (symbolAt x f ^ m) =
            m * MvPolynomial.weightedTotalDegree wgt (symbolAt x f) := by
        induction m with
        | zero => rw [pow_zero, zero_mul, ← MvPolynomial.C_1, MvPolynomial.weightedTotalDegree_C]
        | succ m ih =>
          rw [pow_succ, MvPolynomial.weightedTotalDegree_mul _ _ _ (pow_ne_zero _ hnz) hnz,
            ih, Nat.succ_mul]
      have hb0 : (symbolAt x f).totalDegree = (shape f).b := by
        change (symbolAt x f).totalDegree = f.totalDegree
        unfold MvPolynomial.totalDegree
        rw [hsup0]
      have hj0 : MvPolynomial.weightedTotalDegree oldWeight (symbolAt x f) = (shape f).j := by
        change MvPolynomial.weightedTotalDegree Fin.val (symbolAt x f) = indexDegree f
        rw [K1_13_1.indexDegree_eq]
        unfold MvPolynomial.weightedTotalDegree
        rw [hsup0]
      have hbP : prod.totalDegree = k * (shape f).b := by
        simpa only [prod, MvPolynomial.weightedTotalDegree_one, hb0] using weight_pow (1 : Fin 4 → ℕ) k
      have hjP : MvPolynomial.weightedTotalDegree oldWeight prod = k * (shape f).j := by
        simpa only [prod, hj0] using weight_pow oldWeight k
      have hrk := Height2307Cofactor.rank prod hprod hbP hjP (fun i => symbolAt x (e i)) hei hsupport
        (fun i => by
          simpa only [prod, map_pow] using map_dvd (symbolAt x) (hB T hTsmall (e i) (he i)))
      refine hrk.trans ?_
      rw [hk_eq]
      exact Height2307Inventory.remaining_anti
        (Nat.mul_le_mul_left _ hdb) (Nat.mul_le_mul_left _ hdj)
  have hsum := hrank.trans ((Finset.sum_le_sum fun T hT =>
    hcost T (Nat.le_of_lt_succ (Finset.mem_range.mp hT))).trans
    (sum_by_layer primaryCutoff74 layerWidth74 (by decide) cost))
  have htrunc : ∑ k ∈ Finset.range layerCount74, cost k = ∑ k ∈ Finset.range N, cost k := by
    symm
    apply Finset.sum_subset (Finset.range_mono hN)
    intro k hk hkn
    have hge : N ≤ k := by
      rw [Finset.mem_range] at hkn
      omega
    have hk0 : k ≠ 0 := by omega
    simp only [cost, hk0, ↓reduceIte]
    exact hzero k hge
  rw [htrunc] at hsum
  exact (not_lt_of_ge (hsum.trans (Nat.mul_le_mul_left layerWidth74 hsmall))) hceil_74

private theorem caseB_small_shape {w : I → K} {f : Row 4} (hf : Irreducible f)
    (hB : ∀ T ≤ 539026631, ∀ P, BankRow74 w T P → f ^ requiredOrder74 T ∣ P) :
    (shape f).b ≤ 62 ∧ (shape f).j ≤ 23 := by
  constructor
  · by_contra h
    push Not at h
    exact caseB_impossible hf hB 63 0 64 h (Nat.zero_le _) (by decide) (by decide)
      (fun k hk => by
        unfold Height2307Cofactor.remaining
        exact ite_eq_right (by omega))
      caseB_cost_bound_b
  · by_contra h
    push Not at h
    exact caseB_impossible hf hB 0 24 70 (Nat.zero_le _) h (by decide) (by decide)
      (fun k hk => by
        unfold Height2307Cofactor.remaining
        exact ite_eq_right (by omega))
      caseB_cost_bound_j

private theorem not_rateFits_of_small {f : Row 4} (hb : (shape f).b ≤ 62) (hj : (shape f).j ≤ 23)
    (u : Low6969SharedPrice.Rate) : ¬ Low6969SharedPrice.RateFits (shape f) u := by
  intro hu
  have h1 : 0 < u.split := hu.2.1
  have h2 := hu.2.2.1
  have hch := (K1_13_7_1.shape_chamber f).2
  change 3 * (shape f).t ≤ (shape f).j at hch
  rcases u with ⟨kind, piv, sp, ti, amt⟩
  dsimp only at h1 h2
  fin_cases piv
  · simp [Low6969SharedPrice.coord] at h2; omega
  · simp [Low6969SharedPrice.coord] at h2; omega
  · simp [Low6969SharedPrice.coord] at h2; omega

private theorem ranges_nil_of_j_le_23 (j t : ℕ) (hj : j ≤ 23) :
    Height2307GateDispatch.ranges j t = [] := by
  have hj38 : j < 39 := by omega
  interval_cases j <;> rfl

private theorem not_gated_of_small {f : Row 4} (hj : (shape f).j ≤ 23) (k : ℕ) :
    ¬ Height2307GateDispatch.Gated k (shape f) := by
  unfold Height2307GateDispatch.Gated Height2307GateDispatch.select
  rw [ranges_nil_of_j_le_23 (shape f).j (shape f).t hj]
  simp

/-! ### Layer budget for `Messages2255` -/

private theorem layer_budget_2255 {w : I → K} {n : ℕ} (f : Fin n → Row 4)
    (hf : ∀ i, Irreducible (f i)) (hdiff : ∀ i j, i ≠ j → ¬ Associated (f i) (f j)) :
    Height2307Inventory.LayerBudget (fun i => shape (f i)) (fun i => availability74 w (f i)) := by
  classical
  have h0 := layer_budget_74 (w := w) f hf hdiff
  exact h0

/-! ### Case A proper cut (`T ≤ 539026631`, `TrueWeightLE_70 Q weightCutoff74`) -/

private theorem proper_cut_caseA_2255 {w Γ s} (hm : Messages2255 w Γ s) {f : Row 4}
    (hsmall : SmallFactor74 f) (hchar : f.degreeOf 3 < K1.p)
    (hA : ∃ T ≤ 539026631, ∃ P, BankRow74 w T P ∧ ¬ f ^ requiredOrder74 T ∣ P)
    {l : ℕ} (hlpos : 0 < l) (hle : l ≤ availability74 w f) :
    ProperCut74 f Γ s l := by
  classical
  have hex : ∃ T ≤ 539026631, ∃ P, BankRow74 w T P ∧
      ∃ a, f ^ a ∣ P ∧ ¬ f ^ (a + 1) ∣ P ∧ l ≤ requiredOrder74 T - a := by
    by_cases hl1 : l = 1
    · obtain ⟨T, hT, P, hP, hnd⟩ := hA
      have hhex : ∃ n, ¬ f ^ n ∣ P := ⟨requiredOrder74 T, hnd⟩
      let m := Nat.find hhex
      have hm_spec : ¬ f ^ m ∣ P := Nat.find_spec hhex
      have hm_le : m ≤ requiredOrder74 T := Nat.find_min' hhex hnd
      have hm_pos : 0 < m := by
        by_contra hz
        have : m = 0 := by omega
        rw [this, pow_zero] at hm_spec
        exact hm_spec (one_dvd P)
      refine ⟨T, hT, P, hP, m - 1, ?_, ?_, ?_⟩
      · exact not_not.mp (Nat.find_min hhex (show m - 1 < m by omega))
      · rwa [Nat.sub_add_cancel hm_pos]
      · omega
    · obtain ⟨T, hT, P, hP, hle_req, a, ha_le, hdiv, hnext⟩ := extremal74 (hlpos.trans_le hle)
      have hreq2 : 2 ≤ requiredOrder74 T := by omega
      have hTsmall : T ≤ 539026631 := by
        change 2 ≤ (539072999 - T) / 46368 + 1 at hreq2
        change T ≤ 539072999 at hT
        omega
      exact ⟨T, hTsmall, P, hP, a, hdiv, hnext, by omega⟩
  obtain ⟨T, hTsmall, P, hP, a, hdiv, hnext, hgap⟩ := hex
  have hT : T ≤ primaryCutoff74 := hTsmall.trans (by decide)
  have hP0 : P ≠ 0 := by
    intro hz
    exact hnext (hz ▸ dvd_zero _)
  have hweight70 : TrueWeightLE P weightCutoff74 := trueWeight74_to_cut hP.1 hP.2.1 hTsmall
  have hactiveP : ActiveFits P 5192 := cap_active_74 hP.2.2.1
  have h1 : (1 : Row 4) ≠ 0 := one_ne_zero
  have hrel : IsRelPrime f (1 : Row 4) := isRelPrime_one_right
  obtain ⟨Q, hQprop, hQbox, hQweight, hQactive, hQord⟩ :=
    Low2255Prices.exists_divided_cut_gen hP0 h1 hsmall.1 hsmall.2.1 hchar hrel hgap
      hP.1 hweight70 hactiveP (by simp) hdiv hnext
  have hQbox' : InBox (shape Q) primaryBox :=
    ⟨hQbox.1.trans (Nat.sub_le _ _), hQbox.2.1.trans (Nat.sub_le _ _),
      hQbox.2.2.trans (Nat.sub_le _ _)⟩
  refine ⟨Q, hQprop, hQbox', hQweight, hQactive, ?_⟩
  intro γ hγ
  apply hQord (extend (s γ))
  · simp [atJet]
  · obtain ⟨S, hS, hval⟩ := hm.hits γ hγ
    exact order_of_contact_74 w P hT hP.2.1 hP.2.2.2
      (Polynomial.natDegree_map_le.trans (hm.degree_le_bank hγ)) hS
      (fun i hi => by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hval i hi])

/-! ### Uniform witness-floor contracted price (Case A & B) -/

private theorem companion_price_floor_2255 {w Γ s} (hm : Messages2255 w Γ s)
    {n : ℕ} (f : Fin n → Row 4) (hsmall : ∀ i, SmallFactor74 (f i))
    (hdiff : ∀ i j, i ≠ j → ¬ Associated (f i) (f j))
    (z : Finset (Fin n)) (hz : ∀ j ∈ z, availability74 w (f j) = 0)
    {i : Fin n} (hi : i ∉ z) {l active : ℕ} (hlpos : 0 < l) (hle : l ≤ availability74 w (f i))
    (hact : ActiveFits (f i) active) (hchar : (f i).degreeOf 3 < K1.p)
    (Δ : Finset K) (hsub : Δ ⊆ Γ)
    (hon : ∀ γ ∈ Δ, OnFactor (f i) (extend (s γ)))
    (hoff : ∀ γ ∈ Δ, atJet (∏ j ∈ z, f j) (extend (s γ)) ≠ 0)
    (h : Shape) (hfloor : InBox h (sumShape z (fun j => shape (f j)))) :
    scaleDen * Δ.card ≤ scaleNum * contractedPrice (shape (f i)) h l active := by
  obtain ⟨T, hT, P, hP, hle_req, a, ha_le, hdiv, hnext⟩ := extremal74 (hlpos.trans_le hle)
  have hgap : availability74 w (f i) ≤ requiredOrder74 T - a := by omega
  have hP0 : P ≠ 0 := by
    intro h0
    exact hnext (h0 ▸ dvd_zero _)
  let H : Row 4 := ∏ j ∈ z, f j
  have hH0 : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hsmall j).1.ne_zero
  have hrel : IsRelPrime (f i) H := by
    apply IsRelPrime.prod_right
    intro j hj
    exact (hsmall i).1.isRelPrime_iff_not_dvd.mpr fun hd =>
      hdiff i j (fun heq => hi (heq ▸ hj)) ((hsmall i).1.associated_of_dvd (hsmall j).1 hd)
  have hdivH : H ^ requiredOrder74 T ∣ P := by
    apply retained_power_dvd z f (fun j => (hsmall j).1) hdiff
    intro j hj
    have h0 := available74 (f j) hT P hP
    simpa only [hz j hj, Nat.sub_zero] using h0
  have hweight74 : TrueWeightLE P weightCutoff74 := by
    intro m hm'
    have h1 := hP.2.1 m hm'
    have h2 : m.sum (fun _ e => e) ≤ 4024 := (MvPolynomial.le_totalDegree hm').trans hP.1.1
    change (P.coeff m).natDegree + m.sum (fun j e => (133326 - j.val) * e) ≤ T at h1
    change (P.coeff m).natDegree + m.sum (fun j e => (133378 - j.val) * e) ≤ 539282247
    have hdiff_sum : m.sum (fun j e => (133378 - j.val) * e) =
        m.sum (fun j e => (133326 - j.val) * e) + 52 * m.sum (fun _ e => e) := by
      unfold Finsupp.sum
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hj : j.val < 4 := j.isLt
      show (133378 - j.val) * m j = (133326 - j.val) * m j + 52 * m j
      rw [show 133378 - j.val = (133326 - j.val) + 52 by omega, Nat.add_mul]
    change T ≤ 539072999 at hT
    omega
  have hord (γ : K) (hγ : γ ∈ Δ) : OrderAt P (extend (s γ)) (requiredOrder74 T) := by
    obtain ⟨S, hS, hval⟩ := hm.hits γ (hsub hγ)
    exact order_of_contact_74 w P hT hP.2.1 hP.2.2.2
      (Polynomial.natDegree_map_le.trans (hm.degree_le_bank (hsub hγ))) hS
      (fun j hj => by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hval j hj])
  have hfloor' : InBox h (shape H) := by
    rwa [shape_of_product z f (fun j _ => (hsmall j).1.ne_zero)]
  exact Low2255Prices.price_of_witness_floor_2255 (hm.mono hsub) (hsmall i) hact hchar hon hoff
    hP0 hH0 hrel hlpos (hle.trans hgap) hP.1 hweight74 (cap_active_74 hP.2.2.1) hord
    hdivH hdiv hnext h hfloor'

private theorem div_le_of_scaled {x B : ℕ} (h : scaleDen * x ≤ scaleNum * B) :
    scaleDen * x / scaleNum ≤ B :=
  (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < scaleNum)).mpr
    (h.trans (Nat.le_add_right _ _))

/-! ### Complete `[1, 2255]` family-cardinality theorem for `A = 179,691` -/

theorem below_2255_sharp {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179691 M Γ) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2255) :
    Γ.card ≤ 274806327334922667 := by
  classical
  have hm := messages_of_family M F hi
  obtain ⟨P, hP, hbox, hact, hw, hw53, hw0, hz⟩ := Low2255Anchor.anchor_of_family M F hi
  obtain ⟨book, E, hbook, hE⟩ := Low2255Fat.fat_of_family_2308_74 M F lo (hi.trans (by decide))
  obtain ⟨n, f, factors, different, prodDvd, covers⟩ := anchor_factors hP
  let top := (shape P).t
  have htop : top ≤ 16 := hbox.2.2
  have small (i : Fin n) : SmallFactor74 (f i) := factor_small_74 hP hbox hw
    (factors i).1 (factors i).2.1 (factors i).2.2
  have fits : Fits top (fun i => shape (f i)) := by
    refine ⟨fun i => ⟨(factors i).2.1, index_bounds (f i)⟩, ?_, ?_, ?_⟩
    · have h := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 4 → ℕ) Finset.univ f hP prodDvd
      simp only [weightedTotalDegree_one] at h
      exact h.trans hbox.1
    · have h := sum_weightedTotalDegree_le_of_prod_dvd Fin.val Finset.univ f hP prodDvd
      simp only [← indexDegree_eq] at h
      exact h.trans hbox.2.1
    · have h := sum_weightedTotalDegree_le_of_prod_dvd (Pi.single (3 : Fin 4) 1) Finset.univ f hP prodDvd
      change (∑ i, (f i).degreeOf 3) ≤ P.degreeOf 3
      simpa only [weightedTotalDegree_piSingle] using h
  have hn16 : n ≤ 16 := by
    have hsum1 : n = ∑ _i : Fin n, 1 := by simp
    have hsum2 : (∑ _i : Fin n, 1) ≤ ∑ i : Fin n, (shape (f i)).t :=
      Finset.sum_le_sum fun i _ => (factors i).2.1
    have hsum3 : (∑ i : Fin n, (shape (f i)).t) ≤ top := fits.2.2.2
    omega
  have active_budget : (∑ i, activeDegree (f i)) ≤ 179 :=
    (sum_weightedTotalDegree_le_of_prod_dvd (![1, 2, 2, 2] : Fin 4 → ℕ) Finset.univ f hP prodDvd).trans
      ((activeFits_iff P 179).mp hact)
  have active (i : Fin n) : ActiveFits (f i) 179 := (activeFits_iff _ _).mpr
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (activeDegree (f j)))
      (Finset.mem_univ i)).trans active_budget)
  let l (i : Fin n) := availability74 M.word (f i)
  let z := Finset.univ.filter fun i => l i = 0
  have hzero (i : Fin n) : i ∈ z ↔ l i = 0 := by simp [z]
  obtain ⟨low, pieces, lowSub, lowOn, sub, on, off, total⟩ := priority_pieces
    (fun i => (factors i).2.2) F.scalar book z (fun γ hγ => covers _ (hz γ hγ))
  let lowScaled := scaleDen * low.card / scaleNum
  let pieceScaled (i : Fin n) := scaleDen * (pieces i).card / scaleNum
  have lbound : lowScaled ≤ lowerCap top := div_le_of_scaled <|
    Low2255Lower.lower_count_2255 htop (hm.mono lowSub) _
      (lower_of_anchor_2255 P hP hbox hw53 hw0) lowOn
  have hchar (i : Fin n) : (f i).degreeOf 3 < K1.p :=
    (small i).2.2.1.2.2.trans_lt (by decide : 16 < K1.p)
  have hlayers := layer_budget_2255 (w := M.word) f (fun i => (factors i).1) different
  have halloc : lowScaled + (∑ i, pieceScaled i) ≤ C7Low2270.budget := by
    apply C7Low2270.total Height2307Count6970.exclusions
      (fun k x _ _ => Height2307Orders.order_valid k x)
      Height2307Companion.book_sound C7Low2270.C7PointCertificates.pointTable
      top htop n (fun i => shape (f i)) l pieceScaled lowScaled lbound
      fits (fun i => Height2307Allocation.index_le (f i)) hlayers
    · intro i m hp hl k hk
      have hni : i ∉ z := fun h => (Nat.ne_of_gt (hp.trans_le hl)) ((hzero i).mp h)
      exact div_le_of_scaled <| companion_price_floor_2255 hm f small different z
        (fun j hj => (hzero j).mp hj) hni hp hl (active i) (hchar i)
        (pieces i) (sub i) (fun γ hγ => (on i γ hγ).2) (off i hni) _ (Height2307Bands.admits_floor hk)
    · intro i m u hp hl hu
      by_cases hA : ∃ T ≤ 539026631, ∃ Q, BankRow74 M.word T Q ∧ ¬ (f i) ^ requiredOrder74 T ∣ Q
      · have hcut := proper_cut_caseA_2255 (hm.mono (sub i)) (small i) (hchar i) hA hp hl
        exact div_le_of_scaled <| Low2255Prices.shared_price_2255 (hm.mono (sub i)) (f i) (small i)
          179 (active i) (fun γ hγ => (on i γ hγ).2) m hp hcut u hu
      · push Not at hA
        obtain ⟨hb, hj⟩ := caseB_small_shape (factors i).1 hA
        exact (not_rateFits_of_small hb hj u hu).elim
    · intro i m hp hl k hg
      by_cases hA : ∃ T ≤ 539026631, ∃ Q, BankRow74 M.word T Q ∧ ¬ (f i) ^ requiredOrder74 T ∣ Q
      · have hcut := proper_cut_caseA_2255 (hm.mono (sub i)) (small i) (hchar i) hA hp hl
        have hgp := Low2255Gate.gate_price_2255 (hm.mono (sub i)) (small i)
          (fun γ hγ => (on i γ hγ).2) hp hcut (hchar i) k.val hg
        have h1 : scaleDen * (pieces i).card / scaleNum ≤
            (scaleNum * (Low6969SharedPrice.additiveBase (shape (f i)) m +
              Low6969SharedThirdCut.preciseFee (shape (f i)) m) +
              scaleDen * Height2307GateDispatch.G (shape (f i))) / scaleNum :=
          Nat.div_le_div_right hgp
        rw [Nat.mul_add_div (by decide : 0 < scaleNum)] at h1
        have hgate_le : scaleDen * Height2307GateDispatch.G (shape (f i)) / scaleNum ≤
            C7Low2270.gateG (shape (f i)) := by
          unfold C7Low2270.gateG
          set g := Height2307GateDispatch.G (shape (f i))
          set q := scaleDen * g / scaleNum
          have hq : q * scaleNum ≤ scaleDen * g := Nat.div_mul_le_self (scaleDen * g) scaleNum
          have hcross : scaleDen * (82443 * 46352) ≤ (46360 * 82414) * scaleNum := by decide
          have hmul : q * scaleNum * (82443 * 46352) ≤ (46360 * 82414) * g * scaleNum := by
            calc
              q * scaleNum * (82443 * 46352)
                  ≤ scaleDen * g * (82443 * 46352) := Nat.mul_le_mul_right _ hq
              _ = (scaleDen * (82443 * 46352)) * g := by ring
              _ ≤ ((46360 * 82414) * scaleNum) * g := Nat.mul_le_mul_right _ hcross
              _ = (46360 * 82414) * g * scaleNum := by ring
          have hle : q * (82443 * 46352) ≤ (46360 * 82414) * g := by
            apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < scaleNum)
            simpa only [mul_assoc, mul_comm (82443 * 46352) scaleNum] using hmul
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 82443 * 46352)).mpr hle
        exact h1.trans (Nat.add_le_add_left hgate_le _)
      · push Not at hA
        obtain ⟨_, hj⟩ := caseB_small_shape (factors i).1 hA
        exact (not_gated_of_small hj k.val hg).elim
    · intro i helig
      have hsmall70 : Low6969Prices.SmallFactor (f i) :=
        fat_smallFactor_of_div hP hw hw53 (small i) helig (factors i).2.2
      exact div_le_of_scaled <| Low2255Fat.fat_price_2255 (hm.mono (sub i)) (f i) hsmall70
        (fun γ hγ => (on i γ hγ).2) helig E (fun γ hγ => hE γ (sub i hγ) (on i γ hγ).1)
  have hmod_low : scaleDen * low.card ≤ scaleNum * (lowScaled + 1) := by
    have hq := Nat.div_add_mod (scaleDen * low.card) scaleNum
    have hm' := Nat.mod_lt (scaleDen * low.card) (by decide : 0 < scaleNum)
    dsimp only [lowScaled]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hmod_piece (i : Fin n) : scaleDen * (pieces i).card ≤ scaleNum * (pieceScaled i + 1) := by
    have hq := Nat.div_add_mod (scaleDen * (pieces i).card) scaleNum
    have hm' := Nat.mod_lt (scaleDen * (pieces i).card) (by decide : 0 < scaleNum)
    dsimp only [pieceScaled]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hunscale : scaleDen * (low.card + ∑ i, (pieces i).card) ≤
      scaleNum * (C7Low2270.budget + 17) := by
    calc
      scaleDen * (low.card + ∑ i, (pieces i).card)
          = scaleDen * low.card + ∑ i, scaleDen * (pieces i).card := by
            rw [Nat.mul_add, Finset.mul_sum]
      _ ≤ scaleNum * (lowScaled + 1) + ∑ i, scaleNum * (pieceScaled i + 1) :=
            Nat.add_le_add hmod_low (Finset.sum_le_sum fun i _ => hmod_piece i)
      _ = scaleNum * (lowScaled + (∑ i, pieceScaled i) + 1 + n) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one]
            ring
      _ ≤ scaleNum * (C7Low2270.budget + 17) :=
            Nat.mul_le_mul_left scaleNum (by omega)
  have htotal : low.card + ∑ i, (pieces i).card ≤ 274806327334863067 := by
    dsimp only [scaleDen, scaleNum, C7Low2270.budget] at hunscale
    omega
  omega

/-- Low-window bound against any budget `B` with `274806327334922667 ≤ B`
(instantiate with the 69.74 `lowBudget`, e.g. `(by decide)`). -/
theorem below_2255 {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179691 M Γ) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2255)
    {B : ℕ} (hB : 274806327334922667 ≤ B) :
    Γ.card ≤ B :=
  (below_2255_sharp M F lo hi).trans hB

end
end Koala6974.LowBelow2255

namespace Koala6974.LowBelow
theorem below_2255 {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179691 M Γ) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2255)
    {B : ℕ} (hB : 274806327334922667 ≤ B) :
    Γ.card ≤ B :=
  Koala6974.LowBelow2255.below_2255 M F lo hi hB
end Koala6974.LowBelow
