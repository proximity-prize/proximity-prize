import ProximityPrize.SubmissionLower.Jet4_Subcase2bCertBase24k
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Base

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# Soundness Engine for `m_p = 24000, s = 2, h ≤ 2370` `Subcase 2b` Certificates (`Jet4_Subcase2bSound24k`)

Proves the complete soundness chain connecting the pure-`ℕ`/`ℤ` executable certificate checkers in
`Jet4_Subcase2bCertBase24k` (ZERO `tag 36`, ZERO `BoxInt`, 5-block O(1) `greedySq4M_blk`,
zero-`denomO1` `ambLbFast24k`, `r ≥ 3` against `NEED_EFF_2370`) to the algebraic symbolic-power
layer counts over any infinite field `k` of characteristic `K1.p`.
-/

namespace Koala6978.Jet4.Subcase2bSound24k

noncomputable section

open Finset MvPolynomial
open K1_13 (Shape InBox)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open Koala6978.Jet4.Row4Bank24000 (cap24000 jetExponents24000 jetExponents24000_finite
  jetColumns24000 jetColumns24000_card symCount24000 layerNeed24000 maxOrder24000)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq shape4_j_eq shape4_t_eq shape4_mul_eq
  Box4Support Box4Submodule mem_box4Submodule_iff LinearBoxSubmodule mem_linearBoxSubmodule_iff
  grassmann_inf_finrank quotientSubmodule finrank_quotientSubmodule exists_gcd_quotient_submodule
  quotientSubmodule_le_box4_sub quotientSubmodule_le_linearBox_sub subbox_grassmann_gcd_split_infinite
  HasNoCommonDivisor exists_coprime_in_submodule_infinite
  linWeight MemSymbolicPower r7_symbolic_power_weight_bound_K1p
  nat_weighted_cauchy_schwarz greedyAlloc greedy_weighted_sum_le
  B_A B_A_symm B_A_mono B_A_mono_left B_A_mono_right B_A_add_left B_A_add_right)
open Koala6978.Jet4.Subcase2bCertBase
open Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound (Subcase2bCtx symPowSubmodule mem_symPowSubmodule_iff
  shape4_three_t_le_j shape4_j_le_two_b_add_t shape4_pow_eq shape4_pderiv3_le
  pderiv3_ne_zero_and_t isRelPrime_pderiv3)
open scoped BigOperators

section BasicAlgebra24k

variable {k : Type*} [Field k]

private theorem finsupp_sum_eq_four (m : Fin 4 →₀ ℕ) :
    (m.sum fun _ c => c) = m 0 + m 1 + m 2 + m 3 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]

private theorem finsupp_weight_grade_eq (m : Fin 4 →₀ ℕ) :
    m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp [gradeWeight]

private theorem finsupp_weight_old_eq (m : Fin 4 →₀ ℕ) :
    Finsupp.weight (fun i : Fin 4 => i.val) m = m 1 + 2 * m 2 + 3 * m 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]; omega

private theorem finsupp_weight_oldWeight_eq (m : Fin 4 →₀ ℕ) :
    m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp only [oldWeight, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]; omega

private theorem nat_mul_finset_sup {α : Type*} (c : ℕ) (s : Finset α) (f : α → ℕ) :
    c * s.sup f = s.sup (fun x => c * f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← Nat.mul_max_mul_left, ih]


/-- Ambient `m_p = 24000` polynomial submodule `B₀ = restrictSupport k jetExponents24000`. -/
def jetSubmodule24000 (k : Type*) [Field k] : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k jetExponents24000

/-- Box-restricted ambient submodule `B₂ = restrictSupport k (jetExponents24000 ∩ Box4Support B J T)`. -/
def jetBoxSubmodule24k (k : Type*) [Field k] (B J T : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k (jetExponents24000 ∩ Box4Support B J T)

/-- Shifted convex-hull ambient submodule `restrictSupport k (jetExponentsShift24000 B J T shift)`. -/
def jetSubmoduleShift24k (k : Type*) [Field k] (B J T shift : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k (jetExponentsShift24000 B J T shift)

theorem jetSubmodule24000_finite : Module.Finite k (jetSubmodule24000 k) :=
  MvPolynomial.restrictSupport_finite jetExponents24000_finite

theorem jetSubmodule24000_finrank : Module.finrank k (jetSubmodule24000 k) = S4_24000 := by
  have heq : jetExponents24000 = (jetColumns24000 : Set JetExp) := by
    ext m; simp [jetColumns24000]
  unfold jetSubmodule24000
  rw [heq, MvPolynomial.finrank_restrictSupport_finset, jetColumns24000_card]

theorem jetBoxSubmodule24k_finite (B J T : ℕ) : Module.Finite k (jetBoxSubmodule24k k B J T) :=
  MvPolynomial.restrictSupport_finite (jetExponents24000_finite.subset Set.inter_subset_left)

theorem jetBoxSubmodule24k_le_jetSubmodule24000 (B J T : ℕ) :
    jetBoxSubmodule24k k B J T ≤ jetSubmodule24000 k := by
  intro f hf
  rw [jetSubmodule24000, MvPolynomial.mem_restrictSupport_iff]
  rw [jetBoxSubmodule24k, MvPolynomial.mem_restrictSupport_iff] at hf
  exact hf.trans Set.inter_subset_left

theorem jetBoxSubmodule24k_le_box4 (B J T : ℕ) :
    jetBoxSubmodule24k k B J T ≤ Box4Submodule k B J T := by
  intro f hf
  rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
  rw [jetBoxSubmodule24k, MvPolynomial.mem_restrictSupport_iff] at hf
  exact hf.trans Set.inter_subset_right

theorem jetBoxSubmodule24k_finrank (B J T : ℕ) :
    Module.finrank k (jetBoxSubmodule24k k B J T) = ambCount24000 B J T := by
  let S : Finset JetExp := jetColumns24000.filter (fun m => fitsBox24000 B J T m)
  have heq : jetExponents24000 ∩ Box4Support B J T = (S : Set JetExp) := by
    ext m
    simp only [Set.mem_inter_iff, Finset.mem_coe, S, Finset.mem_filter, jetColumns24000,
      Set.Finite.mem_toFinset, fitsBox24000, decide_eq_true_eq, Box4Support, Set.mem_ofPred_eq]
    have hg : (m.sum fun _ c => c) = m.weight gradeWeight := by
      rw [finsupp_sum_eq_four, finsupp_weight_grade_eq]
    have ho : (m.sum fun i c => i.val * c) = m.weight oldWeight := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, finsupp_weight_oldWeight_eq]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
    rw [hg, ho]
  unfold jetBoxSubmodule24k ambCount24000
  rw [heq, MvPolynomial.finrank_restrictSupport_finset]

theorem jetSubmoduleShift24k_finite (B J T shift : ℕ) :
    Module.Finite k (jetSubmoduleShift24k k B J T shift) :=
  MvPolynomial.restrictSupport_finite (jetExponentsShift24000_finite B J T shift)

theorem jetSubmoduleShift24k_finrank_le (B J T shift : ℕ) :
    Module.finrank k (jetSubmoduleShift24k k B J T shift) ≤ ambCount24000_ub4_shift B J T shift := by
  have heq : jetExponentsShift24000 B J T shift = ((jetExponentsShift24000_finite B J T shift).toFinset : Set JetExp) := by
    ext m; simp
  unfold jetSubmoduleShift24k
  rw [heq, MvPolynomial.finrank_restrictSupport_finset]
  exact ambCount24000_ub4_shift_ge B J T shift

theorem jetBoxSubmodule24k_le_jetSubmoduleShift24k {bs js ts rb rj rt shift : ℕ}
    (hb : bs ≤ rb) (hj : js ≤ rj) (ht : ts ≤ rt) :
    jetBoxSubmodule24k k bs js ts ≤ jetSubmoduleShift24k k rb rj rt shift := by
  intro f hf
  rw [jetSubmoduleShift24k, MvPolynomial.mem_restrictSupport_iff]
  rw [jetBoxSubmodule24k, MvPolynomial.mem_restrictSupport_iff] at hf
  intro m hm
  obtain ⟨⟨h1, h2, h3, hcap⟩, ⟨hb', hj', ht'⟩⟩ := hf hm
  have hg : m.sum (fun _ c => c) = m.weight gradeWeight := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
  have ho : m.sum (fun i c => i.val * c) = m.weight oldWeight := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
  rw [hg] at hb'; rw [ho] at hj'
  exact ⟨le_min (hb'.trans hb) h1, le_min (hj'.trans hj) h2, le_min (ht'.trans ht) h3,
    hcap.trans (le_max_right _ _)⟩

/-- **Convex-Hull Quotient Box-Shift Lemma:**
If `W₂ ≤ jetSubmodule24000 k ⊓ Box4Submodule k B2b B2j B2t` and `h ≠ 0` satisfies
`hb_lo ≤ (shape4 h).b`, `hj_lo ≤ (shape4 h).j`, `ht_lo ≤ (shape4 h).t`, then
`quotientSubmodule W₂ h ≤ jetSubmoduleShift24k k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo`! -/
theorem quotientSubmodule_le_jetSubmoduleShift24k {B2b B2j B2t hb_lo hj_lo ht_lo : ℕ}
    {W₂ : Submodule k (MvPolynomial (Fin 4) k)}
    (hW₂_jet : W₂ ≤ jetSubmodule24000 k)
    (hW₂_box : W₂ ≤ Box4Submodule k B2b B2j B2t)
    {h : MvPolynomial (Fin 4) k} (hh : h ≠ 0)
    (hb : hb_lo ≤ (shape4 h).b) (hj : hj_lo ≤ (shape4 h).j) (ht : ht_lo ≤ (shape4 h).t) :
    quotientSubmodule W₂ h ≤
      jetSubmoduleShift24k k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo := by
  let wHull : Fin 1 → Fin 4 → ℕ := fun _ => ![5723, 9084, 9084, 9084]
  let CHull : Fin 1 → ℕ := fun _ => 211601797
  have hW₂_lin : W₂ ≤ LinearBoxSubmodule k wHull CHull := by
    intro f hf
    rw [mem_linearBoxSubmodule_iff]
    intro r
    have hfj := (MvPolynomial.mem_restrictSupport_iff k).mp (hW₂_jet hf)
    simp only [MvPolynomial.weightedTotalDegree]
    refine Finset.sup_le fun m hm => ?_
    have hl := jetExponents24000_linear_hull (hfj hm)
    have hweq : Finsupp.weight (wHull r) m = 5723 * m.weight gradeWeight + 3361 * (m 1 + m 2 + m 3) := by
      simp [wHull, Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
      omega
    rw [hweq]; exact hl
  have hq_lin := quotientSubmodule_le_linearBox_sub hW₂_lin hh
  have hq_box := quotientSubmodule_le_box4_sub hW₂_box hh
  have hq_box0 := quotientSubmodule_le_box4_sub (b₂ := 32160) (j₂ := 13920) (t₂ := 4320) (by
    intro f hf
    rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    obtain ⟨h1, h2, h3, _⟩ := (MvPolynomial.mem_restrictSupport_iff k).mp (hW₂_jet hf) hm
    have hg : m.sum (fun _ c => c) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    have ho : m.sum (fun i c => i.val * c) = m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    exact ⟨hg ▸ h1, ho ▸ h2, h3⟩) hh
  have hh_hull : 5723 * hb_lo ≤ h.weightedTotalDegree (wHull 0) := by
    have h1 : 5723 * (shape4 h).b ≤ h.weightedTotalDegree (wHull 0) := by
      rw [shape4_b_eq]
      simp only [MvPolynomial.weightedTotalDegree]
      rw [nat_mul_finset_sup]
      refine Finset.sup_le fun m hm => ?_
      refine le_trans ?_ (Finset.le_sup (f := Finsupp.weight (wHull 0)) hm)
      simp [wHull, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four]
      omega
    omega
  intro q hq
  rw [jetSubmoduleShift24k, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have h1 := (mem_box4Submodule_iff.mp (hq_box hq))
  have h0 := (mem_box4Submodule_iff.mp (hq_box0 hq))
  have hl := (mem_linearBoxSubmodule_iff.mp (hq_lin hq)) 0
  have hmb : m.weight gradeWeight ≤ (shape4 q).b := by
    have hg : m.weight gradeWeight = (m.sum fun _ c => c) := by
      rw [finsupp_weight_grade_eq, finsupp_sum_eq_four]
    rw [hg]; simp only [shape4, MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) hm
  have hmj : m.weight oldWeight ≤ (shape4 q).j := by
    have ho : m.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) m := by
      rw [finsupp_weight_oldWeight_eq, finsupp_weight_old_eq]
    rw [ho]; simp only [shape4, MvPolynomial.weightedTotalDegree]
    exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => Finsupp.weight (fun i : Fin 4 => i.val) s) hm
  have hmt : m 3 ≤ (shape4 q).t := by
    simp only [shape4, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun e : Fin 4 →₀ ℕ => e 3) hm
  have hm_hull : Finsupp.weight (wHull 0) m ≤ 211601797 - 5723 * hb_lo := by
    have hsup : Finsupp.weight (wHull 0) m ≤ q.weightedTotalDegree (wHull 0) := Finset.le_sup hm
    dsimp only [CHull] at hl
    omega
  have hweq : Finsupp.weight (wHull 0) m = 5723 * m.weight gradeWeight + 3361 * (m 1 + m 2 + m 3) := by
    simp [wHull, Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    omega
  have hu_le : m 1 + m 2 + m 3 ≤ 13920 := by
    have : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    omega
  refine ⟨le_min (by omega) (by omega), le_min (by omega) (by omega), le_min (by omega) (by omega), ?_⟩
  unfold capLinShift24000
  refine le_trans ?_ (le_max_left _ _)
  exact le_min hu_le (by omega)

/-- Direct wrapper: if `∀ q ∈ U, h * q ∈ jetBoxSubmodule24k k B2b B2j B2t`, then `U ≤ jetSubmoduleShift24k`. -/
theorem submodule_le_jetSubmoduleShift24k_of_mul_mem {B2b B2j B2t hb_lo hj_lo ht_lo : ℕ}
    {U : Submodule k (MvPolynomial (Fin 4) k)}
    {h : MvPolynomial (Fin 4) k} (hh : h ≠ 0)
    (hb : hb_lo ≤ (shape4 h).b) (hj : hj_lo ≤ (shape4 h).j) (ht : ht_lo ≤ (shape4 h).t)
    (hmem : ∀ q ∈ U, h * q ∈ jetBoxSubmodule24k k B2b B2j B2t) :
    U ≤ jetSubmoduleShift24k k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo := by
  have h1 := quotientSubmodule_le_jetSubmoduleShift24k
    (W₂ := jetBoxSubmodule24k k B2b B2j B2t)
    (jetBoxSubmodule24k_le_jetSubmodule24000 B2b B2j B2t)
    (jetBoxSubmodule24k_le_box4 B2b B2j B2t) hh hb hj ht
  exact fun q hq => h1 (hmem q hq)

end BasicAlgebra24k

/-! ## Part 2: `m = 24000` Table Validity Predicates & `greedySq4M_blk_le` -/

/-- Validity of precomputed step-12 2D `wSub` table (`184 × 64`, `11,721` active entries). -/
def WSubValid24k (wSub : WSubTable) : Prop :=
  ∀ i : ℕ, i ≤ 11720 →
    let e := wSubGet wSub i
    e.2.2.2 ≤ ambCount24000 e.1 e.2.1 e.2.2.1

/-- Validity of precomputed `b2Tab24k` box table (`(b, j, t, card)` entries). -/
def B2TabValid24k (b2Tab : Array (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ i : ℕ, i < b2Tab.size →
    let e := b2Tab[i]!
    e.2.2.2 = ambCount24000 e.1 e.2.1 e.2.2.1

/-- Validity of a `gOwnRow` (`length 14`, scaled by `10^6`) at threshold `W_lo` for `t ≤ 4320`. -/
def GOwnRowValid24k {k ι : Type*} [Field k] (T : Finset ι) (w : ι → ℕ)
    (vP : ι → MvPolynomial (Fin 4) k → ℕ) (W_lo : ℕ) (gOwnRow : Array ℕ) : Prop :=
  gOwnRow.size = 14 ∧
  ∀ q : MvPolynomial (Fin 4) k, Irreducible q →
    linWeight 1 5 9 (shape4 q) < W_lo → (shape4 q).t ≤ 4320 →
    ∀ kIdx < 14,
      1000000 * (∑ i ∈ T, vP i q * w i) ≤
        gOwnRow[kIdx]! * slopeVal kIdx (shape4 q).b (shape4 q).j (shape4 q).t * CAP_UNIT

private def genGreedyLoop (r : ℕ) (capFn : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, rem, lin => (rem, lin)
  | n + 1, j, rem, lin =>
    let x := min (capFn j) rem
    genGreedyLoop r capFn n (j + 1) (rem - x) (lin + (2 * (r - (1 + j)) + 1) * x)

private theorem genGreedyLoop_zero_rem (r : ℕ) (capFn : ℕ → ℕ) :
    ∀ n j lin, genGreedyLoop r capFn n j 0 lin = (0, lin) := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro j lin; simp [genGreedyLoop, ih]

private theorem genGreedyLoop_add (r : ℕ) (capFn : ℕ → ℕ) :
    ∀ m n a rem lin,
      genGreedyLoop r capFn (m + n) a rem lin =
        let p := genGreedyLoop r capFn m a rem lin
        genGreedyLoop r capFn n (a + m) p.1 p.2 := by
  intro m; induction m with
  | zero => intro n a rem lin; simp [genGreedyLoop]
  | succ m ih =>
    intro n a rem lin
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [genGreedyLoop]
    rw [ih n (a + 1), show a + 1 + m = a + (m + 1) by omega]

private theorem genGreedyLoop_congr (r : ℕ) (c1 c2 : ℕ → ℕ) :
    ∀ n a rem lin, (∀ j, a ≤ j → j < a + n → c1 j = c2 j) →
      genGreedyLoop r c1 n a rem lin = genGreedyLoop r c2 n a rem lin := by
  intro n; induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro a rem lin h
    simp only [genGreedyLoop]
    rw [h a le_rfl (by omega)]
    exact ih (a + 1) _ _ fun j hj1 hj2 => h j (by omega) (by omega)

private theorem genGreedyLoop_const_eq_blockStep (r a b cap4 rem lin : ℕ) (hbr : b ≤ r) :
    genGreedyLoop r (fun _ => cap4) (b - a) a rem lin = greedyBlockStep r a b cap4 rem lin := by
  have hcap0 : ∀ n j rm l, genGreedyLoop r (fun _ => 0) n j rm l = (rm, l) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih => intro j rm l; simp [genGreedyLoop, ih]
  unfold greedyBlockStep
  by_cases hrem0 : rem = 0
  · subst hrem0; simp [genGreedyLoop_zero_rem]
  by_cases hba : b ≤ a
  · have hsub : b - a = 0 := Nat.sub_eq_zero_of_le hba
    simp [hsub, genGreedyLoop, hba]
  by_cases hc0 : cap4 = 0
  · subst hc0; simp [hcap0]
  have hcond : (rem == 0 || decide (b ≤ a) || cap4 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨hrem0, hba⟩, hc0⟩
  rw [ite_eq_right (by simp [hcond])]
  dsimp only
  obtain ⟨n, rfl⟩ : ∃ n, b = a + n := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hmain : ∀ n a rem lin, a + n ≤ r → 0 < cap4 →
      genGreedyLoop r (fun _ => cap4) n a rem lin =
        let use := min rem (n * cap4)
        let q := use / cap4
        let remStep := use % cap4
        (rem - use,
         lin + cap4 * q * (2 * (r - a) - q) +
           if remStep == 0 then 0 else remStep * (2 * (r - a - q - 1) + 1)) := by
    intro n; induction n with
    | zero => intro a rem lin _ _; simp [genGreedyLoop]
    | succ m ih =>
      intro a rem lin hle hcpos
      simp only [genGreedyLoop]
      by_cases hlt : rem < cap4
      · have hmin : min cap4 rem = rem := min_eq_right (le_of_lt hlt)
        rw [hmin, Nat.sub_self, genGreedyLoop_zero_rem]
        have huse : min rem ((m + 1) * cap4) = rem := min_eq_left (by nlinarith)
        rw [huse, Nat.sub_self, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        by_cases hr0 : rem = 0
        · subst hr0; simp
        · have hne : (rem == 0) = false := beq_false_of_ne hr0
          rw [ite_eq_right (by simp [hne])]
          have h1 : r - a - 0 - 1 = r - (1 + a) := by omega
          rw [h1]; simp; ring
      · push Not at hlt
        have hmin : min cap4 rem = cap4 := min_eq_left hlt
        rw [hmin, ih (a + 1) (rem - cap4) (lin + (2 * (r - (1 + a)) + 1) * cap4) (by omega) hcpos]
        dsimp only
        set use1 := min (rem - cap4) (m * cap4)
        have huse : min rem ((m + 1) * cap4) = cap4 + use1 := by
          have : (m + 1) * cap4 = cap4 + m * cap4 := by ring
          rw [this]; omega
        have hq : (cap4 + use1) / cap4 = use1 / cap4 + 1 := by
          rw [add_comm, Nat.add_div_right _ hcpos]
        have hmod : (cap4 + use1) % cap4 = use1 % cap4 := by
          rw [add_comm, Nat.add_mod_right]
        rw [huse, hq, hmod]
        have hq_le : use1 / cap4 ≤ m := by
          have hle1 : use1 ≤ m * cap4 := min_le_right _ _
          exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hle1)
        have hrem_eq : rem - cap4 - use1 = rem - (cap4 + use1) := by omega
        have hidx : r - (a + 1) - use1 / cap4 - 1 = r - a - (use1 / cap4 + 1) - 1 := by omega
        have hsum_eq :
            (2 * (r - (1 + a)) + 1) * cap4 + cap4 * (use1 / cap4) * (2 * (r - (a + 1)) - use1 / cap4) =
            cap4 * (use1 / cap4 + 1) * (2 * (r - a) - (use1 / cap4 + 1)) := by
          set q := use1 / cap4
          zify [show 1 + a ≤ r by omega, show a + 1 ≤ r by omega,
                show q ≤ 2 * (r - (a + 1)) by omega, show a ≤ r by omega,
                show q + 1 ≤ 2 * (r - a) by omega]
          ring
        refine Prod.ext hrem_eq ?_
        dsimp only
        rw [hidx]
        have : lin + (2 * (r - (1 + a)) + 1) * cap4 +
            cap4 * (use1 / cap4) * (2 * (r - (a + 1)) - use1 / cap4) =
            lin + cap4 * (use1 / cap4 + 1) * (2 * (r - a) - (use1 / cap4 + 1)) := by omega
        omega
  exact hmain n a rem lin hbr (Nat.pos_of_ne_zero hc0)

private theorem genGreedyLoop_eq_greedyAlloc (r : ℕ) (capFn : ℕ → ℕ) (S : ℕ) :
    ∀ n a lin,
      (genGreedyLoop r capFn n a (S - ∑ i ∈ Finset.range a, capFn i) lin).2 =
        lin + ∑ t ∈ Finset.range n, (2 * (r - (1 + (a + t))) + 1) * greedyAlloc capFn S (a + t) := by
  intro n; induction n with
  | zero => intro _ _ ; simp [genGreedyLoop]
  | succ n ih =>
    intro a lin
    simp only [genGreedyLoop]
    have hx : min (capFn a) (S - ∑ i ∈ Finset.range a, capFn i) = greedyAlloc capFn S a := by
      unfold greedyAlloc; rw [min_comm]
    have hrem : S - ∑ i ∈ Finset.range a, capFn i - greedyAlloc capFn S a =
        S - ∑ i ∈ Finset.range (a + 1), capFn i := by
      rw [Finset.sum_range_succ]; unfold greedyAlloc; omega
    rw [hx, hrem, ih (a + 1)]
    rw [Finset.sum_range_succ']
    have hshift : ∑ t ∈ Finset.range n, (2 * (r - (1 + (a + 1 + t))) + 1) * greedyAlloc capFn S (a + 1 + t) =
        ∑ t ∈ Finset.range n, (2 * (r - (1 + (a + (t + 1)))) + 1) * greedyAlloc capFn S (a + (t + 1)) := by
      refine Finset.sum_congr rfl fun t _ => by rw [show a + 1 + t = a + (t + 1) by omega]
    rw [hshift]; simp only [add_zero]; omega

private theorem greedySq4MLoop_eq_genGreedyLoop (MA_u B J T r : ℕ) :
    ∀ n a rem lin,
      greedySq4MLoop MA_u B J T r n (1 + a) rem lin =
        (genGreedyLoop r (fun t => 4 * tailCapU MA_u B J T (1 + t)) n a rem lin).2 := by
  intro n; induction n with
  | zero => intro _ _ _ ; rfl
  | succ n ih =>
    intro a rem lin
    simp only [greedySq4MLoop, genGreedyLoop]
    by_cases hrem : rem = 0
    · subst hrem; simp [genGreedyLoop_zero_rem]
    · have hf : (rem == 0) = false := beq_false_of_ne hrem
      rw [ite_eq_right (by simp [hf])]
      have h1 : 1 + a + 1 = 1 + (a + 1) := by omega
      rw [h1, ih (a + 1)]

private theorem tailCapU_anti (MA_u B J T : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    tailCapU MA_u B J T b ≤ tailCapU MA_u B J T a := by
  unfold tailCapU
  split_ifs with hb ha'
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · have h1 : (2 * (B + 5 * J + 9 * T)) / b ≤ (2 * (B + 5 * J + 9 * T)) / a :=
      Nat.div_le_div_left hab (by omega)
    exact min_le_min_right MA_u (capW8000_mono h1)

/-- **Master O(1) Greedy Soundness:** `greedySq4M_blk ≤ greedySq4M` unconditionally! -/
theorem greedySq4M_blk_le (MA_u W_lo B J T r s_hi : ℕ) :
    greedySq4M_blk MA_u W_lo B J T r s_hi ≤ greedySq4M MA_u B J T r s_hi := by
  unfold greedySq4M_blk greedySq4M
  set L := min (2 * J) r
  set W_h := B + 5 * J + 9 * T
  set j_flat := min L (if W_lo == 0 then 0 else (2 * W_h) / W_lo)
  set span := L - j_flat
  set b1 := j_flat + span / 4
  set b2 := j_flat + (2 * span) / 4
  set b3 := j_flat + (3 * span) / 4
  have hL_r : L ≤ r := min_le_right _ _
  have hjf_L : j_flat ≤ L := min_le_left _ _
  have hb1 : j_flat ≤ b1 := by omega
  have hb2 : b1 ≤ b2 := by omega
  have hb3 : b2 ≤ b3 := by omega
  have hb4 : b3 ≤ L := by omega
  let capBlk : ℕ → ℕ := fun t =>
    if t < j_flat then 4 * MA_u
    else if t < b1 then 4 * tailCapU MA_u B J T (j_flat + 1)
    else if t < b2 then 4 * tailCapU MA_u B J T (b1 + 1)
    else if t < b3 then 4 * tailCapU MA_u B J T (b2 + 1)
    else 4 * tailCapU MA_u B J T (b3 + 1)
  have hsplit_all :
      genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0 =
        let p1 := greedyBlockStep r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0
        if p1.1 == 0 || L ≤ j_flat then p1
        else
          let p2 := greedyBlockStep r j_flat b1 (4 * tailCapU MA_u B J T (j_flat + 1)) p1.1 p1.2
          let p3 := greedyBlockStep r b1 b2 (4 * tailCapU MA_u B J T (b1 + 1)) p2.1 p2.2
          let p4 := greedyBlockStep r b2 b3 (4 * tailCapU MA_u B J T (b2 + 1)) p3.1 p3.2
          greedyBlockStep r b3 L (4 * tailCapU MA_u B J T (b3 + 1)) p4.1 p4.2 := by
    have hL_eq : L = j_flat + (L - j_flat) := by omega
    conv_lhs => rw [hL_eq, genGreedyLoop_add]
    dsimp only
    rw [zero_add]
    have hseg0 : genGreedyLoop r capBlk j_flat 0 (s_hi * MA_u) 0 =
        greedyBlockStep r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0 := by
      rw [genGreedyLoop_congr r capBlk (fun _ => 4 * MA_u) j_flat 0 (s_hi * MA_u) 0
        (fun j _ hj => by dsimp only [capBlk]; rw [ite_eq_left (by omega)])]
      simpa using genGreedyLoop_const_eq_blockStep r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0 (by omega)
    rw [hseg0]
    set p1 := greedyBlockStep r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0
    by_cases hstop : (p1.1 == 0 || decide (L ≤ j_flat)) = true
    · rw [ite_eq_left (by simp [hstop])]
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hstop
      rcases hstop with hrem0 | hLe
      · rw [hrem0, genGreedyLoop_zero_rem]; exact Prod.ext hrem0.symm rfl
      · have h0 : L - j_flat = 0 := by omega
        rw [h0]; rfl
    · rw [ite_eq_right (by simp [hstop])]
      have h1234 : L - j_flat = (b1 - j_flat) + ((b2 - b1) + ((b3 - b2) + (L - b3))) := by omega
      rw [h1234]
      rw [genGreedyLoop_add]; dsimp only
      rw [genGreedyLoop_congr r capBlk (fun _ => 4 * tailCapU MA_u B J T (j_flat + 1))
        (b1 - j_flat) j_flat p1.1 p1.2 (fun j hj1 hj2 => by
          dsimp only [capBlk]; rw [ite_eq_right (by omega), ite_eq_left (by omega)])]
      rw [genGreedyLoop_const_eq_blockStep r j_flat b1 _ p1.1 p1.2 (by omega)]
      set p2 := greedyBlockStep r j_flat b1 (4 * tailCapU MA_u B J T (j_flat + 1)) p1.1 p1.2
      rw [show j_flat + (b1 - j_flat) = b1 by omega, genGreedyLoop_add]; dsimp only
      rw [genGreedyLoop_congr r capBlk (fun _ => 4 * tailCapU MA_u B J T (b1 + 1))
        (b2 - b1) b1 p2.1 p2.2 (fun j hj1 hj2 => by
          dsimp only [capBlk]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)])]
      rw [genGreedyLoop_const_eq_blockStep r b1 b2 _ p2.1 p2.2 (by omega)]
      set p3 := greedyBlockStep r b1 b2 (4 * tailCapU MA_u B J T (b1 + 1)) p2.1 p2.2
      rw [show b1 + (b2 - b1) = b2 by omega, genGreedyLoop_add]; dsimp only
      rw [genGreedyLoop_congr r capBlk (fun _ => 4 * tailCapU MA_u B J T (b2 + 1))
        (b3 - b2) b2 p3.1 p3.2 (fun j hj1 hj2 => by
          dsimp only [capBlk]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)])]
      rw [genGreedyLoop_const_eq_blockStep r b2 b3 _ p3.1 p3.2 (by omega)]
      set p4 := greedyBlockStep r b2 b3 (4 * tailCapU MA_u B J T (b2 + 1)) p3.1 p3.2
      rw [show b2 + (b3 - b2) = b3 by omega]
      rw [genGreedyLoop_congr r capBlk (fun _ => 4 * tailCapU MA_u B J T (b3 + 1))
        (L - b3) b3 p4.1 p4.2 (fun j hj1 hj2 => by
          dsimp only [capBlk]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])]
      exact genGreedyLoop_const_eq_blockStep r b3 L _ p4.1 p4.2 (by omega)
  have hlin_le :
      greedySq4MLoop MA_u B J T r L 1 (s_hi * MA_u) 0 ≤
        (genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0).2 := by
    let cExact : ℕ → ℕ := fun t => 4 * tailCapU MA_u B J T (1 + t)
    have hloop_eq : greedySq4MLoop MA_u B J T r L 1 (s_hi * MA_u) 0 =
        ∑ t ∈ Finset.range L, (2 * (r - (1 + t)) + 1) * greedyAlloc cExact (s_hi * MA_u) t := by
      have h1 := greedySq4MLoop_eq_genGreedyLoop MA_u B J T r L 0 (s_hi * MA_u) 0
      have h2 := genGreedyLoop_eq_greedyAlloc r cExact (s_hi * MA_u) L 0 0
      simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, zero_add] at h2
      simpa only [add_zero] using h1.trans h2
    rw [hloop_eq]
    have hgen_eq := genGreedyLoop_eq_greedyAlloc r capBlk (s_hi * MA_u) L 0 0
    simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, zero_add] at hgen_eq
    rw [hgen_eq]
    let xExact : ℕ → ℕ := fun t => greedyAlloc cExact (s_hi * MA_u) t
    have hx_le : ∀ t < L, xExact t ≤ capBlk t := fun t _ => by
      have h1 : xExact t ≤ cExact t := by unfold xExact greedyAlloc; exact min_le_left _ _
      refine h1.trans ?_
      dsimp only [cExact, capBlk]
      split_ifs with h0 h1' h2' h3'
      · exact Nat.mul_le_mul_left 4 (by unfold tailCapU; split_ifs; exact Nat.zero_le _; exact min_le_right _ _)
      · exact Nat.mul_le_mul_left 4 (tailCapU_anti MA_u B J T (by omega) (by omega))
      · exact Nat.mul_le_mul_left 4 (tailCapU_anti MA_u B J T (by omega) (by omega))
      · exact Nat.mul_le_mul_left 4 (tailCapU_anti MA_u B J T (by omega) (by omega))
      · exact Nat.mul_le_mul_left 4 (tailCapU_anti MA_u B J T (by omega) (by omega))
    have hsum_x : ∑ t ∈ Finset.range L, xExact t ≤ s_hi * MA_u := by
      have heq : ∀ n, ∑ t ∈ Finset.range n, greedyAlloc cExact (s_hi * MA_u) t =
          min (s_hi * MA_u) (∑ t ∈ Finset.range n, cExact t) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          unfold greedyAlloc; omega
      exact (heq L).le.trans (min_le_left _ _)
    exact greedy_weighted_sum_le L (fun t => 2 * (r - (1 + t)) + 1) capBlk xExact (s_hi * MA_u)
      (fun a b hab _ => by omega) hx_le hsum_x
  dsimp only
  have htarget :
      (if (greedyBlockStep r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0).1 == 0 || L ≤ j_flat then
        4 * r * r * MA_u - (greedyBlockStep r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0).2
      else
        let p1 := greedyBlockStep r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0
        let p2 := greedyBlockStep r j_flat b1 (4 * tailCapU MA_u B J T (j_flat + 1)) p1.1 p1.2
        let p3 := greedyBlockStep r b1 b2 (4 * tailCapU MA_u B J T (b1 + 1)) p2.1 p2.2
        let p4 := greedyBlockStep r b2 b3 (4 * tailCapU MA_u B J T (b2 + 1)) p3.1 p3.2
        4 * r * r * MA_u - (greedyBlockStep r b3 L (4 * tailCapU MA_u B J T (b3 + 1)) p4.1 p4.2).2) =
      4 * r * r * MA_u - (genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0).2 := by
    rw [hsplit_all]
    dsimp only
    split_ifs with h <;> rfl
  rw [htarget]
  exact Nat.sub_le_sub_left hlin_le _


/-! ## Part 3: `m = 24000` Soundness Chain -/

section Sound24k

variable {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι)

/-- 1-line `greedySq4M_blk` soundness via `greedySq4M_blk_le` + `ctx.greedySq4M_sound`. -/
theorem greedySq4M_blk_sound {W_lo B J T_b r s_hi : ℕ}
    (hWlo_pos : 1 ≤ W_lo) (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    (hhb : (shape4 h).b ≤ B) (hhj : (shape4 h).j ≤ J) (hht : (shape4 h).t ≤ T_b)
    (hsh : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M) :
    greedySq4M_blk (capW8000 W_lo) W_lo B J T_b r s_hi * (480 * CAP_UNIT) ≤
      1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) :=
  (Nat.mul_le_mul_right _ (greedySq4M_blk_le _ _ _ _ _ _ _)).trans
    (ctx.greedySq4M_sound hWlo_pos hWlo hM hh0 hhb hhj hht hsh)


theorem wCapCountN24k_sound {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    {W_lo r : ℕ} (hr : 1 ≤ r) (hWlo : W_lo ≤ ctx.CW) :
    Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
      wCapCountN24k wSub r W_lo := by
  let L := if r == 1 then W_lo else (r * W_lo + 1) / 2
  have hno_small : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 →
      f ∈ symPowSubmodule ctx.T ctx.P ctx.hP r → L ≤ linWeight 1 5 9 (shape4 f) := by
    intro f hf0 hfr
    by_cases hr1 : r = 1
    · subst hr1
      have hL : L = W_lo := by simp [L]
      rw [hL]
      have hmem : ∀ i ∈ ctx.T, f ∈ ctx.P i := fun i hi => by
        have h1 := hfr i hi
        have hge := ctx.vP_ge_of_mem_symPow i hi 1 f hf0 h1
        by_contra hnm
        have := ctx.vP_zero_of_not_mem i hi f hnm
        omega
      exact hWlo.trans (ctx.hg0_min f hf0 hmem)
    · have hL : L = (r * W_lo + 1) / 2 := by simp [L, hr1]
      rw [hL]
      have hr7 := ctx.vP_r7_W_subset Subset.rfl hf0 (j := r) (C_W' := W_lo)
        (fun i hi => ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))
        (fun g hg0 hall => hWlo.trans (ctx.hg0_min g hg0 hall))
      omega
  unfold wCapCountN24k
  dsimp only
  change Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
    if B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < L then 0
    else
      let idx := min (L / WSUB_STEP24000) 11720
      let entry := wSubGet wSub idx
      if entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L then S4_24000 - entry.2.2.2
      else S4_24000
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  by_cases hDw : B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < L
  · rw [ite_eq_left hDw]
    have hbot : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ := by
      rw [eq_bot_iff]
      intro f ⟨hfj, hfr⟩
      by_contra hf0
      have hLf := hno_small f hf0 hfr
      have hfb : (shape4 f).b ≤ B_MAX24000 := by
        simp only [shape4, MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).1
        have hg : (m.sum fun _ e => e) = m.weight gradeWeight := by
          rw [finsupp_sum_eq_four, finsupp_weight_grade_eq]
        rw [hg]; exact h1
      have hfj' : (shape4 f).j ≤ J_MAX24000 := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).2.1
        have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
          rw [finsupp_weight_old_eq, finsupp_weight_oldWeight_eq]
        rw [ho]; exact h1
      have hft : (shape4 f).t ≤ T_MAX24000 := by
        simp only [shape4, MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).2.2.1
      unfold linWeight at hLf
      omega
    rw [hbot]; simp
  · rw [ite_eq_right hDw]
    set idx := min (L / WSUB_STEP24000) 11720
    set entry := wSubGet wSub idx
    by_cases hbox : entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L
    · rw [ite_eq_left hbox]
      have hdisj : (jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ⊓
          jetBoxSubmodule24k k entry.1 entry.2.1 entry.2.2.1 = ⊥ := by
        rw [eq_bot_iff]
        intro f ⟨⟨_, hfr⟩, hfb⟩
        by_contra hf0
        have hLf := hno_small f hf0 hfr
        have hbox_f := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 entry.1 entry.2.1 entry.2.2.1 hfb)
        have hb_f := hbox_f.1
        have hj_f := hbox_f.2.1
        have ht_f := hbox_f.2.2
        unfold linWeight at hLf
        omega
      have hgr := grassmann_inf_finrank
        (B₀ := jetSubmodule24000 k)
        (W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)
        (B₂ := jetBoxSubmodule24k k entry.1 entry.2.1 entry.2.2.1)
        inf_le_left (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
      rw [hdisj, finrank_bot, add_zero, jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank] at hgr
      change Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_24000 - entry.2.2.2
      have hcard : entry.2.2.2 ≤ ambCount24000 entry.1 entry.2.1 entry.2.2.1 :=
        hwSub idx (min_le_right _ _)
      omega
    · rw [ite_eq_right hbox]
      have hsub := Submodule.finrank_mono (inf_le_left : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r ≤ jetSubmodule24000 k)
      rwa [jetSubmodule24000_finrank] at hsub


private theorem evalBALin_wG0_eq {g0 p : Shape}
    (hb : g0.j ≤ g0.b) (ht : 1 ≤ g0.t) (hj : 3 * g0.t + 3 ≤ g0.j) (hp3t : 3 * p.t ≤ p.j) :
    B_A g0 (chShape p) g0 =
      evalBALin (baLinWeights (mkBAGram g0) g0.b g0.j g0.t) p.b p.j p.t := by
  have hcl : (⟨max g0.b g0.j, g0.j, min g0.t (g0.j / 3)⟩ : Shape) = g0 := by
    cases g0 with | mk b j t => dsimp only at hb ht hj ⊢; simp only [Shape.mk.injEq]; exact ⟨max_eq_left hb, trivial, min_eq_left (by omega)⟩
  rw [evalBALin_eq_B_A hb ht hj hp3t, hcl]

private theorem isRelPrime_of_irreducible_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {p f : R} (hp : Irreducible p) (hndiv : ¬ (p ∣ f)) : IsRelPrime p f := by
  intro d hdp hdf
  obtain ⟨c, hc⟩ := hdp
  rcases hp.isUnit_or_isUnit hc with hdu | hcu
  · exact hdu
  · exfalso
    obtain ⟨u, rfl⟩ := hcu
    have hpd : p ∣ d := ⟨(u⁻¹ : Rˣ), by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hndiv (hpd.trans hdf)

omit [CharP k K1.p] [Infinite k] in
private theorem shape4_pos_of_irreducible {f : MvPolynomial (Fin 4) k} (hf : Irreducible f) :
    0 < (shape4 f).b + (shape4 f).j + (shape4 f).t := by
  by_contra h0
  have hb0 : (shape4 f).b = 0 := by omega
  have htd0 : f.totalDegree = 0 := hb0
  have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
  have hc0 : f.coeff 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hfC; exact hf.ne_zero hfC
  have hu : IsUnit f := by
    rw [hfC]
    exact (IsUnit.mk0 _ hc0).map MvPolynomial.C
  exact hf.not_isUnit hu

omit [CharP k K1.p] [Infinite k] in
private theorem exists_pow_mul_not_dvd {g0 : MvPolynomial (Fin 4) k}
    (hg0_t : 1 ≤ (shape4 g0).t) :
    ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 →
      ∃ e0 : ℕ, ∃ h_rest : MvPolynomial (Fin 4) k,
        h_rest ≠ 0 ∧ ¬ (g0 ∣ h_rest) ∧ f = g0 ^ e0 * h_rest := by
  intro f
  induction ht : (shape4 f).t using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    intro hf0
    by_cases hdvd : g0 ∣ f
    · obtain ⟨q, rfl⟩ := hdvd
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hf0
      have hg0_ne : g0 ≠ 0 := left_ne_zero_of_mul hf0
      have hsm := shape4_mul_eq hg0_ne hq0
      have hqt : (shape4 q).t < n := by
        have := hsm.2.2; omega
      obtain ⟨e0, h_rest, hr0, hnd, hqeq⟩ := ih (shape4 q).t hqt q rfl hq0
      refine ⟨e0 + 1, h_rest, hr0, hnd, ?_⟩
      rw [hqeq, pow_succ']; ring
    · exact ⟨0, f, hf0, hdvd, by simp⟩

private theorem subcones27_props :
    ∀ idx : Fin 27,
      let sc := subcones27[idx.val]'(idx.isLt.trans_le (by decide))
      let v0 := sc.2.1; let v1 := sc.2.2.1; let v2 := sc.2.2.2
      (3 * v0.2.2 ≤ v0.2.1 ∧ 3 * v1.2.2 ≤ v1.2.1 ∧ 3 * v2.2.2 ≤ v2.2.1) ∧
      (sc.1 = 0 → v0.2.1 ≤ v0.1 ∧ v1.2.1 ≤ v1.1 ∧ v2.2.1 ≤ v2.1) ∧
      (sc.1 ≠ 0 → v0.1 ≤ v0.2.1 ∧ v1.1 ≤ v1.2.1 ∧ v2.1 ≤ v2.2.1) := by
  decide

private theorem evalBAGram_lin_comb_3 (G : BAGram)
    {g0b g0j g0t pb pj pt : ℕ} {x y z : ℕ}
    {c0b c0j c0t c1b c1j c1t c2b c2j c2t : ℕ}
    (hpj : pj ≤ pb) (hpt : 3 * pt ≤ pj)
    (h0j : c0j ≤ c0b) (h0t : 3 * c0t ≤ c0j)
    (h1j : c1j ≤ c1b) (h1t : 3 * c1t ≤ c1j)
    (h2j : c2j ≤ c2b) (h2t : 3 * c2t ≤ c2j)
    (hb : 6 * pb = x * c0b + y * c1b + z * c2b)
    (hj : 6 * pj = x * c0j + y * c1j + z * c2j)
    (ht : 6 * pt = x * c0t + y * c1t + z * c2t) :
    6 * evalBAGram G g0b g0j g0t pb pj pt =
      x * evalBAGram G g0b g0j g0t c0b c0j c0t +
      y * evalBAGram G g0b g0j g0t c1b c1j c1t +
      z * evalBAGram G g0b g0j g0t c2b c2j c2t := by
  unfold evalBAGram
  zify [hpj, hpt, h0j, h0t, h1j, h1t, h2j, h2t] at hb hj ht ⊢
  set ug : ℤ := ((g0b - g0j : ℕ) : ℤ)
  set vg : ℤ := ((g0j - 3 * g0t : ℕ) : ℤ)
  have hup : 6 * ((pb : ℤ) - pj) = x * ((c0b : ℤ) - c0j) + y * ((c1b : ℤ) - c1j) + z * ((c2b : ℤ) - c2j) := by linarith
  have hvp : 6 * ((pj : ℤ) - 3 * pt) = x * ((c0j : ℤ) - 3 * c0t) + y * ((c1j : ℤ) - 3 * c1t) + z * ((c2j : ℤ) - 3 * c2t) := by linarith
  linear_combination
    (ug * G.g00 + vg * G.g01 + (g0t : ℤ) * G.g02) * hup +
    (ug * G.g01 + vg * G.g11 + (g0t : ℤ) * G.g12) * hvp +
    (ug * G.g02 + vg * G.g12 + (g0t : ℤ) * G.g22) * ht

private theorem evalBAGram_quad_comb_3 (G : BAGram)
    {pb pj pt : ℕ} {x y z : ℕ}
    {c0b c0j c0t c1b c1j c1t c2b c2j c2t : ℕ}
    (hpj : pj ≤ pb) (hpt : 3 * pt ≤ pj)
    (h0j : c0j ≤ c0b) (h0t : 3 * c0t ≤ c0j)
    (h1j : c1j ≤ c1b) (h1t : 3 * c1t ≤ c1j)
    (h2j : c2j ≤ c2b) (h2t : 3 * c2t ≤ c2j)
    (hb : 6 * pb = x * c0b + y * c1b + z * c2b)
    (hj : 6 * pj = x * c0j + y * c1j + z * c2j)
    (ht : 6 * pt = x * c0t + y * c1t + z * c2t) :
    36 * evalBAGram G pb pj pt pb pj pt =
      x * x * evalBAGram G c0b c0j c0t c0b c0j c0t +
      y * y * evalBAGram G c1b c1j c1t c1b c1j c1t +
      z * z * evalBAGram G c2b c2j c2t c2b c2j c2t +
      2 * x * y * evalBAGram G c0b c0j c0t c1b c1j c1t +
      2 * x * z * evalBAGram G c0b c0j c0t c2b c2j c2t +
      2 * y * z * evalBAGram G c1b c1j c1t c2b c2j c2t := by
  unfold evalBAGram
  zify [hpj, hpt, h0j, h0t, h1j, h1t, h2j, h2t] at hb hj ht ⊢
  set up : ℤ := (pb : ℤ) - pj
  set vp : ℤ := (pj : ℤ) - 3 * pt
  set u0 : ℤ := (c0b : ℤ) - c0j
  set v0 : ℤ := (c0j : ℤ) - 3 * c0t
  set u1 : ℤ := (c1b : ℤ) - c1j
  set v1 : ℤ := (c1j : ℤ) - 3 * c1t
  set u2 : ℤ := (c2b : ℤ) - c2j
  set v2 : ℤ := (c2j : ℤ) - 3 * c2t
  have hup : 6 * up = x * u0 + y * u1 + z * u2 := by dsimp [up, u0, u1, u2]; linarith
  have hvp : 6 * vp = x * v0 + y * v1 + z * v2 := by dsimp [vp, v0, v1, v2]; linarith
  have htp : 6 * (pt : ℤ) = x * c0t + y * c1t + z * c2t := ht
  change 36 * (up * (G.g00 * up + G.g01 * vp + G.g02 * pt) +
      vp * (G.g01 * up + G.g11 * vp + G.g12 * pt) +
      pt * (G.g02 * up + G.g12 * vp + G.g22 * pt)) =
    (x : ℤ) * x * (u0 * (G.g00 * u0 + G.g01 * v0 + G.g02 * c0t) +
      v0 * (G.g01 * u0 + G.g11 * v0 + G.g12 * c0t) +
      c0t * (G.g02 * u0 + G.g12 * v0 + G.g22 * c0t)) +
    (y : ℤ) * y * (u1 * (G.g00 * u1 + G.g01 * v1 + G.g02 * c1t) +
      v1 * (G.g01 * u1 + G.g11 * v1 + G.g12 * c1t) +
      c1t * (G.g02 * u1 + G.g12 * v1 + G.g22 * c1t)) +
    (z : ℤ) * z * (u2 * (G.g00 * u2 + G.g01 * v2 + G.g02 * c2t) +
      v2 * (G.g01 * u2 + G.g11 * v2 + G.g12 * c2t) +
      c2t * (G.g02 * u2 + G.g12 * v2 + G.g22 * c2t)) +
    2 * x * y * (u0 * (G.g00 * u1 + G.g01 * v1 + G.g02 * c1t) +
      v0 * (G.g01 * u1 + G.g11 * v1 + G.g12 * c1t) +
      c0t * (G.g02 * u1 + G.g12 * v1 + G.g22 * c1t)) +
    2 * x * z * (u0 * (G.g00 * u2 + G.g01 * v2 + G.g02 * c2t) +
      v0 * (G.g01 * u2 + G.g11 * v2 + G.g12 * c2t) +
      c0t * (G.g02 * u2 + G.g12 * v2 + G.g22 * c2t)) +
    2 * y * z * (u1 * (G.g00 * u2 + G.g01 * v2 + G.g02 * c2t) +
      v1 * (G.g01 * u2 + G.g11 * v2 + G.g12 * c2t) +
      c1t * (G.g02 * u2 + G.g12 * v2 + G.g22 * c2t))
  have hlhs : 36 * (up * (G.g00 * up + G.g01 * vp + G.g02 * pt) +
      vp * (G.g01 * up + G.g11 * vp + G.g12 * pt) +
      pt * (G.g02 * up + G.g12 * vp + G.g22 * pt)) =
      (6 * up) * (G.g00 * (6 * up) + G.g01 * (6 * vp) + G.g02 * (6 * pt)) +
      (6 * vp) * (G.g01 * (6 * up) + G.g11 * (6 * vp) + G.g12 * (6 * pt)) +
      (6 * pt) * (G.g02 * (6 * up) + G.g12 * (6 * vp) + G.g22 * (6 * pt)) := by ring
  rw [hlhs, hup, hvp, htp]
  ring

private theorem checkAlphaAllN24k_irred {b_hi j_hi t_hi W_lo : ℕ}
    (hthi_pos : 1 ≤ t_hi) (hWlo_pos : 1 ≤ W_lo)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi)
    (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {gOwnRow alpha_N : Array ℕ} (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP W_lo gOwnRow)
    (hchk : checkAlphaAllN W_lo (g0Box b_hi j_hi t_hi) (mkBAGram (g0Box b_hi j_hi t_hi)) gOwnRow alpha_N = true)
    {q : MvPolynomial (Fin 4) k} (hq : Irreducible q) (hndiv : ¬ (ctx.g0 ∣ q)) (hqt : (shape4 q).t ≤ 4320)
    (kIdx : ℕ) (hk : kIdx < 14) :
    SCALE_A * (∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) ≤
      alpha_N[kIdx]! * slopeVal kIdx (shape4 q).b (shape4 q).j (shape4 q).t * ctx.M := by
  set MA_u := capW8000 W_lo
  set g0B := g0Box b_hi j_hi t_hi
  set G := mkBAGram g0B
  set aN := alpha_N[kIdx]!
  set S := slopeVal kIdx (shape4 q).b (shape4 q).j (shape4 q).t
  set E := ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i
  set W := linWeight 1 5 9 (shape4 q)
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by
    have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide)
    omega
  -- Unpack `checkAlphaAllN`
  unfold checkAlphaAllN at hchk
  have hsz : ¬ ((alpha_N.size != 14 || gOwnRow.size != 14) = true) := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hsz] at hchk
  have hk_mem : kIdx ∈ List.range 14 := List.mem_range.mpr hk
  have hk_ok := List.all_eq_true.mp hchk kIdx hk_mem
  dsimp only at hk_ok
  have hown_ok : ¬ ((aN == 0 || !(gOwnRow[kIdx]! * 1000 ≤ aN * MA_u)) = true) := by
    intro h; rw [ite_eq_left h] at hk_ok; simp at hk_ok
  rw [ite_eq_right hown_ok] at hk_ok
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hown_ok
  have haN_pos : 0 < aN := Nat.pos_of_ne_zero hown_ok.1
  have hown_le : gOwnRow[kIdx]! * 1000 ≤ aN * MA_u := not_not.mp hown_ok.2
  -- Case split: W < W_lo vs W_lo ≤ W
  by_cases hWlt : W < W_lo
  · have hgo := hgOwn.2 q hq hWlt hqt kIdx hk
    have hmul : SCALE_A * E * MA_u ≤ aN * S * ctx.M * MA_u := by
      calc SCALE_A * E * MA_u
          = 1000 * (1000000 * E) * MA_u := by unfold SCALE_A; ring
        _ ≤ 1000 * (gOwnRow[kIdx]! * S * CAP_UNIT) * MA_u :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgo)
        _ = (gOwnRow[kIdx]! * 1000) * S * (MA_u * CAP_UNIT) := by ring
        _ ≤ (aN * MA_u) * S * ctx.M :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hown_le) hM
        _ = aN * S * ctx.M * MA_u := by ring
    exact Nat.le_of_mul_le_mul_right hmul hMA_pos
  · have hWge : W_lo ≤ W := by omega
    by_cases hE0 : E = 0
    · rw [hE0, mul_zero]; exact Nat.zero_le _
    have hE_pos : 0 < E := Nat.pos_of_ne_zero hE0
    have hS_pos : 0 < S := by
      -- Since E > 0, ∃ i ∈ T with q ∈ P i, so 1 ≤ (shape4 q).b and 2 ≤ (shape4 q).j
      have hex : ∃ i ∈ ctx.T, 0 < ctx.vP i q * ctx.w i := by
        by_contra hno; push Not at hno
        have : E = 0 := Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hno i hi)
        exact hE0 this
      obtain ⟨i0, hi0, hpos0⟩ := hex
      have hvpos : 0 < ctx.vP i0 q := Nat.pos_of_mul_pos_right hpos0
      have hqP : q ∈ ctx.P i0 := by
        by_contra hnm; have := ctx.vP_zero_of_not_mem i0 hi0 q hnm; omega
      have ⟨hj2, hb1⟩ := ctx.hnoncyl i0 hi0 q hqP hq.ne_zero
      dsimp only [S]; unfold slopeVal; split <;> omega
    -- Simplicial 27-subcone decomposition of `shape4 q`
    obtain ⟨idx, x, y, z, hsc0, hsc1, h6b, h6j, h6t⟩ := cone_decomp_27
      (shape4 q).b (shape4 q).j (shape4 q).t
      (shape4_three_t_le_j q) (shape4_j_le_two_b_add_t q) (shape4_pos_of_irreducible hq)
    set sc := subcones27[idx.val]'(idx.isLt.trans_le (by decide))
    have hsc_eq : subcones27[idx.val]! = sc := by
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (idx.isLt.trans_le (by decide))]
      rfl
    have hci_ok := List.all_eq_true.mp hk_ok idx.val (List.mem_range.mpr idx.isLt)
    rw [hsc_eq] at hci_ok
    obtain ⟨⟨h0t, h1t, h2t⟩, hsc0v, hsc1v⟩ := subcones27_props idx
    set v0 := sc.2.1; set v1 := sc.2.2.1; set v2 := sc.2.2.2
    set c0b := max v0.1 v0.2.1; set c1b := max v1.1 v1.2.1; set c2b := max v2.1 v2.2.1
    have h6cb : 6 * (chShape (shape4 q)).b = x * c0b + y * c1b + z * c2b := by
      unfold chShape
      by_cases h0 : sc.1 = 0
      · have hjb := hsc0 h0
        have ⟨hv0, hv1, hv2⟩ := hsc0v h0
        have : max (shape4 q).b (shape4 q).j = (shape4 q).b := max_eq_left hjb
        have h0' : c0b = v0.1 := max_eq_left hv0
        have h1' : c1b = v1.1 := max_eq_left hv1
        have h2' : c2b = v2.1 := max_eq_left hv2
        rw [this, h0', h1', h2']; exact h6b
      · have hbj := hsc1 h0
        have ⟨hv0, hv1, hv2⟩ := hsc1v h0
        have : max (shape4 q).b (shape4 q).j = (shape4 q).j := max_eq_right hbj
        have h0' : c0b = v0.2.1 := max_eq_right hv0
        have h1' : c1b = v1.2.1 := max_eq_right hv1
        have h2' : c2b = v2.2.1 := max_eq_right hv2
        rw [this, h0', h1', h2']; exact h6j
    have h6S : 6 * S = x * slopeVal kIdx v0.1 v0.2.1 v0.2.2 +
        y * slopeVal kIdx v1.1 v1.2.1 v1.2.2 + z * slopeVal kIdx v2.1 v2.2.1 v2.2.2 := by
      calc 6 * S = slopeVal kIdx (6 * (shape4 q).b) (6 * (shape4 q).j) (6 * (shape4 q).t) :=
            (slopeVal_mul kIdx 6 _ _ _).symm
        _ = slopeVal kIdx (x * v0.1 + y * v1.1 + z * v2.1)
              (x * v0.2.1 + y * v1.2.1 + z * v2.2.1) (x * v0.2.2 + y * v1.2.2 + z * v2.2.2) := by
            rw [h6b, h6j, h6t]
        _ = _ := by rw [slopeVal_add, slopeVal_add, slopeVal_mul, slopeVal_mul, slopeVal_mul]
    have h6W : 6 * W = x * (v0.1 + 5 * v0.2.1 + 9 * v0.2.2) +
        y * (v1.1 + 5 * v1.2.1 + 9 * v1.2.2) + z * (v2.1 + 5 * v2.2.1 + 9 * v2.2.2) := by
      dsimp only [W]; unfold linWeight; linarith [h6b, h6j, h6t]
    have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) hthi_pos
    have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
    have hq_ch : (chShape (shape4 q)).j ≤ (chShape (shape4 q)).b ∧
        3 * (chShape (shape4 q)).t ≤ (chShape (shape4 q)).j := chShape_chamber (shape4_three_t_le_j q)
    split_ifs at hci_ok with hlin
    · -- Linear branch: B_A(g0, q) ≤ aN * S * M!
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlin
      obtain ⟨⟨hL0, hL1⟩, hL2⟩ := hlin
      have hL0' : evalBAGram G g0B.b g0B.j g0B.t c0b v0.2.1 v0.2.2 * SCALE_A ≤
          aN * slopeVal kIdx v0.1 v0.2.1 v0.2.2 * (1920 * MA_u * CAP_UNIT) := by exact_mod_cast hL0
      have hL1' : evalBAGram G g0B.b g0B.j g0B.t c1b v1.2.1 v1.2.2 * SCALE_A ≤
          aN * slopeVal kIdx v1.1 v1.2.1 v1.2.2 * (1920 * MA_u * CAP_UNIT) := by exact_mod_cast hL1
      have hL2' : evalBAGram G g0B.b g0B.j g0B.t c2b v2.2.1 v2.2.2 * SCALE_A ≤
          aN * slopeVal kIdx v2.1 v2.2.1 v2.2.2 * (1920 * MA_u * CAP_UNIT) := by exact_mod_cast hL2
      have hlin_comb := evalBAGram_lin_comb_3 G (g0b := g0B.b) (g0j := g0B.j) (g0t := g0B.t)
        hq_ch.1 hq_ch.2 (le_max_right _ _) h0t (le_max_right _ _) h1t (le_max_right _ _) h2t
        h6cb h6j h6t
      have hrel : IsRelPrime ctx.g0 q := isRelPrime_of_irreducible_not_dvd ctx.hg0_irred hndiv
      have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
        hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 q ctx.hg0_irred.ne_zero hq.ne_zero hrel
      have hE_le : 1920 * E ≤ evalBAGram G g0B.b g0B.j g0B.t
          (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t := by
        rw [evalBAGram_eq_B_A hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ⟨hg0_ch.1, by omega⟩ hq_ch]
        have hsum_le : E ≤ ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 : 1 ≤ ctx.vP i ctx.g0 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
          calc ctx.vP i q * ctx.w i = 1 * ctx.vP i q * ctx.w i := by ring
            _ ≤ ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
          ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
           hjhi.trans (le_max_left _ _), hthi⟩
        exact (Nat.mul_le_mul_left 1920 hsum_le).trans
          (hbent.trans (B_A_mono_left hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 hq_ch hch_g0))
      have htot : (6 * 1920) * (SCALE_A * E) ≤ (6 * 1920) * (aN * S * ctx.M) := by
        calc (6 * 1920) * (SCALE_A * E)
            = 6 * (1920 * E) * SCALE_A := by ring
          _ ≤ 6 * evalBAGram G g0B.b g0B.j g0B.t
                (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t * SCALE_A :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hE_le)
          _ = (x * evalBAGram G g0B.b g0B.j g0B.t c0b v0.2.1 v0.2.2 +
               y * evalBAGram G g0B.b g0B.j g0B.t c1b v1.2.1 v1.2.2 +
               z * evalBAGram G g0B.b g0B.j g0B.t c2b v2.2.1 v2.2.2) * SCALE_A := by rw [hlin_comb]
          _ = x * (evalBAGram G g0B.b g0B.j g0B.t c0b v0.2.1 v0.2.2 * SCALE_A) +
              y * (evalBAGram G g0B.b g0B.j g0B.t c1b v1.2.1 v1.2.2 * SCALE_A) +
              z * (evalBAGram G g0B.b g0B.j g0B.t c2b v2.2.1 v2.2.2 * SCALE_A) := by ring
          _ ≤ x * (aN * slopeVal kIdx v0.1 v0.2.1 v0.2.2 * (1920 * MA_u * CAP_UNIT)) +
              y * (aN * slopeVal kIdx v1.1 v1.2.1 v1.2.2 * (1920 * MA_u * CAP_UNIT)) +
              z * (aN * slopeVal kIdx v2.1 v2.2.1 v2.2.2 * (1920 * MA_u * CAP_UNIT)) :=
              Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left x hL0') (Nat.mul_le_mul_left y hL1'))
                (Nat.mul_le_mul_left z hL2')
          _ = aN * (6 * S) * (1920 * (MA_u * CAP_UNIT)) := by rw [h6S]; ring
          _ ≤ aN * (6 * S) * (1920 * ctx.M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1920 hM)
          _ = (6 * 1920) * (aN * S * ctx.M) := by ring
      exact Nat.le_of_mul_le_mul_left htot (by decide)
    · -- Copositive quadratic branch (`checkCopos3`)!
      have hcop := checkCopos3_sound (x := (x : ℤ)) (y := (y : ℤ)) (z := (z : ℤ))
        (Nat.cast_nonneg x) (Nat.cast_nonneg y) (Nat.cast_nonneg z) hci_ok
      set Qq := evalBAGram G (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t
        (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t
      have hquad_comb := evalBAGram_quad_comb_3 G hq_ch.1 hq_ch.2
        (le_max_right _ _) h0t (le_max_right _ _) h1t (le_max_right _ _) h2t h6cb h6j h6t
      -- Collapse copositive form to `W_lo * SCALE_A^2 * Qq + MA1920 * aN * SCALE_A * S * W ≤ MA1920 * W_lo * aN^2 * S^2`
      set MA1920 := 1920 * MA_u * CAP_UNIT
      have hcop_nat : W_lo * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W ≤
          MA1920 * W_lo * aN * aN * S * S := by
        have h6Sz : (6 : ℤ) * (S : ℤ) = (x : ℤ) * (slopeVal kIdx v0.1 v0.2.1 v0.2.2 : ℕ) +
            (y : ℤ) * (slopeVal kIdx v1.1 v1.2.1 v1.2.2 : ℕ) +
            (z : ℤ) * (slopeVal kIdx v2.1 v2.2.1 v2.2.2 : ℕ) := by exact_mod_cast h6S
        have h6Wz : (6 : ℤ) * (W : ℤ) = (x : ℤ) * (v0.1 + 5 * v0.2.1 + 9 * v0.2.2 : ℕ) +
            (y : ℤ) * (v1.1 + 5 * v1.2.1 + 9 * v1.2.2 : ℕ) +
            (z : ℤ) * (v2.1 + 5 * v2.2.1 + 9 * v2.2.2 : ℕ) := by exact_mod_cast h6W
        have h36Qz : (36 : ℤ) * (Qq : ℤ) =
            (x : ℤ) * x * (evalBAGram G c0b v0.2.1 v0.2.2 c0b v0.2.1 v0.2.2 : ℕ) +
            (y : ℤ) * y * (evalBAGram G c1b v1.2.1 v1.2.2 c1b v1.2.1 v1.2.2 : ℕ) +
            (z : ℤ) * z * (evalBAGram G c2b v2.2.1 v2.2.2 c2b v2.2.1 v2.2.2 : ℕ) +
            2 * x * y * (evalBAGram G c0b v0.2.1 v0.2.2 c1b v1.2.1 v1.2.2 : ℕ) +
            2 * x * z * (evalBAGram G c0b v0.2.1 v0.2.2 c2b v2.2.1 v2.2.2 : ℕ) +
            2 * y * z * (evalBAGram G c1b v1.2.1 v1.2.2 c2b v2.2.1 v2.2.2 : ℕ) := by exact_mod_cast hquad_comb
        have h72 : (0 : ℤ) ≤ (72 : ℤ) * ((MA1920 : ℤ) * W_lo * aN * aN * S * S -
            ((W_lo : ℤ) * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W)) := by
          have hid : (72 : ℤ) * ((MA1920 : ℤ) * W_lo * aN * aN * S * S -
              ((W_lo : ℤ) * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W)) =
              (MA1920 : ℤ) * (2 * W_lo * aN * aN * ((6 : ℤ) * S) * ((6 : ℤ) * S) -
                2 * aN * SCALE_A * ((6 : ℤ) * S) * ((6 : ℤ) * W)) -
              2 * W_lo * SCALE_A * SCALE_A * ((36 : ℤ) * Qq) := by ring
          rw [hid, h6Sz, h6Wz, h36Qz]
          linarith
        have hz : (W_lo : ℤ) * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W ≤
            MA1920 * W_lo * aN * aN * S * S := by linarith
        exact_mod_cast hz
      -- Self-intersection bound: `1920 * ∑ vP*(vP - 1)*w ≤ Qq` (holds for BOTH t = 0 and t ≥ 1!)
      have hself : 1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) ≤ Qq := by
        by_cases ht0 : (shape4 q).t = 0
        · have hz : ∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hle1 := ctx.vP_row3_le_one i hi q hq ht0
            have : ctx.vP i q - 1 = 0 := by omega
            simp [this]
          rw [hz, mul_zero]; exact Nat.zero_le _
        · have ht_pos : 1 ≤ (shape4 q).t := by omega
          have ht_p : (shape4 q).t < K1.p := by
            have : 15000 < K1.p := by decide
            omega
          have hder_ne := (pderiv3_ne_zero_and_t ht_pos ht_p).1
          have hrel := isRelPrime_pderiv3 hq ht_pos ht_p
          have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
            hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 q (MvPolynomial.pderiv 3 q) hq.ne_zero hder_ne hrel
          have hsum_le : ∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i ≤
              ∑ i ∈ ctx.T, ctx.vP i q * ctx.vP i (MvPolynomial.pderiv 3 q) * ctx.w i :=
            Finset.sum_le_sum fun i hi =>
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ctx.vP_deriv3 i hi q hq.ne_zero hder_ne))
          have hdp := shape4_pderiv3_le q
          have hdp_in : InBox (chShape (shape4 (MvPolynomial.pderiv 3 q))) (chShape (shape4 q)) := by
            refine ⟨max_le ((hdp.1.trans (Nat.sub_le _ _)).trans (le_max_left _ _))
                ((hdp.2.1.trans (Nat.sub_le _ _)).trans (le_max_right _ _)),
              hdp.2.1.trans (Nat.sub_le _ _), hdp.2.2.trans (Nat.sub_le _ _)⟩
          have hBA_le : B_A g0B (chShape (shape4 q)) (chShape (shape4 (MvPolynomial.pderiv 3 q))) ≤ Qq := by
            rw [show Qq = B_A g0B (chShape (shape4 q)) (chShape (shape4 q)) from
              evalBAGram_eq_B_A hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 hq_ch hq_ch]
            exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 hq_ch hdp_in
          exact (Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans hBA_le)
      -- Cauchy-Schwarz: `1920 * E^2 ≤ M * Qq + 1920 * M * E`
      have hcs_quad : 1920 * (E * E) ≤ ctx.M * Qq + 1920 * ctx.M * E := by
        have hcs := nat_weighted_cauchy_schwarz ctx.T (fun i => ctx.vP i q) ctx.w
        have hsq_eq : ∑ i ∈ ctx.T, ctx.vP i q ^ 2 * ctx.w i =
            (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + E := by
          dsimp only [E]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hv0 : ctx.vP i q = 0
          · simp [hv0]
          · have hv1 : 1 ≤ ctx.vP i q := by omega
            zify [hv1]; ring
        have h1 : 1920 * (E * E) ≤ ctx.M * (1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + 1920 * E) := by
          calc 1920 * (E * E) = 1920 * E ^ 2 := by ring
            _ ≤ 1920 * (ctx.M * ∑ i ∈ ctx.T, ctx.vP i q ^ 2 * ctx.w i) := Nat.mul_le_mul_left 1920 hcs
            _ = ctx.M * (1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + 1920 * E) := by
                rw [hsq_eq]; ring
        calc 1920 * (E * E)
            ≤ ctx.M * (1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + 1920 * E) := h1
          _ ≤ ctx.M * (Qq + 1920 * E) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hself _)
          _ = ctx.M * Qq + 1920 * ctx.M * E := by ring
      -- Pure-ℕ contradiction from `aN * S * M < SCALE_A * E`!
      have hMA1920_pos : 0 < MA1920 := by
        dsimp only [MA1920]; exact Nat.mul_pos (Nat.mul_pos (by decide) hMA_pos) (by decide)
      have hMA1920_le : MA1920 ≤ 1920 * ctx.M := by
        calc MA1920 = 1920 * (MA_u * CAP_UNIT) := by dsimp [MA1920]; ring
          _ ≤ 1920 * ctx.M := Nat.mul_le_mul_left 1920 hM
      have hscale_le : SCALE_A ≤ aN * S := by
        have h1 : (MA1920 * W_lo * aN * S) * SCALE_A ≤ (MA1920 * W_lo * aN * S) * (aN * S) := by
          calc (MA1920 * W_lo * aN * S) * SCALE_A
              = MA1920 * aN * SCALE_A * S * W_lo := by ring
            _ ≤ MA1920 * aN * SCALE_A * S * W := Nat.mul_le_mul_left _ hWge
            _ ≤ W_lo * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W := Nat.le_add_left _ _
            _ ≤ MA1920 * W_lo * aN * aN * S * S := hcop_nat
            _ = (MA1920 * W_lo * aN * S) * (aN * S) := by ring
        have hpos : 0 < MA1920 * W_lo * aN * S :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMA1920_pos hWlo_pos) haN_pos) hS_pos
        exact Nat.le_of_mul_le_mul_left h1 hpos
      by_contra hlt
      push Not at hlt
      have hME : ctx.M < E := by
        have h1 : SCALE_A * ctx.M < SCALE_A * E :=
          (Nat.mul_le_mul_right ctx.M hscale_le).trans_lt hlt
        exact Nat.lt_of_mul_lt_mul_left h1
      have hsub_le : 1920 * (E * (E - ctx.M)) ≤ ctx.M * Qq := by
        have : 1920 * (E * (E - ctx.M)) + 1920 * ctx.M * E = 1920 * (E * E) := by
          zify [hME.le]; ring
        omega
      have hQ_ub : W_lo * SCALE_A * SCALE_A * Qq ≤
          1920 * ctx.M * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo) := by
        have hdiff_le : aN * SCALE_A * S * W ≤ W_lo * aN * aN * S * S := by
          have : MA1920 * (aN * SCALE_A * S * W) ≤ MA1920 * (W_lo * aN * aN * S * S) := by
            calc MA1920 * (aN * SCALE_A * S * W) = MA1920 * aN * SCALE_A * S * W := by ring
              _ ≤ W_lo * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W := Nat.le_add_left _ _
              _ ≤ MA1920 * W_lo * aN * aN * S * S := hcop_nat
              _ = MA1920 * (W_lo * aN * aN * S * S) := by ring
          exact Nat.le_of_mul_le_mul_left this hMA1920_pos
        have h1 : W_lo * SCALE_A * SCALE_A * Qq ≤ MA1920 * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W) := by
          have hmul_sub : MA1920 * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W) =
              MA1920 * W_lo * aN * aN * S * S - MA1920 * aN * SCALE_A * S * W := by
            rw [Nat.mul_sub]; congr 1 <;> ring
          rw [hmul_sub]
          exact Nat.le_sub_of_add_le hcop_nat
        have h2 : W_lo * aN * aN * S * S - aN * SCALE_A * S * W ≤
            W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hWge) _
        exact h1.trans (Nat.mul_le_mul hMA1920_le h2)
      have hchain : (1920 * W_lo) * ((SCALE_A * E) * (SCALE_A * E - SCALE_A * ctx.M)) ≤
          (1920 * W_lo) * ((aN * S * ctx.M) * (aN * S * ctx.M - SCALE_A * ctx.M)) := by
        have hl : (1920 * W_lo) * ((SCALE_A * E) * (SCALE_A * E - SCALE_A * ctx.M)) =
            W_lo * SCALE_A * SCALE_A * (1920 * (E * (E - ctx.M))) := by
          zify [hME.le, Nat.mul_le_mul_left SCALE_A hME.le]; ring
        have hr : (1920 * W_lo) * ((aN * S * ctx.M) * (aN * S * ctx.M - SCALE_A * ctx.M)) =
            ctx.M * (1920 * ctx.M * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo)) := by
          have hge1 : SCALE_A * ctx.M ≤ aN * S * ctx.M := Nat.mul_le_mul_right _ hscale_le
          have hge2 : aN * SCALE_A * S * W_lo ≤ W_lo * aN * aN * S * S := by
            calc aN * SCALE_A * S * W_lo = W_lo * aN * S * SCALE_A := by ring
              _ ≤ W_lo * aN * S * (aN * S) := Nat.mul_le_mul_left _ hscale_le
              _ = W_lo * aN * aN * S * S := by ring
          zify [hge1, hge2]; ring
        rw [hl, hr]
        exact (Nat.mul_le_mul_left _ hsub_le).trans (by
          calc W_lo * SCALE_A * SCALE_A * (ctx.M * Qq) = ctx.M * (W_lo * SCALE_A * SCALE_A * Qq) := by ring
            _ ≤ ctx.M * (1920 * ctx.M * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo)) :=
                Nat.mul_le_mul_left _ hQ_ub)
      have hstep := Nat.le_of_mul_le_mul_left hchain (Nat.mul_pos (by decide) hWlo_pos)
      have hsub_lt : aN * S * ctx.M - SCALE_A * ctx.M < SCALE_A * E - SCALE_A * ctx.M := by
        have hge1 : SCALE_A * ctx.M ≤ aN * S * ctx.M := Nat.mul_le_mul_right _ hscale_le
        omega
      have hstrict : (aN * S * ctx.M) * (aN * S * ctx.M - SCALE_A * ctx.M) <
          (SCALE_A * E) * (SCALE_A * E - SCALE_A * ctx.M) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hsub_lt
      omega

theorem checkAlphaAllN_sound24k {b_hi j_hi t_hi W_lo : ℕ}
    (hthi_pos : 1 ≤ t_hi) (hWlo_pos : 1 ≤ W_lo)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi)
    (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {gOwnRow alpha_N : Array ℕ} (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP W_lo gOwnRow)
    (hchk : checkAlphaAllN W_lo (g0Box b_hi j_hi t_hi) (mkBAGram (g0Box b_hi j_hi t_hi)) gOwnRow alpha_N = true)
    {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0) (hndiv : ¬ (ctx.g0 ∣ f)) (hft : (shape4 f).t ≤ 4320) :
    ∀ kIdx < 14,
      SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf0 rfl).elim
  | h₂ u hu =>
    intro kIdx _
    have hz : ∑ i ∈ ctx.T, ctx.vP i u * ctx.w i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnm : u ∉ ctx.P i := fun hmem => (ctx.hP i hi).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
      simp [ctx.vP_zero_of_not_mem i hi u hnm]
    rw [hz, mul_zero]; exact Nat.zero_le _
  | h₃ a p ha0 hp ih =>
    intro kIdx hk
    have hp_irred : Irreducible p := hp.irreducible
    have hndiv_a : ¬ (ctx.g0 ∣ a) := fun h => hndiv (dvd_mul_of_dvd_right h p)
    have hndiv_p : ¬ (ctx.g0 ∣ p) := fun h => hndiv (dvd_mul_of_dvd_left h a)
    have hsm := shape4_mul_eq hp_irred.ne_zero ha0
    have hat : (shape4 a).t ≤ 4320 := by have := hsm.2.2; omega
    have hpt : (shape4 p).t ≤ 4320 := by have := hsm.2.2; omega
    have h1 := ih ha0 hndiv_a hat kIdx hk
    have h2 := checkAlphaAllN24k_irred ctx hthi_pos hWlo_pos hbhi hjhi hthi hM hgOwn hchk hp_irred hndiv_p hpt kIdx hk
    have hsum : ∑ i ∈ ctx.T, ctx.vP i (p * a) * ctx.w i =
        (∑ i ∈ ctx.T, ctx.vP i p * ctx.w i) + ∑ i ∈ ctx.T, ctx.vP i a * ctx.w i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ctx.vP_mul i hi p a hp_irred.ne_zero ha0, add_mul]
    have hslope : slopeVal kIdx (shape4 (p * a)).b (shape4 (p * a)).j (shape4 (p * a)).t =
        slopeVal kIdx (shape4 p).b (shape4 p).j (shape4 p).t +
        slopeVal kIdx (shape4 a).b (shape4 a).j (shape4 a).t := by
      rw [hsm.1, hsm.2.1, hsm.2.2]; exact slopeVal_add kIdx _ _ _ _ _ _
    rw [hsum, hslope, mul_add, mul_add, add_mul]
    exact Nat.add_le_add h2 h1

private theorem tailCapSumLoop_eq_sum (MA_u B J T_b : ℕ) (n j0 acc : ℕ) :
    tailCapSumLoop MA_u B J T_b n j0 acc =
      acc + ∑ i ∈ Finset.range n, tailCapU MA_u B J T_b (j0 + i) := by
  induction n generalizing j0 acc with
  | zero => simp [tailCapSumLoop]
  | succ m ih =>
    simp only [tailCapSumLoop, Finset.sum_range_succ']
    rw [ih (j0 + 1)]
    have hc : ∀ i ∈ Finset.range m, tailCapU MA_u B J T_b (j0 + 1 + i) = tailCapU MA_u B J T_b (j0 + (i + 1)) :=
      fun i _ => by congr 1; omega
    rw [Finset.sum_congr rfl hc]
    simp only [Nat.add_zero]; omega

private theorem tailCapSum_bound {W_lo B J T_b r_max : ℕ}
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    (hhb : (shape4 h).b ≤ B) (hhj : (shape4 h).j ≤ J) (hht : (shape4 h).t ≤ T_b) :
    (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) * capW8000 W_lo ≤
      tailCapSum (capW8000 W_lo) B J T_b (min (2 * J) r_max) * ctx.M := by
  set L := min (2 * J) r_max
  have hsum_eq : ∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i =
      ∑ j ∈ Finset.Icc 1 L, ctx.mass (ctx.T.filter fun i => j ≤ ctx.vP i h) := by
    calc ∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i
        = ∑ i ∈ ctx.T, ∑ j ∈ Finset.Icc 1 L, if j ≤ ctx.vP i h then ctx.w i else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hv2j : ctx.vP i h ≤ 2 * J := (ctx.vP_le_two_j hi hh0).trans (by omega)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
          congr 1
          have hcard : (Finset.Icc 1 L |>.filter fun j => j ≤ ctx.vP i h) =
              Finset.Icc 1 (min (ctx.vP i h) r_max) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hcard, Nat.card_Icc]; omega
      _ = ∑ j ∈ Finset.Icc 1 L, ∑ i ∈ ctx.T, if j ≤ ctx.vP i h then ctx.w i else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 L, ctx.mass (ctx.T.filter fun i => j ≤ ctx.vP i h) := by
          refine Finset.sum_congr rfl fun j _ => by dsimp only [Subcase2bCtx.mass]; rw [Finset.sum_filter]
  have hts_eq : tailCapSum (capW8000 W_lo) B J T_b L =
      ∑ j ∈ Finset.Icc 1 L, tailCapU (capW8000 W_lo) B J T_b j := by
    unfold tailCapSum
    rw [tailCapSumLoop_eq_sum, zero_add]
    refine Finset.sum_bij (fun idx _ => idx + 1) ?_ ?_ ?_ ?_
    · intro idx hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro idx _; congr 1; omega
  rw [hsum_eq, hts_eq, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj =>
    ctx.tailMass_mul_le_tailCapU (Finset.mem_Icc.mp hj).1 hWlo hM hh0 hhb hhj hht

private theorem slopesCheckLoop_false_exists {alpha_N : Array ℕ} {rb rj rt lhs rhs : ℕ} :
    ∀ n, slopesCheckLoop alpha_N rb rj rt lhs rhs n = false →
      ∃ k < n, rhs * alpha_N[k]! * slopeVal k rb rj rt < lhs := by
  intro n
  induction n with
  | zero => simp [slopesCheckLoop]
  | succ m ih =>
    intro h
    unfold slopesCheckLoop at h
    split_ifs at h with hle
    · obtain ⟨k, hk, hlt⟩ := ih h
      exact ⟨k, by omega, hlt⟩
    · exact ⟨m, by omega, by omega⟩

private theorem slopesEndpointReject_true_exists {alpha_N : Array ℕ}
    {b0 j0 t0 rem0 b1 j1 t1 rem1 : ℕ} :
    ∀ n, slopesEndpointReject alpha_N b0 j0 t0 rem0 b1 j1 t1 rem1 n = true →
      ∃ k < n, (4 * EX_DEN) * alpha_N[k]! * slopeVal k b0 j0 t0 < rem0 * SCALE_A ∧
               (4 * EX_DEN) * alpha_N[k]! * slopeVal k b1 j1 t1 < rem1 * SCALE_A := by
  intro n
  induction n with
  | zero => intro h; simp [slopesEndpointReject] at h
  | succ m ih =>
    intro h
    unfold slopesEndpointReject at h
    dsimp only at h
    split_ifs at h with hboth
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
      exact ⟨m, Nat.lt_succ_self m, hboth⟩
    · obtain ⟨k, hk, hcond⟩ := ih h
      exact ⟨k, by omega, hcond⟩

private theorem canFitE0Loop_false_at {b_lo j_lo t_lo MA_u MA1920 ex_num : ℕ}
    {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ} {B J T_b s_lo r_max : ℕ} :
    ∀ fuel eStart, canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T_b s_lo r_max fuel eStart = false →
      ∀ e0, eStart ≤ e0 → e0 < eStart + fuel →
        let rb := B - e0 * b_lo
        let rj := J - e0 * j_lo
        let rt := T_b - e0 * t_lo
        let sub := 4 * e0 * (EX_DEN + ex_num)
        sub < s_lo * EX_DEN ∧
        (rj = 0 ∨
         4 * EX_DEN * tailCapSum MA_u rb rj rt (min (2 * rj) (max 1 (r_max - e0))) < (s_lo * EX_DEN - sub) * MA_u ∨
         evalBALin wG0 rb rj rt * (4 * EX_DEN) < (s_lo * EX_DEN - sub) * MA1920 ∨
         ∃ k < 14, (4 * EX_DEN) * alpha_N[k]! * slopeVal k rb rj rt < (s_lo * EX_DEN - sub) * SCALE_A) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h1 h2; omega
  | succ m ih =>
    intro eStart hloop e0 hge hlt
    unfold canFitE0Loop at hloop
    dsimp only at hloop
    by_cases heq : e0 = eStart
    · subst heq
      set rb := B - e0 * b_lo
      set rj := J - e0 * j_lo
      set rt := T_b - e0 * t_lo
      set sub := 4 * e0 * (EX_DEN + ex_num)
      have hhit_false :
          (if s_lo * EX_DEN ≤ sub then true
           else if rj == 0 then false
           else
             let rem4E := s_lo * EX_DEN - sub
             if evalBALin wG0 rb rj rt * (4 * EX_DEN) < rem4E * MA1920 then false
             else if !(slopesCheckLoop alpha_N rb rj rt (rem4E * SCALE_A) (4 * EX_DEN) 14) then false
             else
               let r_rem := max 1 (r_max - e0)
               let ksum_r := tailCapSum MA_u rb rj rt (min (2 * rj) r_rem)
               !(4 * EX_DEN * ksum_r < rem4E * MA_u)) = false := by
        cases hhit : (if s_lo * EX_DEN ≤ sub then true
           else if rj == 0 then false
           else
             let rem4E := s_lo * EX_DEN - sub
             if evalBALin wG0 rb rj rt * (4 * EX_DEN) < rem4E * MA1920 then false
             else if !(slopesCheckLoop alpha_N rb rj rt (rem4E * SCALE_A) (4 * EX_DEN) 14) then false
             else
               let r_rem := max 1 (r_max - e0)
               let ksum_r := tailCapSum MA_u rb rj rt (min (2 * rj) r_rem)
               !(4 * EX_DEN * ksum_r < rem4E * MA_u))
        · rfl
        · rw [hhit] at hloop; simp at hloop
      by_cases h1 : s_lo * EX_DEN ≤ sub
      · rw [ite_eq_left h1] at hhit_false; simp at hhit_false
      · rw [ite_eq_right h1] at hhit_false
        by_cases h2 : rj = 0
        · exact ⟨by omega, Or.inl h2⟩
        · rw [ite_eq_right (by simp [h2])] at hhit_false
          dsimp only at hhit_false
          by_cases h4 : evalBALin wG0 rb rj rt * (4 * EX_DEN) < (s_lo * EX_DEN - sub) * MA1920
          · exact ⟨by omega, Or.inr (Or.inr (Or.inl h4))⟩
          · rw [ite_eq_right h4] at hhit_false
            by_cases h5 : slopesCheckLoop alpha_N rb rj rt ((s_lo * EX_DEN - sub) * SCALE_A) (4 * EX_DEN) 14 = false
            · exact ⟨by omega, Or.inr (Or.inr (Or.inr (slopesCheckLoop_false_exists 14 h5)))⟩
            · have h5t : slopesCheckLoop alpha_N rb rj rt ((s_lo * EX_DEN - sub) * SCALE_A) (4 * EX_DEN) 14 = true :=
                Bool.eq_true_of_not_eq_false h5
              rw [h5t] at hhit_false
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false',
                decide_eq_true_eq] at hhit_false
              exact ⟨by omega, Or.inr (Or.inl hhit_false)⟩
    · have hrest : canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T_b s_lo r_max m (eStart + 1) = false := by
        cases hhit : (if s_lo * EX_DEN ≤ 4 * eStart * (EX_DEN + ex_num) then true
           else if J - eStart * j_lo == 0 then false
           else
             let rem4E := s_lo * EX_DEN - 4 * eStart * (EX_DEN + ex_num)
             if evalBALin wG0 (B - eStart * b_lo) (J - eStart * j_lo) (T_b - eStart * t_lo) * (4 * EX_DEN) < rem4E * MA1920 then false
             else if !(slopesCheckLoop alpha_N (B - eStart * b_lo) (J - eStart * j_lo) (T_b - eStart * t_lo) (rem4E * SCALE_A) (4 * EX_DEN) 14) then false
             else
               let r_rem := max 1 (r_max - eStart)
               let ksum_r := tailCapSum MA_u (B - eStart * b_lo) (J - eStart * j_lo) (T_b - eStart * t_lo)
                 (min (2 * (J - eStart * j_lo)) r_rem)
               !(4 * EX_DEN * ksum_r < rem4E * MA_u))
        · rw [hhit] at hloop; simpa using hloop
        · rw [hhit] at hloop; simp at hloop
      exact ih (eStart + 1) hrest e0 (by omega) (by omega)

theorem canFitN_sound24k {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num B J T_b s_lo r_max : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo)
    (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hT4320 : T_b ≤ 4320)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    (hcf : canFitN b_lo j_lo t_lo (capW8000 W_lo) ex_num
      (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi)) (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
      alpha_N B J T_b s_lo r_max = false)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    (hhb : (shape4 h).b ≤ B) (hhj : (shape4 h).j ≤ J) (hht : (shape4 h).t ≤ T_b) :
    4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) < s_lo * ctx.M := by
  set MA_u := capW8000 W_lo
  set g0B := g0Box b_hi j_hi t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by
    have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide)
    omega
  unfold canFitN at hcf
  dsimp only at hcf
  by_cases hs0 : s_lo = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hs0)] at hcf; simp at hcf
  rw [ite_eq_right (by simp [hs0])] at hcf
  have hs_pos : 0 < s_lo := Nat.pos_of_ne_zero hs0
  by_cases hJ0 : J = 0
  · have hsum0 : ∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hj0 : (shape4 h).j = 0 := by omega
      simp [ctx.vP_eq_zero_of_j_eq_zero hi hh0 hj0]
    rw [hsum0, mul_zero]; exact Nat.mul_pos hs_pos hM_pos
  rw [ite_eq_right (by simp [hJ0])] at hcf
  set MA1920 := 1920 * MA_u * CAP_UNIT
  set emax := min ((s_lo + 3) / 4) (min (B / b_lo) (min (J / j_lo) (T_b / t_lo)))
  have hg0_t1 : 1 ≤ (shape4 ctx.g0).t := ht_lo_pos.trans htlo
  obtain ⟨e0, h_rest, hr0, hndiv, hheq⟩ := exists_pow_mul_not_dvd hg0_t1 h hh0
  have hsm := shape4_mul_eq (pow_ne_zero e0 ctx.hg0_irred.ne_zero) hr0
  have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e0
  have hrb : e0 * b_lo + (shape4 h_rest).b ≤ B := by
    have : (shape4 h).b = e0 * (shape4 ctx.g0).b + (shape4 h_rest).b := by rw [hheq, hsm.1, hsp.1]
    have : e0 * b_lo ≤ e0 * (shape4 ctx.g0).b := Nat.mul_le_mul_left e0 hblo
    omega
  have hrj : e0 * j_lo + (shape4 h_rest).j ≤ J := by
    have : (shape4 h).j = e0 * (shape4 ctx.g0).j + (shape4 h_rest).j := by rw [hheq, hsm.2.1, hsp.2.1]
    have : e0 * j_lo ≤ e0 * (shape4 ctx.g0).j := Nat.mul_le_mul_left e0 hjlo
    omega
  have hrt : e0 * t_lo + (shape4 h_rest).t ≤ T_b := by
    have : (shape4 h).t = e0 * (shape4 ctx.g0).t + (shape4 h_rest).t := by rw [hheq, hsm.2.2, hsp.2.2]
    have : e0 * t_lo ≤ e0 * (shape4 ctx.g0).t := Nat.mul_le_mul_left e0 htlo
    omega
  have he0_box : e0 ≤ min (B / b_lo) (min (J / j_lo) (T_b / t_lo)) := by
    refine le_min ?_ (le_min ?_ ?_)
    · exact (Nat.le_div_iff_mul_le hb_lo_pos).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le hj_lo_pos).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le ht_lo_pos).mpr (by omega)
  have hemax_b : emax * b_lo ≤ B :=
    (Nat.le_div_iff_mul_le hb_lo_pos).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hemax_j : emax * j_lo ≤ J :=
    (Nat.le_div_iff_mul_le hj_lo_pos).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hemax_t : emax * t_lo ≤ T_b :=
    (Nat.le_div_iff_mul_le ht_lo_pos).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Helper: handle the standard `tailCapSum` + `canFitE0Loop` tail!
  have htail_kill :
      (if 4 * tailCapSum MA_u B J T_b (min (2 * J) r_max) < s_lo * MA_u then false
       else canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T_b s_lo r_max (emax + 1) 0) = false →
      4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) < s_lo * ctx.M ∨
      (4 * e0 * (EX_DEN + ex_num) < s_lo * EX_DEN ∧
        (J - e0 * j_lo = 0 ∨
         4 * EX_DEN * tailCapSum MA_u (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo)
           (min (2 * (J - e0 * j_lo)) (max 1 (r_max - e0))) < (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * MA_u ∨
         evalBALin wG0 (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo) * (4 * EX_DEN) <
           (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * MA1920 ∨
         ∃ k < 14, (4 * EX_DEN) * alpha_N[k]! * slopeVal k (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo) <
           (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * SCALE_A)) := by
    intro htail
    by_cases hksum : 4 * tailCapSum MA_u B J T_b (min (2 * J) r_max) < s_lo * MA_u
    · left
      have htb := tailCapSum_bound ctx (r_max := r_max) hWlo hM hh0 hhb hhj hht
      have hmul : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) * MA_u < s_lo * ctx.M * MA_u := by
        calc 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) * MA_u
            = 4 * ((∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) * MA_u) := by ring
          _ ≤ 4 * (tailCapSum MA_u B J T_b (min (2 * J) r_max) * ctx.M) := Nat.mul_le_mul_left 4 htb
          _ = (4 * tailCapSum MA_u B J T_b (min (2 * J) r_max)) * ctx.M := by ring
          _ < (s_lo * MA_u) * ctx.M := Nat.mul_lt_mul_of_pos_right hksum hM_pos
          _ = s_lo * ctx.M * MA_u := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    · right
      rw [ite_eq_right hksum] at htail
      have he0_le : e0 ≤ emax := by
        by_contra hgt
        have hmin_eq : emax = (s_lo + 3) / 4 := by dsimp [emax]; omega
        have hbad := (canFitE0Loop_false_at (emax + 1) 0 htail emax (Nat.zero_le _) (by omega)).1
        rw [hmin_eq] at hbad
        have h4 : s_lo ≤ 4 * ((s_lo + 3) / 4) := by omega
        have : s_lo * EX_DEN ≤ 4 * ((s_lo + 3) / 4) * (EX_DEN + ex_num) := by
          calc s_lo * EX_DEN ≤ 4 * ((s_lo + 3) / 4) * EX_DEN := Nat.mul_le_mul_right _ h4
            _ ≤ 4 * ((s_lo + 3) / 4) * (EX_DEN + ex_num) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        omega
      exact canFitE0Loop_false_at (emax + 1) 0 htail e0 (Nat.zero_le _) (by omega)
  -- Dispatch on the `O(1)` endpoint fast-reject branch!
  have hmain :
      4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) < s_lo * ctx.M ∨
      (4 * e0 * (EX_DEN + ex_num) < s_lo * EX_DEN ∧
        (J - e0 * j_lo = 0 ∨
         4 * EX_DEN * tailCapSum MA_u (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo)
           (min (2 * (J - e0 * j_lo)) (max 1 (r_max - e0))) < (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * MA_u ∨
         evalBALin wG0 (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo) * (4 * EX_DEN) <
           (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * MA1920 ∨
         ∃ k < 14, (4 * EX_DEN) * alpha_N[k]! * slopeVal k (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo) <
           (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * SCALE_A)) := by
    by_cases hsub1 : 4 * emax * (EX_DEN + ex_num) < s_lo * EX_DEN
    · rw [ite_eq_left hsub1] at hcf
      have he0_le : e0 ≤ emax := by
        by_contra hgt
        have hmin_eq : emax = (s_lo + 3) / 4 := by dsimp [emax]; omega
        rw [hmin_eq] at hsub1
        have h4 : s_lo ≤ 4 * ((s_lo + 3) / 4) := by omega
        have : s_lo * EX_DEN ≤ 4 * ((s_lo + 3) / 4) * (EX_DEN + ex_num) := by
          calc s_lo * EX_DEN ≤ 4 * ((s_lo + 3) / 4) * EX_DEN := Nat.mul_le_mul_right _ h4
            _ ≤ 4 * ((s_lo + 3) / 4) * (EX_DEN + ex_num) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        omega
      have hsub_e0 : 4 * e0 * (EX_DEN + ex_num) < s_lo * EX_DEN :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 he0_le)) hsub1
      set rem0 := s_lo * EX_DEN
      set rem1 := s_lo * EX_DEN - 4 * emax * (EX_DEN + ex_num)
      set b1 := B - emax * b_lo
      set j1 := J - emax * j_lo
      set t1 := T_b - emax * t_lo
      -- Exact affine interpolation identities for `0 ≤ e0 ≤ emax`
      have hlin_b : emax * (B - e0 * b_lo) = (emax - e0) * B + e0 * b1 := by
        have h1 : e0 * b_lo ≤ B := by omega
        dsimp only [b1]; zify [he0_le, hemax_b, h1]; ring
      have hlin_j : emax * (J - e0 * j_lo) = (emax - e0) * J + e0 * j1 := by
        have h1 : e0 * j_lo ≤ J := by omega
        dsimp only [j1]; zify [he0_le, hemax_j, h1]; ring
      have hlin_t : emax * (T_b - e0 * t_lo) = (emax - e0) * T_b + e0 * t1 := by
        have h1 : e0 * t_lo ≤ T_b := by omega
        dsimp only [t1]; zify [he0_le, hemax_t, h1]; ring
      have hlin_rem : emax * (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) = (emax - e0) * rem0 + e0 * rem1 := by
        have h1 : 4 * emax * (EX_DEN + ex_num) ≤ s_lo * EX_DEN := hsub1.le
        have h2 : 4 * e0 * (EX_DEN + ex_num) ≤ s_lo * EX_DEN := hsub_e0.le
        dsimp only [rem0, rem1]
        zify [he0_le, h1, h2]
        ring
      by_cases hba_ep : (evalBALin wG0 B J T_b * (4 * EX_DEN) < rem0 * MA1920 &&
          evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920) = true
      · right
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hba_ep
        refine ⟨hsub_e0, Or.inr (Or.inr (Or.inl ?_))⟩
        rcases Nat.eq_zero_or_pos emax with hem0 | hem_pos
        · have he00 : e0 = 0 := by omega
          subst he00; simpa [rem0] using hba_ep.1
        · have hconv : emax * evalBALin wG0 (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo) ≤
              (emax - e0) * evalBALin wG0 B J T_b + e0 * evalBALin wG0 b1 j1 t1 := by
            unfold evalBALin
            have hmax : emax * max (B - e0 * b_lo) (J - e0 * j_lo) ≤
                (emax - e0) * max B J + e0 * max b1 j1 := by
              rw [← Nat.mul_max_mul_left, hlin_b, hlin_j]
              exact max_le
                (Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _)) (Nat.mul_le_mul_left _ (le_max_left _ _)))
                (Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right _ _)) (Nat.mul_le_mul_left _ (le_max_right _ _)))
            have h1 : emax * (wG0.1 * max (B - e0 * b_lo) (J - e0 * j_lo)) ≤
                wG0.1 * ((emax - e0) * max B J + e0 * max b1 j1) := by
              rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hmax
            have h2 : emax * (wG0.2.1 * (J - e0 * j_lo)) = wG0.2.1 * ((emax - e0) * J + e0 * j1) := by
              rw [mul_left_comm, hlin_j]
            have h3 : emax * (wG0.2.2 * (T_b - e0 * t_lo)) = wG0.2.2 * ((emax - e0) * T_b + e0 * t1) := by
              rw [mul_left_comm, hlin_t]
            linarith
          have hstrict : emax * (evalBALin wG0 (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo) * (4 * EX_DEN)) <
              emax * ((s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * MA1920) := by
            have hlt_comb : ((emax - e0) * evalBALin wG0 B J T_b + e0 * evalBALin wG0 b1 j1 t1) * (4 * EX_DEN) <
                ((emax - e0) * rem0 + e0 * rem1) * MA1920 := by
              have ha := Nat.mul_le_mul_left (emax - e0) hba_ep.1.le
              have hb := Nat.mul_le_mul_left e0 hba_ep.2.le
              rcases Nat.eq_zero_or_pos e0 with he00 | he0_pos
              · have hsub_pos : 0 < emax - e0 := by omega
                have ha' := Nat.mul_lt_mul_of_pos_left hba_ep.1 hsub_pos
                nlinarith
              · have hb' := Nat.mul_lt_mul_of_pos_left hba_ep.2 he0_pos
                nlinarith
            calc emax * (evalBALin wG0 (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo) * (4 * EX_DEN))
                = (emax * evalBALin wG0 (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo)) * (4 * EX_DEN) := by ring
              _ ≤ ((emax - e0) * evalBALin wG0 B J T_b + e0 * evalBALin wG0 b1 j1 t1) * (4 * EX_DEN) :=
                  Nat.mul_le_mul_right _ hconv
              _ < ((emax - e0) * rem0 + e0 * rem1) * MA1920 := hlt_comb
              _ = emax * ((s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * MA1920) := by rw [← hlin_rem]; ring
          exact Nat.lt_of_mul_lt_mul_left hstrict
      · rw [ite_eq_right hba_ep] at hcf
        by_cases hsl_ep : slopesEndpointReject alpha_N B J T_b rem0 b1 j1 t1 rem1 14 = true
        · right
          obtain ⟨k, hk14, hk0, hk1⟩ := slopesEndpointReject_true_exists 14 hsl_ep
          refine ⟨hsub_e0, Or.inr (Or.inr (Or.inr ⟨k, hk14, ?_⟩))⟩
          rcases Nat.eq_zero_or_pos emax with hem0 | hem_pos
          · have he00 : e0 = 0 := by omega
            subst he00; simpa [rem0] using hk0
          · have hlin_sl : emax * slopeVal k (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo) =
                (emax - e0) * slopeVal k B J T_b + e0 * slopeVal k b1 j1 t1 := by
              rw [← slopeVal_mul, hlin_b, hlin_j, hlin_t, slopeVal_add, slopeVal_mul, slopeVal_mul]
            have hstrict : emax * ((4 * EX_DEN) * alpha_N[k]! * slopeVal k (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo)) <
                emax * ((s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * SCALE_A) := by
              have hlt_comb : (emax - e0) * ((4 * EX_DEN) * alpha_N[k]! * slopeVal k B J T_b) +
                  e0 * ((4 * EX_DEN) * alpha_N[k]! * slopeVal k b1 j1 t1) <
                  ((emax - e0) * rem0 + e0 * rem1) * SCALE_A := by
                have ha := Nat.mul_le_mul_left (emax - e0) hk0.le
                have hb := Nat.mul_le_mul_left e0 hk1.le
                rcases Nat.eq_zero_or_pos e0 with he00 | he0_pos
                · have hsub_pos : 0 < emax - e0 := by omega
                  have ha' := Nat.mul_lt_mul_of_pos_left hk0 hsub_pos
                  nlinarith
                · have hb' := Nat.mul_lt_mul_of_pos_left hk1 he0_pos
                  nlinarith
              calc emax * ((4 * EX_DEN) * alpha_N[k]! * slopeVal k (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo))
                  = (4 * EX_DEN) * alpha_N[k]! * (emax * slopeVal k (B - e0 * b_lo) (J - e0 * j_lo) (T_b - e0 * t_lo)) := by ring
                _ = (emax - e0) * ((4 * EX_DEN) * alpha_N[k]! * slopeVal k B J T_b) +
                    e0 * ((4 * EX_DEN) * alpha_N[k]! * slopeVal k b1 j1 t1) := by rw [hlin_sl]; ring
                _ < ((emax - e0) * rem0 + e0 * rem1) * SCALE_A := hlt_comb
                _ = emax * ((s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * SCALE_A) := by rw [← hlin_rem]; ring
            exact Nat.lt_of_mul_lt_mul_left hstrict
        · rw [ite_eq_right hsl_ep] at hcf
          exact htail_kill hcf
    · rw [ite_eq_right hsub1] at hcf
      exact htail_kill hcf
  rcases hmain with hdone | ⟨hsub_lt, hkill⟩
  · exact hdone
  · set rb := B - e0 * b_lo
    set rj := J - e0 * j_lo
    set rt := T_b - e0 * t_lo
    set sub := 4 * e0 * (EX_DEN + ex_num)
    set rem4E := s_lo * EX_DEN - sub
    set r_rem := max 1 (r_max - e0)
    -- Split `min (vP i h) r_max ≤ e0 * vP i g0 + min (vP i h_rest) r_rem`!
    have hsplit : 4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) ≤
        sub * ctx.M + 4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) := by
      have hterm : ∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i ≤
          e0 * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
          ∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have hg1 : 1 ≤ ctx.vP i ctx.g0 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
        have hvh : ctx.vP i h = e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest := by
          rw [hheq, ctx.vP_mul i hi _ _ (pow_ne_zero e0 ctx.hg0_irred.ne_zero) hr0, ctx.vP_pow hi ctx.hg0_irred.ne_zero e0]
        have hmin_le : min (ctx.vP i h) r_max ≤ e0 * ctx.vP i ctx.g0 + min (ctx.vP i h_rest) r_rem := by
          rw [hvh]; dsimp [r_rem]
          by_cases her : e0 ≤ r_max
          · have h1 : e0 ≤ e0 * ctx.vP i ctx.g0 := Nat.le_mul_of_pos_right e0 hg1
            omega
          · have h1 : e0 ≤ e0 * ctx.vP i ctx.g0 := Nat.le_mul_of_pos_right e0 hg1
            omega
        calc min (ctx.vP i h) r_max * ctx.w i
            ≤ (e0 * ctx.vP i ctx.g0 + min (ctx.vP i h_rest) r_rem) * ctx.w i :=
              Nat.mul_le_mul_right _ hmin_le
          _ = e0 * (ctx.vP i ctx.g0 * ctx.w i) + min (ctx.vP i h_rest) r_rem * ctx.w i := by ring
      have hg0_sum : EX_DEN * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) ≤ (EX_DEN + ex_num) * ctx.M := by
        have hdecomp : ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i =
            ctx.M + ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i := by
          dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hg1 : 1 ≤ ctx.vP i ctx.g0 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
          zify [hg1]; ring
        rw [hdecomp, mul_add]
        calc EX_DEN * ctx.M + EX_DEN * ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i
            ≤ EX_DEN * ctx.M + ex_num * ctx.M := Nat.add_le_add_left hex _
          _ = (EX_DEN + ex_num) * ctx.M := by ring
      calc 4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i)
          ≤ 4 * EX_DEN * (e0 * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
              ∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) := Nat.mul_le_mul_left _ hterm
        _ = 4 * e0 * (EX_DEN * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i)) +
              4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) := by ring
        _ ≤ 4 * e0 * ((EX_DEN + ex_num) * ctx.M) +
              4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hg0_sum) _
        _ = sub * ctx.M + 4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) := by
            dsimp [sub]; ring
    -- Show `4 * EX_DEN * (∑ i ∈ T, min (vP i h_rest) r_rem * w i) < rem4E * M` from `hkill`!
    have hrem_lt : 4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) < rem4E * ctx.M := by
      rcases hkill with hrj0 | htail | hba | ⟨k, hk14, hsl⟩
      · have h0 : ∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have : (shape4 h_rest).j = 0 := by omega
          simp [ctx.vP_eq_zero_of_j_eq_zero hi hr0 this]
        rw [h0, mul_zero]; exact Nat.mul_pos (by omega) hM_pos
      · have htb := tailCapSum_bound ctx (B := rb) (J := rj) (T_b := rt) (r_max := r_rem)
          hWlo hM hr0 (by omega) (by omega) (by omega)
        have hmul : 4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) * MA_u <
            rem4E * ctx.M * MA_u := by
          calc 4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) * MA_u
              = 4 * EX_DEN * ((∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) * MA_u) := by ring
            _ ≤ 4 * EX_DEN * (tailCapSum MA_u rb rj rt (min (2 * rj) r_rem) * ctx.M) :=
                Nat.mul_le_mul_left _ htb
            _ = (4 * EX_DEN * tailCapSum MA_u rb rj rt (min (2 * rj) r_rem)) * ctx.M := by ring
            _ < (rem4E * MA_u) * ctx.M := Nat.mul_lt_mul_of_pos_right htail hM_pos
            _ = rem4E * ctx.M * MA_u := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      · have hrel : IsRelPrime ctx.g0 h_rest := isRelPrime_of_irreducible_not_dvd ctx.hg0_irred hndiv
        have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) (by omega)
        have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
        have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
          hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 h_rest ctx.hg0_irred.ne_zero hr0 hrel
        have hsum_le : ∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i ≤
            ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i h_rest * ctx.w i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hg1 : 1 ≤ ctx.vP i ctx.g0 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
          calc min (ctx.vP i h_rest) r_rem * ctx.w i
              ≤ 1 * ctx.vP i h_rest * ctx.w i := by rw [one_mul]; exact Nat.mul_le_mul_right _ (min_le_left _ _)
            _ ≤ ctx.vP i ctx.g0 * ctx.vP i h_rest * ctx.w i :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg1)
        have heval : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 h_rest)) ≤ evalBALin wG0 rb rj rt := by
          have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
            ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
             hjhi.trans (le_max_left _ _), hthi⟩
          have h1 : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 h_rest)) ≤
              B_A g0B (chShape (shape4 h_rest)) g0B := by
            rw [B_A_symm]
            exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hch_g0
          have h2 : B_A g0B (chShape (shape4 h_rest)) g0B = evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t :=
            evalBALin_wG0_eq hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j h_rest)
          have h3 : evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t ≤
              evalBALin wG0 rb rj rt := by
            unfold evalBALin
            have hmax : max (shape4 h_rest).b (shape4 h_rest).j ≤ max rb rj := max_le_max (by omega) (by omega)
            exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hmax)
              (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))
          exact h1.trans (h2.le.trans h3)
        have h1920 : 1920 * (4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i)) <
            1920 * (rem4E * ctx.M) := by
          calc 1920 * (4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i))
              = (1920 * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i)) * (4 * EX_DEN) := by ring
            _ ≤ evalBALin wG0 rb rj rt * (4 * EX_DEN) :=
                Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans heval))
            _ < rem4E * (1920 * MA_u * CAP_UNIT) := hba
            _ = 1920 * (rem4E * (MA_u * CAP_UNIT)) := by ring
            _ ≤ 1920 * (rem4E * ctx.M) := Nat.mul_le_mul_left 1920 (Nat.mul_le_mul_left rem4E hM)
        exact Nat.lt_of_mul_lt_mul_left h1920
      · have hal := halpha h_rest hr0 hndiv (by omega) k hk14
        have hsum_le : ∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i ≤
            ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (min_le_left _ _)
        have hsl_mono := slopeVal_mono k (b₁ := (shape4 h_rest).b) (b₂ := rb)
          (j₁ := (shape4 h_rest).j) (j₂ := rj) (t₁ := (shape4 h_rest).t) (t₂ := rt)
          (by omega) (by omega) (by omega)
        have hsc : SCALE_A * (4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i)) <
            SCALE_A * (rem4E * ctx.M) := by
          calc SCALE_A * (4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i))
              = (4 * EX_DEN) * (SCALE_A * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i)) := by ring
            _ ≤ (4 * EX_DEN) * (alpha_N[k]! * slopeVal k (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t * ctx.M) :=
                Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left SCALE_A hsum_le).trans hal)
            _ ≤ ((4 * EX_DEN) * alpha_N[k]! * slopeVal k rb rj rt) * ctx.M := by
                have h1 : alpha_N[k]! * slopeVal k (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t ≤
                    alpha_N[k]! * slopeVal k rb rj rt := Nat.mul_le_mul_left _ hsl_mono
                calc (4 * EX_DEN) * (alpha_N[k]! * slopeVal k (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t * ctx.M)
                    = (4 * EX_DEN) * (alpha_N[k]! * slopeVal k (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t) * ctx.M := by ring
                  _ ≤ (4 * EX_DEN) * (alpha_N[k]! * slopeVal k rb rj rt) * ctx.M :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
                  _ = ((4 * EX_DEN) * alpha_N[k]! * slopeVal k rb rj rt) * ctx.M := by ring
            _ < (rem4E * SCALE_A) * ctx.M := Nat.mul_lt_mul_of_pos_right hsl hM_pos
            _ = SCALE_A * (rem4E * ctx.M) := by ring
        exact Nat.lt_of_mul_lt_mul_left hsc
    have hfinal : EX_DEN * (4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i)) <
        EX_DEN * (s_lo * ctx.M) := by
      calc EX_DEN * (4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i))
          = 4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) := by ring
        _ ≤ sub * ctx.M + 4 * EX_DEN * (∑ i ∈ ctx.T, min (ctx.vP i h_rest) r_rem * ctx.w i) := hsplit
        _ < sub * ctx.M + rem4E * ctx.M := Nat.add_lt_add_left hrem_lt _
        _ = (sub + rem4E) * ctx.M := by ring
        _ = (s_lo * EX_DEN) * ctx.M := by rw [show sub + rem4E = s_lo * EX_DEN by dsimp [rem4E]; omega]
        _ = EX_DEN * (s_lo * ctx.M) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfinal

theorem checkHStream24k_sound
    {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo)
    (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    {r dim2 card2 B2b B2j B2t : ℕ}
    (_hr3 : 3 ≤ r) (hdim2 : 2 ≤ dim2)
    (hcard2 : card2 = ambCount24000 B2b B2j B2t)
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    {U : Submodule k (MvPolynomial (Fin 4) k)}
    (hU_dim : dim2 ≤ Module.finrank k U)
    (hU_mem : ∀ q ∈ U, h * q ∈ jetBoxSubmodule24k k B2b B2j B2t ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r)
    (hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q') :
    ∀ fuel s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest,
      checkHStream24k b_lo j_lo t_lo W_lo (capW8000 W_lo) ex_num
        (mkBAGram (g0Box b_hi j_hi t_hi))
        (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
          (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
        alpha_N r dim2 card2 B2b B2j B2t ((r * W_lo + 1) / 2)
        s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel ws = some rest →
      s_lo * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) →
      4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M →
      hb_lo ≤ (shape4 h).b → (shape4 h).b ≤ hb_hi →
      hj_lo ≤ (shape4 h).j → (shape4 h).j ≤ hj_hi →
      ht_lo ≤ (shape4 h).t → (shape4 h).t ≤ ht_hi → ht_hi ≤ B2t →
      False := by
  set MA_u := capW8000 W_lo
  set g0B := g0Box b_hi j_hi t_hi
  set G := mkBAGram g0B
  set wG0 := baLinWeights G g0B.b g0B.j g0B.t
  set W_r_need := (r * W_lo + 1) / 2
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by
    have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide)
    omega
  have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) (by omega)
  have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
  -- Shape bound on `h` from `U ≠ ⊥`: `h` lies inside `(B2b, B2j, B2t)`!
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hU_dim; omega
  have hU_has_nz : ∃ q ∈ U, q ≠ 0 := by
    by_contra hno; push Not at hno
    exact hU_ne_bot (eq_bot_iff.mpr hno)
  have hh_in_B2 : (shape4 h).b ≤ B2b ∧ (shape4 h).j ≤ B2j ∧ (shape4 h).t ≤ B2t := by
    obtain ⟨q0, hq0U, hq0_ne⟩ := hU_has_nz
    have hhq := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 B2b B2j B2t (hU_mem q0 hq0U).1)
    have hsm := shape4_mul_eq hh0 hq0_ne
    have h1 : (shape4 (h * q0)).b = (shape4 h).b + (shape4 q0).b := hsm.1
    have h2 : (shape4 (h * q0)).j = (shape4 h).j + (shape4 q0).j := hsm.2.1
    have h3 : (shape4 (h * q0)).t = (shape4 h).t + (shape4 q0).t := hsm.2.2
    omega
  -- `U` is finite-dimensional (injects into `jetBoxSubmodule24k k B2b B2j B2t` via `q ↦ h * q`)
  have hW2_le : U.map (LinearMap.mulLeft k h) ≤ jetBoxSubmodule24k k B2b B2j B2t := by
    rintro _ ⟨q, hqU, rfl⟩; exact (hU_mem q hqU).1
  have hmul_inj : Function.Injective (LinearMap.mulLeft k h) := fun a b hab =>
    mul_left_cancel₀ hh0 hab
  have hfin_W2_eq : Module.finrank k (U.map (LinearMap.mulLeft k h)) = Module.finrank k U :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (LinearMap.mulLeft k h) hmul_inj U).symm
  have hU_dim_le_card2 : Module.finrank k U ≤ card2 := by
    have : Module.Finite k (jetBoxSubmodule24k k B2b B2j B2t) := jetBoxSubmodule24k_finite _ _ _
    rw [← hfin_W2_eq, hcard2, ← jetBoxSubmodule24k_finrank (k := k)]
    exact Submodule.finrank_mono hW2_le
  -- Induct on `fuel`!
  intro fuel
  induction fuel with
  | zero =>
    intro s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest hchk
    dsimp only [checkHStream24k] at hchk; cases hchk
  | succ f ih =>
    intro s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest hchk
      hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
    cases ws with
    | nil => dsimp only [checkHStream24k] at hchk; cases hchk
    | cons w tail =>
      unfold checkHStream24k at hchk
      dsimp only at hchk
      set tag := w &&& 63
      -- Helper: for any `q ∈ U, q ≠ 0`, `shape4 q ≤ (B2b - hb_lo, B2j - hj_lo, B2t - ht_lo)`
      have hq_shape : ∀ q ∈ U, q ≠ 0 →
          (shape4 q).b ≤ B2b - hb_lo ∧ (shape4 q).j ≤ B2j - hj_lo ∧ (shape4 q).t ≤ B2t - ht_lo := by
        intro q hqU hq0
        have hhq := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 B2b B2j B2t (hU_mem q hqU).1)
        have hsm := shape4_mul_eq hh0 hq0
        have h1 : (shape4 (h * q)).b = (shape4 h).b + (shape4 q).b := hsm.1
        have h2 : (shape4 (h * q)).j = (shape4 h).j + (shape4 q).j := hsm.2.1
        have h3 : (shape4 (h * q)).t = (shape4 h).t + (shape4 q).t := hsm.2.2
        omega
      -- Helper: `U ≤ jetSubmoduleShift24k k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo`
      have hU_le_shift : U ≤ jetSubmoduleShift24k k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo :=
        submodule_le_jetSubmoduleShift24k_of_mul_mem hh0 hhb_lo hhj_lo hht_lo (fun q hqU => (hU_mem q hqU).1)
      -- Helper: `rem_s * M ≤ 4 * ∑ (r - min (vP i h) r) * w i`
      have hrem_lb : (if 4 * r ≤ s_hi then 0 else 4 * r - s_hi) * ctx.M ≤
          4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) := by
        split_ifs with h4r
        · simp
        · have hadd : (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) +
              (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) = r * ctx.M := by
            rw [← Finset.sum_add_distrib]
            dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← add_mul, Nat.sub_add_cancel (min_le_right _ _)]
          rw [Nat.sub_mul]
          have : 4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) +
              4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) = 4 * r * ctx.M := by
            rw [← mul_add, hadd]; ring
          omega
      -- Helper: for `q ∈ U, q ≠ 0` and `i ∈ T`, `r - min (vP i h) r ≤ vP i q`
      have hq_vP : ∀ q ∈ U, q ≠ 0 → ∀ i ∈ ctx.T, r - min (ctx.vP i h) r ≤ ctx.vP i q := by
        intro q hqU hq0 i hi
        have hmem := (hU_mem q hqU).2 i hi
        have hge := ctx.vP_ge_of_mem_symPow i hi r (h * q) (mul_ne_zero hh0 hq0) hmem
        rw [ctx.vP_mul i hi h q hh0 hq0] at hge
        omega
      -- Branch on `tag`!
      by_cases htag0 : (tag == 0 || tag == 40) = true
      · -- tag == 0 or 40: split on `s`!
        rw [ite_eq_left htag0] at hchk
        set sm := if tag == 40 then (s_lo + s_hi) / 2 else w >>> 6
        by_cases hsm0 : (sm == 0) = true
        · rw [ite_eq_left hsm0] at hchk
          by_cases hsp1 : (s_lo == 0 && 1 < s_hi && hj_lo == 0) = true
          · rw [ite_eq_left hsp1] at hchk
            cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
              r dim2 card2 B2b B2j B2t W_r_need 0 1 0 B2b 0 B2j 0 B2t f tail with
            | none => rw [hleft] at hchk; cases hchk
            | some rest1 =>
              rw [hleft] at hchk
              by_cases hle1 : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 1 * ctx.M
              · exact ih 0 1 0 B2b 0 B2j 0 B2t tail rest1 hleft
                  (by simp) hle1 (Nat.zero_le _) hh_in_B2.1
                  (Nat.zero_le _) hh_in_B2.2.1 (Nat.zero_le _) hh_in_B2.2.2 le_rfl
              · have hsum_pos : 0 < ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by omega
                have hne0 : ∃ i0 ∈ ctx.T, ctx.vP i0 h ≠ 0 := by
                  by_contra hall0; push Not at hall0
                  have : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i = 0 :=
                    Finset.sum_eq_zero fun i hi => by simp [hall0 i hi]
                  omega
                obtain ⟨i0, hi0, hvne⟩ := hne0
                have hhP : h ∈ ctx.P i0 := by
                  by_contra hnm; exact hvne (ctx.vP_zero_of_not_mem i0 hi0 h hnm)
                have ⟨hj2, hb1⟩ := ctx.hnoncyl i0 hi0 h hhP hh0
                exact ih 1 s_hi (max 1 hb_lo) hb_hi (max 2 hj_lo) hj_hi ht_lo ht_hi rest1 rest hchk
                  (by omega) hs_hi (max_le hb1 hhb_lo) hhb_hi (max_le hj2 hhj_lo) hhj_hi hht_lo hht_hi hht_hi_B2
          · rw [ite_eq_right hsp1] at hchk
            by_cases hsp2 : (s_lo == 0 && 1 < s_hi) = true
            · rw [ite_eq_left hsp2] at hchk
              cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
                r dim2 card2 B2b B2j B2t W_r_need 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi f tail with
              | none => rw [hleft] at hchk; cases hchk
              | some rest1 =>
                rw [hleft] at hchk
                by_cases hle : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 1 * ctx.M
                · exact ih 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                    (by simp) hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
                · exact ih 1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                    (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · rw [ite_eq_right hsp2] at hchk; cases hchk
        · rw [ite_eq_right hsm0] at hchk
          by_cases hsp3 : (s_lo < sm && sm < s_hi) = true
          · rw [ite_eq_left hsp3] at hchk
            cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
              r dim2 card2 B2b B2j B2t W_r_need s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi f tail with
            | none => rw [hleft] at hchk; cases hchk
            | some rest1 =>
              rw [hleft] at hchk
              by_cases hle : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ sm * ctx.M
              · exact ih s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                  hs_lo hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
              · exact ih sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                  (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
          · rw [ite_eq_right hsp3] at hchk; cases hchk
      rw [ite_eq_right htag0] at hchk
      by_cases htag1 : (tag == 1 || tag == 41) = true
      · -- tag == 1 or 41: split b at bm
        rw [ite_eq_left htag1] at hchk
        set bm := if tag == 41 then (hb_lo + hb_hi) / 2 else w >>> 6
        by_cases hbm : (hb_lo ≤ bm && bm < hb_hi) = true
        · rw [ite_eq_left hbm] at hchk
          cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
            r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).b ≤ bm
            · exact ih s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                hs_lo hs_hi hhb_lo hle hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                hs_lo hs_hi (by omega) hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [ite_eq_right hbm] at hchk; cases hchk
      rw [ite_eq_right htag1] at hchk
      by_cases htag2 : (tag == 2 || tag == 42) = true
      · -- tag == 2 or 42: split j at jm
        rw [ite_eq_left htag2] at hchk
        set jm := if tag == 42 then (hj_lo + hj_hi) / 2 else w >>> 6
        by_cases hjm : (hj_lo ≤ jm && jm < hj_hi) = true
        · rw [ite_eq_left hjm] at hchk
          cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
            r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).j ≤ jm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi tail rest1 hleft
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hle hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi rest1 rest hchk
                hs_lo hs_hi hhb_lo hhb_hi (by omega) hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [ite_eq_right hjm] at hchk; cases hchk
      rw [ite_eq_right htag2] at hchk
      by_cases htag3 : (tag == 3 || tag == 43) = true
      · -- tag == 3 or 43: split t at tm
        rw [ite_eq_left htag3] at hchk
        set tm := if tag == 43 then (ht_lo + ht_hi) / 2 else w >>> 6
        by_cases htm : (ht_lo ≤ tm && tm < ht_hi) = true
        · rw [ite_eq_left htm] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htm
          cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
            r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).t ≤ tm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm tail rest1 hleft
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hle (by omega)
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi rest1 rest hchk
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi (by omega) hht_hi hht_hi_B2
        · rw [ite_eq_right htm] at hchk; cases hchk
      rw [ite_eq_right htag3] at hchk
      by_cases htag10 : (tag == 10) = true
      · -- tag == 10: geometry / empty kill
        rw [ite_eq_left htag10] at hchk
        by_cases hgeo : (hj_hi < 3 * ht_lo || 2 * hb_hi + ht_hi < hj_lo || hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo) = true
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hgeo
          have h3t := shape4_three_t_le_j h
          have h2b := shape4_j_le_two_b_add_t h
          omega
        · rw [ite_eq_right hgeo] at hchk; cases hchk
      rw [ite_eq_right htag10] at hchk
      by_cases htag11 : (tag == 11) = true
      · -- tag == 11: !canFitN on h
        rw [ite_eq_left htag11] at hchk
        by_cases hcf : (0 < s_lo && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N hb_hi hj_hi ht_hi s_lo r)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcf
          have hlt := canFitN_sound24k ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo hM (hht_hi_B2.trans hB2t) hex halpha hcf.2
            hh0 hhb_hi hhj_hi hht_hi
          omega
        · rw [ite_eq_right hcf] at hchk; cases hchk
      rw [ite_eq_right htag11] at hchk
      · -- Tags 12, 13, 14..27, 30, 31, 32
        set rb := B2b - hb_lo
        set rj := B2j - hj_lo
        set rt := B2t - ht_lo
        set rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
        have hU_dim_le_rc : Module.finrank k U ≤ rc := by
          dsimp only [rc]
          split_ifs
          · exact hU_dim_le_card2
          · have : Module.Finite k (jetSubmoduleShift24k k rb rj rt hb_lo) := jetSubmoduleShift24k_finite _ _ _ _
            exact (Submodule.finrank_mono hU_le_shift).trans (jetSubmoduleShift24k_finrank_le _ _ _ _)
        by_cases htag12 : (tag == 12) = true
        · -- tag == 12: rc < dim2
          rw [ite_eq_left htag12] at hchk
          by_cases hrc : rc < dim2
          · omega
          · rw [ite_eq_right hrc] at hchk; cases hchk
        · rw [ite_eq_right htag12] at hchk
          by_cases htag37 : (tag == 37) = true
          · -- tag == 37: 3-disjoint-strip linear `dim(U) < dim2` + pure-`ℕ` `wG0` Farkas kill!
            rw [ite_eq_left htag37] at hchk
            by_cases h37 : (0 < s_lo && hb_lo ≤ hb_hi && hj_lo ≤ hj_hi && ht_lo ≤ ht_hi &&
                hb_hi ≤ B2b && hj_hi ≤ B2j && ht_hi ≤ B2t &&
                checkTag37_24k b_lo j_lo t_lo MA_u ex_num wG0 dim2 B2b B2j B2t s_lo
                  hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc ((w >>> 11) &&& 3)) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h37
              obtain ⟨⟨⟨⟨⟨⟨⟨hs_pos, _⟩, _⟩, _⟩, hhb_B2⟩, hhj_B2⟩, hht_B2⟩, hchk37⟩ := h37
              have hrc_eq : rc = ambCount24000_ub4_shift rb rj rt hb_lo := by
                dsimp only [rc]
                have hne0 : (s_lo == 0) = false := beq_false_of_ne (by omega)
                rw [hne0]; simp
              unfold checkTag37_24k at hchk37
              by_cases hrc_lt : rc < dim2
              · omega
              · rw [ite_eq_right hrc_lt] at hchk37
                set sl := cutSlopes24k B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
                set Db := hb_hi - hb_lo; set Dj := hj_hi - hj_lo; set Dt := ht_hi - ht_lo
                set db := (shape4 h).b - hb_lo; set dj := (shape4 h).j - hj_lo; set dt := (shape4 h).t - ht_lo
                set E4 := 4 * (EX_DEN + ex_num)
                set MA1920 := 1920 * MA_u * CAP_UNIT
                set wg0_g := wG0.1 * min b_lo j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
                set Cs := min ((EX_DEN + ex_num) * MA1920) (EX_DEN * wg0_g)
                set baseA := wG0.1 * hb_lo + wG0.2.1 * hj_lo + wG0.2.2 * ht_lo
                set fk := (w >>> 11) &&& 3
                -- Step 1: Prove `s_lo * Cs ≤ E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t`
                have hlin_h : s_lo * Cs ≤ E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t := by
                  obtain ⟨e0, h_rest, hr0, hndiv, hheq⟩ := exists_pow_mul_not_dvd (ht_lo_pos.trans htlo) h hh0
                  have hsm := shape4_mul_eq (pow_ne_zero e0 ctx.hg0_irred.ne_zero) hr0
                  have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e0
                  have hhb_eq : (shape4 h).b = e0 * (shape4 ctx.g0).b + (shape4 h_rest).b := by rw [hheq, hsm.1, hsp.1]
                  have hhj_eq : (shape4 h).j = e0 * (shape4 ctx.g0).j + (shape4 h_rest).j := by rw [hheq, hsm.2.1, hsp.2.1]
                  have hht_eq : (shape4 h).t = e0 * (shape4 ctx.g0).t + (shape4 h_rest).t := by rw [hheq, hsm.2.2, hsp.2.2]
                  have heval_split : e0 * wg0_g + evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t ≤
                      evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t := by
                    unfold evalBALin
                    have hmax_le : e0 * min b_lo j_lo + max (shape4 h_rest).b (shape4 h_rest).j ≤
                        max (shape4 h).b (shape4 h).j := by
                      rw [hhb_eq, hhj_eq]
                      have h1 : e0 * min b_lo j_lo ≤ e0 * (shape4 ctx.g0).b :=
                        Nat.mul_le_mul_left e0 ((min_le_left _ _).trans hblo)
                      have h2 : e0 * min b_lo j_lo ≤ e0 * (shape4 ctx.g0).j :=
                        Nat.mul_le_mul_left e0 ((min_le_right _ _).trans hjlo)
                      omega
                    have h1 := Nat.mul_le_mul_left wG0.1 hmax_le
                    have h2 : wG0.2.1 * (e0 * j_lo + (shape4 h_rest).j) ≤ wG0.2.1 * (shape4 h).j := by
                      rw [hhj_eq]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left e0 hjlo) _)
                    have h3 : wG0.2.2 * (e0 * t_lo + (shape4 h_rest).t) ≤ wG0.2.2 * (shape4 h).t := by
                      rw [hht_eq]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left e0 htlo) _)
                    dsimp only [wg0_g]; linarith
                  have hsum_split : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i ≤
                      e0 * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
                      ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hvh : ctx.vP i h = e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest := by
                      rw [hheq, ctx.vP_mul i hi _ _ (pow_ne_zero e0 ctx.hg0_irred.ne_zero) hr0, ctx.vP_pow hi ctx.hg0_irred.ne_zero e0]
                    have hle : min (ctx.vP i h) r ≤ e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest := by
                      rw [← hvh]; exact min_le_left _ _
                    calc min (ctx.vP i h) r * ctx.w i ≤ (e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest) * ctx.w i :=
                          Nat.mul_le_mul_right _ hle
                      _ = e0 * (ctx.vP i ctx.g0 * ctx.w i) + ctx.vP i h_rest * ctx.w i := by ring
                  have hg0_sum : EX_DEN * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) ≤ (EX_DEN + ex_num) * ctx.M := by
                    have hdecomp : ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i =
                        ctx.M + ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i := by
                      dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun i hi => ?_
                      have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
                      zify [hg1]; ring
                    rw [hdecomp, mul_add]
                    calc EX_DEN * ctx.M + EX_DEN * ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i
                        ≤ EX_DEN * ctx.M + ex_num * ctx.M := Nat.add_le_add_left hex _
                      _ = (EX_DEN + ex_num) * ctx.M := by ring
                  have hrest_ba : 1920 * (∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i) ≤
                      evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t := by
                    have hrel := isRelPrime_of_irreducible_not_dvd ctx.hg0_irred hndiv
                    have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
                      hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 h_rest ctx.hg0_irred.ne_zero hr0 hrel
                    have hsum_le : ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i ≤
                        ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i h_rest * ctx.w i :=
                      Finset.sum_le_sum fun i hi => by
                        have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
                        calc ctx.vP i h_rest * ctx.w i = 1 * ctx.vP i h_rest * ctx.w i := by ring
                          _ ≤ ctx.vP i ctx.g0 * ctx.vP i h_rest * ctx.w i :=
                              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg1)
                    have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
                      ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
                       hjhi.trans (le_max_left _ _), hthi⟩
                    have h1 : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 h_rest)) ≤ B_A g0B (chShape (shape4 h_rest)) g0B := by
                      rw [B_A_symm]
                      exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hch_g0
                    have h2 := evalBALin_wG0_eq hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j h_rest)
                    exact (Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans (h1.trans h2.le))
                  have hCs1 : Cs ≤ (EX_DEN + ex_num) * (1920 * ctx.M) :=
                    (min_le_left _ _).trans (Nat.mul_le_mul_left _ (by
                      calc MA1920 = 1920 * (MA_u * CAP_UNIT) := by dsimp [MA1920]; ring
                        _ ≤ 1920 * ctx.M := Nat.mul_le_mul_left 1920 hM))
                  have hCs2 : Cs ≤ EX_DEN * wg0_g := min_le_right _ _
                  have hmul : (1920 * EX_DEN * ctx.M) * (s_lo * Cs) ≤
                      (1920 * EX_DEN * ctx.M) * (E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t) := by
                    calc (1920 * EX_DEN * ctx.M) * (s_lo * Cs)
                        = 1920 * EX_DEN * Cs * (s_lo * ctx.M) := by ring
                      _ ≤ 1920 * EX_DEN * Cs * (4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)) :=
                          Nat.mul_le_mul_left _ hs_lo
                      _ ≤ 1920 * EX_DEN * Cs * (4 * (e0 * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
                            ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i)) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hsum_split)
                      _ = 4 * e0 * (1920 * Cs) * (EX_DEN * ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
                          4 * EX_DEN * Cs * (1920 * ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i) := by ring
                      _ ≤ 4 * e0 * (1920 * (EX_DEN * wg0_g)) * ((EX_DEN + ex_num) * ctx.M) +
                          4 * EX_DEN * ((EX_DEN + ex_num) * (1920 * ctx.M)) *
                            evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t :=
                          Nat.add_le_add
                            (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1920 hCs2)) hg0_sum)
                            (Nat.mul_le_mul (Nat.mul_le_mul_left _ hCs1) hrest_ba)
                      _ = (1920 * EX_DEN * ctx.M) * (E4 * (e0 * wg0_g + evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t)) := by
                          dsimp [E4]; ring
                      _ ≤ (1920 * EX_DEN * ctx.M) * (E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left E4 heval_split)
                  have hpos : 0 < 1920 * EX_DEN * ctx.M :=
                    Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) hM_pos
                  exact Nat.le_of_mul_le_mul_left hmul hpos
                -- Step 2: Apply `farkas3VerifyOne_sound` (Case A: `hj ≤ hb`, Case B: `hb < hj`)
                rcases hsl_eq : sl with ⟨mb, mj, mt⟩
                rw [hsl_eq] at hchk37
                dsimp only at hchk37
                change (if (!((decide (E4 * baseA < s_lo * Cs) &&
                    farkas3VerifyOne mb mj mt (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2)
                      (s_lo * Cs - E4 * baseA) (rc - dim2) Db Dj Dt fk))) = true then false
                  else if hb_lo < hj_hi then
                    let baseB := (wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo
                    decide (E4 * baseB < s_lo * Cs) &&
                      farkas3VerifyOne mb mj mt 0 (E4 * (wG0.1 + wG0.2.1)) (E4 * wG0.2.2)
                        (s_lo * Cs - E4 * baseB) (rc - dim2) Db Dj Dt fk
                  else true) = true at hchk37
                have hokA_t : (decide (E4 * baseA < s_lo * Cs) &&
                    farkas3VerifyOne mb mj mt (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2)
                      (s_lo * Cs - E4 * baseA) (rc - dim2) Db Dj Dt fk) = true := by
                  cases hb : (decide (E4 * baseA < s_lo * Cs) &&
                      farkas3VerifyOne mb mj mt (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2)
                        (s_lo * Cs - E4 * baseA) (rc - dim2) Db Dj Dt fk)
                  · rw [hb] at hchk37; simp at hchk37
                  · rfl
                rw [hokA_t] at hchk37
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk37
                have hstrip_gt : rc - dim2 < mb * db + mj * dj + mt * dt := by
                  by_cases hjb : (shape4 h).j ≤ (shape4 h).b
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hokA_t
                    have hevA : evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t =
                        baseA + wG0.1 * db + wG0.2.1 * dj + wG0.2.2 * dt := by
                      unfold evalBALin; rw [max_eq_left hjb]
                      have h1 : (shape4 h).b = hb_lo + db := by omega
                      have h2 : (shape4 h).j = hj_lo + dj := by omega
                      have h3 : (shape4 h).t = ht_lo + dt := by omega
                      rw [h1, h2, h3]; dsimp [baseA]; ring
                    have hlinA : s_lo * Cs - E4 * baseA ≤ (E4 * wG0.1) * db + (E4 * wG0.2.1) * dj + (E4 * wG0.2.2) * dt := by
                      rw [hevA] at hlin_h
                      have : E4 * (baseA + wG0.1 * db + wG0.2.1 * dj + wG0.2.2 * dt) =
                          E4 * baseA + ((E4 * wG0.1) * db + (E4 * wG0.2.1) * dj + (E4 * wG0.2.2) * dt) := by ring
                      omega
                    exact farkas3VerifyOne_sound (by omega) (by omega) (by omega) hlinA hokA_t.2
                  · have hlt_hj : hb_lo < hj_hi := by omega
                    rw [ite_eq_left hlt_hj] at hchk37
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk37
                    set baseB := (wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo
                    have hevB : evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t =
                        baseB + (wG0.1 + wG0.2.1) * dj + wG0.2.2 * dt := by
                      unfold evalBALin; rw [max_eq_right (by omega : (shape4 h).b ≤ (shape4 h).j)]
                      have h2 : (shape4 h).j = hj_lo + dj := by omega
                      have h3 : (shape4 h).t = ht_lo + dt := by omega
                      rw [h2, h3]; dsimp [baseB]; ring
                    have hlinB : s_lo * Cs - E4 * baseB ≤ 0 * db + (E4 * (wG0.1 + wG0.2.1)) * dj + (E4 * wG0.2.2) * dt := by
                      rw [hevB] at hlin_h
                      have : E4 * (baseB + (wG0.1 + wG0.2.1) * dj + wG0.2.2 * dt) =
                          E4 * baseB + (0 * db + (E4 * (wG0.1 + wG0.2.1)) * dj + (E4 * wG0.2.2) * dt) := by ring
                      omega
                    exact farkas3VerifyOne_sound (by omega) (by omega) (by omega) hlinB hchk37.2
                -- Step 3: `dim U ≤ #(S_h) ≤ rc - (sl.1*db + sl.2.1*dj + sl.2.2*dt) < dim2`, contradiction!
                have hU_le_h : U ≤ jetSubmoduleShift24k k (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b :=
                  submodule_le_jetSubmoduleShift24k_of_mul_mem hh0 le_rfl le_rfl le_rfl (fun q hqU => (hU_mem q hqU).1)
                have hU_card : Module.finrank k U ≤
                    (jetExponentsShift24000_finite (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b).toFinset.card := by
                  have : Module.Finite k (jetSubmoduleShift24k k (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b) :=
                    jetSubmoduleShift24k_finite _ _ _ _
                  have h1 := Submodule.finrank_mono hU_le_h
                  have heq : jetExponentsShift24000 (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b =
                      ((jetExponentsShift24000_finite (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b).toFinset : Set JetExp) := by
                    ext m; simp
                  unfold jetSubmoduleShift24k at h1
                  rwa [heq, MvPolynomial.finrank_restrictSupport_finset] at h1
                have hstrips := card_jetExponentsShift24000_sub_strips_le hB2b hB2j hB2t
                  hhb_lo hhb_hi hhb_B2 hhj_lo hhj_hi hhj_B2 hht_lo hht_hi hht_B2
                have hsl_val : cutSlopes24k B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi = (mb, mj, mt) := hsl_eq
                rw [hsl_val, ← hrc_eq] at hstrips
                dsimp only at hstrips
                dsimp only [db, dj, dt] at hstrip_gt
                omega
            · rw [ite_eq_right h37] at hchk; cases hchk
          rw [ite_eq_right htag37] at hchk
          set rem_s := if 4 * r ≤ s_hi then 0 else 4 * r - s_hi
          -- Pick a nonzero `q_nc ∈ U` with `¬ (ctx.g0 ∣ q_nc)` for tags 13 and 14..27
          have hq_not_g0 : ∃ q ∈ U, q ≠ 0 ∧ ¬ (ctx.g0 ∣ q) := by
            obtain ⟨q1, hq1U, hq10⟩ := hU_has_nz
            obtain ⟨q2, hq2U, hq20, hrel⟩ := hU_coprime q1 hq1U hq10
            by_cases h1 : ctx.g0 ∣ q1
            · refine ⟨q2, hq2U, hq20, fun h2 => ?_⟩
              exact ctx.hg0_irred.not_isUnit (hrel h1 h2)
            · exact ⟨q1, hq1U, hq10, h1⟩
          by_cases htag13 : (tag == 13) = true
          · -- tag == 13: rem_s > 0 && (rj == 0 || evalBALin wG0 rb rj rt * 4 < rem_s * MA1920)
            rw [ite_eq_left htag13] at hchk
            by_cases h13 : (0 < rem_s && (rj == 0 || evalBALin wG0 rb rj rt * 4 < rem_s * (1920 * MA_u * CAP_UNIT))) = true
            · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h13
              obtain ⟨q, hqU, hq0, hndiv⟩ := hq_not_g0
              obtain ⟨hqb, hqj, hqt⟩ := hq_shape q hqU hq0
              have hq_sum_lb : rem_s * ctx.M ≤ 4 * (∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) :=
                hrem_lb.trans (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun i hi =>
                  Nat.mul_le_mul_right _ (hq_vP q hqU hq0 i hi)))
              rcases h13.2 with hrj0 | hba
              · have h0 : ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i = 0 :=
                  Finset.sum_eq_zero fun i hi => by
                    simp [ctx.vP_eq_zero_of_j_eq_zero hi hq0 (by omega)]
                have hpos : 0 < rem_s * ctx.M := Nat.mul_pos h13.1 hM_pos
                omega
              · have hrel := isRelPrime_of_irreducible_not_dvd ctx.hg0_irred hndiv
                have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
                  hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 q ctx.hg0_irred.ne_zero hq0 hrel
                have hsum_le : ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i ≤
                    ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i :=
                  Finset.sum_le_sum fun i hi => by
                    have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
                    calc ctx.vP i q * ctx.w i = 1 * ctx.vP i q * ctx.w i := by ring
                      _ ≤ ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i :=
                          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg1)
                have heval : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 q)) ≤ evalBALin wG0 rb rj rt := by
                  have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
                    ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
                     hjhi.trans (le_max_left _ _), hthi⟩
                  have h1 : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 q)) ≤ B_A g0B (chShape (shape4 q)) g0B := by
                    rw [B_A_symm]
                    exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hch_g0
                  have h2 : B_A g0B (chShape (shape4 q)) g0B = evalBALin wG0 (shape4 q).b (shape4 q).j (shape4 q).t :=
                    evalBALin_wG0_eq hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j q)
                  have h3 : evalBALin wG0 (shape4 q).b (shape4 q).j (shape4 q).t ≤ evalBALin wG0 rb rj rt := by
                    unfold evalBALin
                    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (max_le_max hqb hqj))
                      (Nat.mul_le_mul_left _ hqj)) (Nat.mul_le_mul_left _ hqt)
                  exact h1.trans (h2.le.trans h3)
                have h1920 : 1920 * (rem_s * ctx.M) < 1920 * (rem_s * ctx.M) := by
                  calc 1920 * (rem_s * ctx.M)
                      ≤ (1920 * ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) * 4 := by
                        have := Nat.mul_le_mul_left 1920 hq_sum_lb; linarith
                    _ ≤ evalBALin wG0 rb rj rt * 4 :=
                        Nat.mul_le_mul_right 4 ((Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans heval))
                    _ < rem_s * (1920 * MA_u * CAP_UNIT) := hba
                    _ = 1920 * (rem_s * (MA_u * CAP_UNIT)) := by ring
                    _ ≤ 1920 * (rem_s * ctx.M) := Nat.mul_le_mul_left 1920 (Nat.mul_le_mul_left rem_s hM)
                omega
            · rw [ite_eq_right h13] at hchk; cases hchk
          rw [ite_eq_right htag13] at hchk
          by_cases htag14 : (14 ≤ tag && tag < 28) = true
          · -- tags 14..27: rem_s > 0 && 4 * alpha_N[k]! * slopeVal k rb rj rt < rem_s * SCALE_A
            rw [ite_eq_left htag14] at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htag14
            by_cases h14 : (0 < rem_s && 4 * alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt < rem_s * SCALE_A) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h14
              obtain ⟨q, hqU, hq0, hndiv⟩ := hq_not_g0
              obtain ⟨hqb, hqj, hqt⟩ := hq_shape q hqU hq0
              have hq_sum_lb : rem_s * ctx.M ≤ 4 * (∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) :=
                hrem_lb.trans (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun i hi =>
                  Nat.mul_le_mul_right _ (hq_vP q hqU hq0 i hi)))
              have hal := halpha q hq0 hndiv (show (shape4 q).t ≤ 4320 by have : T_MAX24000 = 4320 := rfl; omega) (tag - 14) (by omega)
              have hsl := slopeVal_mono (tag - 14) hqb hqj hqt
              have hsc : SCALE_A * (rem_s * ctx.M) < SCALE_A * (rem_s * ctx.M) := by
                calc SCALE_A * (rem_s * ctx.M)
                    ≤ 4 * (SCALE_A * ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) := by
                      have := Nat.mul_le_mul_left SCALE_A hq_sum_lb; linarith
                  _ ≤ 4 * (alpha_N[tag - 14]! * slopeVal (tag - 14) (shape4 q).b (shape4 q).j (shape4 q).t * ctx.M) :=
                      Nat.mul_le_mul_left 4 hal
                  _ ≤ (4 * alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt) * ctx.M := by
                      have h1 : alpha_N[tag - 14]! * slopeVal (tag - 14) (shape4 q).b (shape4 q).j (shape4 q).t ≤
                          alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt := Nat.mul_le_mul_left _ hsl
                      calc 4 * (alpha_N[tag - 14]! * slopeVal (tag - 14) (shape4 q).b (shape4 q).j (shape4 q).t * ctx.M)
                          = 4 * (alpha_N[tag - 14]! * slopeVal (tag - 14) (shape4 q).b (shape4 q).j (shape4 q).t) * ctx.M := by ring
                        _ ≤ 4 * (alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt) * ctx.M :=
                            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h1)
                        _ = (4 * alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt) * ctx.M := by ring
                  _ < (rem_s * SCALE_A) * ctx.M := Nat.mul_lt_mul_of_pos_right h14.2 hM_pos
                  _ = SCALE_A * (rem_s * ctx.M) := by ring
              omega
            · rw [ite_eq_right h14] at hchk; cases hchk
          rw [ite_eq_right htag14] at hchk
          · -- Tags 30, 31, 32, 33 (radial), 34 (grid): Grassmann witness (bs, js, ts, m)!
            set sq4M := if s_lo == 0 && hj_lo == 0 then ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4
                        else greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi
            set limBez := sq4M * 480 * CAP_UNIT
            set wB2 := baLinWeights G rb rj rt
            set wit :=
              if tag == 33 then
                let shi := w >>> 6
                ((rb * shi) / 256, (rj * shi) / 256, (rt * shi) / 256)
              else if tag == 34 then
                let idx := w >>> 6
                let ti := idx / 13
                let ji := idx % 13
                let t := (rt * ti) / 10
                let jmin := 3 * t
                let j := jmin + ((rj - jmin) * ji) / 12
                let jtCost := wB2.2.1 * j + wB2.2.2 * t
                let b :=
                  if jtCost < limBez then
                    if 0 < wB2.1 then min rb ((limBez - jtCost - 1) / wB2.1) else rb
                  else 0
                (b, j, t)
              else
                ((w >>> 33) &&& 32767, (w >>> 19) &&& 16383, (w >>> 6) &&& 8191)
            set bs := wit.1
            set js := wit.2.1
            set ts := wit.2.2
            set m  := (w >>> 48) &&& 255
            by_cases hoob : (rb < bs || rj < js || rt < ts) = true
            · rw [ite_eq_left hoob] at hchk; cases hchk
            rw [ite_eq_right hoob] at hchk
            by_cases hrc_lt : rc < dim2
            · omega
            rw [ite_eq_right hrc_lt] at hchk
            by_cases hneed : ambLbFast24k bs js ts < rc - dim2 + 1
            · rw [ite_eq_left hneed] at hchk; cases hchk
            rw [ite_eq_right hneed] at hchk
            · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hoob
              obtain ⟨⟨hbs_le, hjs_le⟩, hts_le⟩ := hoob
              have hrc_ge : dim2 ≤ rc := by omega
              have hlb_ge : rc - dim2 + 1 ≤ ambLbFast24k bs js ts := by omega
              -- Grassmann intersection produces a nonzero `q1 ∈ U` with `shape4 q1 ≤ (bs, js, ts)`!
              have hq1_ex : ∃ q1 ∈ U, q1 ≠ 0 ∧ (shape4 q1).b ≤ bs ∧ (shape4 q1).j ≤ js ∧ (shape4 q1).t ≤ ts := by
                by_cases h00 : (s_lo == 0 && hj_lo == 0) = true
                · have hrc_eq : rc = card2 := by dsimp [rc]; rw [ite_eq_left h00]
                  have hV_le : jetBoxSubmodule24k k bs js ts ≤ jetBoxSubmodule24k k B2b B2j B2t := by
                    intro f hf; rw [jetBoxSubmodule24k, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
                    intro e he; obtain ⟨h1, hb', hj', ht'⟩ := hf he
                    exact ⟨h1, hb'.trans (hbs_le.trans (Nat.sub_le _ _)),
                           hj'.trans (hjs_le.trans (Nat.sub_le _ _)),
                           ht'.trans (hts_le.trans (Nat.sub_le _ _))⟩
                  have : Module.Finite k (jetBoxSubmodule24k k B2b B2j B2t) := jetBoxSubmodule24k_finite _ _ _
                  have hgr := grassmann_inf_finrank hW2_le hV_le
                  rw [hfin_W2_eq, jetBoxSubmodule24k_finrank, jetBoxSubmodule24k_finrank, ← hcard2] at hgr
                  have hlb_bs := ambLbFast24k_le bs js ts
                  have hinf_pos : 0 < Module.finrank k ↥(U.map (LinearMap.mulLeft k h) ⊓ jetBoxSubmodule24k k bs js ts) := by omega
                  have hne_bot : U.map (LinearMap.mulLeft k h) ⊓ jetBoxSubmodule24k k bs js ts ≠ ⊥ := by
                    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
                  obtain ⟨f1, ⟨⟨q1, hq1U, rfl⟩, hf1V⟩, hf10⟩ :
                      ∃ f1 ∈ U.map (LinearMap.mulLeft k h) ⊓ jetBoxSubmodule24k k bs js ts, f1 ≠ 0 := by
                    by_contra hno; push Not at hno
                    exact hne_bot (eq_bot_iff.mpr hno)
                  have hq10 : q1 ≠ 0 := right_ne_zero_of_mul hf10
                  have hf1b := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 bs js ts hf1V)
                  have hb1 : (shape4 (h * q1)).b ≤ bs := hf1b.1
                  have hj1 : (shape4 (h * q1)).j ≤ js := hf1b.2.1
                  have ht1 : (shape4 (h * q1)).t ≤ ts := hf1b.2.2
                  have hsm := shape4_mul_eq hh0 hq10
                  have h1 : (shape4 (h * q1)).b = (shape4 h).b + (shape4 q1).b := hsm.1
                  have h2 : (shape4 (h * q1)).j = (shape4 h).j + (shape4 q1).j := hsm.2.1
                  have h3 : (shape4 (h * q1)).t = (shape4 h).t + (shape4 q1).t := hsm.2.2
                  exact ⟨q1, hq1U, hq10, by omega, by omega, by omega⟩
                · have hrc_eq : rc = ambCount24000_ub4_shift rb rj rt hb_lo := by
                    dsimp [rc]; rw [ite_eq_right h00]
                  have hV_le := jetBoxSubmodule24k_le_jetSubmoduleShift24k (k := k) (shift := hb_lo) hbs_le hjs_le hts_le
                  have : Module.Finite k (jetSubmoduleShift24k k rb rj rt hb_lo) := jetSubmoduleShift24k_finite _ _ _ _
                  have hgr := grassmann_inf_finrank hU_le_shift hV_le
                  rw [jetBoxSubmodule24k_finrank] at hgr
                  have hA_le : Module.finrank k (jetSubmoduleShift24k k rb rj rt hb_lo) ≤ rc := by
                    rw [hrc_eq]; exact jetSubmoduleShift24k_finrank_le _ _ _ _
                  have hlb_bs := ambLbFast24k_le bs js ts
                  have hinf_pos : 0 < Module.finrank k ↥(U ⊓ jetBoxSubmodule24k k bs js ts) := by omega
                  have hne_bot : U ⊓ jetBoxSubmodule24k k bs js ts ≠ ⊥ := by
                    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
                  obtain ⟨q1, ⟨hq1U, hq1V⟩, hq10⟩ : ∃ q1 ∈ U ⊓ jetBoxSubmodule24k k bs js ts, q1 ≠ 0 := by
                    by_contra hno; push Not at hno
                    exact hne_bot (eq_bot_iff.mpr hno)
                  have hq1b := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 bs js ts hq1V)
                  exact ⟨q1, hq1U, hq10, hq1b.1, hq1b.2.1, hq1b.2.2⟩
              obtain ⟨q1, hq1U, hq10, hq1b, hq1j, hq1t⟩ := hq1_ex
              by_cases htag30 : (tag == 30 || tag == 33 || tag == 34) = true
              · -- tag == 30, 33, or 34: Bézout on coprime `(q1, q2)`!
                rw [ite_eq_left htag30] at hchk
                by_cases hbez : evalBALin wB2 bs js ts < limBez
                · obtain ⟨q2, hq2U, hq20, hrel⟩ := hU_coprime q1 hq1U hq10
                  obtain ⟨hq2b, hq2j, hq2t⟩ := hq_shape q2 hq2U hq20
                  have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
                    hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 q1 q2 hq10 hq20 hrel
                  have hsum_sq : ∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i ≤
                      ∑ i ∈ ctx.T, ctx.vP i q1 * ctx.vP i q2 * ctx.w i :=
                    Finset.sum_le_sum fun i hi => by
                      have h1 := hq_vP q1 hq1U hq10 i hi
                      have h2 := hq_vP q2 hq2U hq20 i hi
                      rw [sq]
                      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
                  have hBA_le : B_A g0B (chShape (shape4 q1)) (chShape (shape4 q2)) ≤
                      evalBALin (baLinWeights G rb rj rt) bs js ts := by
                    have hq2_in : InBox (chShape (shape4 q2)) ⟨max rb rj, rj, min rt (rj / 3)⟩ := by
                      have h3t := shape4_three_t_le_j q2
                      exact ⟨max_le_max hq2b hq2j, hq2j, le_min hq2t (show (shape4 q2).t ≤ rj / 3 by omega)⟩
                    have h1 : B_A g0B (chShape (shape4 q1)) (chShape (shape4 q2)) ≤
                        B_A g0B (chShape (shape4 q1)) ⟨max rb rj, rj, min rt (rj / 3)⟩ :=
                      B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2
                        (chShape_chamber (shape4_three_t_le_j _)) hq2_in
                    have h2 := (evalBALin_eq_B_A (g0 := g0B) (p := shape4 q1) (qb := rb) (qj := rj) (qt := rt)
                      hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j q1)).symm
                    have h3 : evalBALin (baLinWeights G rb rj rt) (shape4 q1).b (shape4 q1).j (shape4 q1).t ≤
                        evalBALin (baLinWeights G rb rj rt) bs js ts := by
                      unfold evalBALin
                      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (max_le_max hq1b hq1j))
                        (Nat.mul_le_mul_left _ hq1j)) (Nat.mul_le_mul_left _ hq1t)
                    exact h1.trans (h2.le.trans h3)
                  have hsq_lb : (if s_lo == 0 && hj_lo == 0 then ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4
                      else greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi) * (480 * CAP_UNIT) ≤
                      1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by
                    split_ifs with h00
                    · by_cases h4r : 4 * r ≤ s_hi
                      · have h0 : 4 * r - s_hi = 0 := by omega
                        rw [h0]; simp
                      · have hrem_lb' : (4 * r - s_hi) * ctx.M ≤
                            4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) := by
                          simpa only [rem_s, ite_eq_right h4r] using hrem_lb
                        have hcs := nat_weighted_cauchy_schwarz ctx.T (fun i => r - min (ctx.vP i h) r) ctx.w
                        have hsqM : (4 * r - s_hi) * (4 * r - s_hi) * ctx.M ≤
                            16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by
                          have hmul : (4 * r - s_hi) * (4 * r - s_hi) * ctx.M * ctx.M ≤
                              (16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i)) * ctx.M := by
                            calc (4 * r - s_hi) * (4 * r - s_hi) * ctx.M * ctx.M
                                = ((4 * r - s_hi) * ctx.M) ^ 2 := by ring
                              _ ≤ (4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i)) ^ 2 :=
                                  Nat.pow_le_pow_left hrem_lb' 2
                              _ = 16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) ^ 2 := by ring
                              _ ≤ 16 * (ctx.M * ∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) :=
                                  Nat.mul_le_mul_left 16 (by simpa only [Subcase2bCtx.M, Subcase2bCtx.mass, sq] using hcs)
                              _ = (16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i)) * ctx.M := by ring
                          exact Nat.le_of_mul_le_mul_right hmul hM_pos
                        have hdiv4 : (((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4) * 4 ≤
                            (4 * r - s_hi) * (4 * r - s_hi) * MA_u := Nat.div_mul_le_self _ 4
                        calc (((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4) * (480 * CAP_UNIT)
                            = ((((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4) * 4) * (120 * CAP_UNIT) := by ring
                          _ ≤ ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) * (120 * CAP_UNIT) :=
                              Nat.mul_le_mul_right _ hdiv4
                          _ = 120 * ((4 * r - s_hi) * (4 * r - s_hi) * (MA_u * CAP_UNIT)) := by ring
                          _ ≤ 120 * ((4 * r - s_hi) * (4 * r - s_hi) * ctx.M) :=
                              Nat.mul_le_mul_left 120 (Nat.mul_le_mul_left _ hM)
                          _ ≤ 120 * (16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i)) :=
                              Nat.mul_le_mul_left 120 hsqM
                          _ = 1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by ring
                    · exact greedySq4M_blk_sound ctx hWlo_pos hWlo hM hh0 hhb_hi hhj_hi hht_hi hs_hi
                  have hcomb : limBez ≤ evalBALin wB2 bs js ts := by
                    have h1 : sq4M * (480 * CAP_UNIT) ≤ evalBALin wB2 bs js ts :=
                      hsq_lb.trans ((Nat.mul_le_mul_left 1920 hsum_sq).trans (hbent.trans hBA_le))
                    have hmul_eq : limBez = sq4M * (480 * CAP_UNIT) := by dsimp [limBez]; ring
                    exact hmul_eq.le.trans h1
                  exact Nat.not_lt.mpr hcomb hbez
                · rw [ite_eq_right hbez] at hchk; cases hchk
              rw [ite_eq_right htag30] at hchk
              by_cases htag31 : (tag == 31) = true
              · -- tag == 31: !canFitN on q1 with rem_s!
                rw [ite_eq_left htag31] at hchk
                by_cases h31 : (0 < rem_s && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N bs js ts rem_s r)) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h31
                  have hlt := canFitN_sound24k ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
                    hblo hjlo htlo hbhi hjhi hthi hWlo hM (show ts ≤ 4320 by have : T_MAX24000 = 4320 := rfl; omega) hex halpha h31.2
                    hq10 hq1b hq1j hq1t
                  have hge : rem_s * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i q1) r * ctx.w i) :=
                    hrem_lb.trans (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun i hi => by
                      have h1 := hq_vP q1 hq1U hq10 i hi
                      have h2 : r - min (ctx.vP i h) r ≤ r := Nat.sub_le _ _
                      exact Nat.mul_le_mul_right _ (le_min h1 h2)))
                  omega
                · rw [ite_eq_right h31] at hchk; cases hchk
              rw [ite_eq_right htag31] at hchk
              by_cases htag32 : (tag == 32) = true
              · -- tag == 32: R7 kill on `h * q1` (m == 255) or `q1` on `T_{≤ m}` (m < r)!
                rw [ite_eq_left htag32] at hchk
                set Wh_hi := hb_hi + 5 * hj_hi + 9 * ht_hi
                by_cases hm255 : (m == 255) = true
                · rw [ite_eq_left hm255] at hchk
                  by_cases hlt255 : bs + 5 * js + 9 * ts < W_r_need - Wh_hi
                  · -- m == 255: W_r_need ≤ W(h * q1) ≤ Wh_hi + (bs + 5*js + 9*ts)
                    have hhq0 : h * q1 ≠ 0 := mul_ne_zero hh0 hq10
                    have hWr_le : W_r_need ≤ linWeight 1 5 9 (shape4 (h * q1)) := by
                      dsimp only [W_r_need]
                      have hr7 := ctx.vP_r7_W_subset Subset.rfl hhq0 (j := r) (C_W' := W_lo)
                        (fun i hi => ctx.vP_ge_of_mem_symPow i hi r (h * q1) hhq0 ((hU_mem q1 hq1U).2 i hi))
                        (fun g hg0 hall => hWlo.trans (ctx.hg0_min g hg0 hall))
                      omega
                    have hsm := shape4_mul_eq hh0 hq10
                    have hWsum : linWeight 1 5 9 (shape4 (h * q1)) =
                        linWeight 1 5 9 (shape4 h) + linWeight 1 5 9 (shape4 q1) := by
                      unfold linWeight; rw [hsm.1, hsm.2.1, hsm.2.2]; omega
                    have hWh_le : linWeight 1 5 9 (shape4 h) ≤ Wh_hi := by unfold linWeight; omega
                    have hWq_le : linWeight 1 5 9 (shape4 q1) ≤ bs + 5 * js + 9 * ts := by unfold linWeight; omega
                    omega
                  · rw [ite_eq_right hlt255] at hchk; cases hchk
                · rw [ite_eq_right hm255] at hchk
                  by_cases hmr : m < r
                  swap
                  · rw [ite_eq_right hmr] at hchk; cases hchk
                  rw [ite_eq_left hmr] at hchk
                  by_cases hwt : min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))) (if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))) < MA_u
                  swap
                  · rw [ite_eq_right hwt] at hchk; cases hchk
                  rw [ite_eq_left hwt] at hchk
                  by_cases hltm : bs + 5 * js + 9 * ts <
                      (if r - m == 1 then capInv8000 (MA_u - min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))) (if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))))
                       else ((r - m) * capInv8000 (MA_u - min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))) (if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1)))) + 1) / 2)
                  swap
                  · rw [ite_eq_right hltm] at hchk; cases hchk
                  -- m < r: split T = T_hi ∪ T_lo (`vP i h ≥ m + 1` vs `vP i h ≤ m`)!
                  set T_hi := ctx.T.filter fun i => m + 1 ≤ ctx.vP i h
                  set T_lo := ctx.T.filter fun i => ctx.vP i h ≤ m
                  set wt1 := (s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))
                  set wt2 := if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))
                  set wt := min wt1 wt2
                  have hwt_lt : wt < MA_u := hwt
                  have hM_split : ctx.mass T_hi + ctx.mass T_lo = ctx.M := by
                    dsimp only [Subcase2bCtx.mass, Subcase2bCtx.M, T_hi, T_lo]
                    have hpart : ctx.T.filter (fun i => ¬ (m + 1 ≤ ctx.vP i h)) =
                        ctx.T.filter (fun i => ctx.vP i h ≤ m) := by
                      ext i; simp only [Finset.mem_filter]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
                    rw [← hpart, Finset.sum_filter_add_sum_filter_not]
                  have hThi_1 : ctx.mass T_hi * MA_u ≤ wt1 * ctx.M := by
                    have hmarkov : 4 * (m + 1) * ctx.mass T_hi ≤ s_hi * ctx.M := by
                      have h1 : (m + 1) * ctx.mass T_hi ≤ ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by
                        calc (m + 1) * ctx.mass T_hi
                            = ∑ i ∈ T_hi, (m + 1) * ctx.w i := by dsimp [Subcase2bCtx.mass]; rw [Finset.mul_sum]
                          _ ≤ ∑ i ∈ T_hi, min (ctx.vP i h) r * ctx.w i :=
                              Finset.sum_le_sum fun i hi => by
                                have hm1 := (Finset.mem_filter.mp hi).2
                                exact Nat.mul_le_mul_right _ (le_min hm1 (by omega))
                          _ ≤ ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i :=
                              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                      calc 4 * (m + 1) * ctx.mass T_hi = 4 * ((m + 1) * ctx.mass T_hi) := by ring
                        _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
                        _ ≤ s_hi * ctx.M := hs_hi
                    have hceil : s_hi * MA_u ≤ 4 * (m + 1) * wt1 := by
                      dsimp only [wt1]
                      have hdiv := Nat.div_add_mod (s_hi * MA_u + 4 * m + 3) (4 * (m + 1))
                      have hmod := Nat.mod_lt (s_hi * MA_u + 4 * m + 3) (show 0 < 4 * (m + 1) by omega)
                      omega
                    have hmul : (4 * (m + 1)) * (ctx.mass T_hi * MA_u) ≤ (4 * (m + 1)) * (wt1 * ctx.M) := by
                      calc (4 * (m + 1)) * (ctx.mass T_hi * MA_u)
                          = (4 * (m + 1) * ctx.mass T_hi) * MA_u := by ring
                        _ ≤ (s_hi * ctx.M) * MA_u := Nat.mul_le_mul_right MA_u hmarkov
                        _ = (s_hi * MA_u) * ctx.M := by ring
                        _ ≤ (4 * (m + 1) * wt1) * ctx.M := Nat.mul_le_mul_right ctx.M hceil
                        _ = (4 * (m + 1)) * (wt1 * ctx.M) := by ring
                    exact Nat.le_of_mul_le_mul_left hmul (by omega)
                  have hThi_2 : ctx.mass T_hi * MA_u ≤ wt2 * ctx.M := by
                    have htm := ctx.tailMass_mul_le_tailCapU (j := m + 1) (by omega) hWlo hM hh0 hhb_hi hhj_hi hht_hi
                    have hle : tailCapU MA_u hb_hi hj_hi ht_hi (m + 1) ≤ wt2 := by
                      unfold tailCapU; dsimp only [wt2, Wh_hi]
                      split_ifs
                      · exact le_rfl
                      · exact min_le_left _ _
                    exact htm.trans (Nat.mul_le_mul_right ctx.M hle)
                  have hThi_wt : ctx.mass T_hi * MA_u ≤ wt * ctx.M := by
                    dsimp only [wt]; by_cases hle : wt1 ≤ wt2
                    · rw [min_eq_left hle]; exact hThi_1
                    · rw [min_eq_right (le_of_not_ge hle)]; exact hThi_2
                  have hTlo_lb : (MA_u - wt) * CAP_UNIT ≤ ctx.mass T_lo := by
                    have h1 : (MA_u - wt) * ctx.M ≤ ctx.mass T_lo * MA_u := by
                      have hsum : ctx.mass T_hi * MA_u + ctx.mass T_lo * MA_u = MA_u * ctx.M := by
                        rw [← add_mul, hM_split, mul_comm]
                      rw [Nat.sub_mul]; omega
                    have h2 : ((MA_u - wt) * CAP_UNIT) * MA_u ≤ ctx.mass T_lo * MA_u := by
                      calc ((MA_u - wt) * CAP_UNIT) * MA_u
                          = (MA_u - wt) * (MA_u * CAP_UNIT) := by ring
                        _ ≤ (MA_u - wt) * ctx.M := Nat.mul_le_mul_left _ hM
                        _ ≤ ctx.mass T_lo * MA_u := h1
                    exact Nat.le_of_mul_le_mul_right h2 hMA_pos
                  set cw_tm := capInv8000 (MA_u - wt)
                  have hcw_min : ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 → (∀ i ∈ T_lo, g ∈ ctx.P i) →
                      cw_tm ≤ linWeight 1 5 9 (shape4 g) := by
                    intro g hg0 hall
                    by_contra hlt_g
                    have hcap_lt : capW8000 (linWeight 1 5 9 (shape4 g)) < MA_u - wt := by
                      by_contra hge
                      have hinv := capInv8000_le (MA_u - wt) (linWeight 1 5 9 (shape4 g)) (by omega)
                      omega
                    have hg_lt_CW : linWeight 1 5 9 (shape4 g) < ctx.CW := by
                      by_contra hge
                      have h1 : MA_u ≤ capW8000 (linWeight 1 5 9 (shape4 g)) :=
                        capW8000_mono (hWlo.trans (by omega))
                      have h2 : MA_u - wt ≤ MA_u := Nat.sub_le _ _
                      omega
                    have hih := ctx.ih_cap T_lo (Finset.filter_subset _ _) (linWeight 1 5 9 (shape4 g)) hg_lt_CW
                      ⟨g, hg0, hall, le_rfl⟩
                    have hstrict : capW8000 (linWeight 1 5 9 (shape4 g)) * CAP_UNIT < (MA_u - wt) * CAP_UNIT :=
                      Nat.mul_lt_mul_of_pos_right hcap_lt (by decide)
                    have hTlo_le : ctx.mass T_lo ≤ capW8000 (linWeight 1 5 9 (shape4 g)) * CAP_UNIT := hih
                    omega
                  have hq1_Tlo : ∀ i ∈ T_lo, r - m ≤ ctx.vP i q1 := fun i hi => by
                    have hle_m := (Finset.mem_filter.mp hi).2
                    have h1 := hq_vP q1 hq1U hq10 i (Finset.filter_subset _ _ hi)
                    omega
                  set r_tm := r - m
                  have hWf1_le : (if r_tm == 1 then cw_tm else (r_tm * cw_tm + 1) / 2) ≤
                      linWeight 1 5 9 (shape4 q1) := by
                    by_cases hrtm1 : r_tm = 1
                    · rw [show (r_tm == 1) = true from beq_iff_eq.mpr hrtm1]; simp only [ite_true]
                      refine hcw_min q1 hq10 fun i hi => ?_
                      have hge := hq1_Tlo i hi
                      by_contra hnm
                      have := ctx.vP_zero_of_not_mem i (Finset.filter_subset _ _ hi) q1 hnm
                      omega
                    · rw [show (r_tm == 1) = false from beq_false_of_ne hrtm1]; simp only [Bool.false_eq_true, ite_false]
                      have hr7 := ctx.vP_r7_W_subset (Finset.filter_subset _ _) hq10 (j := r_tm) (C_W' := cw_tm)
                        hq1_Tlo hcw_min
                      omega
                  have hWq1_le : linWeight 1 5 9 (shape4 q1) ≤ bs + 5 * js + 9 * ts := by unfold linWeight; omega
                  have hltm' : bs + 5 * js + 9 * ts < (if r_tm == 1 then cw_tm else (r_tm * cw_tm + 1) / 2) := hltm
                  omega
              · rw [ite_eq_right htag32] at hchk; cases hchk

private theorem typeAE0Find24k_sound_aux {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num r : ℕ}
    (_hb_lo_pos : 1 ≤ b_lo) (_hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo) (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0)
    (hfB : f ∈ jetSubmodule24000 k) (hfr : f ∈ symPowSubmodule ctx.T ctx.P ctx.hP r)
    {e : ℕ} {f_rest : MvPolynomial (Fin 4) k}
    (hfr0 : f_rest ≠ 0) (hndiv : ¬ (ctx.g0 ∣ f_rest)) (hfeq : f = ctx.g0 ^ e * f_rest) :
    ∀ fuel eStart, eStart ≤ e →
      match typeAE0Find24k b_lo j_lo t_lo (1920 * capW8000 W_lo * CAP_UNIT) ex_num
        (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
          (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
        alpha_N r fuel eStart with
      | none => e < eStart + fuel → False
      | some e0 => e0 ≤ e := by
  set MA_u := capW8000 W_lo
  set MA1920 := 1920 * MA_u * CAP_UNIT
  set g0B := g0Box b_hi j_hi t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by
    have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide)
    omega
  have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) (by omega)
  have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
  -- Shape bounds of `f = g0 ^ e * f_rest` inside `jetSubmodule24000`
  have hfb : (shape4 f).b ≤ B_MAX24000 := by
    simp only [shape4, MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
    have hg : m.sum (fun _ e => e) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    rw [hg]; exact this
  have hfj : (shape4 f).j ≤ J_MAX24000 := by
    simp only [shape4, MvPolynomial.weightedTotalDegree]
    refine Finset.sup_le fun m hm => ?_
    have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
    have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
      rw [finsupp_weight_old_eq, finsupp_weight_oldWeight_eq]
    rw [ho]; exact this
  have hft : (shape4 f).t ≤ T_MAX24000 := by
    simp only [shape4, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
  have hsm := shape4_mul_eq (pow_ne_zero e ctx.hg0_irred.ne_zero) hfr0
  have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e
  have hrb_e : e * b_lo + (shape4 f_rest).b ≤ B_MAX24000 := by
    have : (shape4 f).b = e * (shape4 ctx.g0).b + (shape4 f_rest).b := by rw [hfeq, hsm.1, hsp.1]
    have := Nat.mul_le_mul_left e hblo; omega
  have hrj_e : e * j_lo + (shape4 f_rest).j ≤ J_MAX24000 := by
    have : (shape4 f).j = e * (shape4 ctx.g0).j + (shape4 f_rest).j := by rw [hfeq, hsm.2.1, hsp.2.1]
    have := Nat.mul_le_mul_left e hjlo; omega
  have hrt_e : e * t_lo + (shape4 f_rest).t ≤ T_MAX24000 := by
    have : (shape4 f).t = e * (shape4 ctx.g0).t + (shape4 f_rest).t := by rw [hfeq, hsm.2.2, hsp.2.2]
    have := Nat.mul_le_mul_left e htlo; omega
  -- Helper: if `e0 = e`, `ok` MUST be `true`!
  have hok_at_e :
      ¬ (r * EX_DEN ≤ e * (EX_DEN + ex_num)) →
      0 < J_MAX24000 - e * j_lo ∧
      (r * EX_DEN - e * (EX_DEN + ex_num)) * MA1920 ≤
        evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) * EX_DEN ∧
      ((List.range 14).all fun k =>
        (r * EX_DEN - e * (EX_DEN + ex_num)) * SCALE_A ≤
          EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo)) = true := by
    intro hnot_sub
    set remE := r * EX_DEN - e * (EX_DEN + ex_num)
    have hremE_pos : 0 < remE := by omega
    have hrem_lb : remE * ctx.M ≤ EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by
      have hrM : r * ctx.M ≤ e * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
          ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i := by
        dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have hge := ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi)
        rw [hfeq, ctx.vP_mul i hi _ _ (pow_ne_zero e ctx.hg0_irred.ne_zero) hfr0, ctx.vP_pow hi ctx.hg0_irred.ne_zero e] at hge
        calc r * ctx.w i ≤ (e * ctx.vP i ctx.g0 + ctx.vP i f_rest) * ctx.w i := Nat.mul_le_mul_right _ hge
          _ = e * (ctx.vP i ctx.g0 * ctx.w i) + ctx.vP i f_rest * ctx.w i := by ring
      have hg0_sum : EX_DEN * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) ≤ (EX_DEN + ex_num) * ctx.M := by
        have hdecomp : ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i =
            ctx.M + ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i := by
          dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
          zify [hg1]; ring
        rw [hdecomp, mul_add]
        calc EX_DEN * ctx.M + EX_DEN * ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i
            ≤ EX_DEN * ctx.M + ex_num * ctx.M := Nat.add_le_add_left hex _
          _ = (EX_DEN + ex_num) * ctx.M := by ring
      have hmul := Nat.mul_le_mul_left EX_DEN hrM
      have hsub_le : r * EX_DEN * ctx.M ≤ e * (EX_DEN + ex_num) * ctx.M +
          EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by
        calc r * EX_DEN * ctx.M = EX_DEN * (r * ctx.M) := by ring
          _ ≤ e * (EX_DEN * ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
              EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by linarith
          _ ≤ e * ((EX_DEN + ex_num) * ctx.M) +
              EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left e hg0_sum) _
          _ = e * (EX_DEN + ex_num) * ctx.M + EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by ring
      rw [show remE * ctx.M = r * EX_DEN * ctx.M - e * (EX_DEN + ex_num) * ctx.M by
        dsimp [remE]; rw [Nat.sub_mul]]
      omega
    refine ⟨?_, ?_, ?_⟩
    · by_contra h0; have hrj0 : J_MAX24000 - e * j_lo = 0 := by omega
      have h0 : ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp [ctx.vP_eq_zero_of_j_eq_zero hi hfr0 (by omega)]
      have hpos : 0 < remE * ctx.M := Nat.mul_pos hremE_pos hM_pos
      rw [h0, mul_zero] at hrem_lb
      omega
    · by_contra hnot; have hba : evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) * EX_DEN < remE * MA1920 := by omega
      have hrel := isRelPrime_of_irreducible_not_dvd ctx.hg0_irred hndiv
      have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
        hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 f_rest ctx.hg0_irred.ne_zero hfr0 hrel
      have hsum_le : ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i ≤
          ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i f_rest * ctx.w i :=
        Finset.sum_le_sum fun i hi => by
          have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
          calc ctx.vP i f_rest * ctx.w i = 1 * ctx.vP i f_rest * ctx.w i := by ring
            _ ≤ ctx.vP i ctx.g0 * ctx.vP i f_rest * ctx.w i :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg1)
      have heval : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 f_rest)) ≤
          evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) := by
        have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
          ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
           hjhi.trans (le_max_left _ _), hthi⟩
        have h1 : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 f_rest)) ≤ B_A g0B (chShape (shape4 f_rest)) g0B := by
          rw [B_A_symm]
          exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hch_g0
        have h2 : B_A g0B (chShape (shape4 f_rest)) g0B = evalBALin wG0 (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t :=
          evalBALin_wG0_eq hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j f_rest)
        have h3 : evalBALin wG0 (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t ≤
            evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) := by
          unfold evalBALin
          exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (max_le_max (by omega) (by omega)))
            (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))
        exact h1.trans (h2.le.trans h3)
      have h1920 : 1920 * (remE * ctx.M) < 1920 * (remE * ctx.M) := by
        calc 1920 * (remE * ctx.M)
            ≤ (1920 * ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) * EX_DEN := by
              have := Nat.mul_le_mul_left 1920 hrem_lb; linarith
          _ ≤ evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) * EX_DEN :=
              Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans heval))
          _ < remE * MA1920 := hba
          _ = 1920 * (remE * (MA_u * CAP_UNIT)) := by dsimp [MA1920]; ring
          _ ≤ 1920 * (remE * ctx.M) := Nat.mul_le_mul_left 1920 (Nat.mul_le_mul_left remE hM)
      omega
    · rw [List.all_eq_true]
      intro k hk_mem
      have hk14 : k < 14 := List.mem_range.mp hk_mem
      rw [decide_eq_true_eq]
      by_contra hnot
      have hsl : EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) < remE * SCALE_A := by omega
      have hal := halpha f_rest hfr0 hndiv (show (shape4 f_rest).t ≤ 4320 by have : T_MAX24000 = 4320 := rfl; omega) k hk14
      have hsl_m := slopeVal_mono k (b₁ := (shape4 f_rest).b) (b₂ := B_MAX24000 - e * b_lo)
        (j₁ := (shape4 f_rest).j) (j₂ := J_MAX24000 - e * j_lo)
        (t₁ := (shape4 f_rest).t) (t₂ := T_MAX24000 - e * t_lo) (by omega) (by omega) (by omega)
      have hlt : SCALE_A * (remE * ctx.M) < SCALE_A * (remE * ctx.M) := by
        calc SCALE_A * (remE * ctx.M)
            ≤ EX_DEN * (SCALE_A * ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by
              have := Nat.mul_le_mul_left SCALE_A hrem_lb; linarith
          _ ≤ EX_DEN * (alpha_N[k]! * slopeVal k (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t * ctx.M) :=
              Nat.mul_le_mul_left _ hal
          _ ≤ (EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo)) * ctx.M := by
              have h1 := Nat.mul_le_mul_left alpha_N[k]! hsl_m
              calc EX_DEN * (alpha_N[k]! * slopeVal k (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t * ctx.M)
                  = EX_DEN * (alpha_N[k]! * slopeVal k (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t) * ctx.M := by ring
                _ ≤ EX_DEN * (alpha_N[k]! * slopeVal k (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo)) * ctx.M :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
                _ = _ := by ring
          _ < (remE * SCALE_A) * ctx.M := Nat.mul_lt_mul_of_pos_right hsl hM_pos
          _ = SCALE_A * (remE * ctx.M) := by ring
      omega
  -- Now induct on `fuel`!
  intro fuel
  induction fuel with
  | zero =>
    intro eStart he_ge
    simp only [typeAE0Find24k]
    intro h1; omega
  | succ m ih =>
    intro eStart he_ge
    unfold typeAE0Find24k
    dsimp only
    have hoob_false : (B_MAX24000 < eStart * b_lo || J_MAX24000 < eStart * j_lo || T_MAX24000 < eStart * t_lo) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      have h1 := Nat.mul_le_mul_right b_lo he_ge
      have h2 := Nat.mul_le_mul_right j_lo he_ge
      have h3 := Nat.mul_le_mul_right t_lo he_ge
      omega
    rw [hoob_false]; simp only [Bool.false_eq_true, ite_false]
    by_cases heq : eStart = e
    · subst heq
      by_cases h1 : r * EX_DEN ≤ eStart * (EX_DEN + ex_num)
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        obtain ⟨h2, h3, h4⟩ := hok_at_e h1
        have hok : ((0 < J_MAX24000 - eStart * j_lo) &&
            ((r * EX_DEN - eStart * (EX_DEN + ex_num)) * MA1920 ≤
              evalBALin wG0 (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo) * EX_DEN) &&
            ((List.range 14).all fun k =>
              (r * EX_DEN - eStart * (EX_DEN + ex_num)) * SCALE_A ≤
                EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨h2, h3⟩, h4⟩
        rw [ite_eq_left hok]
    · by_cases h1 : r * EX_DEN ≤ eStart * (EX_DEN + ex_num)
      · rw [ite_eq_left h1]; exact he_ge
      · rw [ite_eq_right h1]
        cases hok : ((0 < J_MAX24000 - eStart * j_lo) &&
            ((r * EX_DEN - eStart * (EX_DEN + ex_num)) * MA1920 ≤
              evalBALin wG0 (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo) * EX_DEN) &&
            ((List.range 14).all fun k =>
              (r * EX_DEN - eStart * (EX_DEN + ex_num)) * SCALE_A ≤
                EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo)))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := ih (eStart + 1) (by omega)
          cases hrec : typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r m (eStart + 1) with
          | none => rw [hrec] at this; intro h1; exact this (by omega)
          | some e0 => rw [hrec] at this; exact this
        · simp only [↓reduceIte]; exact he_ge

/-- Full soundness of `typeAE0Find`: if `none`, then `dim(B₀ ∩ I^{(r)}) = 0`; if `some e0`,
then `dim(B₀ ∩ I^{(r)}) ≤ min S4_24000 (ambCount24000_ub4_shift (B - e0*b_lo) (J - e0*j_lo) (T - e0*t_lo) (e0*b_lo))`. -/
theorem typeAE0Find24k_dim_bound {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num r : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo) (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M) :
    match typeAE0Find24k b_lo j_lo t_lo (1920 * capW8000 W_lo * CAP_UNIT) ex_num
      (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
        (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
      alpha_N r (r + 1) 0 with
    | none => Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0
    | some e0 =>
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        if e0 == 0 then S4_24000
        else min S4_24000 (ambCount24000_ub4_shift (B_MAX24000 - e0 * b_lo)
          (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo) (e0 * b_lo)) := by
  set MA1920 := 1920 * capW8000 W_lo * CAP_UNIT
  set g0B := g0Box b_hi j_hi t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  have hS4_le : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_24000 := by
    have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
    rw [← jetSubmodule24000_finrank (k := k)]
    exact Submodule.finrank_mono inf_le_left
  cases hfind : typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r (r + 1) 0 with
  | none =>
    suffices hbot : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ by rw [hbot, finrank_bot]
    rw [eq_bot_iff]
    intro f ⟨hfB, hfr⟩
    by_contra hf0
    obtain ⟨e, f_rest, hfr0, hndiv, hfeq⟩ := exists_pow_mul_not_dvd (ht_lo_pos.trans htlo) f hf0
    have haux := typeAE0Find24k_sound_aux ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
      hblo hjlo htlo hbhi hjhi hthi hM hex halpha hf0 hfB hfr hfr0 hndiv hfeq (r + 1) 0 (Nat.zero_le e)
    rw [hfind] at haux
    -- Note if `e > r`, then `r * b_lo ≤ e * b_lo ≤ B_MAX24000` (same for j, t), so at `eStart = r` `typeAE0Find` returns `some r`, contradicting `hfind = none`!
    -- Notice: in `typeAE0Find24k_sound_aux`, when `eStart + fuel > e`, `none` is IMPOSSIBLE!
    -- For `e ≤ r`, `0 + (r + 1) > e`; for `e > r`, at `eStart = r`, `r * EX_DEN ≤ r * (EX_DEN + ex_num)` forces `some r`!
    -- Unified 1-induction proof for both `e ≤ r` and `e > r` (`target = min e r < r + 1`):
    exfalso
    have hfb : (shape4 f).b ≤ B_MAX24000 := by
      simp only [shape4, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
      rw [finsupp_sum_eq_four, ← finsupp_weight_grade_eq]; exact h1
    have hfj : (shape4 f).j ≤ J_MAX24000 := by
      simp only [shape4, MvPolynomial.weightedTotalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
      rw [finsupp_weight_old_eq, ← finsupp_weight_oldWeight_eq]; exact h1
    have hft : (shape4 f).t ≤ T_MAX24000 := by
      simp only [shape4, MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
    have hsm := shape4_mul_eq (pow_ne_zero e ctx.hg0_irred.ne_zero) hfr0
    have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e
    have hne_none : ∀ fuel eStart, eStart ≤ min e r → min e r < eStart + fuel →
        typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r fuel eStart ≠ none := by
      intro fuel
      induction fuel with
      | zero => intro _ h1 h2; omega
      | succ n ihn =>
        intro eStart h1 h2
        unfold typeAE0Find24k; dsimp only
        have heS_le_e : eStart ≤ e := h1.trans (min_le_left _ _)
        have hoob_f : (B_MAX24000 < eStart * b_lo || J_MAX24000 < eStart * j_lo || T_MAX24000 < eStart * t_lo) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
          have : (shape4 f).b = e * (shape4 ctx.g0).b + (shape4 f_rest).b := by rw [hfeq, hsm.1, hsp.1]
          have : (shape4 f).j = e * (shape4 ctx.g0).j + (shape4 f_rest).j := by rw [hfeq, hsm.2.1, hsp.2.1]
          have : (shape4 f).t = e * (shape4 ctx.g0).t + (shape4 f_rest).t := by rw [hfeq, hsm.2.2, hsp.2.2]
          have := Nat.mul_le_mul heS_le_e hblo
          have := Nat.mul_le_mul heS_le_e hjlo
          have := Nat.mul_le_mul heS_le_e htlo
          omega
        rw [hoob_f]; simp only [Bool.false_eq_true, ite_false]
        by_cases h1 : r * EX_DEN ≤ eStart * (EX_DEN + ex_num)
        · rw [ite_eq_left h1]; simp
        · rw [ite_eq_right h1]
          cases hok : ((0 < J_MAX24000 - eStart * j_lo) &&
              ((r * EX_DEN - eStart * (EX_DEN + ex_num)) * MA1920 ≤
                evalBALin wG0 (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo) * EX_DEN) &&
              ((List.range 14).all fun k =>
                (r * EX_DEN - eStart * (EX_DEN + ex_num)) * SCALE_A ≤
                  EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo)))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases heq : eStart = min e r
            · exfalso
              by_cases hmin_r : min e r = r
              · have hr_sub : r * EX_DEN ≤ eStart * (EX_DEN + ex_num) := by
                  rw [heq, hmin_r]; exact Nat.mul_le_mul_left r (Nat.le_add_right _ _)
                exact h1 hr_sub
              · have heS_eq_e : eStart = e := by omega
                have haux1 := typeAE0Find24k_sound_aux ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
                  hblo hjlo htlo hbhi hjhi hthi hM hex halpha hf0 hfB hfr hfr0 hndiv hfeq 1 e le_rfl
                have h1none : typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r 1 e = none := by
                  rw [← heS_eq_e]
                  unfold typeAE0Find24k; dsimp only; rw [hoob_f]; simp only [Bool.false_eq_true, ite_false]
                  rw [ite_eq_right h1, hok]; rfl
                rw [h1none] at haux1
                exact haux1 (by omega)
            · exact ihn (eStart + 1) (by omega) (by omega)
          · simp
    exact hne_none (r + 1) 0 (Nat.zero_le _) (by omega) hfind
  | some e0 =>
    dsimp only
    split_ifs with he0
    · exact hS4_le
    · refine le_min hS4_le ?_
      -- Every `f ∈ jetSubmodule24000 k ⊓ symPowSubmodule T P r` is divisible by `ctx.g0 ^ e0`!
      set W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
      set h0 := ctx.g0 ^ e0
      have hh0_ne : h0 ≠ 0 := pow_ne_zero e0 ctx.hg0_irred.ne_zero
      have hh0_shape := shape4_pow_eq ctx.hg0_irred.ne_zero e0
      have hdvd_W : ∀ f ∈ W, h0 ∣ f := by
        intro f ⟨hfB, hfr⟩
        by_cases hf0 : f = 0
        · subst hf0; exact dvd_zero _
        · obtain ⟨e, f_rest, hfr0, hndiv, hfeq⟩ := exists_pow_mul_not_dvd (ht_lo_pos.trans htlo) f hf0
          have haux := typeAE0Find24k_sound_aux ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hM hex halpha hf0 hfB hfr hfr0 hndiv hfeq (r + 1) 0 (Nat.zero_le e)
          change (match typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r (r + 1) 0 with
            | none => e < 0 + (r + 1) → False | some e0 => e0 ≤ e) at haux
          rw [hfind] at haux
          exact ⟨ctx.g0 ^ (e - e0) * f_rest, by rw [hfeq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le haux]⟩
      -- Define quotient submodule `Q := { q | h0 * q ∈ W }`
      let Q : Submodule k (MvPolynomial (Fin 4) k) :=
        { carrier := { q | h0 * q ∈ W }
          add_mem' := fun {a b} ha hb => by change h0 * (a + b) ∈ W; rw [mul_add]; exact W.add_mem ha hb
          zero_mem' := by simp
          smul_mem' := fun c {q} hq => by change h0 * (c • q) ∈ W; rw [mul_smul_comm]; exact W.smul_mem c hq }
      have hmap_eq : Q.map (LinearMap.mulLeft k h0) = W := by
        ext f; constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hfW
          obtain ⟨q, rfl⟩ := hdvd_W f hfW
          exact ⟨q, hfW, rfl⟩
      have hmul_inj : Function.Injective (LinearMap.mulLeft k h0) := fun a b hab => mul_left_cancel₀ hh0_ne hab
      have hfin_eq : Module.finrank k W = Module.finrank k Q := by
        rw [← hmap_eq]
        exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (LinearMap.mulLeft k h0) hmul_inj Q).symm
      have hQ_le : Q ≤ jetSubmoduleShift24k k (B_MAX24000 - e0 * b_lo) (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo) (e0 * b_lo) := by
        refine submodule_le_jetSubmoduleShift24k_of_mul_mem hh0_ne
          (by rw [hh0_shape.1]; exact Nat.mul_le_mul_left e0 hblo)
          (by rw [hh0_shape.2.1]; exact Nat.mul_le_mul_left e0 hjlo)
          (by rw [hh0_shape.2.2]; exact Nat.mul_le_mul_left e0 htlo)
          fun q hq => ?_
        have h1 : ∀ m ∈ (h0 * q).support, m ∈ jetExponents24000 := (MvPolynomial.mem_restrictSupport_iff k).mp hq.1
        rw [jetBoxSubmodule24k, MvPolynomial.mem_restrictSupport_iff]
        intro m hm
        have hm8 := h1 m hm
        refine ⟨hm8, ?_, ?_, hm8.2.2.1⟩
        · rw [finsupp_sum_eq_four, ← finsupp_weight_grade_eq]; exact hm8.1
        · have ho : (m.sum fun i c => i.val * c) = m.weight oldWeight := by
            rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, finsupp_weight_oldWeight_eq]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
          rw [ho]; exact hm8.2.1
      have : Module.Finite k (jetSubmoduleShift24k k (B_MAX24000 - e0 * b_lo) (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo) (e0 * b_lo)) :=
        jetSubmoduleShift24k_finite _ _ _ _
      rw [hfin_eq]
      exact (Submodule.finrank_mono hQ_le).trans (jetSubmoduleShift24k_finrank_le _ _ _ _)

private theorem typeALoop24k_sound {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    {tile : TileCert} {W_lo : ℕ}
    (hb_lo_pos : 1 ≤ tile.b_lo) (hj_lo_pos : 1 ≤ tile.j_lo) (ht_lo_pos : 1 ≤ tile.t_lo)
    (hWlo_pos : 1 ≤ W_lo)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (htlo : tile.t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ tile.ex_num * ctx.M)
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        tile.alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M) :
    ∀ fuel r0 acc, 1 ≤ r0 →
      (typeALoop24k wSub tile W_lo (1920 * capW8000 W_lo * CAP_UNIT)
        (baLinWeights (mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi))
          (g0Box tile.b_hi tile.j_hi tile.t_hi).b (g0Box tile.b_hi tile.j_hi tile.t_hi).j
          (g0Box tile.b_hi tile.j_hi tile.t_hi).t) fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (typeALoop24k wSub tile W_lo (1920 * capW8000 W_lo * CAP_UNIT)
          (baLinWeights (mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi))
            (g0Box tile.b_hi tile.j_hi tile.t_hi).b (g0Box tile.b_hi tile.j_hi tile.t_hi).j
            (g0Box tile.b_hi tile.j_hi tile.t_hi).t) fuel r0 acc).1 := by
  set MA1920 := 1920 * capW8000 W_lo * CAP_UNIT
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [typeALoop24k] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold typeALoop24k at hstop ⊢
    dsimp only at hstop ⊢
    have hdim_zero_all : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) = 0 →
        ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
      intro h0
      refine Finset.sum_eq_zero fun r hr => ?_
      have hge := (Finset.mem_Icc.mp hr).1
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
        Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone hge))
      omega
    have hwc := wCapCountN24k_sound ctx hwSub hr0 hWlo
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN24k wSub r0 W_lo = 0 := beq_iff_eq.mp hwc0
      rw [hdim_zero_all (by omega), add_zero]
    · have hfind := typeAE0Find24k_dim_bound ctx (r := r0) hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
        hblo hjlo htlo hbhi hjhi hthi hM hex halpha
      cases hf : typeAE0Find24k tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 tile.alpha_N r0 (r0 + 1) 0 with
      | none =>
        rw [hf] at hfind hstop
        rw [hdim_zero_all hfind, add_zero]
      | some e0 =>
        rw [hf] at hfind hstop
        dsimp only at hstop ⊢
        set c0 := if e0 == 0 then S4_24000
                  else min S4_24000 (ambCount24000_ub4_shift (B_MAX24000 - e0 * tile.b_lo)
                    (J_MAX24000 - e0 * tile.j_lo) (T_MAX24000 - e0 * tile.t_lo) (e0 * tile.b_lo))
        have hdim_le : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ min (wCapCountN24k wSub r0 W_lo) c0 :=
          le_min hwc hfind
        split_ifs at hstop ⊢ with hc0
        · have : min (wCapCountN24k wSub r0 W_lo) c0 = 0 := beq_iff_eq.mp hc0
          rw [hdim_zero_all (by omega), add_zero]
        · have hrec := ih (r0 + 1) (acc + min (wCapCountN24k wSub r0 W_lo) c0) (by omega) hstop
          by_cases hleM : r0 ≤ maxOrder24000
          · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            omega
          · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
            have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty]
            rw [hemp2, Finset.sum_empty, add_zero] at hrec
            omega

private theorem bpsMinAt24k_sound (r0 : ℕ) (bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ))
    (hbps : ∀ bp ∈ bps, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) :
    ∀ cur, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ cur →
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ bpsMinAt r0 bps cur ∧
      bpsMinAt r0 bps cur ≤ cur := by
  induction bps with
  | nil => intro cur hcur; exact ⟨hcur, le_rfl⟩
  | cons bp rest ih =>
    intro cur hcur
    unfold bpsMinAt
    have hrest : ∀ b ∈ rest, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP b.1) ≤ b.2.1 :=
      fun b hb => hbps b (List.mem_cons_of_mem bp hb)
    have hcur' : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
        (if bp.1 == r0 then min cur bp.2.1 else cur) := by
      split_ifs with heq
      · have hr : bp.1 = r0 := beq_iff_eq.mp heq
        refine le_min hcur ?_
        rw [← hr]; exact hbps bp (List.mem_cons_self ..)
      · exact hcur
    have ⟨h1, h2⟩ := ih hrest _ hcur'
    refine ⟨h1, h2.trans ?_⟩
    split_ifs <;> [exact min_le_left _ _; exact le_rfl]

private theorem typeBLoop24k_sound {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    {bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ)} {W_lo : ℕ} (hWlo : W_lo ≤ ctx.CW)
    (hbps : ∀ bp ∈ bps, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) :
    ∀ fuel r0 cur acc, 1 ≤ r0 →
      (∀ r ≥ r0, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ cur) →
      (typeBLoop24k wSub bps W_lo fuel r0 cur acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (typeBLoop24k wSub bps W_lo fuel r0 cur acc).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro r0 cur acc _ hcur hstop
    unfold typeBLoop24k at hstop ⊢
    have hc0 : cur = 0 := beq_iff_eq.mp hstop
    have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero ((hcur r (Finset.mem_Icc.mp hr).1).trans hc0.le)
    rw [hz, add_zero]
  | succ m ih =>
    intro r0 cur acc hr0 hcur hstop
    unfold typeBLoop24k at hstop ⊢
    dsimp only at hstop ⊢
    have hwc := wCapCountN24k_sound ctx hwSub hr0 hWlo
    have ⟨hbp_le, _⟩ := bpsMinAt24k_sound ctx r0 bps hbps cur (hcur r0 le_rfl)
    have hcur'_all : ∀ r ≥ r0, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        bpsMinAt r0 bps cur := fun r hr => by
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      exact (Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone hr))).trans hbp_le
    set c := min (bpsMinAt r0 bps cur) (wCapCountN24k wSub r0 W_lo)
    have hdim_r0 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ c :=
      le_min hbp_le hwc
    split_ifs at hstop ⊢ with hc0
    · have h0 : c = 0 := beq_iff_eq.mp hc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
            Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
          Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
        omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (bpsMinAt r0 bps cur) (acc + c) (by omega)
        (fun r hr => hcur'_all r (by omega)) hstop
      by_cases hleM : r0 ≤ maxOrder24000
      · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        omega
      · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        rw [hemp2, Finset.sum_empty, add_zero] at hrec
        omega

/-- **Master Tile Certificate Soundness (`checkTileCert24k_sound`):**
If `checkTileCert24k wSub b2Tab gOwnRow tile = true` and `shape4 ctx.g0` lies in `tile` with
`capW8000 W_lo * CAP_UNIT ≤ ctx.M` (where `W_lo = min (b_lo + 5*j_lo + 9*t_lo) W_MAX`),
then the total symbolic-power dimension over `1 ≤ r ≤ maxOrder24000` is strictly `< NEED_EFF_2370 = NEED_EFF_2370`! -/
theorem checkTileCert24k_sound
    {wSub : WSubTable} {b2Tab : Array (ℕ × ℕ × ℕ × ℕ)} {gOwnRow : Array ℕ} {tile : TileCert}
    (hwSub : WSubValid24k wSub) (hb2Tab : B2TabValid24k b2Tab)
    (hb2_bounds : ∀ i < b2Tab.size,
      b2Tab[i]!.1 ≤ B_MAX24000 ∧ b2Tab[i]!.2.1 ≤ J_MAX24000 ∧ b2Tab[i]!.2.2.1 ≤ T_MAX24000)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi)
    (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi)
    (htlo : tile.t_lo ≤ (shape4 ctx.g0).t) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hblo_pos : 1 ≤ tile.b_lo) (hjlo_pos : 1 ≤ tile.j_lo)
    (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX) gOwnRow)
    (hM : capW8000 (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX) * CAP_UNIT ≤ ctx.M)
    (hchk : checkTileCert24k wSub b2Tab gOwnRow tile = true) :
    ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370 := by
  unfold checkTileCert24k at hchk
  dsimp only at hchk
  have hvalid : ¬ (tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
      tile.t_lo == 0 || tile.t_hi > 22) = true := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hvalid] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hvalid
  have htlo_pos : 1 ≤ tile.t_lo := by omega
  have hthi22 : tile.t_hi ≤ 22 := by omega
  set W_lo := min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX
  set W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  have hWlo_pos : 1 ≤ W_lo := by dsimp [W_lo, W_MAX]; omega
  have hWlo_le : W_lo ≤ ctx.CW := by
    have : tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo ≤ ctx.CW := by unfold Subcase2bCtx.CW linWeight; omega
    exact (min_le_left _ _).trans this
  have hWhi_ge : ctx.CW ≤ W_hi := by unfold Subcase2bCtx.CW linWeight; omega
  have hgram_ok : ¬ ((!(mkBAGram g0B).beq tile.gram) = true) := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hgram_ok] at hchk
  have hGeq : tile.gram = mkBAGram g0B := by
    have h1 : (mkBAGram g0B).beq tile.gram = true := by
      cases hb : (mkBAGram g0B).beq tile.gram <;> simp_all
    exact ((BAGram.beq_iff _ _).mp h1).symm
  rw [hGeq] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hex_chk, halpha_chk⟩, hmain_chk⟩ := hchk
  have hex := ctx.checkExNumN_sound htlo_pos htlo hbhi hjhi hthi hthi22 hWlo_pos hWlo_le hWhi_ge hM hex_chk
  have halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        tile.alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M :=
    fun f hf0 hndiv hft =>
      checkAlphaAllN_sound24k ctx (by omega) hWlo_pos hbhi hjhi hthi hM hgOwn halpha_chk hf0 hndiv hft
  change ∑ r ∈ Finset.Icc 3 maxOrder24000,
    Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370
  split_ifs at hmain_chk with htypeA
  · -- Type A!
    unfold checkTypeAN24k at hmain_chk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
    have hsum := typeALoop24k_sound ctx hwSub hblo_pos hjlo_pos htlo_pos hWlo_pos
      hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex halpha 4800 3 0 (by omega) hmain_chk.1
    rw [zero_add] at hsum
    exact hsum.trans_lt hmain_chk.2
  · -- Type B!
    unfold checkTypeBN24k at hmain_chk
    dsimp only at hmain_chk
    split_ifs at hmain_chk with hbps_neg
    have hbps_ok : (tile.bps.toList.all fun bp =>
        let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
        (3 ≤ r) &&
        if 0 ≤ b2i then
          let box := b2Tab[b2i.toNat]!
          let dim2 := box.2.2.2 + Nr - S4_24000
          let W_r_need := (r * W_lo + 1) / 2
          (b2i.toNat < b2Tab.size) && (S4_24000 + 2 ≤ box.2.2.2 + Nr) &&
          match checkHStream24k tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num (mkBAGram g0B)
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
            r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
            0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
          | some [] => true
          | _ => false
        else if 0 ≤ subi then
          let box := b2Tab[subi.toNat]!
          (subi.toNat < b2Tab.size) && (S4_24000 - box.2.2.2 ≤ Nr) &&
          !(canFitN tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N box.1 box.2.1 box.2.2.1 (4 * r) r)
        else if Nr == 0 then
          !(canFitN tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r)
        else wCapCountN24k wSub r W_lo ≤ Nr) = true := by
      exact Bool.eq_true_of_not_eq_false fun hf => hbps_neg (congrArg (!·) hf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
    have hbps_sound : ∀ bp ∈ tile.bps.toList,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1 := by
      intro bp hbp
      have hok := List.all_eq_true.mp hbps_ok bp hbp
      dsimp only at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hr1, hbranch⟩ := hok
      set r := bp.1
      set Nr := bp.2.1
      set b2i := bp.2.2.1
      set subi := bp.2.2.2.1
      set ws := bp.2.2.2.2
      by_cases hb2i : 0 ≤ b2i
      · -- Grassmann + UFD GCD splitting + `checkHStream24k_sound`!
        rw [ite_eq_left hb2i] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
        obtain ⟨⟨hb2_lt, hdim_ge2⟩, hstream⟩ := hbranch
        set box := b2Tab[b2i.toNat]!
        have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab b2i.toNat hb2_lt
        have ⟨hB2b, hB2j, hB2t⟩ := hb2_bounds b2i.toNat hb2_lt
        by_contra hgt
        push Not at hgt
        -- `W₂ := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1 ⊓ symPowSubmodule T P r` has `finrank W₂ ≥ dim2`!
        set W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
        set B2 := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1
        set W2 := W ⊓ B2
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule24000 k) (W := W) (B₂ := B2)
          inf_le_left (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
        rw [jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank, ← hbox_card] at hgr
        set dim2 := box.2.2.2 + Nr - S4_24000
        have hW2_dim : dim2 ≤ Module.finrank k W2 := by
          have hW_gt : Nr < Module.finrank k W := hgt
          have hgr' : Module.finrank k W + box.2.2.2 ≤ S4_24000 + Module.finrank k W2 := hgr
          omega
        have hW2_nz : ∃ f ∈ W2, f ≠ 0 := by
          have hne_bot : W2 ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hW2_dim; omega
          by_contra hno; push Not at hno; exact hne_bot (eq_bot_iff.mpr hno)
        -- UFD GCD splitting on `W2` over infinite field `k`!
        obtain ⟨h, hh0, _, hU_dim_eq, hU_cop⟩ := exists_gcd_quotient_submodule W2 hW2_nz
        set U := quotientSubmodule W2 h
        have hU_dim : dim2 ≤ Module.finrank k U := by rw [hU_dim_eq]; exact hW2_dim
        have hU_mem : ∀ q ∈ U, h * q ∈ B2 ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r := fun q hqU =>
          ⟨hqU.2, hqU.1.2⟩
        have hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q' := by
          intro q hqU hq0
          exact exists_coprime_in_submodule_infinite hU_cop hqU hq0
        -- Bounds on `h` at root: `0 ≤ 4*∑ ≤ 4*r*M`, `0 ≤ shape4 h ≤ (box.1, box.2.1, box.2.2.1)`
        have hU_ne_bot : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hU_dim; omega
        obtain ⟨q0, hq0U, hq0_ne⟩ : ∃ q ∈ U, q ≠ 0 := by
          by_contra hno; push Not at hno; exact hU_ne_bot (eq_bot_iff.mpr hno)
        have hhq0 := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ (hU_mem q0 hq0U).1)
        have hsm0 := shape4_mul_eq hh0 hq0_ne
        have hh_le_b : (shape4 h).b ≤ box.1 := by
          have : (shape4 (h * q0)).b = (shape4 h).b + (shape4 q0).b := hsm0.1
          omega
        have hh_le_j : (shape4 h).j ≤ box.2.1 := by
          have : (shape4 (h * q0)).j = (shape4 h).j + (shape4 q0).j := hsm0.2.1
          omega
        have hh_le_t : (shape4 h).t ≤ box.2.2.1 := by
          have : (shape4 (h * q0)).t = (shape4 h).t + (shape4 q0).t := hsm0.2.2
          omega
        have hs_ub : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * r * ctx.M := by
          have h1 : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i ≤ r * ctx.M := by
            dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (min_le_right _ _)
          calc 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * (r * ctx.M) := Nat.mul_le_mul_left 4 h1
            _ = 4 * r * ctx.M := by ring
        cases hres : checkHStream24k tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
          (mkBAGram g0B) (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
          r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 ((r * W_lo + 1) / 2)
          0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
        | none => rw [hres] at hstream; cases hstream
        | some rest =>
          exact checkHStream24k_sound ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex halpha hr1 (by omega)
            hbox_card hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
            ws.length 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws rest hres
            (by simp) hs_ub (Nat.zero_le _) hh_le_b (Nat.zero_le _) hh_le_j (Nat.zero_le _) hh_le_t le_rfl
      rw [ite_eq_right hb2i] at hbranch
      by_cases hsubi : 0 ≤ subi
      · -- Sub-box `canFitN = false` kill!
        rw [ite_eq_left hsubi] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbranch
        obtain ⟨⟨hsub_lt, hNr_ge⟩, hcf⟩ := hbranch
        set box := b2Tab[subi.toNat]!
        have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab subi.toNat hsub_lt
        have ⟨_, _, hB2t⟩ := hb2_bounds subi.toNat hsub_lt
        have hdisj : (jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ⊓
            jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1 = ⊥ := by
          rw [eq_bot_iff]
          intro f ⟨⟨_, hfr⟩, hfb⟩
          by_contra hf0
          have hbox_f := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ hfb)
          have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by omega) hex halpha hcf
            hf0 hbox_f.1 hbox_f.2.1 hbox_f.2.2
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by
                have hvi := ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi)
                rw [min_eq_right hvi]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule24000 k)
          (W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)
          (B₂ := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1)
          inf_le_left (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
        rw [hdisj, finrank_bot, add_zero, jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank, ← hbox_card] at hgr
        omega
      rw [ite_eq_right hsubi] at hbranch
      by_cases hNr0 : (Nr == 0) = true
      · -- `Nr == 0` full-box `canFitN = false` kill!
        rw [ite_eq_left hNr0] at hbranch
        have hcf : canFitN tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
            B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r = false := by
          simpa [Bool.not_eq_true'] using hbranch
        have hbot : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ := by
          rw [eq_bot_iff]
          intro f ⟨hfB, hfr⟩
          by_contra hf0
          have hfb : (shape4 f).b ≤ B_MAX24000 := by
            simp only [shape4, MvPolynomial.totalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
            have hg : m.sum (fun _ e => e) = m.weight gradeWeight := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
            rw [hg]; exact this
          have hfj : (shape4 f).j ≤ J_MAX24000 := by
            simp only [shape4, MvPolynomial.weightedTotalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
            have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
              rw [finsupp_weight_old_eq, finsupp_weight_oldWeight_eq]
            rw [ho]; exact this
          have hft : (shape4 f).t ≤ T_MAX24000 := by
            simp only [shape4, MvPolynomial.degreeOf_eq_sup]
            exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
          have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by decide) hex halpha hcf hf0 hfb hfj hft
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by
                rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        rw [hbot, finrank_bot]; exact Nat.zero_le _
      · -- Fallback `wCapCountN24k wSub r W_lo ≤ Nr`
        rw [ite_eq_right hNr0] at hbranch
        exact (wCapCountN24k_sound ctx hwSub (by omega) hWlo_le).trans (of_decide_eq_true hbranch)
    have hS4_all : ∀ r ≥ 3, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_24000 := by
      intro r _
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      rw [← jetSubmodule24000_finrank (k := k)]
      exact Submodule.finrank_mono inf_le_left
    have hsum := typeBLoop24k_sound ctx hwSub hWlo_le hbps_sound 1500 3 S4_24000 0 (by omega) hS4_all hmain_chk.1
    rw [zero_add] at hsum
    exact hsum.trans_lt hmain_chk.2



/-! ### Theorem 6.8: `branch1_kill_sound24k` (`r ≥ 3` against `NEED_EFF_2370`) -/

private theorem checkBranch1Kill24kLoop_sound {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    {CW_kill : ℕ} (hCW : CW_kill ≤ ctx.CW) :
    ∀ fuel r0 acc, 1 ≤ r0 →
      (checkBranch1Kill24kLoop wSub CW_kill fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (checkBranch1Kill24kLoop wSub CW_kill fuel r0 acc).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkBranch1Kill24kLoop] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold checkBranch1Kill24kLoop at hstop ⊢
    dsimp only at hstop ⊢
    have hwc := wCapCountN24k_sound ctx hwSub hr0 hCW
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN24k wSub r0 CW_kill = 0 := beq_iff_eq.mp hwc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
            Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
          Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
        omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (acc + wCapCountN24k wSub r0 CW_kill) (by omega) hstop
      by_cases hleM : r0 ≤ maxOrder24000
      · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        omega
      · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        rw [hemp2, Finset.sum_empty, add_zero] at hrec
        omega

theorem branch1_kill_sound24k {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    {CW_kill : ℕ} (hCW : CW_kill ≤ ctx.CW) (hchk : checkBranch1Kill24k wSub CW_kill = true) :
    ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370 := by
  unfold checkBranch1Kill24k at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum := checkBranch1Kill24kLoop_sound ctx hwSub hCW 1500 3 0 (by omega) hchk.1
  rw [zero_add] at hsum
  exact hsum.trans_lt hchk.2

/-- 2-line corollary: `< NEED_EFF_2370` (`layerNeed24000 - 4 * S4_24000`) on `Icc 3 maxOrder24000`
implies `< layerNeed24000 - 2 * symCount24000` on `Icc 1 maxOrder24000`
(since `r = 1, 2` each have `finrank ≤ S4_24000`). -/
theorem sum_Icc1_lt_of_sum_Icc3_lt
    (h3 : ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370) :
    ∑ r ∈ Finset.Icc 1 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) <
      layerNeed24000 - 2 * symCount24000 := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  have h1 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP 1) ≤ S4_24000 := by
    rw [← jetSubmodule24000_finrank (k := k)]; exact Submodule.finrank_mono inf_le_left
  have h2 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP 2) ≤ S4_24000 := by
    rw [← jetSubmodule24000_finrank (k := k)]; exact Submodule.finrank_mono inf_le_left
  have h3m : 3 ≤ maxOrder24000 := by decide
  have hsp : Finset.Icc 1 maxOrder24000 = insert 1 (insert 2 (Finset.Icc 3 maxOrder24000)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hneed : NEED_EFF_2370 + 2 * S4_24000 = layerNeed24000 - 2 * symCount24000 := by decide
  omega

end Sound24k

end

end Koala6978.Jet4.Subcase2bSound24k
