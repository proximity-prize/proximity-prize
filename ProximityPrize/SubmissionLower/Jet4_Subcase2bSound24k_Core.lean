import ProximityPrize.SubmissionLower.Jet4_Subcase2bCertBase24k
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound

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

theorem finsupp_sum_eq_four_bridge80 (m : Fin 4 →₀ ℕ) :
    (m.sum fun _ c => c) = m 0 + m 1 + m 2 + m 3 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]

theorem finsupp_weight_grade_eq_bridge80 (m : Fin 4 →₀ ℕ) :
    m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp [gradeWeight]

theorem finsupp_weight_old_eq_bridge80 (m : Fin 4 →₀ ℕ) :
    Finsupp.weight (fun i : Fin 4 => i.val) m = m 1 + 2 * m 2 + 3 * m 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]; omega

theorem finsupp_weight_oldWeight_eq_bridge80 (m : Fin 4 →₀ ℕ) :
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
      rw [finsupp_sum_eq_four_bridge80, finsupp_weight_grade_eq_bridge80]
    have ho : (m.sum fun i c => i.val * c) = m.weight oldWeight := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, finsupp_weight_oldWeight_eq_bridge80]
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
      rw [finsupp_weight_grade_eq_bridge80, finsupp_sum_eq_four_bridge80]
    rw [hg]; simp only [shape4, MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) hm
  have hmj : m.weight oldWeight ≤ (shape4 q).j := by
    have ho : m.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) m := by
      rw [finsupp_weight_oldWeight_eq_bridge80, finsupp_weight_old_eq_bridge80]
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
          rw [finsupp_sum_eq_four_bridge80, finsupp_weight_grade_eq_bridge80]
        rw [hg]; exact h1
      have hfj' : (shape4 f).j ≤ J_MAX24000 := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).2.1
        have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
          rw [finsupp_weight_old_eq_bridge80, finsupp_weight_oldWeight_eq_bridge80]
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


theorem evalBALin_wG0_eq_bridge80 {g0 p : Shape}
    (hb : g0.j ≤ g0.b) (ht : 1 ≤ g0.t) (hj : 3 * g0.t + 3 ≤ g0.j) (hp3t : 3 * p.t ≤ p.j) :
    B_A g0 (chShape p) g0 =
      evalBALin (baLinWeights (mkBAGram g0) g0.b g0.j g0.t) p.b p.j p.t := by
  have hcl : (⟨max g0.b g0.j, g0.j, min g0.t (g0.j / 3)⟩ : Shape) = g0 := by
    cases g0 with | mk b j t => dsimp only at hb ht hj ⊢; simp only [Shape.mk.injEq]; exact ⟨max_eq_left hb, trivial, min_eq_left (by omega)⟩
  rw [evalBALin_eq_B_A hb ht hj hp3t, hcl]

theorem isRelPrime_of_irreducible_not_dvd_bridge80 {R : Type*} [CommRing R] [IsDomain R]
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
theorem exists_pow_mul_not_dvd_bridge80 {g0 : MvPolynomial (Fin 4) k}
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
  obtain ⟨e0, h_rest, hr0, hndiv, hheq⟩ := exists_pow_mul_not_dvd_bridge80 hg0_t1 h hh0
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
      · have hrel : IsRelPrime ctx.g0 h_rest := isRelPrime_of_irreducible_not_dvd_bridge80 ctx.hg0_irred hndiv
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
            evalBALin_wG0_eq_bridge80 hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j h_rest)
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

end Sound24k

end

end Koala6978.Jet4.Subcase2bSound24k
