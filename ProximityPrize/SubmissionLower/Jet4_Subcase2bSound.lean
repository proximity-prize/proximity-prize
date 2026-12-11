import ProximityPrize.SubmissionLower.Jet4_Subcase2bCertBase

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Soundness Engine for `m_p = 8000` `Subcase 2b` Certificates (`Jet4_Subcase2bSound`)

Proves the complete soundness chain connecting the pure-`ℕ`/`ℤ` executable certificate checkers in
`Jet4_Subcase2bCertBase` to the algebraic symbolic-power layer counts over any infinite field `k`
of characteristic `K1.p` (instantiated at `K1_13_6.GenericField` in `Jet4_Subcase2b.lean`).
-/

namespace Koala6978.Jet4.Subcase2bSound

noncomputable section

open Finset MvPolynomial
open K1_13 (Shape InBox)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open Koala6978.Jet4.Row4Bank8000 (cap8000 jetExponents8000 jetExponents8000_finite
  jetColumns8000 jetColumns8000_card symCount8000 layerNeed8000 maxOrder8000)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq shape4_j_eq shape4_t_eq shape4_mul_eq
  Box4Support Box4Submodule mem_box4Submodule_iff LinearBoxSubmodule mem_linearBoxSubmodule_iff
  grassmann_inf_finrank quotientSubmodule finrank_quotientSubmodule exists_gcd_quotient_submodule
  quotientSubmodule_le_box4_sub quotientSubmodule_le_linearBox_sub subbox_grassmann_gcd_split_infinite
  HasNoCommonDivisor exists_coprime_in_submodule_infinite
  linWeight MemSymbolicPower r7_symbolic_power_weight_bound_K1p
  nat_weighted_cauchy_schwarz greedyAlloc greedy_weighted_sum_le
  B_A B_A_symm B_A_mono B_A_mono_left B_A_mono_right B_A_add_left B_A_add_right)
open Koala6978.Jet4.Subcase2bCertBase
open scoped BigOperators

/-! ## Part 1: `shape4`, `pderiv 3`, and Ambient Submodule Helpers -/

section BasicAlgebra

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

theorem shape4_three_t_le_j (f : MvPolynomial (Fin 4) k) : 3 * (shape4 f).t ≤ (shape4 f).j := by
  simp only [shape4, MvPolynomial.degreeOf_eq_sup, MvPolynomial.weightedTotalDegree]
  rw [nat_mul_finset_sup]
  refine Finset.sup_le fun m hm => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun m : Fin 4 →₀ ℕ => Finsupp.weight (fun i : Fin 4 => i.val) m) hm)
  rw [finsupp_weight_old_eq]; omega

theorem shape4_j_le_two_b_add_t (f : MvPolynomial (Fin 4) k) :
    (shape4 f).j ≤ 2 * (shape4 f).b + (shape4 f).t := by
  simp only [shape4, MvPolynomial.weightedTotalDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  have hb : (m.sum fun _ e => e) ≤ f.support.sup (fun s => s.sum fun _ e => e) :=
    Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hm
  have ht : m 3 ≤ f.support.sup (fun e : Fin 4 →₀ ℕ => e 3) :=
    Finset.le_sup (f := fun e : Fin 4 →₀ ℕ => e 3) hm
  rw [finsupp_sum_eq_four] at hb
  rw [finsupp_weight_old_eq]
  omega

theorem shape4_zero : shape4 (0 : MvPolynomial (Fin 4) k) = ⟨0, 0, 0⟩ := by
  simp [shape4, MvPolynomial.weightedTotalDegree]

theorem shape4_C (c : k) : shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k) = ⟨0, 0, 0⟩ := by
  have hb : (shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k)).b = 0 := by
    simp [shape4, MvPolynomial.totalDegree_C]
  have hj : (shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k)).j = 0 := by
    simp only [shape4, MvPolynomial.weightedTotalDegree]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
    have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
    subst hm0; simp
  have ht : (shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k)).t = 0 := by
    simp [shape4, MvPolynomial.degreeOf_C]
  cases h : shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k)
  simp only [h] at hb hj ht; subst hb; subst hj; subst ht; rfl

theorem shape4_eq_zero_of_isUnit {u : MvPolynomial (Fin 4) k} (hu : IsUnit u) :
    shape4 u = ⟨0, 0, 0⟩ := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have hmul := shape4_mul_eq hu0 hv0
  have h1 : shape4 (1 : MvPolynomial (Fin 4) k) = ⟨0, 0, 0⟩ := by
    simpa using shape4_C (1 : k)
  rw [hv, h1] at hmul
  cases h : shape4 u
  simp only [h] at hmul
  congr 1 <;> omega

theorem shape4_pow_eq {f : MvPolynomial (Fin 4) k} (hf : f ≠ 0) (e : ℕ) :
    (shape4 (f ^ e)).b = e * (shape4 f).b ∧
    (shape4 (f ^ e)).j = e * (shape4 f).j ∧
    (shape4 (f ^ e)).t = e * (shape4 f).t := by
  induction e with
  | zero =>
    have h1 : shape4 (1 : MvPolynomial (Fin 4) k) = ⟨0, 0, 0⟩ := by
      simpa using shape4_C (1 : k)
    simp [h1]
  | succ n ih =>
    rw [pow_succ]
    have hm := shape4_mul_eq (pow_ne_zero n hf) hf
    refine ⟨?_, ?_, ?_⟩ <;> [rw [hm.1, ih.1]; rw [hm.2.1, ih.2.1]; rw [hm.2.2, ih.2.2]] <;> ring

theorem shape4_pderiv3_le (f : MvPolynomial (Fin 4) k) :
    (shape4 (MvPolynomial.pderiv 3 f)).b ≤ (shape4 f).b - 1 ∧
    (shape4 (MvPolynomial.pderiv 3 f)).j ≤ (shape4 f).j - 3 ∧
    (shape4 (MvPolynomial.pderiv 3 f)).t ≤ (shape4 f).t - 1 := by
  have hmem : ∀ m ∈ (MvPolynomial.pderiv 3 f).support,
      m + Finsupp.single (3 : Fin 4) 1 ∈ f.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    rw [MvPolynomial.mem_support_iff]
    intro hz; rw [hz, zero_mul] at hm; exact hm rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [shape4, MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have hle : ((m + Finsupp.single (3 : Fin 4) 1).sum fun _ e => e) ≤
        f.support.sup (fun s => s.sum fun _ e => e) :=
      Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) (hmem m hm)
    rw [finsupp_sum_eq_four] at hle ⊢
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at hle
    omega
  · simp only [shape4, MvPolynomial.weightedTotalDegree]
    refine Finset.sup_le fun m hm => ?_
    have hle : Finsupp.weight (fun i : Fin 4 => i.val) (m + Finsupp.single (3 : Fin 4) 1) ≤
        f.support.sup (fun s => Finsupp.weight (fun i : Fin 4 => i.val) s) :=
      Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => Finsupp.weight (fun i : Fin 4 => i.val) s) (hmem m hm)
    rw [finsupp_weight_old_eq] at hle ⊢
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at hle
    omega
  · simp only [shape4, MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    have hle : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) ≤ f.support.sup (fun e : Fin 4 →₀ ℕ => e 3) :=
      Finset.le_sup (f := fun e : Fin 4 →₀ ℕ => e 3) (hmem m hm)
    have hadd : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
    omega

theorem shape4_iter_pderiv3_le (f : MvPolynomial (Fin 4) k) (d : ℕ) :
    (shape4 ((MvPolynomial.pderiv 3)^[d] f)).b ≤ (shape4 f).b - d ∧
    (shape4 ((MvPolynomial.pderiv 3)^[d] f)).j ≤ (shape4 f).j - 3 * d ∧
    (shape4 ((MvPolynomial.pderiv 3)^[d] f)).t ≤ (shape4 f).t - d := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := shape4_pderiv3_le ((MvPolynomial.pderiv 3)^[n] f)
    omega

theorem pderiv3_ne_zero_and_t [CharP k K1.p] {f : MvPolynomial (Fin 4) k}
    (ht1 : 1 ≤ (shape4 f).t) (htp : (shape4 f).t < K1.p) :
    MvPolynomial.pderiv 3 f ≠ 0 ∧ (shape4 (MvPolynomial.pderiv 3 f)).t = (shape4 f).t - 1 := by
  have hne : f.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hf0 : f = 0 := MvPolynomial.support_eq_empty.mp h
    subst hf0; simp [shape4_zero] at ht1
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support hne (fun e : Fin 4 →₀ ℕ => e 3)
  have hm3 : m 3 = (shape4 f).t := by
    simpa [shape4, MvPolynomial.degreeOf_eq_sup] using hmax.symm
  let m' : Fin 4 →₀ ℕ := m - Finsupp.single 3 1
  have hm'_add : m' + Finsupp.single 3 1 = m := by
    ext i; fin_cases i <;> simp [m'] <;> omega
  have hm'3 : m' 3 = (shape4 f).t - 1 := by simp [m', hm3]
  have hcoeff_ne : (MvPolynomial.pderiv 3 f).coeff m' ≠ 0 := by
    rw [MvPolynomial.coeff_pderiv, hm'_add]
    have hcm0 : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hnat0 : ((m' 3 + 1 : ℕ) : k) ≠ 0 := by
      have heq : m' 3 + 1 = (shape4 f).t := by omega
      rw [heq]
      intro hzero
      have hdvd : K1.p ∣ (shape4 f).t := (CharP.cast_eq_zero_iff k K1.p _).mp hzero
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hnat0' : (m' 3 : k) + 1 ≠ 0 := by exact_mod_cast hnat0
    exact mul_ne_zero hcm0 hnat0'
  have hne0 : MvPolynomial.pderiv 3 f ≠ 0 := fun hz => hcoeff_ne (by simp [hz])
  have hge : (shape4 f).t - 1 ≤ (shape4 (MvPolynomial.pderiv 3 f)).t := by
    rw [← hm'3]
    simp only [shape4, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun e : Fin 4 →₀ ℕ => e 3) (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
  exact ⟨hne0, le_antisymm (shape4_pderiv3_le f).2.2 hge⟩

theorem iter_pderiv3_ne_zero [CharP k K1.p] {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0) {d : ℕ}
    (hd : d ≤ (shape4 f).t) (htp : (shape4 f).t < K1.p) :
    (MvPolynomial.pderiv 3)^[d] f ≠ 0 ∧ (shape4 ((MvPolynomial.pderiv 3)^[d] f)).t = (shape4 f).t - d := by
  induction d with
  | zero => exact ⟨hf0, by simp⟩
  | succ n ih =>
    obtain ⟨hne_n, ht_n⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨hne', ht'⟩ := pderiv3_ne_zero_and_t (f := (MvPolynomial.pderiv 3)^[n] f) (by omega) (by omega)
    exact ⟨hne', by omega⟩

theorem isRelPrime_pderiv3 [CharP k K1.p] {q : MvPolynomial (Fin 4) k}
    (hq : Irreducible q) (ht1 : 1 ≤ (shape4 q).t) (htp : (shape4 q).t < K1.p) :
    IsRelPrime q (MvPolynomial.pderiv 3 q) := by
  have hne := (pderiv3_ne_zero_and_t ht1 htp).1
  have hndvd : ¬ q ∣ MvPolynomial.pderiv 3 q := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun hz => hne (by simp [hc, hz])
    have hmul := shape4_mul_eq hq.ne_zero hc0
    have hle := (shape4_pderiv3_le q).2.2
    rw [← hc] at hmul
    omega
  exact hq.isRelPrime_iff_not_dvd.mpr hndvd

/-- Ambient `m_p = 8000` polynomial submodule `B₀ = restrictSupport k jetExponents8000`. -/
def jetSubmodule8000 (k : Type*) [Field k] : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k jetExponents8000

/-- Box-restricted ambient submodule `B₂ = restrictSupport k (jetExponents8000 ∩ Box4Support B J T)`. -/
def jetBoxSubmodule (k : Type*) [Field k] (B J T : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k (jetExponents8000 ∩ Box4Support B J T)

/-- Shifted convex-hull ambient submodule `restrictSupport k (jetExponentsShift B J T shift)`. -/
def jetSubmoduleShift (k : Type*) [Field k] (B J T shift : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k (jetExponentsShift B J T shift)

theorem jetSubmodule8000_finite : Module.Finite k (jetSubmodule8000 k) :=
  MvPolynomial.restrictSupport_finite jetExponents8000_finite

theorem jetSubmodule8000_finrank : Module.finrank k (jetSubmodule8000 k) = S4_8000 := by
  have heq : jetExponents8000 = (jetColumns8000 : Set JetExp) := by
    ext m; simp [jetColumns8000]
  unfold jetSubmodule8000
  rw [heq, MvPolynomial.finrank_restrictSupport_finset, jetColumns8000_card]

theorem jetBoxSubmodule_finite (B J T : ℕ) : Module.Finite k (jetBoxSubmodule k B J T) :=
  MvPolynomial.restrictSupport_finite (jetExponents8000_finite.subset Set.inter_subset_left)

theorem jetBoxSubmodule_le_jetSubmodule8000 (B J T : ℕ) :
    jetBoxSubmodule k B J T ≤ jetSubmodule8000 k := by
  intro f hf
  rw [jetSubmodule8000, MvPolynomial.mem_restrictSupport_iff]
  rw [jetBoxSubmodule, MvPolynomial.mem_restrictSupport_iff] at hf
  exact hf.trans Set.inter_subset_left

theorem jetBoxSubmodule_le_box4 (B J T : ℕ) :
    jetBoxSubmodule k B J T ≤ Box4Submodule k B J T := by
  intro f hf
  rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
  rw [jetBoxSubmodule, MvPolynomial.mem_restrictSupport_iff] at hf
  exact hf.trans Set.inter_subset_right

theorem jetBoxSubmodule_finrank (B J T : ℕ) :
    Module.finrank k (jetBoxSubmodule k B J T) = ambCount8000 B J T := by
  let S : Finset JetExp := jetColumns8000.filter (fun m => fitsBox8000 B J T m)
  have heq : jetExponents8000 ∩ Box4Support B J T = (S : Set JetExp) := by
    ext m
    simp only [Set.mem_inter_iff, Finset.mem_coe, S, Finset.mem_filter, jetColumns8000,
      Set.Finite.mem_toFinset, fitsBox8000, decide_eq_true_eq, Box4Support, Set.mem_setOf_eq]
    have hg : (m.sum fun _ c => c) = m.weight gradeWeight := by
      rw [finsupp_sum_eq_four, finsupp_weight_grade_eq]
    have ho : (m.sum fun i c => i.val * c) = m.weight oldWeight := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, finsupp_weight_oldWeight_eq]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
    rw [hg, ho]
  unfold jetBoxSubmodule ambCount8000
  rw [heq, MvPolynomial.finrank_restrictSupport_finset]

theorem jetSubmoduleShift_finite (B J T shift : ℕ) :
    Module.Finite k (jetSubmoduleShift k B J T shift) :=
  MvPolynomial.restrictSupport_finite (jetExponentsShift_finite B J T shift)

theorem jetSubmoduleShift_finrank_le (B J T shift : ℕ) :
    Module.finrank k (jetSubmoduleShift k B J T shift) ≤ ambCount8000_ub_shift B J T shift := by
  have heq : jetExponentsShift B J T shift = ((jetExponentsShift_finite B J T shift).toFinset : Set JetExp) := by
    ext m; simp
  unfold jetSubmoduleShift
  rw [heq, MvPolynomial.finrank_restrictSupport_finset]
  exact ambCount8000_ub_shift_ge B J T shift

theorem jetBoxSubmodule_le_jetSubmoduleShift {bs js ts rb rj rt shift : ℕ}
    (hb : bs ≤ rb) (hj : js ≤ rj) (ht : ts ≤ rt) :
    jetBoxSubmodule k bs js ts ≤ jetSubmoduleShift k rb rj rt shift := by
  intro f hf
  rw [jetSubmoduleShift, MvPolynomial.mem_restrictSupport_iff]
  rw [jetBoxSubmodule, MvPolynomial.mem_restrictSupport_iff] at hf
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
If `W₂ ≤ jetSubmodule8000 k ⊓ Box4Submodule k B2b B2j B2t` and `h ≠ 0` satisfies
`hb_lo ≤ (shape4 h).b`, `hj_lo ≤ (shape4 h).j`, `ht_lo ≤ (shape4 h).t`, then
`quotientSubmodule W₂ h ≤ jetSubmoduleShift k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo`! -/
theorem quotientSubmodule_le_jetSubmoduleShift {B2b B2j B2t hb_lo hj_lo ht_lo : ℕ}
    {W₂ : Submodule k (MvPolynomial (Fin 4) k)}
    (hW₂_jet : W₂ ≤ jetSubmodule8000 k)
    (hW₂_box : W₂ ≤ Box4Submodule k B2b B2j B2t)
    {h : MvPolynomial (Fin 4) k} (hh : h ≠ 0)
    (hb : hb_lo ≤ (shape4 h).b) (hj : hj_lo ≤ (shape4 h).j) (ht : ht_lo ≤ (shape4 h).t) :
    quotientSubmodule W₂ h ≤
      jetSubmoduleShift k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo := by
  let wHull : Fin 1 → Fin 4 → ℕ := fun _ => ![1759, 3227, 3227, 3227]
  let CHull : Fin 1 → ℕ := fun _ => 23032197
  have hW₂_lin : W₂ ≤ LinearBoxSubmodule k wHull CHull := by
    intro f hf
    rw [mem_linearBoxSubmodule_iff]
    intro r
    have hfj := (MvPolynomial.mem_restrictSupport_iff k).mp (hW₂_jet hf)
    simp only [MvPolynomial.weightedTotalDegree]
    refine Finset.sup_le fun m hm => ?_
    have hl := jetExponents8000_linear_hull (hfj hm)
    have hweq : Finsupp.weight (wHull r) m = 1759 * m.weight gradeWeight + 1468 * (m 1 + m 2 + m 3) := by
      simp [wHull, Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
      omega
    rw [hweq]; exact hl
  have hq_lin := quotientSubmodule_le_linearBox_sub hW₂_lin hh
  have hq_box := quotientSubmodule_le_box4_sub hW₂_box hh
  have hq_box0 := quotientSubmodule_le_box4_sub (b₂ := 10667) (j₂ := 4667) (t₂ := 1390) (by
    intro f hf
    rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    obtain ⟨h1, h2, h3, _⟩ := (MvPolynomial.mem_restrictSupport_iff k).mp (hW₂_jet hf) hm
    have hg : m.sum (fun _ c => c) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    have ho : m.sum (fun i c => i.val * c) = m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    exact ⟨hg ▸ h1, ho ▸ h2, h3⟩) hh
  have hh_hull : 1759 * hb_lo ≤ h.weightedTotalDegree (wHull 0) := by
    have h1 : 1759 * (shape4 h).b ≤ h.weightedTotalDegree (wHull 0) := by
      rw [shape4_b_eq]
      simp only [MvPolynomial.weightedTotalDegree]
      rw [nat_mul_finset_sup]
      refine Finset.sup_le fun m hm => ?_
      refine le_trans ?_ (Finset.le_sup (f := Finsupp.weight (wHull 0)) hm)
      simp [wHull, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four]
      omega
    omega
  intro q hq
  rw [jetSubmoduleShift, MvPolynomial.mem_restrictSupport_iff]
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
  have hm_hull : Finsupp.weight (wHull 0) m ≤ 23032197 - 1759 * hb_lo := by
    have hsup : Finsupp.weight (wHull 0) m ≤ q.weightedTotalDegree (wHull 0) := Finset.le_sup hm
    dsimp only [CHull] at hl
    omega
  have hweq : Finsupp.weight (wHull 0) m = 1759 * m.weight gradeWeight + 1468 * (m 1 + m 2 + m 3) := by
    simp [wHull, Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    omega
  have hu_le : m 1 + m 2 + m 3 ≤ 4667 := by
    have : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    omega
  refine ⟨le_min (by omega) (by omega), le_min (by omega) (by omega), le_min (by omega) (by omega), ?_⟩
  unfold capLinShift
  refine le_trans ?_ (le_max_left _ _)
  exact le_min hu_le (by omega)

/-- Direct wrapper: if `∀ q ∈ U, h * q ∈ jetBoxSubmodule k B2b B2j B2t`, then `U ≤ jetSubmoduleShift`. -/
theorem submodule_le_jetSubmoduleShift_of_mul_mem {B2b B2j B2t hb_lo hj_lo ht_lo : ℕ}
    {U : Submodule k (MvPolynomial (Fin 4) k)}
    {h : MvPolynomial (Fin 4) k} (hh : h ≠ 0)
    (hb : hb_lo ≤ (shape4 h).b) (hj : hj_lo ≤ (shape4 h).j) (ht : ht_lo ≤ (shape4 h).t)
    (hmem : ∀ q ∈ U, h * q ∈ jetBoxSubmodule k B2b B2j B2t) :
    U ≤ jetSubmoduleShift k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo := by
  have h1 := quotientSubmodule_le_jetSubmoduleShift
    (W₂ := jetBoxSubmodule k B2b B2j B2t)
    (jetBoxSubmodule_le_jetSubmodule8000 B2b B2j B2t)
    (jetBoxSubmodule_le_box4 B2b B2j B2t) hh hb hj ht
  exact fun q hq => h1 (hmem q hq)

end BasicAlgebra

/-! ## Part 2: Abstract Context `Subcase2bCtx` and Table Validity Predicates -/

/-- Symbolic-power intersection submodule `I^{(r)} := ⋂_{i ∈ T} (P i)^{(r)}` as a `k`-submodule. -/
def symPowSubmodule {k ι : Type*} [Field k] (T : Finset ι)
    (P : ι → Ideal (MvPolynomial (Fin 4) k)) (hP : ∀ i ∈ T, (P i).IsPrime) (r : ℕ) :
    Submodule k (MvPolynomial (Fin 4) k) where
  carrier := { f | ∀ (i : ι) (hi : i ∈ T), @MemSymbolicPower 4 k _ (P i) (hP i hi) r f }
  add_mem' := fun {a b} ha hb i hi => by
    haveI := hP i hi
    have h1 := ha i hi; have h2 := hb i hi
    unfold MemSymbolicPower at h1 h2 ⊢
    rw [map_add]; exact Ideal.add_mem _ h1 h2
  zero_mem' := fun i hi => by
    haveI := hP i hi
    unfold MemSymbolicPower; rw [map_zero]; exact Ideal.zero_mem _
  smul_mem' := fun c {f} hf i hi => by
    haveI := hP i hi
    have h1 := hf i hi
    unfold MemSymbolicPower at h1 ⊢
    rw [MvPolynomial.smul_eq_C_mul, map_mul]
    exact Ideal.mul_mem_left _ _ h1

theorem mem_symPowSubmodule_iff {k ι : Type*} [Field k] {T : Finset ι}
    {P : ι → Ideal (MvPolynomial (Fin 4) k)} {hP : ∀ i ∈ T, (P i).IsPrime} {r : ℕ}
    {f : MvPolynomial (Fin 4) k} :
    f ∈ symPowSubmodule T P hP r ↔
      ∀ (i : ι) (hi : i ∈ T), @MemSymbolicPower 4 k _ (P i) (hP i hi) r f := Iff.rfl

/-- Validity of precomputed step-4 2D `wSub` table (`182 × 64` `(b, j, t, card)` entries). -/
def WSubValid (wSub : WSubTable) : Prop :=
  ∀ i : ℕ, i ≤ 11628 →
    let e := wSubGet wSub i
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1

/-- Validity of precomputed `b2Tab` box table (`(b, j, t, card)` entries). -/
def B2TabValid (b2Tab : Array (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ i : ℕ, i < b2Tab.size →
    let e := b2Tab[i]!
    e.2.2.2 = ambCount8000 e.1 e.2.1 e.2.2.1

/-- Validity of a `gOwnRow` (`length 14`, scaled by `10^6`) at threshold `W_own = W_lo - 1`:
for EVERY irreducible `q` with `W(q) < W_lo` (and `1 ≤ j(q)`), `10^6 * ∑_{i ∈ T} vP i q * w i ≤ gOwnRow[k]! * slopeVal k q * CAP_UNIT`. -/
def GOwnRowValid {k ι : Type*} [Field k] (T : Finset ι) (w : ι → ℕ)
    (vP : ι → MvPolynomial (Fin 4) k → ℕ) (W_lo : ℕ) (gOwnRow : Array ℕ) : Prop :=
  gOwnRow.size = 14 ∧
  ∀ q : MvPolynomial (Fin 4) k, Irreducible q →
    linWeight 1 5 9 (shape4 q) < W_lo → (shape4 q).t ≤ 1390 →
    ∀ kIdx < 14,
      1000000 * (∑ i ∈ T, vP i q * w i) ≤
        gOwnRow[kIdx]! * slopeVal kIdx (shape4 q).b (shape4 q).j (shape4 q).t * CAP_UNIT

/-- Abstract algebraic context for `Subcase 2b` at a fixed non-persistent prime family `T`
with minimum-weight irreducible `g0 ∈ ⋂_{i ∈ T} P i`. -/
structure Subcase2bCtx (k ι : Type*) [Field k] [CharP k K1.p] [Infinite k] where
  T : Finset ι
  P : ι → Ideal (MvPolynomial (Fin 4) k)
  w : ι → ℕ
  vP : ι → MvPolynomial (Fin 4) k → ℕ
  hP : ∀ i ∈ T, (P i).IsPrime
  hht : ∀ i ∈ T, (P i).height ≤ 2
  hnoncyl : ∀ i ∈ T, ∀ f ∈ P i, f ≠ 0 → 2 ≤ (shape4 f).j ∧ 1 ≤ (shape4 f).b
  vP_zero_of_not_mem : ∀ i ∈ T, ∀ f, f ∉ P i → vP i f = 0
  vP_pos_of_mem : ∀ i ∈ T, ∀ f, f ∈ P i → f ≠ 0 → 1 ≤ vP i f
  vP_mem_symPow : ∀ (i : ι) (hi : i ∈ T) (f : MvPolynomial (Fin 4) k),
    @MemSymbolicPower 4 k _ (P i) (hP i hi) (vP i f) f
  vP_ge_of_mem_symPow : ∀ (i : ι) (hi : i ∈ T) (r : ℕ) (f : MvPolynomial (Fin 4) k),
    f ≠ 0 → @MemSymbolicPower 4 k _ (P i) (hP i hi) r f → r ≤ vP i f
  vP_mul : ∀ i ∈ T, ∀ f g, f ≠ 0 → g ≠ 0 → vP i (f * g) = vP i f + vP i g
  vP_row3_le_one : ∀ i ∈ T, ∀ q, Irreducible q → (shape4 q).t = 0 → vP i q ≤ 1
  vP_deriv3 : ∀ i ∈ T, ∀ f, f ≠ 0 → MvPolynomial.pderiv 3 f ≠ 0 → vP i f - 1 ≤ vP i (MvPolynomial.pderiv 3 f)
  /-- Weighted bent-chart mixed Bézout bound on `g0_box` for ANY coprime `f₁, f₂`. -/
  bent_bound : ∀ (g0_box : Shape) (g0 : MvPolynomial (Fin 4) k),
    Irreducible g0 → 1 ≤ (shape4 g0).t → (shape4 g0).t < K1.p →
    (∀ i ∈ T, g0 ∈ P i) → InBox (shape4 g0) g0_box →
    g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
    ∀ f₁ f₂ : MvPolynomial (Fin 4) k, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
      1920 * (∑ i ∈ T, vP i f₁ * vP i f₂ * w i) ≤
        B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂))
  /-- Minimizer `g0` of `W(shape4 g) = b + 5*j + 9*t` in `⋂_{i ∈ T} P i \ {0}`. -/
  g0 : MvPolynomial (Fin 4) k
  hg0_irred : Irreducible g0
  hg0_t_pos : 1 ≤ (shape4 g0).t
  hg0_t_lt : (shape4 g0).t < K1.p
  hg0_mem : ∀ i ∈ T, g0 ∈ P i
  hg0_min : ∀ f, f ≠ 0 → (∀ i ∈ T, f ∈ P i) →
    linWeight 1 5 9 (shape4 g0) ≤ linWeight 1 5 9 (shape4 f)
  /-- Strong induction hypothesis on subsets `T' ⊆ T` with strictly smaller `C_W`. -/
  ih_cap : ∀ (T' : Finset ι), T' ⊆ T → ∀ C_W' : ℕ,
    C_W' < linWeight 1 5 9 (shape4 g0) →
    (∃ f : MvPolynomial (Fin 4) k, f ≠ 0 ∧ (∀ i ∈ T', f ∈ P i) ∧ linWeight 1 5 9 (shape4 f) ≤ C_W') →
    (∑ i ∈ T', w i) ≤ capW8000 C_W' * CAP_UNIT

namespace Subcase2bCtx

variable {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι)

abbrev mass (T' : Finset ι) : ℕ := ∑ i ∈ T', ctx.w i

abbrev M : ℕ := ctx.mass ctx.T

abbrev CW : ℕ := linWeight 1 5 9 (shape4 ctx.g0)

abbrev symPow (r : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  symPowSubmodule ctx.T ctx.P ctx.hP r

theorem vP_pow {i : ι} (hi : i ∈ ctx.T) {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0) (e : ℕ) :
    ctx.vP i (f ^ e) = e * ctx.vP i f := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ctx.vP_zero_of_not_mem i hi 1 fun h1 =>
      (ctx.hP i hi).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  | succ n ihn =>
    rw [pow_succ, ctx.vP_mul i hi _ _ (pow_ne_zero n hf0) hf0, ihn]; ring

theorem vP_iter_deriv3 {i : ι} (hi : i ∈ ctx.T) {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0)
    (htp : (shape4 f).t < K1.p) :
    ∀ d ≤ (shape4 f).t, ctx.vP i f - d ≤ ctx.vP i ((MvPolynomial.pderiv 3)^[d] f) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ n ih =>
    intro hle
    have hih := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hne_n := (iter_pderiv3_ne_zero hf0 (d := n) (by omega) htp).1
    have hne_n1 : MvPolynomial.pderiv 3 ((MvPolynomial.pderiv 3)^[n] f) ≠ 0 := by
      rw [← Function.iterate_succ_apply' (MvPolynomial.pderiv (R := k) 3) n f]
      exact (iter_pderiv3_ne_zero hf0 (d := n + 1) (by omega) htp).1
    have hstep := ctx.vP_deriv3 i hi _ hne_n hne_n1
    omega

theorem vP_eq_zero_of_j_eq_zero {i : ι} (hi : i ∈ ctx.T) {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0)
    (hj0 : (shape4 f).j = 0) : ctx.vP i f = 0 := by
  refine ctx.vP_zero_of_not_mem i hi f fun hmem => ?_
  have := (ctx.hnoncyl i hi f hmem hf0).1
  omega

theorem vP_le_two_j {i : ι} (hi : i ∈ ctx.T) {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0) :
    ctx.vP i f ≤ 2 * (shape4 f).j := by
  have hr7 := r7_symbolic_power_weight_bound_K1p ({i} : Finset ι) ctx.P
    (fun j hj => ctx.hP j (Finset.mem_singleton.mp hj ▸ hi))
    (fun j hj => ctx.hht j (Finset.mem_singleton.mp hj ▸ hi))
    (W_b := 0) (W_j := 1) (W_t := 0) (C_W := 1)
    (fun g hg hg0 => by
      have hgP : g ∈ ctx.P i := by
        simpa using (Ideal.mem_iInf.mp hg) i
      have hj2 := (ctx.hnoncyl i hi g hgP hg0).1
      unfold linWeight; omega)
    hf0
    (fun j hj => by
      rcases Finset.mem_singleton.mp hj with rfl
      exact ctx.vP_mem_symPow j hi f)
  unfold linWeight at hr7
  omega

theorem vP_r7_W_subset {T' : Finset ι} (hsub : T' ⊆ ctx.T) {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0)
    {j C_W' : ℕ} (hge : ∀ i ∈ T', j ≤ ctx.vP i f)
    (hmin : ∀ g, g ≠ 0 → (∀ i ∈ T', g ∈ ctx.P i) → C_W' ≤ linWeight 1 5 9 (shape4 g)) :
    j * C_W' ≤ 2 * linWeight 1 5 9 (shape4 f) := by
  refine r7_symbolic_power_weight_bound_K1p T' ctx.P
    (fun i hi => ctx.hP i (hsub hi))
    (fun i hi => ctx.hht i (hsub hi))
    (fun g hg hg0 => hmin g hg0 fun i hi => by
      have h1 := Ideal.mem_iInf.mp hg i
      exact Ideal.mem_iInf.mp h1 hi)
    hf0
    (fun i hi => ?_)
  have h1 := ctx.vP_mem_symPow i (hsub hi) f
  have hle := hge i hi
  -- Monotonicity of MemSymbolicPower in order r: P^(v) ⊆ P^(j) for j ≤ v
  unfold MemSymbolicPower at h1 ⊢
  exact Ideal.pow_le_pow_right hle h1

/-- Minimum weight `W(shape4 g) ≥ 11` for any nonzero `g ∈ P i` (since `j ≥ 2, b ≥ 1`). -/
theorem eleven_le_W_of_mem {i : ι} (hi : i ∈ ctx.T) {g : MvPolynomial (Fin 4) k}
    (hgP : g ∈ ctx.P i) (hg0 : g ≠ 0) : 11 ≤ linWeight 1 5 9 (shape4 g) := by
  have ⟨hj2, hb1⟩ := ctx.hnoncyl i hi g hgP hg0
  unfold linWeight; omega

/-- For any nonempty `T' ⊆ T` and any `f ≠ 0` with `∀ i ∈ T', j ≤ vP i f`,
`T'` is empty whenever `2 * W(f) < 11 * j`! -/
theorem tail_empty_of_high_order {T' : Finset ι} (hsub : T' ⊆ ctx.T)
    {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0) {j : ℕ}
    (hge : ∀ i ∈ T', j ≤ ctx.vP i f) (hbig : 2 * linWeight 1 5 9 (shape4 f) < 11 * j) :
    T' = ∅ := by
  by_contra hne
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hr7 := ctx.vP_r7_W_subset hsub hf0 hge (C_W' := 11) fun g hg0 hall =>
    ctx.eleven_le_W_of_mem (hsub hi0) (hall i0 hi0) hg0
  omega

/-- **Key Tail-Mass Ratio Lemma (`tailCapU` soundness):**
For ANY `f ≠ 0` with `shape4 f ≤ (B, J, T_b)` and ANY `j ≥ 1`, letting `T_j := T.filter (fun i => j ≤ vP i f)`:
if `capW8000 W_lo * CAP_UNIT ≤ M` and `W_lo ≤ CW`, then
`mass T_j * capW8000 W_lo ≤ tailCapU (capW8000 W_lo) B J T_b j * M`! -/
theorem tailMass_mul_le_tailCapU {W_lo B J T_b j : ℕ} (hj1 : 1 ≤ j)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0)
    (hfb : (shape4 f).b ≤ B) (hfj : (shape4 f).j ≤ J) (hft : (shape4 f).t ≤ T_b) :
    ctx.mass (ctx.T.filter fun i => j ≤ ctx.vP i f) * capW8000 W_lo ≤
      tailCapU (capW8000 W_lo) B J T_b j * ctx.M := by
  set Tj := ctx.T.filter fun i => j ≤ ctx.vP i f
  set MA_u := capW8000 W_lo
  unfold tailCapU
  split_ifs with hgt
  · have hemp : Tj = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi hle
      have := ctx.vP_le_two_j hi hf0
      omega
    simp [mass, hemp]
  · by_cases hcap_lt : capW8000 ((2 * (B + 5 * J + 9 * T_b)) / j) < MA_u
    · rw [min_eq_left hcap_lt.le]
      -- Since capW8000 wu < capW8000 W_lo, by monotonicity wu < W_lo ≤ CW!
      set wu := (2 * (B + 5 * J + 9 * T_b)) / j
      have hwu_lt : wu < ctx.CW := by
        by_contra hge
        have h1 : MA_u ≤ capW8000 wu := capW8000_mono (by omega)
        omega
      -- Either Tj = ∅ or ∃ g ∈ J(Tj) \ {0} with W(g) ≤ wu!
      by_cases hne : Tj.Nonempty
      · have hex : ∃ g : MvPolynomial (Fin 4) k, g ≠ 0 ∧ (∀ i ∈ Tj, g ∈ ctx.P i) ∧
            linWeight 1 5 9 (shape4 g) ≤ wu := by
          by_contra hno
          push Not at hno
          have hr7 := ctx.vP_r7_W_subset (Finset.filter_subset _ _) hf0
            (C_W' := wu + 1)
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun g hg0 hall => Nat.succ_le_of_lt (hno g hg0 hall))
          have hWf : linWeight 1 5 9 (shape4 f) ≤ B + 5 * J + 9 * T_b := by
            unfold linWeight; omega
          have hdiv : j * (wu + 1) > 2 * (B + 5 * J + 9 * T_b) := by
            have := Nat.lt_mul_div_succ (2 * (B + 5 * J + 9 * T_b)) (by omega : 0 < j)
            omega
          omega
        have hih := ctx.ih_cap Tj (Finset.filter_subset _ _) wu hwu_lt hex
        calc ctx.mass Tj * MA_u
            ≤ (capW8000 wu * CAP_UNIT) * MA_u := Nat.mul_le_mul_right _ hih
          _ = capW8000 wu * (MA_u * CAP_UNIT) := by ring
          _ ≤ capW8000 wu * ctx.M := Nat.mul_le_mul_left _ hM
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [mass, hne]
    · rw [min_eq_right (le_of_not_gt hcap_lt)]
      have hsub_m : ctx.mass Tj ≤ ctx.M :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact (Nat.mul_le_mul_right MA_u hsub_m).trans_eq (mul_comm _ _)

/-! ### Theorem 6.1: `wCapCountN_sound` -/

theorem wCapCountN_sound {wSub : WSubTable} (hwSub : WSubValid wSub)
    {W_lo r : ℕ} (hr : 1 ≤ r) (hWlo : W_lo ≤ ctx.CW) :
    Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
      wCapCountN wSub r W_lo := by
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
  unfold wCapCountN
  dsimp only
  change Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
    if B_MAX8000 + 5 * J_MAX8000 + 9 * T_MAX8000 < L then 0
    else
      let idx := min (L / 4) 11628
      let entry := wSubGet wSub idx
      if entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L then S4_8000 - entry.2.2.2
      else S4_8000
  haveI : Module.Finite k (jetSubmodule8000 k) := jetSubmodule8000_finite
  by_cases hDw : B_MAX8000 + 5 * J_MAX8000 + 9 * T_MAX8000 < L
  · rw [if_pos hDw]
    have hbot : jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ := by
      rw [eq_bot_iff]
      intro f ⟨hfj, hfr⟩
      by_contra hf0
      have hLf := hno_small f hf0 hfr
      have hfb : (shape4 f).b ≤ B_MAX8000 := by
        simp only [shape4, MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).1
        have hg : (m.sum fun _ e => e) = m.weight gradeWeight := by
          rw [finsupp_sum_eq_four, finsupp_weight_grade_eq]
        rw [hg]; exact h1
      have hfj' : (shape4 f).j ≤ J_MAX8000 := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).2.1
        have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
          rw [finsupp_weight_old_eq, finsupp_weight_oldWeight_eq]
        rw [ho]; exact h1
      have hft : (shape4 f).t ≤ T_MAX8000 := by
        simp only [shape4, MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).2.2.1
      unfold linWeight at hLf
      omega
    rw [hbot]; simp
  · rw [if_neg hDw]
    set idx := min (L / 4) 11628
    set entry := wSubGet wSub idx
    by_cases hbox : entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L
    · rw [if_pos hbox]
      have hdisj : (jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ⊓
          jetBoxSubmodule k entry.1 entry.2.1 entry.2.2.1 = ⊥ := by
        rw [eq_bot_iff]
        intro f ⟨⟨_, hfr⟩, hfb⟩
        by_contra hf0
        have hLf := hno_small f hf0 hfr
        have hbox_f := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 entry.1 entry.2.1 entry.2.2.1 hfb)
        have hb_f := hbox_f.1
        have hj_f := hbox_f.2.1
        have ht_f := hbox_f.2.2
        unfold linWeight at hLf
        omega
      have hgr := grassmann_inf_finrank
        (B₀ := jetSubmodule8000 k)
        (W := jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)
        (B₂ := jetBoxSubmodule k entry.1 entry.2.1 entry.2.2.1)
        inf_le_left (jetBoxSubmodule_le_jetSubmodule8000 _ _ _)
      rw [hdisj, finrank_bot, add_zero, jetSubmodule8000_finrank, jetBoxSubmodule_finrank] at hgr
      change Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_8000 - entry.2.2.2
      have hcard : entry.2.2.2 ≤ ambCount8000 entry.1 entry.2.1 entry.2.2.1 :=
        hwSub idx (min_le_right _ _)
      omega
    · rw [if_neg hbox]
      have hsub := Submodule.finrank_mono (inf_le_left : jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r ≤ jetSubmodule8000 k)
      rwa [jetSubmodule8000_finrank] at hsub

/-! ### Theorem 6.2: `checkExNumN_sound` -/

private theorem exR7Loop_eq_sum (W_hi t_lo MA_u v0 n acc : ℕ) :
    exR7Loop W_hi t_lo MA_u v0 n acc =
      acc + ∑ i ∈ Finset.range n,
        min (capW8000 (min (W_hi - (if v0 + i ≤ t_lo + 1 then 25 * (v0 + i - 1) else 25))
                           ((2 * W_hi) / (v0 + i)))) MA_u := by
  induction n generalizing v0 acc with
  | zero => simp [exR7Loop]
  | succ m ih =>
    simp only [exR7Loop, Finset.sum_range_succ']
    rw [ih (v0 + 1)]
    have hcongr : ∀ i ∈ Finset.range m,
        min (capW8000 (min (W_hi - (if v0 + 1 + i ≤ t_lo + 1 then 25 * (v0 + 1 + i - 1) else 25))
                           ((2 * W_hi) / (v0 + 1 + i)))) MA_u =
        min (capW8000 (min (W_hi - (if v0 + (i + 1) ≤ t_lo + 1 then 25 * (v0 + (i + 1) - 1) else 25))
                           ((2 * W_hi) / (v0 + (i + 1))))) MA_u := fun i _ => by
      have : v0 + 1 + i = v0 + (i + 1) := by omega
      rw [this]
    rw [Finset.sum_congr rfl hcongr]
    simp only [Nat.add_zero]; omega

theorem checkExNumN_sound {b_hi j_hi t_lo t_hi W_lo W_hi ex_num : ℕ}
    (htlo : 1 ≤ t_lo) (htlo_le : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi)
    (hthi : (shape4 ctx.g0).t ≤ t_hi) (ht22 : t_hi ≤ 22)
    (hWlo_pos : 1 ≤ W_lo)
    (hWlo : W_lo ≤ ctx.CW) (hWhi : ctx.CW ≤ W_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hchk : checkExNumN W_lo W_hi t_lo (g0Box b_hi j_hi t_hi) (mkBAGram (g0Box b_hi j_hi t_hi)) ex_num = true) :
    EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M := by
  set MA_u := capW8000 W_lo
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  set g0B := g0Box b_hi j_hi t_hi
  have ht_p : (shape4 ctx.g0).t < K1.p := by
    have hp : 15000 < K1.p := by decide
    omega
  have hg0_pos : 1 ≤ (shape4 ctx.g0).t := htlo.trans htlo_le
  have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) (by omega)
  have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
  -- Mass bound on T_{≥ v} for any v ≥ 2
  have hT2_mass : ∀ (v : ℕ), 2 ≤ v →
      let drop := if v ≤ t_lo + 1 then 25 * (v - 1) else 25
      let wu := min (W_hi - drop) ((2 * W_hi) / v)
      ctx.mass (ctx.T.filter fun i => v ≤ ctx.vP i ctx.g0) * MA_u ≤
        min (capW8000 wu) MA_u * ctx.M := by
    intro v hv
    set drop := if v ≤ t_lo + 1 then 25 * (v - 1) else 25
    set wu := min (W_hi - drop) ((2 * W_hi) / v)
    set Tv := ctx.T.filter fun i => v ≤ ctx.vP i ctx.g0
    -- Derivative witness `d = if v ≤ t_lo + 1 then v - 1 else 1`
    set d := if v ≤ t_lo + 1 then v - 1 else 1
    have hd_pos : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
    have hd_le : d ≤ (shape4 ctx.g0).t := by dsimp [d]; split_ifs <;> omega
    have hd_le_v : d ≤ v - 1 := by dsimp [d]; split_ifs <;> omega
    have hdrop_eq : drop = 25 * d := by dsimp [drop, d]; split_ifs <;> omega
    obtain ⟨hder_ne, _⟩ := iter_pderiv3_ne_zero ctx.hg0_irred.ne_zero hd_le ht_p
    have hder_shape := shape4_iter_pderiv3_le ctx.g0 d
    have hder_mem : ∀ i ∈ Tv, (MvPolynomial.pderiv 3)^[d] ctx.g0 ∈ ctx.P i := by
      intro i hi
      have hvi : v ≤ ctx.vP i ctx.g0 := (Finset.mem_filter.mp hi).2
      have hvd := ctx.vP_iter_deriv3 (Finset.filter_subset _ _ hi) ctx.hg0_irred.ne_zero ht_p d hd_le
      by_contra hnm
      have hz := ctx.vP_zero_of_not_mem i (Finset.filter_subset _ _ hi) _ hnm
      omega
    have hder_W : linWeight 1 5 9 (shape4 ((MvPolynomial.pderiv 3)^[d] ctx.g0)) ≤ ctx.CW - 25 * d := by
      unfold CW linWeight
      have h3t := shape4_three_t_le_j ctx.g0
      have hb_ge : d ≤ (shape4 ctx.g0).b := by
        have h2b := shape4_j_le_two_b_add_t ctx.g0; omega
      omega
    have hder_lt : linWeight 1 5 9 (shape4 ((MvPolynomial.pderiv 3)^[d] ctx.g0)) < ctx.CW := by
      have h3t := shape4_three_t_le_j ctx.g0
      have h2b := shape4_j_le_two_b_add_t ctx.g0
      have hcw_ge : 25 * d ≤ ctx.CW := by unfold CW linWeight; omega
      omega
    dsimp only
    change ctx.mass Tv * MA_u ≤ min (capW8000 wu) MA_u * ctx.M
    by_cases hcap_lt : capW8000 wu < MA_u
    · rw [min_eq_left hcap_lt.le]
      -- We get a witness in J(Tv)\{0} of weight ≤ min (CW - 25*d) ((2*CW)/v) ≤ wu, and strictly < CW!
      by_cases hne : Tv.Nonempty
      · have hwu_lt_or_use : ∃ cW' : ℕ, cW' < ctx.CW ∧ cW' ≤ wu ∧
            ∃ g : MvPolynomial (Fin 4) k, g ≠ 0 ∧ (∀ i ∈ Tv, g ∈ ctx.P i) ∧
              linWeight 1 5 9 (shape4 g) ≤ cW' := by
          by_cases h1 : ctx.CW - 25 * d ≤ (2 * W_hi) / v
          · refine ⟨ctx.CW - 25 * d, ?_, ?_, (MvPolynomial.pderiv 3)^[d] ctx.g0, hder_ne, hder_mem, hder_W⟩
            · omega
            · exact le_min (by omega) h1
          · -- Since capW8000 wu < capW8000 W_lo, wu < W_lo ≤ CW!
            have hwu_lt : wu < ctx.CW := by
              by_contra hge; have := capW8000_mono (show W_lo ≤ wu by omega); omega
            refine ⟨wu, hwu_lt, le_rfl, ?_⟩
            by_contra hno; push Not at hno
            have hr7 := ctx.vP_r7_W_subset (Finset.filter_subset _ _) ctx.hg0_irred.ne_zero
              (j := v) (C_W' := wu + 1)
              (fun i hi => (Finset.mem_filter.mp hi).2)
              (fun g hg0 hall => Nat.succ_le_of_lt (hno g hg0 hall))
            have hwu_eq : wu = (2 * W_hi) / v := min_eq_right (by omega)
            have hdiv : 2 * W_hi < v * ((2 * W_hi) / v + 1) :=
              Nat.lt_mul_div_succ (2 * W_hi) (by omega)
            rw [hwu_eq] at hr7; unfold CW at hWhi; omega
        obtain ⟨cW', hcW_lt, hcW_le, hex⟩ := hwu_lt_or_use
        have hih := (ctx.ih_cap Tv (Finset.filter_subset _ _) cW' hcW_lt hex).trans
          (Nat.mul_le_mul_right _ (capW8000_mono hcW_le))
        calc ctx.mass Tv * MA_u
            ≤ (capW8000 wu * CAP_UNIT) * MA_u := Nat.mul_le_mul_right _ hih
          _ = capW8000 wu * (MA_u * CAP_UNIT) := by ring
          _ ≤ capW8000 wu * ctx.M := Nat.mul_le_mul_left _ hM
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [mass, hne]
    · rw [min_eq_right (le_of_not_gt hcap_lt)]
      exact (Nat.mul_le_mul_right MA_u (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))).trans_eq (mul_comm _ _)
  unfold checkExNumN at hchk
  dsimp only at hchk
  set vmax := (2 * W_hi) / 11
  set r7sum := if vmax < 2 then 0 else exR7Loop W_hi t_lo MA_u 2 (vmax - 1) 0
  by_cases hbr1 : EX_DEN * r7sum ≤ ex_num * MA_u
  · -- Branch 1: R7 tail sum over v = 2 .. (2 * W_hi) / 11!
    have hsum_eq : (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) =
        ∑ v ∈ Finset.Icc 2 vmax, ctx.mass (ctx.T.filter fun i => v ≤ ctx.vP i ctx.g0) := by
      have hmax_v : ∀ i ∈ ctx.T, ctx.vP i ctx.g0 ≤ vmax := by
        intro i hi
        by_contra hgt
        have hemp := ctx.tail_empty_of_high_order (T' := {i}) (Finset.singleton_subset_iff.mpr hi)
          ctx.hg0_irred.ne_zero (j := ctx.vP i ctx.g0) (by simp) (by
            have hdiv : 2 * W_hi < 11 * (vmax + 1) := Nat.lt_mul_div_succ (2 * W_hi) (by decide)
            have : ctx.CW ≤ W_hi := hWhi
            unfold CW at this; omega)
        exact Finset.singleton_ne_empty i hemp
      calc (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i)
          = ∑ i ∈ ctx.T, ∑ v ∈ Finset.Icc 2 vmax, if v ≤ ctx.vP i ctx.g0 then ctx.w i else 0 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hle := hmax_v i hi
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
            congr 1
            have hcard : (Finset.Icc 2 vmax |>.filter fun v => v ≤ ctx.vP i ctx.g0) =
                Finset.Icc 2 (ctx.vP i ctx.g0) := by
              ext v; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hcard, Nat.card_Icc]; omega
        _ = ∑ v ∈ Finset.Icc 2 vmax, ∑ i ∈ ctx.T, if v ≤ ctx.vP i ctx.g0 then ctx.w i else 0 :=
            Finset.sum_comm
        _ = ∑ v ∈ Finset.Icc 2 vmax, ctx.mass (ctx.T.filter fun i => v ≤ ctx.vP i ctx.g0) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            dsimp only [mass]; rw [Finset.sum_filter]
    have hr7_eq : r7sum =
        ∑ v ∈ Finset.Icc 2 vmax,
          min (capW8000 (min (W_hi - (if v ≤ t_lo + 1 then 25 * (v - 1) else 25))
                             ((2 * W_hi) / v))) MA_u := by
      dsimp only [r7sum]
      by_cases hv2 : vmax < 2
      · rw [ite_eq_left hv2]
        have hemp : Finset.Icc 2 vmax = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
      · rw [ite_eq_right hv2, exR7Loop_eq_sum, zero_add]
        refine Finset.sum_bij (fun idx _ => idx + 2) ?_ ?_ ?_ ?_
        · intro idx hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro v hv; simp only [Finset.mem_Icc] at hv
          exact ⟨v - 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro idx _
          have h1 : 2 + idx = idx + 2 := by omega
          simp only [h1]
    rw [hr7_eq] at hbr1
    have hmul_MA : (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) * MA_u ≤
        (∑ v ∈ Finset.Icc 2 vmax,
          min (capW8000 (min (W_hi - (if v ≤ t_lo + 1 then 25 * (v - 1) else 25))
                             ((2 * W_hi) / v))) MA_u) * ctx.M := by
      rw [hsum_eq, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun v hv => hT2_mass v (Finset.mem_Icc.mp hv).1
    have htot : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) * MA_u ≤
        ex_num * ctx.M * MA_u := by
      calc EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) * MA_u
          = EX_DEN * ((∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) * MA_u) := by ring
        _ ≤ EX_DEN * ((∑ v ∈ Finset.Icc 2 vmax,
              min (capW8000 (min (W_hi - (if v ≤ t_lo + 1 then 25 * (v - 1) else 25))
                                 ((2 * W_hi) / v))) MA_u) * ctx.M) := Nat.mul_le_mul_left _ hmul_MA
        _ = (EX_DEN * ∑ v ∈ Finset.Icc 2 vmax,
              min (capW8000 (min (W_hi - (if v ≤ t_lo + 1 then 25 * (v - 1) else 25))
                                 ((2 * W_hi) / v))) MA_u) * ctx.M := by ring
        _ ≤ (ex_num * MA_u) * ctx.M := Nat.mul_le_mul_right _ hbr1
        _ = ex_num * ctx.M * MA_u := by ring
    exact Nat.le_of_mul_le_mul_right htot hMA_pos
  · -- Branch 2: Zero-sqrt self-intersection Cauchy-Schwarz quadratic!
    rw [if_neg hbr1] at hchk
    have hquad : EX_DEN * EX_DEN *
        (if 25 ≤ W_hi then min (capW8000 (W_hi - 25)) MA_u else 0) *
        evalBAGram (mkBAGram g0B) g0B.b g0B.j g0B.t g0B.b g0B.j g0B.t ≤
        1920 * CAP_UNIT * ex_num * MA_u *
          (ex_num * MA_u + EX_DEN * (if 25 ≤ W_hi then min (capW8000 (W_hi - 25)) MA_u else 0)) :=
      of_decide_eq_true hchk
    set T2 := ctx.T.filter fun i => 2 ≤ ctx.vP i ctx.g0
    set M2 := ctx.mass T2
    set E := ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i
    set Ms_u := if 25 ≤ W_hi then min (capW8000 (W_hi - 25)) MA_u else 0
    set Q_self := evalBAGram (mkBAGram g0B) g0B.b g0B.j g0B.t g0B.b g0B.j g0B.t
    have hE_eq : E = ∑ i ∈ T2, (ctx.vP i ctx.g0 - 1) * ctx.w i := by
      dsimp only [E, T2]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h2
      · rfl
      · have : ctx.vP i ctx.g0 - 1 = 0 := by omega
        rw [this, zero_mul]
    -- Bound M2 * MA_u ≤ Ms_u * M
    have hM2_le : M2 * MA_u ≤ Ms_u * ctx.M := by
      have h25 : 25 ≤ W_hi := by
        have h3t := shape4_three_t_le_j ctx.g0
        have h2b := shape4_j_le_two_b_add_t ctx.g0
        unfold CW linWeight at hWhi; omega
      have hMs : Ms_u = min (capW8000 (W_hi - 25)) MA_u := by simp [Ms_u, h25]
      rw [hMs]
      have hT2 := hT2_mass 2 le_rfl
      have hdrop2 : (if 2 ≤ t_lo + 1 then 25 * (2 - 1) else 25) = 25 := by split_ifs <;> omega
      have hwu2 : min (W_hi - 25) ((2 * W_hi) / 2) = W_hi - 25 := by omega
      simpa only [hdrop2, hwu2] using hT2
    -- Bent mixed bound on coprime pair (g0, pderiv 3 g0): 1920 * E * (E + M2) ≤ M2 * Q_self
    have hder_ne := (pderiv3_ne_zero_and_t hg0_pos ht_p).1
    have hrel := isRelPrime_pderiv3 ctx.hg0_irred hg0_pos ht_p
    have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
      hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 (MvPolynomial.pderiv 3 ctx.g0)
      ctx.hg0_irred.ne_zero hder_ne hrel
    have hBA_le : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 (MvPolynomial.pderiv 3 ctx.g0))) ≤
        Q_self := by
      have hg0_3t : 3 * g0B.t ≤ g0B.j := by
        have h1 : 3 * g0B.t + 3 ≤ g0B.j := hg0_ch.2.2
        omega
      rw [show Q_self = B_A g0B g0B g0B from
        evalBAGram_eq_B_A hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ⟨hg0_ch.1, hg0_3t⟩ ⟨hg0_ch.1, hg0_3t⟩]
      have hch1 : InBox (chShape (shape4 ctx.g0)) g0B := by
        refine ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans (le_max_left _ _ |>.trans (le_max_right _ _))),
          hjhi.trans (le_max_left _ _), hthi⟩
      have hdp := shape4_pderiv3_le ctx.g0
      have hch2 : InBox (chShape (shape4 (MvPolynomial.pderiv 3 ctx.g0))) g0B := by
        refine ⟨max_le ((hdp.1.trans (Nat.sub_le _ _)).trans (hbhi.trans (le_max_left _ _)))
            ((hdp.2.1.trans (Nat.sub_le _ _)).trans (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _)))),
          (hdp.2.1.trans (Nat.sub_le _ _)).trans (hjhi.trans (le_max_left _ _)),
          (hdp.2.2.trans (Nat.sub_le _ _)).trans hthi⟩
      exact B_A_mono hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2
        (chShape_chamber (shape4_three_t_le_j (MvPolynomial.pderiv 3 ctx.g0))) ⟨hg0_ch.1, hg0_3t⟩ hch1 hch2
    have hsum_sq : ∑ i ∈ T2, (ctx.vP i ctx.g0 - 1) ^ 2 * ctx.w i + E ≤
        ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i (MvPolynomial.pderiv 3 ctx.g0) * ctx.w i := by
      rw [hE_eq, ← Finset.sum_add_distrib]
      calc ∑ i ∈ T2, ((ctx.vP i ctx.g0 - 1) ^ 2 * ctx.w i + (ctx.vP i ctx.g0 - 1) * ctx.w i)
          ≤ ∑ i ∈ T2, ctx.vP i ctx.g0 * ctx.vP i (MvPolynomial.pderiv 3 ctx.g0) * ctx.w i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h2 : 2 ≤ ctx.vP i ctx.g0 := (Finset.mem_filter.mp hi).2
            have hd := ctx.vP_deriv3 i (Finset.filter_subset _ _ hi) ctx.g0 ctx.hg0_irred.ne_zero hder_ne
            have hmul : (ctx.vP i ctx.g0 - 1) ^ 2 + (ctx.vP i ctx.g0 - 1) =
                ctx.vP i ctx.g0 * (ctx.vP i ctx.g0 - 1) := by
              zify [show 1 ≤ ctx.vP i ctx.g0 by omega]; ring
            calc (ctx.vP i ctx.g0 - 1) ^ 2 * ctx.w i + (ctx.vP i ctx.g0 - 1) * ctx.w i
                = ((ctx.vP i ctx.g0 - 1) ^ 2 + (ctx.vP i ctx.g0 - 1)) * ctx.w i := by ring
              _ = ctx.vP i ctx.g0 * (ctx.vP i ctx.g0 - 1) * ctx.w i := by rw [hmul]
              _ ≤ ctx.vP i ctx.g0 * ctx.vP i (MvPolynomial.pderiv 3 ctx.g0) * ctx.w i :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
        _ ≤ ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i (MvPolynomial.pderiv 3 ctx.g0) * ctx.w i :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hcs := nat_weighted_cauchy_schwarz T2 (fun i => ctx.vP i ctx.g0 - 1) ctx.w
    rw [← hE_eq] at hcs
    have hE_quad : 1920 * E * (E + M2) ≤ M2 * Q_self := by
      have h1 : 1920 * (∑ i ∈ T2, (ctx.vP i ctx.g0 - 1) ^ 2 * ctx.w i + E) ≤ Q_self :=
        (Nat.mul_le_mul_left 1920 hsum_sq).trans (hbent.trans hBA_le)
      calc 1920 * E * (E + M2)
          = 1920 * (E ^ 2 + M2 * E) := by ring
        _ ≤ 1920 * (M2 * (∑ i ∈ T2, (ctx.vP i ctx.g0 - 1) ^ 2 * ctx.w i) + M2 * E) :=
            Nat.mul_le_mul_left 1920 (Nat.add_le_add_right hcs _)
        _ = M2 * (1920 * (∑ i ∈ T2, (ctx.vP i ctx.g0 - 1) ^ 2 * ctx.w i + E)) := by ring
        _ ≤ M2 * Q_self := Nat.mul_le_mul_left M2 h1
    -- Contradiction from EX_DEN * E > ex_num * M (zero division, pure nlinarith!)
    by_contra hlt
    push Not at hlt
    have hM2_pos : 0 < M2 := by
      by_contra h0
      have hM20 : M2 = 0 := by omega
      have hE0 : E = 0 := by
        rw [hE_eq]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hwi0 : ctx.w i = 0 := by
          have := Finset.single_le_sum (f := ctx.w) (fun _ _ => Nat.zero_le _) hi
          change ctx.w i ≤ M2 at this; omega
        simp [hwi0]
      rw [hE0, mul_zero] at hlt; omega
    have hMs_pos : 0 < Ms_u := by
      by_contra h0
      have hMs0 : Ms_u = 0 := by omega
      rw [hMs0, zero_mul] at hM2_le
      nlinarith
    -- Multiply `1920 * E * (E + M2) ≤ M2 * Q_self` by `EX_DEN^2 * Ms_u` and apply `hquad`!
    have hstep1 : 1920 * (Ms_u * (EX_DEN * E) * (EX_DEN * E + EX_DEN * M2)) ≤
        1920 * (M2 * (MA_u * CAP_UNIT) * ex_num * (ex_num * MA_u + EX_DEN * Ms_u)) := by
      calc 1920 * (Ms_u * (EX_DEN * E) * (EX_DEN * E + EX_DEN * M2))
          = EX_DEN * EX_DEN * Ms_u * (1920 * E * (E + M2)) := by ring
        _ ≤ EX_DEN * EX_DEN * Ms_u * (M2 * Q_self) := Nat.mul_le_mul_left _ hE_quad
        _ = M2 * (EX_DEN * EX_DEN * Ms_u * Q_self) := by ring
        _ ≤ M2 * (1920 * CAP_UNIT * ex_num * MA_u * (ex_num * MA_u + EX_DEN * Ms_u)) :=
            Nat.mul_le_mul_left M2 hquad
        _ = 1920 * (M2 * (MA_u * CAP_UNIT) * ex_num * (ex_num * MA_u + EX_DEN * Ms_u)) := by ring
    have hstep2 : Ms_u * (EX_DEN * E) * (EX_DEN * E + EX_DEN * M2) ≤
        M2 * (MA_u * CAP_UNIT) * ex_num * (ex_num * MA_u + EX_DEN * Ms_u) :=
      Nat.le_of_mul_le_mul_left hstep1 (by decide)
    -- Term-by-term strict comparison:
    -- Term 1: M2 * (MA_u * CAP_UNIT) * ex_num^2 * MA_u ≤ Ms_u * (ex_num * M)^2 < Ms_u * (EX_DEN * E)^2
    -- Term 2: M2 * (MA_u * CAP_UNIT) * ex_num * EX_DEN * Ms_u ≤ Ms_u * (ex_num * M) * (EX_DEN * M2) < Ms_u * (EX_DEN * E) * (EX_DEN * M2)
    have ht1 : M2 * (MA_u * CAP_UNIT) * ex_num * (ex_num * MA_u) ≤ Ms_u * (ex_num * ctx.M) * (ex_num * ctx.M) := by
      calc M2 * (MA_u * CAP_UNIT) * ex_num * (ex_num * MA_u)
          = (M2 * MA_u) * (MA_u * CAP_UNIT) * (ex_num * ex_num) := by ring
        _ ≤ (Ms_u * ctx.M) * ctx.M * (ex_num * ex_num) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hM2_le hM)
        _ = Ms_u * (ex_num * ctx.M) * (ex_num * ctx.M) := by ring
    have ht2 : M2 * (MA_u * CAP_UNIT) * ex_num * (EX_DEN * Ms_u) ≤
        Ms_u * (ex_num * ctx.M) * (EX_DEN * M2) := by
      calc M2 * (MA_u * CAP_UNIT) * ex_num * (EX_DEN * Ms_u)
          = (MA_u * CAP_UNIT) * (Ms_u * ex_num * (EX_DEN * M2)) := by ring
        _ ≤ ctx.M * (Ms_u * ex_num * (EX_DEN * M2)) := Nat.mul_le_mul_right _ hM
        _ = Ms_u * (ex_num * ctx.M) * (EX_DEN * M2) := by ring
    have hlt1 : Ms_u * (ex_num * ctx.M) * (ex_num * ctx.M) < Ms_u * (EX_DEN * E) * (EX_DEN * E) := by
      have h1 : (ex_num * ctx.M) * (ex_num * ctx.M) < (EX_DEN * E) * (EX_DEN * E) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      calc Ms_u * (ex_num * ctx.M) * (ex_num * ctx.M)
          = Ms_u * ((ex_num * ctx.M) * (ex_num * ctx.M)) := by ring
        _ < Ms_u * ((EX_DEN * E) * (EX_DEN * E)) := Nat.mul_lt_mul_of_pos_left h1 hMs_pos
        _ = Ms_u * (EX_DEN * E) * (EX_DEN * E) := by ring
    have hlt2 : Ms_u * (ex_num * ctx.M) * (EX_DEN * M2) < Ms_u * (EX_DEN * E) * (EX_DEN * M2) := by
      have hpos : 0 < EX_DEN * M2 := Nat.mul_pos (by decide) hM2_pos
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hlt hMs_pos) hpos
    have hfinal : M2 * (MA_u * CAP_UNIT) * ex_num * (ex_num * MA_u + EX_DEN * Ms_u) <
        Ms_u * (EX_DEN * E) * (EX_DEN * E + EX_DEN * M2) := by
      have hl : M2 * (MA_u * CAP_UNIT) * ex_num * (ex_num * MA_u + EX_DEN * Ms_u) =
          M2 * (MA_u * CAP_UNIT) * ex_num * (ex_num * MA_u) +
          M2 * (MA_u * CAP_UNIT) * ex_num * (EX_DEN * Ms_u) := by ring
      have hr : Ms_u * (EX_DEN * E) * (EX_DEN * E + EX_DEN * M2) =
          Ms_u * (EX_DEN * E) * (EX_DEN * E) + Ms_u * (EX_DEN * E) * (EX_DEN * M2) := by ring
      rw [hl, hr]; omega
    omega

/-! ### Helper Lemmas for Theorems 6.3–6.6 -/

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

/-! ### Theorem 6.3: `checkAlphaAllN_sound` -/

private theorem checkAlphaAllN_irred {b_hi j_hi t_hi W_lo : ℕ}
    (hthi_pos : 1 ≤ t_hi) (hWlo_pos : 1 ≤ W_lo)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi)
    (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {gOwnRow alpha_N : Array ℕ} (hgOwn : GOwnRowValid ctx.T ctx.w ctx.vP W_lo gOwnRow)
    (hchk : checkAlphaAllN W_lo (g0Box b_hi j_hi t_hi) (mkBAGram (g0Box b_hi j_hi t_hi)) gOwnRow alpha_N = true)
    {q : MvPolynomial (Fin 4) k} (hq : Irreducible q) (hndiv : ¬ (ctx.g0 ∣ q)) (hqt : (shape4 q).t ≤ 1390)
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
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_lt] at hown_ok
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

theorem checkAlphaAllN_sound {b_hi j_hi t_hi W_lo : ℕ}
    (hthi_pos : 1 ≤ t_hi) (hWlo_pos : 1 ≤ W_lo)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi)
    (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {gOwnRow alpha_N : Array ℕ} (hgOwn : GOwnRowValid ctx.T ctx.w ctx.vP W_lo gOwnRow)
    (hchk : checkAlphaAllN W_lo (g0Box b_hi j_hi t_hi) (mkBAGram (g0Box b_hi j_hi t_hi)) gOwnRow alpha_N = true)
    {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0) (hndiv : ¬ (ctx.g0 ∣ f)) (hft : (shape4 f).t ≤ 1390) :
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
    have hat : (shape4 a).t ≤ 1390 := by have := hsm.2.2; omega
    have hpt : (shape4 p).t ≤ 1390 := by have := hsm.2.2; omega
    have h1 := ih ha0 hndiv_a hat kIdx hk
    have h2 := ctx.checkAlphaAllN_irred hthi_pos hWlo_pos hbhi hjhi hthi hM hgOwn hchk hp_irred hndiv_p hpt kIdx hk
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

/-! ### Theorem 6.4: `canFitN_sound` -/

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
          refine Finset.sum_congr rfl fun j _ => by dsimp only [mass]; rw [Finset.sum_filter]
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
      · rw [if_pos h1] at hhit_false; simp at hhit_false
      · rw [if_neg h1] at hhit_false
        by_cases h2 : rj = 0
        · exact ⟨by omega, Or.inl h2⟩
        · rw [if_neg (by simp [h2])] at hhit_false
          dsimp only at hhit_false
          by_cases h4 : evalBALin wG0 rb rj rt * (4 * EX_DEN) < (s_lo * EX_DEN - sub) * MA1920
          · exact ⟨by omega, Or.inr (Or.inr (Or.inl h4))⟩
          · rw [if_neg h4] at hhit_false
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

theorem canFitN_sound {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num B J T_b s_lo r_max : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo)
    (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hT1390 : T_b ≤ 1390)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 1390 →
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
  · rw [if_pos (beq_iff_eq.mpr hs0)] at hcf; simp at hcf
  rw [if_neg (by simp [hs0])] at hcf
  have hs_pos : 0 < s_lo := Nat.pos_of_ne_zero hs0
  by_cases hJ0 : J = 0
  · have hsum0 : ∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hj0 : (shape4 h).j = 0 := by omega
      simp [ctx.vP_eq_zero_of_j_eq_zero hi hh0 hj0]
    rw [hsum0, mul_zero]; exact Nat.mul_pos hs_pos hM_pos
  rw [if_neg (by simp [hJ0])] at hcf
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
      have htb := ctx.tailCapSum_bound (r_max := r_max) hWlo hM hh0 hhb hhj hht
      have hmul : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) * MA_u < s_lo * ctx.M * MA_u := by
        calc 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) * MA_u
            = 4 * ((∑ i ∈ ctx.T, min (ctx.vP i h) r_max * ctx.w i) * MA_u) := by ring
          _ ≤ 4 * (tailCapSum MA_u B J T_b (min (2 * J) r_max) * ctx.M) := Nat.mul_le_mul_left 4 htb
          _ = (4 * tailCapSum MA_u B J T_b (min (2 * J) r_max)) * ctx.M := by ring
          _ < (s_lo * MA_u) * ctx.M := Nat.mul_lt_mul_of_pos_right hksum hM_pos
          _ = s_lo * ctx.M * MA_u := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    · right
      rw [if_neg hksum] at htail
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
    · rw [if_pos hsub1] at hcf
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
      · rw [if_neg hba_ep] at hcf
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
        · rw [if_neg hsl_ep] at hcf
          exact htail_kill hcf
    · rw [if_neg hsub1] at hcf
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
          dsimp only [M, mass]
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
      · have htb := ctx.tailCapSum_bound (B := rb) (J := rj) (T_b := rt) (r_max := r_rem)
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

/-! ### Theorem 6.5: `greedySq4M_sound` -/

private theorem greedySq4MLoop_eq_greedyAlloc (MA_u B J T_b r : ℕ) :
    ∀ n j0 rem lin,
      greedySq4MLoop MA_u B J T_b r n j0 rem lin =
        lin + ∑ i ∈ Finset.range n,
          (2 * (r - (j0 + i)) + 1) *
            greedyAlloc (fun idx => 4 * tailCapU MA_u B J T_b (j0 + idx)) rem i := by
  intro n
  induction n with
  | zero => intro _ _ _; simp [greedySq4MLoop]
  | succ m ih =>
    intro j0 rem lin
    unfold greedySq4MLoop
    by_cases hrem0 : rem = 0
    · subst hrem0
      simp only [beq_self_eq_true, ite_true]
      have hz : ∑ i ∈ Finset.range (m + 1),
          (2 * (r - (j0 + i)) + 1) *
            greedyAlloc (fun idx => 4 * tailCapU MA_u B J T_b (j0 + idx)) 0 i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hga : greedyAlloc (fun idx => 4 * tailCapU MA_u B J T_b (j0 + idx)) 0 i = 0 := by
          unfold greedyAlloc; simp
        simp [hga]
      omega
    · have hne : (rem == 0) = false := beq_false_of_ne hrem0
      rw [hne]; simp only [Bool.false_eq_true, ite_false]
      rw [ih (j0 + 1), Finset.sum_range_succ']
      set x0 := min (4 * tailCapU MA_u B J T_b j0) rem
      have hg0 : greedyAlloc (fun idx => 4 * tailCapU MA_u B J T_b (j0 + idx)) rem 0 = x0 := by
        unfold greedyAlloc; simp [x0]
      have hcongr : ∀ i ∈ Finset.range m,
          (2 * (r - (j0 + 1 + i)) + 1) *
            greedyAlloc (fun idx => 4 * tailCapU MA_u B J T_b (j0 + 1 + idx)) (rem - x0) i =
          (2 * (r - (j0 + (i + 1))) + 1) *
            greedyAlloc (fun idx => 4 * tailCapU MA_u B J T_b (j0 + idx)) rem (i + 1) := by
        intro i _
        have h1 : j0 + 1 + i = j0 + (i + 1) := by omega
        rw [h1]; congr 1
        unfold greedyAlloc
        dsimp only
        have hsum_eq : ∑ t ∈ Finset.range (i + 1), 4 * tailCapU MA_u B J T_b (j0 + t) =
            4 * tailCapU MA_u B J T_b j0 +
            ∑ t ∈ Finset.range i, 4 * tailCapU MA_u B J T_b (j0 + 1 + t) := by
          rw [Finset.sum_range_succ', add_comm]; simp only [Nat.add_zero]
          congr 1; refine Finset.sum_congr rfl fun t _ => by congr 2; omega
        rw [hsum_eq, ← h1]
        dsimp only [x0]
        by_cases hle : 4 * tailCapU MA_u B J T_b j0 ≤ rem
        · rw [min_eq_left hle, Nat.sub_add_eq]
        · rw [min_eq_right (le_of_not_ge hle), Nat.sub_self, Nat.zero_sub,
              Nat.sub_eq_zero_of_le (by omega)]
      rw [Finset.sum_congr rfl hcongr, hg0]
      simp only [Nat.add_zero]; omega

private theorem greedyAlloc_mul_right (c : ℕ → ℕ) (S M i : ℕ) :
    greedyAlloc (fun t => c t * M) (S * M) i = greedyAlloc c S i * M := by
  unfold greedyAlloc
  dsimp only
  rw [← Finset.sum_mul, ← Nat.sub_mul]
  by_cases h : c i ≤ S - ∑ t ∈ Finset.range i, c t
  · rw [min_eq_left (Nat.mul_le_mul_right M h), min_eq_left h]
  · rw [min_eq_right (Nat.mul_le_mul_right M (le_of_not_ge h)), min_eq_right (le_of_not_ge h)]

theorem greedySq4M_sound {W_lo B J T_b r s_hi : ℕ}
    (hWlo_pos : 1 ≤ W_lo) (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    (hhb : (shape4 h).b ≤ B) (hhj : (shape4 h).j ≤ J) (hht : (shape4 h).t ≤ T_b)
    (hsh : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M) :
    greedySq4M (capW8000 W_lo) B J T_b r s_hi * (480 * CAP_UNIT) ≤
      1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by
  set MA_u := capW8000 W_lo
  set L := min (2 * J) r
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by
    have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide)
    omega
  -- Exact identity: `(r - k)^2 + ∑_{j=1}^k (2*(r - j) + 1) = r^2`
  have hsq_id : ∀ k ≤ r, (r - k) ^ 2 + ∑ j ∈ Finset.Icc 1 k, (2 * (r - j) + 1) = r ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m ≤ r := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hm
      zify [hk, hm] at hih ⊢
      linarith
  have htot_eq : (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) +
      ∑ t ∈ Finset.range L, (2 * (r - (1 + t)) + 1) *
        ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) = r ^ 2 * ctx.M := by
    have hsum_L : ∑ t ∈ Finset.range L, (2 * (r - (1 + t)) + 1) *
          ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) =
        ∑ i ∈ ctx.T, (∑ j ∈ Finset.Icc 1 (min (ctx.vP i h) r), (2 * (r - j) + 1)) * ctx.w i := by
      calc ∑ t ∈ Finset.range L, (2 * (r - (1 + t)) + 1) *
              ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h)
          = ∑ t ∈ Finset.range L, ∑ i ∈ ctx.T,
              if 1 + t ≤ ctx.vP i h then (2 * (r - (1 + t)) + 1) * ctx.w i else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp only [mass]; rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        _ = ∑ i ∈ ctx.T, ∑ t ∈ Finset.range L,
              if 1 + t ≤ ctx.vP i h then (2 * (r - (1 + t)) + 1) * ctx.w i else 0 := Finset.sum_comm
        _ = ∑ i ∈ ctx.T, (∑ j ∈ Finset.Icc 1 (min (ctx.vP i h) r), (2 * (r - j) + 1)) * ctx.w i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hv2j : ctx.vP i h ≤ 2 * J := (ctx.vP_le_two_j hi hh0).trans (by omega)
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_bij (fun t _ => 1 + t) ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht
              simp only [Finset.mem_Icc]; omega
            · intro a _ b _ hab; omega
            · intro j hj; simp only [Finset.mem_Icc] at hj
              refine ⟨j - 1, ?_, by omega⟩
              simp only [Finset.mem_filter, Finset.mem_range]; omega
            · intro t _; rfl
    rw [hsum_L, ← Finset.sum_add_distrib]
    dsimp only [M, mass]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, hsq_id _ (min_le_right _ _)]
  -- Apply `greedy_weighted_sum_le` to `x t = 4 * MA_u * mass(T_{1+t})` and `c t = 4 * tailCapU * M`
  let W_fn : ℕ → ℕ := fun t => 2 * (r - (1 + t)) + 1
  let c_fn : ℕ → ℕ := fun t => 4 * tailCapU MA_u B J T_b (1 + t) * ctx.M
  let x_fn : ℕ → ℕ := fun t => 4 * MA_u * ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h)
  have hW_anti : ∀ a b, a ≤ b → b < L → W_fn b ≤ W_fn a := fun a b hab _ => by dsimp [W_fn]; omega
  have hx_le : ∀ t < L, x_fn t ≤ c_fn t := fun t _ => by
    dsimp only [x_fn, c_fn]
    have htm := ctx.tailMass_mul_le_tailCapU (j := 1 + t) (by omega) hWlo hM hh0 hhb hhj hht
    calc 4 * MA_u * ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h)
        = 4 * (ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) * MA_u) := by ring
      _ ≤ 4 * (tailCapU MA_u B J T_b (1 + t) * ctx.M) := Nat.mul_le_mul_left 4 htm
      _ = 4 * tailCapU MA_u B J T_b (1 + t) * ctx.M := by ring
  have hsum_x : ∑ t ∈ Finset.range L, x_fn t ≤ s_hi * MA_u * ctx.M := by
    have hx_sum : ∑ t ∈ Finset.range L, ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) =
        ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by
      calc ∑ t ∈ Finset.range L, ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h)
          = ∑ t ∈ Finset.range L, ∑ i ∈ ctx.T, if 1 + t ≤ ctx.vP i h then ctx.w i else 0 := by
            refine Finset.sum_congr rfl fun t _ => by dsimp only [mass]; rw [Finset.sum_filter]
        _ = ∑ i ∈ ctx.T, ∑ t ∈ Finset.range L, if 1 + t ≤ ctx.vP i h then ctx.w i else 0 := Finset.sum_comm
        _ = ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hv2j : ctx.vP i h ≤ 2 * J := (ctx.vP_le_two_j hi hh0).trans (by omega)
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
            congr 1
            have hcard : (Finset.range L |>.filter fun t => 1 + t ≤ ctx.vP i h) =
                Finset.range (min (ctx.vP i h) r) := by
              ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hcard, Finset.card_range]
    calc ∑ t ∈ Finset.range L, x_fn t
        = MA_u * (4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := by
          dsimp only [x_fn]; rw [← Finset.mul_sum, hx_sum]; ring
      _ ≤ MA_u * (s_hi * ctx.M) := Nat.mul_le_mul_left MA_u hsh
      _ = s_hi * MA_u * ctx.M := by ring
  have hgreedy := greedy_weighted_sum_le L W_fn c_fn x_fn (s_hi * MA_u * ctx.M) hW_anti hx_le hsum_x
  have hloop_mul : greedySq4MLoop MA_u B J T_b r L 1 (s_hi * MA_u) 0 * ctx.M =
      ∑ t ∈ Finset.range L, W_fn t * greedyAlloc c_fn (s_hi * MA_u * ctx.M) t := by
    rw [greedySq4MLoop_eq_greedyAlloc, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [W_fn, c_fn]
    rw [greedyAlloc_mul_right (fun idx => 4 * tailCapU MA_u B J T_b (1 + idx)) (s_hi * MA_u) ctx.M t]
    ring
  have hlin_le : ∑ t ∈ Finset.range L, W_fn t * x_fn t ≤
      greedySq4MLoop MA_u B J T_b r L 1 (s_hi * MA_u) 0 * ctx.M := by
    rw [hloop_mul]; exact hgreedy
  have hsub_bound : greedySq4M MA_u B J T_b r s_hi * ctx.M ≤
      4 * MA_u * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by
    unfold greedySq4M
    have h4eq : 4 * MA_u * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) +
        ∑ t ∈ Finset.range L, W_fn t * x_fn t = 4 * r * r * MA_u * ctx.M := by
      have hwx : ∑ t ∈ Finset.range L, W_fn t * x_fn t =
          4 * MA_u * ∑ t ∈ Finset.range L, (2 * (r - (1 + t)) + 1) *
            ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by dsimp [W_fn, x_fn]; ring
      rw [hwx, ← mul_add, htot_eq]; ring
    rw [Nat.sub_mul]
    have hsub1 : 4 * r * r * MA_u * ctx.M - greedySq4MLoop MA_u B J T_b r L 1 (s_hi * MA_u) 0 * ctx.M ≤
        4 * r * r * MA_u * ctx.M - ∑ t ∈ Finset.range L, W_fn t * x_fn t :=
      Nat.sub_le_sub_left hlin_le _
    have hsub2 : 4 * r * r * MA_u * ctx.M - ∑ t ∈ Finset.range L, W_fn t * x_fn t =
        4 * MA_u * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by omega
    exact hsub1.trans_eq hsub2
  have hfinal : greedySq4M MA_u B J T_b r s_hi * (480 * CAP_UNIT) * ctx.M ≤
      1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) * ctx.M := by
    calc greedySq4M MA_u B J T_b r s_hi * (480 * CAP_UNIT) * ctx.M
        = (greedySq4M MA_u B J T_b r s_hi * ctx.M) * (480 * CAP_UNIT) := by ring
      _ ≤ (4 * MA_u * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i)) * (480 * CAP_UNIT) :=
          Nat.mul_le_mul_right _ hsub_bound
      _ = 1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) * (MA_u * CAP_UNIT) := by ring
      _ ≤ 1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) * ctx.M :=
          Nat.mul_le_mul_left _ hM
  exact Nat.le_of_mul_le_mul_right hfinal hM_pos

/-! ### Theorem 6.6: `checkHStream_sound` -/

theorem checkHStream_sound
    {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo)
    (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 1390 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    {r dim2 card2 B2b B2j B2t : ℕ}
    (hr1 : 1 ≤ r) (hdim2 : 2 ≤ dim2)
    (hcard2 : card2 = ambCount8000 B2b B2j B2t)
    (hB2b : B2b ≤ B_MAX8000) (hB2j : B2j ≤ J_MAX8000) (hB2t : B2t ≤ T_MAX8000)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    {U : Submodule k (MvPolynomial (Fin 4) k)}
    (hU_dim : dim2 ≤ Module.finrank k U)
    (hU_mem : ∀ q ∈ U, h * q ∈ jetBoxSubmodule k B2b B2j B2t ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r)
    (hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q') :
    ∀ fuel s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest,
      checkHStream b_lo j_lo t_lo (capW8000 W_lo) ex_num
        (mkBAGram (g0Box b_hi j_hi t_hi))
        (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
          (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
        alpha_N r dim2 card2 B2b B2j B2t (if r == 1 then W_lo else (r * W_lo + 1) / 2)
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
  set W_r_need := if r == 1 then W_lo else (r * W_lo + 1) / 2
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
    have hhq := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 B2b B2j B2t (hU_mem q0 hq0U).1)
    have hsm := shape4_mul_eq hh0 hq0_ne
    have h1 : (shape4 (h * q0)).b = (shape4 h).b + (shape4 q0).b := hsm.1
    have h2 : (shape4 (h * q0)).j = (shape4 h).j + (shape4 q0).j := hsm.2.1
    have h3 : (shape4 (h * q0)).t = (shape4 h).t + (shape4 q0).t := hsm.2.2
    omega
  -- `U` is finite-dimensional (injects into `jetBoxSubmodule k B2b B2j B2t` via `q ↦ h * q`)
  have hW2_le : U.map (LinearMap.mulLeft k h) ≤ jetBoxSubmodule k B2b B2j B2t := by
    rintro _ ⟨q, hqU, rfl⟩; exact (hU_mem q hqU).1
  have hmul_inj : Function.Injective (LinearMap.mulLeft k h) := fun a b hab =>
    mul_left_cancel₀ hh0 hab
  have hfin_W2_eq : Module.finrank k (U.map (LinearMap.mulLeft k h)) = Module.finrank k U :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (LinearMap.mulLeft k h) hmul_inj U).symm
  have hU_dim_le_card2 : Module.finrank k U ≤ card2 := by
    letI : Module.Finite k (jetBoxSubmodule k B2b B2j B2t) := jetBoxSubmodule_finite _ _ _
    rw [← hfin_W2_eq, hcard2, ← jetBoxSubmodule_finrank (k := k)]
    exact Submodule.finrank_mono hW2_le
  -- Induct on `fuel`!
  intro fuel
  induction fuel with
  | zero =>
    intro s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest hchk
    dsimp only [checkHStream] at hchk; cases hchk
  | succ f ih =>
    intro s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest hchk
      hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
    cases ws with
    | nil => dsimp only [checkHStream] at hchk; cases hchk
    | cons w tail =>
      unfold checkHStream at hchk
      dsimp only at hchk
      set tag := w &&& 63
      -- Helper: for any `q ∈ U, q ≠ 0`, `shape4 q ≤ (B2b - hb_lo, B2j - hj_lo, B2t - ht_lo)`
      have hq_shape : ∀ q ∈ U, q ≠ 0 →
          (shape4 q).b ≤ B2b - hb_lo ∧ (shape4 q).j ≤ B2j - hj_lo ∧ (shape4 q).t ≤ B2t - ht_lo := by
        intro q hqU hq0
        have hhq := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 B2b B2j B2t (hU_mem q hqU).1)
        have hsm := shape4_mul_eq hh0 hq0
        have h1 : (shape4 (h * q)).b = (shape4 h).b + (shape4 q).b := hsm.1
        have h2 : (shape4 (h * q)).j = (shape4 h).j + (shape4 q).j := hsm.2.1
        have h3 : (shape4 (h * q)).t = (shape4 h).t + (shape4 q).t := hsm.2.2
        omega
      -- Helper: `U ≤ jetSubmoduleShift k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo`
      have hU_le_shift : U ≤ jetSubmoduleShift k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo :=
        submodule_le_jetSubmoduleShift_of_mul_mem hh0 hhb_lo hhj_lo hht_lo (fun q hqU => (hU_mem q hqU).1)
      -- Helper: `rem_s * M ≤ 4 * ∑ (r - min (vP i h) r) * w i`
      have hrem_lb : (if 4 * r ≤ s_hi then 0 else 4 * r - s_hi) * ctx.M ≤
          4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) := by
        split_ifs with h4r
        · simp
        · have hadd : (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) +
              (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) = r * ctx.M := by
            rw [← Finset.sum_add_distrib]
            dsimp only [M, mass]; rw [Finset.mul_sum]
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
      by_cases htag0 : (tag == 0) = true
      · -- tag == 0: split on `s`!
        rw [if_pos htag0] at hchk
        set sm := w >>> 6
        by_cases hsm0 : (sm == 0) = true
        · rw [if_pos hsm0] at hchk
          by_cases hsp1 : (s_lo == 0 && 1 < s_hi && hj_lo == 0) = true
          · rw [if_pos hsp1] at hchk
            cases hleft : checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N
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
          · rw [if_neg hsp1] at hchk
            by_cases hsp2 : (s_lo == 0 && 1 < s_hi) = true
            · rw [if_pos hsp2] at hchk
              cases hleft : checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N
                r dim2 card2 B2b B2j B2t W_r_need 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi f tail with
              | none => rw [hleft] at hchk; cases hchk
              | some rest1 =>
                rw [hleft] at hchk
                by_cases hle : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 1 * ctx.M
                · exact ih 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                    (by simp) hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
                · exact ih 1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                    (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · rw [if_neg hsp2] at hchk; cases hchk
        · rw [if_neg hsm0] at hchk
          by_cases hsp3 : (s_lo < sm && sm < s_hi) = true
          · rw [if_pos hsp3] at hchk
            cases hleft : checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N
              r dim2 card2 B2b B2j B2t W_r_need s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi f tail with
            | none => rw [hleft] at hchk; cases hchk
            | some rest1 =>
              rw [hleft] at hchk
              by_cases hle : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ sm * ctx.M
              · exact ih s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                  hs_lo hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
              · exact ih sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                  (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
          · rw [if_neg hsp3] at hchk; cases hchk
      rw [if_neg htag0] at hchk
      by_cases htag1 : (tag == 1) = true
      · -- tag == 1: split b at bm
        rw [if_pos htag1] at hchk
        set bm := w >>> 6
        by_cases hbm : (hb_lo ≤ bm && bm < hb_hi) = true
        · rw [if_pos hbm] at hchk
          cases hleft : checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N
            r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).b ≤ bm
            · exact ih s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                hs_lo hs_hi hhb_lo hle hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                hs_lo hs_hi (by omega) hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [if_neg hbm] at hchk; cases hchk
      rw [if_neg htag1] at hchk
      by_cases htag2 : (tag == 2) = true
      · -- tag == 2: split j at jm
        rw [if_pos htag2] at hchk
        set jm := w >>> 6
        by_cases hjm : (hj_lo ≤ jm && jm < hj_hi) = true
        · rw [if_pos hjm] at hchk
          cases hleft : checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N
            r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).j ≤ jm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi tail rest1 hleft
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hle hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi rest1 rest hchk
                hs_lo hs_hi hhb_lo hhb_hi (by omega) hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [if_neg hjm] at hchk; cases hchk
      rw [if_neg htag2] at hchk
      by_cases htag3 : (tag == 3) = true
      · -- tag == 3: split t at tm
        rw [if_pos htag3] at hchk
        set tm := w >>> 6
        by_cases htm : (ht_lo ≤ tm && tm < ht_hi) = true
        · rw [if_pos htm] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htm
          cases hleft : checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N
            r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).t ≤ tm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm tail rest1 hleft
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hle (by omega)
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi rest1 rest hchk
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi (by omega) hht_hi hht_hi_B2
        · rw [if_neg htm] at hchk; cases hchk
      rw [if_neg htag3] at hchk
      by_cases htag10 : (tag == 10) = true
      · -- tag == 10: geometry / empty kill
        rw [if_pos htag10] at hchk
        by_cases hgeo : (hj_hi < 3 * ht_lo || 2 * hb_hi + ht_hi < hj_lo || hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo) = true
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hgeo
          have h3t := shape4_three_t_le_j h
          have h2b := shape4_j_le_two_b_add_t h
          omega
        · rw [if_neg hgeo] at hchk; cases hchk
      rw [if_neg htag10] at hchk
      by_cases htag11 : (tag == 11) = true
      · -- tag == 11: !canFitN on h
        rw [if_pos htag11] at hchk
        by_cases hcf : (0 < s_lo && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N hb_hi hj_hi ht_hi s_lo r)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcf
          have hlt := ctx.canFitN_sound hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo hM (hht_hi_B2.trans hB2t) hex halpha hcf.2
            hh0 hhb_hi hhj_hi hht_hi
          omega
        · rw [if_neg hcf] at hchk; cases hchk
      rw [if_neg htag11] at hchk
      · -- Tags 12, 13, 14..27, 30, 31, 32
        set rb := B2b - hb_lo
        set rj := B2j - hj_lo
        set rt := B2t - ht_lo
        set rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount8000_ub_shift rb rj rt hb_lo
        have hU_dim_le_rc : Module.finrank k U ≤ rc := by
          dsimp only [rc]
          split_ifs
          · exact hU_dim_le_card2
          · letI : Module.Finite k (jetSubmoduleShift k rb rj rt hb_lo) := jetSubmoduleShift_finite _ _ _ _
            exact (Submodule.finrank_mono hU_le_shift).trans (jetSubmoduleShift_finrank_le _ _ _ _)
        by_cases htag12 : (tag == 12) = true
        · -- tag == 12: rc < dim2
          rw [if_pos htag12] at hchk
          by_cases hrc : rc < dim2
          · omega
          · rw [if_neg hrc] at hchk; cases hchk
        · rw [if_neg htag12] at hchk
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
            rw [if_pos htag13] at hchk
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
            · rw [if_neg h13] at hchk; cases hchk
          rw [if_neg htag13] at hchk
          by_cases htag14 : (14 ≤ tag && tag < 28) = true
          · -- tags 14..27: rem_s > 0 && 4 * alpha_N[k]! * slopeVal k rb rj rt < rem_s * SCALE_A
            rw [if_pos htag14] at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htag14
            by_cases h14 : (0 < rem_s && 4 * alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt < rem_s * SCALE_A) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h14
              obtain ⟨q, hqU, hq0, hndiv⟩ := hq_not_g0
              obtain ⟨hqb, hqj, hqt⟩ := hq_shape q hqU hq0
              have hq_sum_lb : rem_s * ctx.M ≤ 4 * (∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) :=
                hrem_lb.trans (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun i hi =>
                  Nat.mul_le_mul_right _ (hq_vP q hqU hq0 i hi)))
              have hal := halpha q hq0 hndiv (show (shape4 q).t ≤ 1390 by have : T_MAX8000 = 1390 := rfl; omega) (tag - 14) (by omega)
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
            · rw [if_neg h14] at hchk; cases hchk
          rw [if_neg htag14] at hchk
          · -- Tags 30, 31, 32: Grassmann witness (bs, js, ts, m)!
            set ts := (w >>> 6) &&& 2047
            set js := (w >>> 17) &&& 8191
            set bs := (w >>> 30) &&& 16383
            set m  := (w >>> 44) &&& 255
            by_cases hoob : (rb < bs || rj < js || rt < ts) = true
            · rw [if_pos hoob] at hchk; cases hchk
            rw [if_neg hoob] at hchk
            by_cases hrc_lt : rc < dim2
            · omega
            rw [if_neg hrc_lt] at hchk
            by_cases hneed : ambCount8000_lb bs js ts < rc - dim2 + 1
            · rw [if_pos hneed] at hchk; cases hchk
            rw [if_neg hneed] at hchk
            · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hoob
              obtain ⟨⟨hbs_le, hjs_le⟩, hts_le⟩ := hoob
              have hrc_ge : dim2 ≤ rc := by omega
              have hlb_ge : rc - dim2 + 1 ≤ ambCount8000_lb bs js ts := by omega
              -- Grassmann intersection produces a nonzero `q1 ∈ U` with `shape4 q1 ≤ (bs, js, ts)`!
              have hq1_ex : ∃ q1 ∈ U, q1 ≠ 0 ∧ (shape4 q1).b ≤ bs ∧ (shape4 q1).j ≤ js ∧ (shape4 q1).t ≤ ts := by
                by_cases h00 : (s_lo == 0 && hj_lo == 0) = true
                · have hrc_eq : rc = card2 := by dsimp [rc]; rw [ite_eq_left h00]
                  have hV_le : jetBoxSubmodule k bs js ts ≤ jetBoxSubmodule k B2b B2j B2t := by
                    intro f hf; rw [jetBoxSubmodule, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
                    intro e he; obtain ⟨h1, hb', hj', ht'⟩ := hf he
                    exact ⟨h1, hb'.trans (hbs_le.trans (Nat.sub_le _ _)),
                           hj'.trans (hjs_le.trans (Nat.sub_le _ _)),
                           ht'.trans (hts_le.trans (Nat.sub_le _ _))⟩
                  letI : Module.Finite k (jetBoxSubmodule k B2b B2j B2t) := jetBoxSubmodule_finite _ _ _
                  have hgr := grassmann_inf_finrank hW2_le hV_le
                  rw [hfin_W2_eq, jetBoxSubmodule_finrank, jetBoxSubmodule_finrank, ← hcard2] at hgr
                  have hlb_bs := ambCount8000_lb_le bs js ts
                  have hinf_pos : 0 < Module.finrank k ↥(U.map (LinearMap.mulLeft k h) ⊓ jetBoxSubmodule k bs js ts) := by omega
                  have hne_bot : U.map (LinearMap.mulLeft k h) ⊓ jetBoxSubmodule k bs js ts ≠ ⊥ := by
                    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
                  obtain ⟨f1, ⟨⟨q1, hq1U, rfl⟩, hf1V⟩, hf10⟩ :
                      ∃ f1 ∈ U.map (LinearMap.mulLeft k h) ⊓ jetBoxSubmodule k bs js ts, f1 ≠ 0 := by
                    by_contra hno; push Not at hno
                    exact hne_bot (eq_bot_iff.mpr hno)
                  have hq10 : q1 ≠ 0 := right_ne_zero_of_mul hf10
                  have hf1b := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 bs js ts hf1V)
                  have hb1 : (shape4 (h * q1)).b ≤ bs := hf1b.1
                  have hj1 : (shape4 (h * q1)).j ≤ js := hf1b.2.1
                  have ht1 : (shape4 (h * q1)).t ≤ ts := hf1b.2.2
                  have hsm := shape4_mul_eq hh0 hq10
                  have h1 : (shape4 (h * q1)).b = (shape4 h).b + (shape4 q1).b := hsm.1
                  have h2 : (shape4 (h * q1)).j = (shape4 h).j + (shape4 q1).j := hsm.2.1
                  have h3 : (shape4 (h * q1)).t = (shape4 h).t + (shape4 q1).t := hsm.2.2
                  exact ⟨q1, hq1U, hq10, by omega, by omega, by omega⟩
                · have hrc_eq : rc = ambCount8000_ub_shift rb rj rt hb_lo := by
                    dsimp [rc]; rw [ite_eq_right h00]
                  have hV_le := jetBoxSubmodule_le_jetSubmoduleShift (k := k) (shift := hb_lo) hbs_le hjs_le hts_le
                  letI : Module.Finite k (jetSubmoduleShift k rb rj rt hb_lo) := jetSubmoduleShift_finite _ _ _ _
                  have hgr := grassmann_inf_finrank hU_le_shift hV_le
                  rw [jetBoxSubmodule_finrank] at hgr
                  have hA_le : Module.finrank k (jetSubmoduleShift k rb rj rt hb_lo) ≤ rc := by
                    rw [hrc_eq]; exact jetSubmoduleShift_finrank_le _ _ _ _
                  have hlb_bs := ambCount8000_lb_le bs js ts
                  have hinf_pos : 0 < Module.finrank k ↥(U ⊓ jetBoxSubmodule k bs js ts) := by omega
                  have hne_bot : U ⊓ jetBoxSubmodule k bs js ts ≠ ⊥ := by
                    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
                  obtain ⟨q1, ⟨hq1U, hq1V⟩, hq10⟩ : ∃ q1 ∈ U ⊓ jetBoxSubmodule k bs js ts, q1 ≠ 0 := by
                    by_contra hno; push Not at hno
                    exact hne_bot (eq_bot_iff.mpr hno)
                  have hq1b := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 bs js ts hq1V)
                  exact ⟨q1, hq1U, hq10, hq1b.1, hq1b.2.1, hq1b.2.2⟩
              obtain ⟨q1, hq1U, hq10, hq1b, hq1j, hq1t⟩ := hq1_ex
              by_cases htag30 : (tag == 30) = true
              · -- tag == 30: Bézout on coprime `(q1, q2)`!
                rw [if_pos htag30] at hchk
                by_cases hbez : evalBALin (baLinWeights G rb rj rt) bs js ts <
                    (if s_lo == 0 && hj_lo == 0 then ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4
                     else greedySq4M MA_u hb_hi hj_hi ht_hi r s_hi) * (480 * CAP_UNIT)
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
                      else greedySq4M MA_u hb_hi hj_hi ht_hi r s_hi) * (480 * CAP_UNIT) ≤
                      1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by
                    split_ifs with h00
                    · by_cases h4r : 4 * r ≤ s_hi
                      · have h0 : 4 * r - s_hi = 0 := by omega
                        rw [h0]; simp
                      · have hrem_lb' : (4 * r - s_hi) * ctx.M ≤
                            4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) := by
                          simpa only [rem_s, if_neg h4r] using hrem_lb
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
                                  Nat.mul_le_mul_left 16 (by simpa only [M, mass, sq] using hcs)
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
                    · exact ctx.greedySq4M_sound hWlo_pos hWlo hM hh0 hhb_hi hhj_hi hht_hi hs_hi
                  have hcomb : (if s_lo == 0 && hj_lo == 0 then ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4
                      else greedySq4M MA_u hb_hi hj_hi ht_hi r s_hi) * (480 * CAP_UNIT) ≤
                      evalBALin (baLinWeights G rb rj rt) bs js ts :=
                    hsq_lb.trans ((Nat.mul_le_mul_left 1920 hsum_sq).trans (hbent.trans hBA_le))
                  omega
                · rw [if_neg hbez] at hchk; cases hchk
              rw [if_neg htag30] at hchk
              by_cases htag31 : (tag == 31) = true
              · -- tag == 31: !canFitN on q1 with rem_s!
                rw [if_pos htag31] at hchk
                by_cases h31 : (0 < rem_s && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N bs js ts rem_s r)) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h31
                  have hlt := ctx.canFitN_sound hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
                    hblo hjlo htlo hbhi hjhi hthi hWlo hM (show ts ≤ 1390 by have : T_MAX8000 = 1390 := rfl; omega) hex halpha h31.2
                    hq10 hq1b hq1j hq1t
                  have hge : rem_s * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i q1) r * ctx.w i) :=
                    hrem_lb.trans (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun i hi => by
                      have h1 := hq_vP q1 hq1U hq10 i hi
                      have h2 : r - min (ctx.vP i h) r ≤ r := Nat.sub_le _ _
                      exact Nat.mul_le_mul_right _ (le_min h1 h2)))
                  omega
                · rw [if_neg h31] at hchk; cases hchk
              rw [if_neg htag31] at hchk
              by_cases htag32 : (tag == 32) = true
              · -- tag == 32: R7 kill on `h * q1` (m == 255) or `q1` on `T_{≤ m}` (m < r)!
                rw [if_pos htag32] at hchk
                set Wh_hi := hb_hi + 5 * hj_hi + 9 * ht_hi
                by_cases hm255 : (m == 255) = true
                · rw [if_pos hm255] at hchk
                  by_cases hlt255 : bs + 5 * js + 9 * ts < W_r_need - Wh_hi
                  · -- m == 255: W_r_need ≤ W(h * q1) ≤ Wh_hi + (bs + 5*js + 9*ts)
                    have hhq0 : h * q1 ≠ 0 := mul_ne_zero hh0 hq10
                    have hWr_le : W_r_need ≤ linWeight 1 5 9 (shape4 (h * q1)) := by
                      dsimp only [W_r_need]
                      by_cases hr_eq1 : r = 1
                      · subst hr_eq1; simp only [beq_self_eq_true, ite_true]
                        have hmem : ∀ i ∈ ctx.T, h * q1 ∈ ctx.P i := fun i hi => by
                          have hge := ctx.vP_ge_of_mem_symPow i hi 1 (h * q1) hhq0 ((hU_mem q1 hq1U).2 i hi)
                          by_contra hnm; have := ctx.vP_zero_of_not_mem i hi _ hnm; omega
                        exact hWlo.trans (ctx.hg0_min (h * q1) hhq0 hmem)
                      · have hne1 : (r == 1) = false := beq_false_of_ne hr_eq1
                        rw [hne1]; simp only [Bool.false_eq_true, ite_false]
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
                  · rw [if_neg hlt255] at hchk; cases hchk
                · rw [if_neg hm255] at hchk
                  by_cases hmr : m < r
                  swap
                  · rw [if_neg hmr] at hchk; cases hchk
                  rw [if_pos hmr] at hchk
                  by_cases hwt : min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))) (if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))) < MA_u
                  swap
                  · rw [if_neg hwt] at hchk; cases hchk
                  rw [if_pos hwt] at hchk
                  by_cases hltm : bs + 5 * js + 9 * ts <
                      (if r - m == 1 then capInv8000 (MA_u - min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))) (if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))))
                       else ((r - m) * capInv8000 (MA_u - min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))) (if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1)))) + 1) / 2)
                  swap
                  · rw [if_neg hltm] at hchk; cases hchk
                  -- m < r: split T = T_hi ∪ T_lo (`vP i h ≥ m + 1` vs `vP i h ≤ m`)!
                  set T_hi := ctx.T.filter fun i => m + 1 ≤ ctx.vP i h
                  set T_lo := ctx.T.filter fun i => ctx.vP i h ≤ m
                  set wt1 := (s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))
                  set wt2 := if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))
                  set wt := min wt1 wt2
                  have hwt_lt : wt < MA_u := hwt
                  have hM_split : ctx.mass T_hi + ctx.mass T_lo = ctx.M := by
                    dsimp only [mass, M, T_hi, T_lo]
                    have hpart : ctx.T.filter (fun i => ¬ (m + 1 ≤ ctx.vP i h)) =
                        ctx.T.filter (fun i => ctx.vP i h ≤ m) := by
                      ext i; simp only [Finset.mem_filter]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
                    rw [← hpart, Finset.sum_filter_add_sum_filter_not]
                  have hThi_1 : ctx.mass T_hi * MA_u ≤ wt1 * ctx.M := by
                    have hmarkov : 4 * (m + 1) * ctx.mass T_hi ≤ s_hi * ctx.M := by
                      have h1 : (m + 1) * ctx.mass T_hi ≤ ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by
                        calc (m + 1) * ctx.mass T_hi
                            = ∑ i ∈ T_hi, (m + 1) * ctx.w i := by dsimp [mass]; rw [Finset.mul_sum]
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
              · rw [if_neg htag32] at hchk; cases hchk

/-! ### Theorem 6.7: `checkTypeAN_sound`, `checkTypeBN_sound`, `checkTileCert_sound`, `branch1_kill_sound` -/

theorem symPowSubmodule_antitone {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    symPowSubmodule ctx.T ctx.P ctx.hP r₂ ≤ symPowSubmodule ctx.T ctx.P ctx.hP r₁ := by
  intro f hf i hi
  have h1 := hf i hi
  unfold MemSymbolicPower at h1 ⊢
  exact Ideal.pow_le_pow_right h h1

private theorem typeAE0Find_sound_aux {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num r : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo) (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 1390 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0)
    (hfB : f ∈ jetSubmodule8000 k) (hfr : f ∈ symPowSubmodule ctx.T ctx.P ctx.hP r)
    {e : ℕ} {f_rest : MvPolynomial (Fin 4) k}
    (hfr0 : f_rest ≠ 0) (hndiv : ¬ (ctx.g0 ∣ f_rest)) (hfeq : f = ctx.g0 ^ e * f_rest) :
    ∀ fuel eStart, eStart ≤ e →
      match typeAE0Find b_lo j_lo t_lo (1920 * capW8000 W_lo * CAP_UNIT) ex_num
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
  -- Shape bounds of `f = g0 ^ e * f_rest` inside `jetSubmodule8000`
  have hfb : (shape4 f).b ≤ B_MAX8000 := by
    simp only [shape4, MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
    have hg : m.sum (fun _ e => e) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    rw [hg]; exact this
  have hfj : (shape4 f).j ≤ J_MAX8000 := by
    simp only [shape4, MvPolynomial.weightedTotalDegree]
    refine Finset.sup_le fun m hm => ?_
    have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
    have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
      rw [finsupp_weight_old_eq, finsupp_weight_oldWeight_eq]
    rw [ho]; exact this
  have hft : (shape4 f).t ≤ T_MAX8000 := by
    simp only [shape4, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
  have hsm := shape4_mul_eq (pow_ne_zero e ctx.hg0_irred.ne_zero) hfr0
  have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e
  have hrb_e : e * b_lo + (shape4 f_rest).b ≤ B_MAX8000 := by
    have : (shape4 f).b = e * (shape4 ctx.g0).b + (shape4 f_rest).b := by rw [hfeq, hsm.1, hsp.1]
    have := Nat.mul_le_mul_left e hblo; omega
  have hrj_e : e * j_lo + (shape4 f_rest).j ≤ J_MAX8000 := by
    have : (shape4 f).j = e * (shape4 ctx.g0).j + (shape4 f_rest).j := by rw [hfeq, hsm.2.1, hsp.2.1]
    have := Nat.mul_le_mul_left e hjlo; omega
  have hrt_e : e * t_lo + (shape4 f_rest).t ≤ T_MAX8000 := by
    have : (shape4 f).t = e * (shape4 ctx.g0).t + (shape4 f_rest).t := by rw [hfeq, hsm.2.2, hsp.2.2]
    have := Nat.mul_le_mul_left e htlo; omega
  -- Helper: if `e0 = e`, `ok` MUST be `true`!
  have hok_at_e :
      ¬ (r * EX_DEN ≤ e * (EX_DEN + ex_num)) →
      ¬ (J_MAX8000 - e * j_lo = 0) ∧
      ¬ (evalBALin wG0 (B_MAX8000 - e * b_lo) (J_MAX8000 - e * j_lo) (T_MAX8000 - e * t_lo) * EX_DEN <
          (r * EX_DEN - e * (EX_DEN + ex_num)) * MA1920) ∧
      slopesCheckLoop alpha_N (B_MAX8000 - e * b_lo) (J_MAX8000 - e * j_lo) (T_MAX8000 - e * t_lo)
        ((r * EX_DEN - e * (EX_DEN + ex_num)) * SCALE_A) EX_DEN 14 = true := by
    intro hnot_sub
    set remE := r * EX_DEN - e * (EX_DEN + ex_num)
    have hremE_pos : 0 < remE := by omega
    have hrem_lb : remE * ctx.M ≤ EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by
      have hrM : r * ctx.M ≤ e * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
          ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i := by
        dsimp only [M, mass]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have hge := ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi)
        rw [hfeq, ctx.vP_mul i hi _ _ (pow_ne_zero e ctx.hg0_irred.ne_zero) hfr0, ctx.vP_pow hi ctx.hg0_irred.ne_zero e] at hge
        calc r * ctx.w i ≤ (e * ctx.vP i ctx.g0 + ctx.vP i f_rest) * ctx.w i := Nat.mul_le_mul_right _ hge
          _ = e * (ctx.vP i ctx.g0 * ctx.w i) + ctx.vP i f_rest * ctx.w i := by ring
      have hg0_sum : EX_DEN * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) ≤ (EX_DEN + ex_num) * ctx.M := by
        have hdecomp : ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i =
            ctx.M + ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i := by
          dsimp only [M, mass]; rw [← Finset.sum_add_distrib]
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
    · intro hrj0
      have h0 : ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp [ctx.vP_eq_zero_of_j_eq_zero hi hfr0 (by omega)]
      have hpos : 0 < remE * ctx.M := Nat.mul_pos hremE_pos hM_pos
      rw [h0, mul_zero] at hrem_lb
      omega
    · intro hba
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
          evalBALin wG0 (B_MAX8000 - e * b_lo) (J_MAX8000 - e * j_lo) (T_MAX8000 - e * t_lo) := by
        have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
          ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
           hjhi.trans (le_max_left _ _), hthi⟩
        have h1 : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 f_rest)) ≤ B_A g0B (chShape (shape4 f_rest)) g0B := by
          rw [B_A_symm]
          exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hch_g0
        have h2 : B_A g0B (chShape (shape4 f_rest)) g0B = evalBALin wG0 (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t :=
          evalBALin_wG0_eq hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j f_rest)
        have h3 : evalBALin wG0 (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t ≤
            evalBALin wG0 (B_MAX8000 - e * b_lo) (J_MAX8000 - e * j_lo) (T_MAX8000 - e * t_lo) := by
          unfold evalBALin
          exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (max_le_max (by omega) (by omega)))
            (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))
        exact h1.trans (h2.le.trans h3)
      have h1920 : 1920 * (remE * ctx.M) < 1920 * (remE * ctx.M) := by
        calc 1920 * (remE * ctx.M)
            ≤ (1920 * ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) * EX_DEN := by
              have := Nat.mul_le_mul_left 1920 hrem_lb; linarith
          _ ≤ evalBALin wG0 (B_MAX8000 - e * b_lo) (J_MAX8000 - e * j_lo) (T_MAX8000 - e * t_lo) * EX_DEN :=
              Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans heval))
          _ < remE * MA1920 := hba
          _ = 1920 * (remE * (MA_u * CAP_UNIT)) := by dsimp [MA1920]; ring
          _ ≤ 1920 * (remE * ctx.M) := Nat.mul_le_mul_left 1920 (Nat.mul_le_mul_left remE hM)
      omega
    · cases hsc : slopesCheckLoop alpha_N (B_MAX8000 - e * b_lo) (J_MAX8000 - e * j_lo) (T_MAX8000 - e * t_lo)
        (remE * SCALE_A) EX_DEN 14
      · exfalso
        obtain ⟨k, hk14, hsl⟩ := slopesCheckLoop_false_exists 14 hsc
        have hal := halpha f_rest hfr0 hndiv (show (shape4 f_rest).t ≤ 1390 by have : T_MAX8000 = 1390 := rfl; omega) k hk14
        have hsl_m := slopeVal_mono k (b₁ := (shape4 f_rest).b) (b₂ := B_MAX8000 - e * b_lo)
          (j₁ := (shape4 f_rest).j) (j₂ := J_MAX8000 - e * j_lo)
          (t₁ := (shape4 f_rest).t) (t₂ := T_MAX8000 - e * t_lo) (by omega) (by omega) (by omega)
        have hlt : SCALE_A * (remE * ctx.M) < SCALE_A * (remE * ctx.M) := by
          calc SCALE_A * (remE * ctx.M)
              ≤ EX_DEN * (SCALE_A * ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by
                have := Nat.mul_le_mul_left SCALE_A hrem_lb; linarith
            _ ≤ EX_DEN * (alpha_N[k]! * slopeVal k (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t * ctx.M) :=
                Nat.mul_le_mul_left _ hal
            _ ≤ (EX_DEN * alpha_N[k]! * slopeVal k (B_MAX8000 - e * b_lo) (J_MAX8000 - e * j_lo) (T_MAX8000 - e * t_lo)) * ctx.M := by
                have h1 := Nat.mul_le_mul_left alpha_N[k]! hsl_m
                calc EX_DEN * (alpha_N[k]! * slopeVal k (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t * ctx.M)
                    = EX_DEN * (alpha_N[k]! * slopeVal k (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t) * ctx.M := by ring
                  _ ≤ EX_DEN * (alpha_N[k]! * slopeVal k (B_MAX8000 - e * b_lo) (J_MAX8000 - e * j_lo) (T_MAX8000 - e * t_lo)) * ctx.M :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
                  _ = _ := by ring
            _ < (remE * SCALE_A) * ctx.M := Nat.mul_lt_mul_of_pos_right hsl hM_pos
            _ = SCALE_A * (remE * ctx.M) := by ring
        omega
      · rfl
  -- Now induct on `fuel`!
  intro fuel
  induction fuel with
  | zero =>
    intro eStart he_ge
    simp only [typeAE0Find]
    intro h1; omega
  | succ m ih =>
    intro eStart he_ge
    unfold typeAE0Find
    dsimp only
    have hoob_false : (B_MAX8000 < eStart * b_lo || J_MAX8000 < eStart * j_lo || T_MAX8000 < eStart * t_lo) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      have h1 := Nat.mul_le_mul_right b_lo he_ge
      have h2 := Nat.mul_le_mul_right j_lo he_ge
      have h3 := Nat.mul_le_mul_right t_lo he_ge
      omega
    rw [hoob_false]; simp only [Bool.false_eq_true, ite_false]
    by_cases heq : eStart = e
    · subst heq
      have hok_true :
          (if r * EX_DEN ≤ eStart * (EX_DEN + ex_num) then true
           else if J_MAX8000 - eStart * j_lo == 0 then false
           else if evalBALin wG0 (B_MAX8000 - eStart * b_lo) (J_MAX8000 - eStart * j_lo) (T_MAX8000 - eStart * t_lo) * EX_DEN <
               (r * EX_DEN - eStart * (EX_DEN + ex_num)) * MA1920 then false
           else slopesCheckLoop alpha_N (B_MAX8000 - eStart * b_lo) (J_MAX8000 - eStart * j_lo) (T_MAX8000 - eStart * t_lo)
             ((r * EX_DEN - eStart * (EX_DEN + ex_num)) * SCALE_A) EX_DEN 14) = true := by
        by_cases h1 : r * EX_DEN ≤ eStart * (EX_DEN + ex_num)
        · rw [if_pos h1]
        · rw [if_neg h1]
          obtain ⟨h2, h3, h4⟩ := hok_at_e h1
          rw [if_neg (by simp [h2]), if_neg h3, h4]
      rw [hok_true]; exact le_rfl
    · cases hok : (if r * EX_DEN ≤ eStart * (EX_DEN + ex_num) then true
           else if J_MAX8000 - eStart * j_lo == 0 then false
           else if evalBALin wG0 (B_MAX8000 - eStart * b_lo) (J_MAX8000 - eStart * j_lo) (T_MAX8000 - eStart * t_lo) * EX_DEN <
               (r * EX_DEN - eStart * (EX_DEN + ex_num)) * MA1920 then false
           else slopesCheckLoop alpha_N (B_MAX8000 - eStart * b_lo) (J_MAX8000 - eStart * j_lo) (T_MAX8000 - eStart * t_lo)
             ((r * EX_DEN - eStart * (EX_DEN + ex_num)) * SCALE_A) EX_DEN 14)
      · have := ih (eStart + 1) (by omega)
        cases hrec : typeAE0Find b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r m (eStart + 1) with
        | none => rw [hrec] at this; intro h1; exact this (by omega)
        | some e0 => rw [hrec] at this; exact this
      · exact he_ge

/-- Full soundness of `typeAE0Find`: if `none`, then `dim(B₀ ∩ I^{(r)}) = 0`; if `some e0`,
then `dim(B₀ ∩ I^{(r)}) ≤ min S4_8000 (ambCount8000_ub_shift (B - e0*b_lo) (J - e0*j_lo) (T - e0*t_lo) (e0*b_lo))`. -/
theorem typeAE0Find_dim_bound {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num r : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo) (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 1390 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M) :
    match typeAE0Find b_lo j_lo t_lo (1920 * capW8000 W_lo * CAP_UNIT) ex_num
      (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
        (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
      alpha_N r (r + 1) 0 with
    | none => Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0
    | some e0 =>
      Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        if e0 == 0 then S4_8000
        else min S4_8000 (ambCount8000_ub_shift (B_MAX8000 - e0 * b_lo)
          (J_MAX8000 - e0 * j_lo) (T_MAX8000 - e0 * t_lo) (e0 * b_lo)) := by
  set MA1920 := 1920 * capW8000 W_lo * CAP_UNIT
  set g0B := g0Box b_hi j_hi t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  have hS4_le : Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_8000 := by
    letI : Module.Finite k (jetSubmodule8000 k) := jetSubmodule8000_finite
    rw [← jetSubmodule8000_finrank (k := k)]
    exact Submodule.finrank_mono inf_le_left
  cases hfind : typeAE0Find b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r (r + 1) 0 with
  | none =>
    suffices hbot : jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ by rw [hbot, finrank_bot]
    rw [eq_bot_iff]
    intro f ⟨hfB, hfr⟩
    by_contra hf0
    obtain ⟨e, f_rest, hfr0, hndiv, hfeq⟩ := exists_pow_mul_not_dvd (ht_lo_pos.trans htlo) f hf0
    have haux := ctx.typeAE0Find_sound_aux hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
      hblo hjlo htlo hbhi hjhi hthi hM hex halpha hf0 hfB hfr hfr0 hndiv hfeq (r + 1) 0 (Nat.zero_le e)
    rw [hfind] at haux
    -- Note if `e > r`, then `r * b_lo ≤ e * b_lo ≤ B_MAX8000` (same for j, t), so at `eStart = r` `typeAE0Find` returns `some r`, contradicting `hfind = none`!
    -- Notice: in `typeAE0Find_sound_aux`, when `eStart + fuel > e`, `none` is IMPOSSIBLE!
    -- For `e ≤ r`, `0 + (r + 1) > e`; for `e > r`, at `eStart = r`, `r * EX_DEN ≤ r * (EX_DEN + ex_num)` forces `some r`!
    -- Unified 1-induction proof for both `e ≤ r` and `e > r` (`target = min e r < r + 1`):
    exfalso
    have hfb : (shape4 f).b ≤ B_MAX8000 := by
      simp only [shape4, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
      rw [finsupp_sum_eq_four, ← finsupp_weight_grade_eq]; exact h1
    have hfj : (shape4 f).j ≤ J_MAX8000 := by
      simp only [shape4, MvPolynomial.weightedTotalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
      rw [finsupp_weight_old_eq, ← finsupp_weight_oldWeight_eq]; exact h1
    have hft : (shape4 f).t ≤ T_MAX8000 := by
      simp only [shape4, MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
    have hsm := shape4_mul_eq (pow_ne_zero e ctx.hg0_irred.ne_zero) hfr0
    have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e
    have hne_none : ∀ fuel eStart, eStart ≤ min e r → min e r < eStart + fuel →
        typeAE0Find b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r fuel eStart ≠ none := by
      intro fuel
      induction fuel with
      | zero => intro _ h1 h2; omega
      | succ n ihn =>
        intro eStart h1 h2
        unfold typeAE0Find; dsimp only
        have heS_le_e : eStart ≤ e := h1.trans (min_le_left _ _)
        have hoob_f : (B_MAX8000 < eStart * b_lo || J_MAX8000 < eStart * j_lo || T_MAX8000 < eStart * t_lo) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
          have : (shape4 f).b = e * (shape4 ctx.g0).b + (shape4 f_rest).b := by rw [hfeq, hsm.1, hsp.1]
          have : (shape4 f).j = e * (shape4 ctx.g0).j + (shape4 f_rest).j := by rw [hfeq, hsm.2.1, hsp.2.1]
          have : (shape4 f).t = e * (shape4 ctx.g0).t + (shape4 f_rest).t := by rw [hfeq, hsm.2.2, hsp.2.2]
          have := Nat.mul_le_mul heS_le_e hblo
          have := Nat.mul_le_mul heS_le_e hjlo
          have := Nat.mul_le_mul heS_le_e htlo
          omega
        rw [hoob_f]; simp only [Bool.false_eq_true, ite_false]
        cases hok : (if r * EX_DEN ≤ eStart * (EX_DEN + ex_num) then true
           else if J_MAX8000 - eStart * j_lo == 0 then false
           else if evalBALin wG0 (B_MAX8000 - eStart * b_lo) (J_MAX8000 - eStart * j_lo) (T_MAX8000 - eStart * t_lo) * EX_DEN <
               (r * EX_DEN - eStart * (EX_DEN + ex_num)) * MA1920 then false
           else slopesCheckLoop alpha_N (B_MAX8000 - eStart * b_lo) (J_MAX8000 - eStart * j_lo) (T_MAX8000 - eStart * t_lo)
             ((r * EX_DEN - eStart * (EX_DEN + ex_num)) * SCALE_A) EX_DEN 14)
        · by_cases heq : eStart = min e r
          · exfalso
            by_cases hmin_r : min e r = r
            · have hr_sub : r * EX_DEN ≤ eStart * (EX_DEN + ex_num) := by
                rw [heq, hmin_r]; exact Nat.mul_le_mul_left r (Nat.le_add_right _ _)
              rw [if_pos hr_sub] at hok; cases hok
            · have heS_eq_e : eStart = e := by omega
              have haux1 := ctx.typeAE0Find_sound_aux hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
                hblo hjlo htlo hbhi hjhi hthi hM hex halpha hf0 hfB hfr hfr0 hndiv hfeq 1 e le_rfl
              have h1none : typeAE0Find b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r 1 e = none := by
                rw [← heS_eq_e]
                unfold typeAE0Find; dsimp only; rw [hoob_f]; simp only [Bool.false_eq_true, ite_false]
                rw [hok]; rfl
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
      -- Every `f ∈ jetSubmodule8000 k ⊓ symPowSubmodule T P r` is divisible by `ctx.g0 ^ e0`!
      set W := jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
      set h0 := ctx.g0 ^ e0
      have hh0_ne : h0 ≠ 0 := pow_ne_zero e0 ctx.hg0_irred.ne_zero
      have hh0_shape := shape4_pow_eq ctx.hg0_irred.ne_zero e0
      have hdvd_W : ∀ f ∈ W, h0 ∣ f := by
        intro f ⟨hfB, hfr⟩
        by_cases hf0 : f = 0
        · subst hf0; exact dvd_zero _
        · obtain ⟨e, f_rest, hfr0, hndiv, hfeq⟩ := exists_pow_mul_not_dvd (ht_lo_pos.trans htlo) f hf0
          have haux := ctx.typeAE0Find_sound_aux hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hM hex halpha hf0 hfB hfr hfr0 hndiv hfeq (r + 1) 0 (Nat.zero_le e)
          change (match typeAE0Find b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r (r + 1) 0 with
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
      have hQ_le : Q ≤ jetSubmoduleShift k (B_MAX8000 - e0 * b_lo) (J_MAX8000 - e0 * j_lo) (T_MAX8000 - e0 * t_lo) (e0 * b_lo) := by
        refine submodule_le_jetSubmoduleShift_of_mul_mem hh0_ne
          (by rw [hh0_shape.1]; exact Nat.mul_le_mul_left e0 hblo)
          (by rw [hh0_shape.2.1]; exact Nat.mul_le_mul_left e0 hjlo)
          (by rw [hh0_shape.2.2]; exact Nat.mul_le_mul_left e0 htlo)
          fun q hq => ?_
        have h1 : ∀ m ∈ (h0 * q).support, m ∈ jetExponents8000 := (MvPolynomial.mem_restrictSupport_iff k).mp hq.1
        rw [jetBoxSubmodule, MvPolynomial.mem_restrictSupport_iff]
        intro m hm
        have hm8 := h1 m hm
        refine ⟨hm8, ?_, ?_, hm8.2.2.1⟩
        · rw [finsupp_sum_eq_four, ← finsupp_weight_grade_eq]; exact hm8.1
        · have ho : (m.sum fun i c => i.val * c) = m.weight oldWeight := by
            rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, finsupp_weight_oldWeight_eq]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
          rw [ho]; exact hm8.2.1
      haveI : Module.Finite k (jetSubmoduleShift k (B_MAX8000 - e0 * b_lo) (J_MAX8000 - e0 * j_lo) (T_MAX8000 - e0 * t_lo) (e0 * b_lo)) :=
        jetSubmoduleShift_finite _ _ _ _
      rw [hfin_eq]
      exact (Submodule.finrank_mono hQ_le).trans (jetSubmoduleShift_finrank_le _ _ _ _)

private theorem typeALoop_sound {wSub : WSubTable} (hwSub : WSubValid wSub)
    {tile : TileCert} {W_lo : ℕ}
    (hb_lo_pos : 1 ≤ tile.b_lo) (hj_lo_pos : 1 ≤ tile.j_lo) (ht_lo_pos : 1 ≤ tile.t_lo)
    (hWlo_pos : 1 ≤ W_lo)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (htlo : tile.t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ tile.ex_num * ctx.M)
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 1390 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        tile.alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M) :
    ∀ fuel r0 acc, 1 ≤ r0 →
      (typeALoop wSub tile W_lo (1920 * capW8000 W_lo * CAP_UNIT)
        (baLinWeights (mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi))
          (g0Box tile.b_hi tile.j_hi tile.t_hi).b (g0Box tile.b_hi tile.j_hi tile.t_hi).j
          (g0Box tile.b_hi tile.j_hi tile.t_hi).t) fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder8000,
        Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (typeALoop wSub tile W_lo (1920 * capW8000 W_lo * CAP_UNIT)
          (baLinWeights (mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi))
            (g0Box tile.b_hi tile.j_hi tile.t_hi).b (g0Box tile.b_hi tile.j_hi tile.t_hi).j
            (g0Box tile.b_hi tile.j_hi tile.t_hi).t) fuel r0 acc).1 := by
  set MA1920 := 1920 * capW8000 W_lo * CAP_UNIT
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [typeALoop] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold typeALoop at hstop ⊢
    dsimp only at hstop ⊢
    have hdim_zero_all : Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) = 0 →
        ∑ r ∈ Finset.Icc r0 maxOrder8000,
          Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
      intro h0
      refine Finset.sum_eq_zero fun r hr => ?_
      have hge := (Finset.mem_Icc.mp hr).1
      letI : Module.Finite k (jetSubmodule8000 k) := jetSubmodule8000_finite
      have hmono : Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
          Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
        Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone hge))
      omega
    have hwc := ctx.wCapCountN_sound hwSub hr0 hWlo
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN wSub r0 W_lo = 0 := beq_iff_eq.mp hwc0
      rw [hdim_zero_all (by omega), add_zero]
    · have hfind := ctx.typeAE0Find_dim_bound (r := r0) hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
        hblo hjlo htlo hbhi hjhi hthi hM hex halpha
      cases hf : typeAE0Find tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 tile.alpha_N r0 (r0 + 1) 0 with
      | none =>
        rw [hf] at hfind hstop
        rw [hdim_zero_all hfind, add_zero]
      | some e0 =>
        rw [hf] at hfind hstop
        dsimp only at hstop ⊢
        set c0 := if e0 == 0 then S4_8000
                  else min S4_8000 (ambCount8000_ub_shift (B_MAX8000 - e0 * tile.b_lo)
                    (J_MAX8000 - e0 * tile.j_lo) (T_MAX8000 - e0 * tile.t_lo) (e0 * tile.b_lo))
        have hdim_le : Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ min (wCapCountN wSub r0 W_lo) c0 :=
          le_min hwc hfind
        split_ifs at hstop ⊢ with hc0
        · have : min (wCapCountN wSub r0 W_lo) c0 = 0 := beq_iff_eq.mp hc0
          rw [hdim_zero_all (by omega), add_zero]
        · have hrec := ih (r0 + 1) (acc + min (wCapCountN wSub r0 W_lo) c0) (by omega) hstop
          by_cases hleM : r0 ≤ maxOrder8000
          · have hsplit : Finset.Icc r0 maxOrder8000 = insert r0 (Finset.Icc (r0 + 1) maxOrder8000) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            omega
          · have hemp : Finset.Icc r0 maxOrder8000 = ∅ := Finset.Icc_eq_empty (by omega)
            have hemp2 : Finset.Icc (r0 + 1) maxOrder8000 = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty]
            rw [hemp2, Finset.sum_empty, add_zero] at hrec
            omega

private theorem bpsMinAt_sound (r0 : ℕ) (bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ))
    (hbps : ∀ bp ∈ bps, Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) :
    ∀ cur, Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ cur →
      Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ bpsMinAt r0 bps cur ∧
      bpsMinAt r0 bps cur ≤ cur := by
  induction bps with
  | nil => intro cur hcur; exact ⟨hcur, le_rfl⟩
  | cons bp rest ih =>
    intro cur hcur
    unfold bpsMinAt
    have hrest : ∀ b ∈ rest, Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP b.1) ≤ b.2.1 :=
      fun b hb => hbps b (List.mem_cons_of_mem bp hb)
    have hcur' : Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
        (if bp.1 == r0 then min cur bp.2.1 else cur) := by
      split_ifs with heq
      · have hr : bp.1 = r0 := beq_iff_eq.mp heq
        refine le_min hcur ?_
        rw [← hr]; exact hbps bp (List.mem_cons_self ..)
      · exact hcur
    have ⟨h1, h2⟩ := ih hrest _ hcur'
    refine ⟨h1, h2.trans ?_⟩
    split_ifs <;> [exact min_le_left _ _; exact le_rfl]

private theorem typeBLoop_sound {wSub : WSubTable} (hwSub : WSubValid wSub)
    {bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ)} {W_lo : ℕ} (hWlo : W_lo ≤ ctx.CW)
    (hbps : ∀ bp ∈ bps, Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) :
    ∀ fuel r0 cur acc, 1 ≤ r0 →
      (∀ r ≥ r0, Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ cur) →
      (typeBLoop wSub bps W_lo fuel r0 cur acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder8000,
        Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (typeBLoop wSub bps W_lo fuel r0 cur acc).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro r0 cur acc _ hcur hstop
    unfold typeBLoop at hstop ⊢
    have hc0 : cur = 0 := beq_iff_eq.mp hstop
    have hz : ∑ r ∈ Finset.Icc r0 maxOrder8000,
        Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero ((hcur r (Finset.mem_Icc.mp hr).1).trans hc0.le)
    rw [hz, add_zero]
  | succ m ih =>
    intro r0 cur acc hr0 hcur hstop
    unfold typeBLoop at hstop ⊢
    dsimp only at hstop ⊢
    have hwc := ctx.wCapCountN_sound hwSub hr0 hWlo
    have ⟨hbp_le, _⟩ := ctx.bpsMinAt_sound r0 bps hbps cur (hcur r0 le_rfl)
    have hcur'_all : ∀ r ≥ r0, Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        bpsMinAt r0 bps cur := fun r hr => by
      letI : Module.Finite k (jetSubmodule8000 k) := jetSubmodule8000_finite
      exact (Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone hr))).trans hbp_le
    set c := min (bpsMinAt r0 bps cur) (wCapCountN wSub r0 W_lo)
    have hdim_r0 : Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ c :=
      le_min hbp_le hwc
    split_ifs at hstop ⊢ with hc0
    · have h0 : c = 0 := beq_iff_eq.mp hc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder8000,
          Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        letI : Module.Finite k (jetSubmodule8000 k) := jetSubmodule8000_finite
        have hmono : Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
            Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
          Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
        omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (bpsMinAt r0 bps cur) (acc + c) (by omega)
        (fun r hr => hcur'_all r (by omega)) hstop
      by_cases hleM : r0 ≤ maxOrder8000
      · have hsplit : Finset.Icc r0 maxOrder8000 = insert r0 (Finset.Icc (r0 + 1) maxOrder8000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        omega
      · have hemp : Finset.Icc r0 maxOrder8000 = ∅ := Finset.Icc_eq_empty (by omega)
        have hemp2 : Finset.Icc (r0 + 1) maxOrder8000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        rw [hemp2, Finset.sum_empty, add_zero] at hrec
        omega

/-- **Master Tile Certificate Soundness (`checkTileCert_sound`):**
If `checkTileCert wSub b2Tab gOwnRow tile = true` and `shape4 ctx.g0` lies in `tile` with
`capW8000 W_lo * CAP_UNIT ≤ ctx.M` (where `W_lo = min (b_lo + 5*j_lo + 9*t_lo) W_MAX`),
then the total symbolic-power dimension over `1 ≤ r ≤ maxOrder8000` is strictly `< NEED_8000 = layerNeed8000`! -/
theorem checkTileCert_sound
    {wSub : WSubTable} {b2Tab : Array (ℕ × ℕ × ℕ × ℕ)} {gOwnRow : Array ℕ} {tile : TileCert}
    (hwSub : WSubValid wSub) (hb2Tab : B2TabValid b2Tab)
    (hb2_bounds : ∀ i < b2Tab.size,
      b2Tab[i]!.1 ≤ B_MAX8000 ∧ b2Tab[i]!.2.1 ≤ J_MAX8000 ∧ b2Tab[i]!.2.2.1 ≤ T_MAX8000)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi)
    (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi)
    (htlo : tile.t_lo ≤ (shape4 ctx.g0).t) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hblo_pos : 1 ≤ tile.b_lo) (hjlo_pos : 1 ≤ tile.j_lo)
    (hgOwn : GOwnRowValid ctx.T ctx.w ctx.vP (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX) gOwnRow)
    (hM : capW8000 (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX) * CAP_UNIT ≤ ctx.M)
    (hchk : checkTileCert wSub b2Tab gOwnRow tile = true) :
    ∑ r ∈ Finset.Icc 1 maxOrder8000,
      Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < layerNeed8000 := by
  unfold checkTileCert at hchk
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
    have : tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo ≤ ctx.CW := by unfold CW linWeight; omega
    exact (min_le_left _ _).trans this
  have hWhi_ge : ctx.CW ≤ W_hi := by unfold CW linWeight; omega
  have hgram_ok : ¬ ((!(mkBAGram g0B).beq tile.gram) = true) := by
    intro h; rw [if_pos h] at hchk; simp at hchk
  rw [if_neg hgram_ok] at hchk
  have hGeq : tile.gram = mkBAGram g0B := by
    have h1 : (mkBAGram g0B).beq tile.gram = true := by
      cases hb : (mkBAGram g0B).beq tile.gram <;> simp_all
    exact ((BAGram.beq_iff _ _).mp h1).symm
  rw [hGeq] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hex_chk, halpha_chk⟩, hmain_chk⟩ := hchk
  have hex := ctx.checkExNumN_sound htlo_pos htlo hbhi hjhi hthi hthi22 hWlo_pos hWlo_le hWhi_ge hM hex_chk
  have halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 1390 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        tile.alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M :=
    fun f hf0 hndiv hft =>
      ctx.checkAlphaAllN_sound (by omega) hWlo_pos hbhi hjhi hthi hM hgOwn halpha_chk hf0 hndiv hft
  change ∑ r ∈ Finset.Icc 1 maxOrder8000,
    Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_8000
  split_ifs at hmain_chk with htypeA
  · -- Type A!
    unfold checkTypeAN at hmain_chk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
    have hsum := ctx.typeALoop_sound hwSub hblo_pos hjlo_pos htlo_pos hWlo_pos
      hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex halpha 1600 1 0 le_rfl hmain_chk.1
    rw [zero_add] at hsum
    exact hsum.trans_lt hmain_chk.2
  · -- Type B!
    unfold checkTypeBN at hmain_chk
    dsimp only at hmain_chk
    split_ifs at hmain_chk with hbps_neg
    have hbps_ok : (tile.bps.toList.all fun bp =>
        let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
        (1 ≤ r) &&
        if 0 ≤ b2i then
          let box := b2Tab[b2i.toNat]!
          let dim2 := box.2.2.2 + Nr - S4_8000
          let W_r_need := if r == 1 then W_lo else (r * W_lo + 1) / 2
          (b2i.toNat < b2Tab.size) && (S4_8000 + 2 ≤ box.2.2.2 + Nr) &&
          match checkHStream tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num (mkBAGram g0B)
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
            r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
            0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
          | some [] => true
          | _ => false
        else if 0 ≤ subi then
          let box := b2Tab[subi.toNat]!
          (subi.toNat < b2Tab.size) && (S4_8000 - box.2.2.2 ≤ Nr) &&
          !(canFitN tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N box.1 box.2.1 box.2.2.1 (4 * r) r)
        else if Nr == 0 then
          !(canFitN tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N B_MAX8000 J_MAX8000 T_MAX8000 (4 * r) r)
        else wCapCountN wSub r W_lo ≤ Nr) = true := by
      exact Bool.eq_true_of_not_eq_false fun hf => hbps_neg (congrArg (!·) hf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
    have hbps_sound : ∀ bp ∈ tile.bps.toList,
        Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1 := by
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
      · -- Grassmann + UFD GCD splitting + `checkHStream_sound`!
        rw [if_pos hb2i] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
        obtain ⟨⟨hb2_lt, hdim_ge2⟩, hstream⟩ := hbranch
        set box := b2Tab[b2i.toNat]!
        have hbox_card : box.2.2.2 = ambCount8000 box.1 box.2.1 box.2.2.1 := hb2Tab b2i.toNat hb2_lt
        have ⟨hB2b, hB2j, hB2t⟩ := hb2_bounds b2i.toNat hb2_lt
        by_contra hgt
        push Not at hgt
        -- `W₂ := jetBoxSubmodule k box.1 box.2.1 box.2.2.1 ⊓ symPowSubmodule T P r` has `finrank W₂ ≥ dim2`!
        set W := jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
        set B2 := jetBoxSubmodule k box.1 box.2.1 box.2.2.1
        set W2 := W ⊓ B2
        haveI : Module.Finite k (jetSubmodule8000 k) := jetSubmodule8000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule8000 k) (W := W) (B₂ := B2)
          inf_le_left (jetBoxSubmodule_le_jetSubmodule8000 _ _ _)
        rw [jetSubmodule8000_finrank, jetBoxSubmodule_finrank, ← hbox_card] at hgr
        set dim2 := box.2.2.2 + Nr - S4_8000
        have hW2_dim : dim2 ≤ Module.finrank k W2 := by
          have hW_gt : Nr < Module.finrank k W := hgt
          have hgr' : Module.finrank k W + box.2.2.2 ≤ S4_8000 + Module.finrank k W2 := hgr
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
        have hhq0 := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 _ _ _ (hU_mem q0 hq0U).1)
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
            dsimp only [M, mass]; rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (min_le_right _ _)
          calc 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * (r * ctx.M) := Nat.mul_le_mul_left 4 h1
            _ = 4 * r * ctx.M := by ring
        cases hres : checkHStream tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
          (mkBAGram g0B) (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
          r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 (if r == 1 then W_lo else (r * W_lo + 1) / 2)
          0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
        | none => rw [hres] at hstream; cases hstream
        | some rest =>
          exact ctx.checkHStream_sound hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex halpha hr1 (by omega)
            hbox_card hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
            ws.length 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws rest hres
            (by simp) hs_ub (Nat.zero_le _) hh_le_b (Nat.zero_le _) hh_le_j (Nat.zero_le _) hh_le_t le_rfl
      rw [if_neg hb2i] at hbranch
      by_cases hsubi : 0 ≤ subi
      · -- Sub-box `canFitN = false` kill!
        rw [if_pos hsubi] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbranch
        obtain ⟨⟨hsub_lt, hNr_ge⟩, hcf⟩ := hbranch
        set box := b2Tab[subi.toNat]!
        have hbox_card : box.2.2.2 = ambCount8000 box.1 box.2.1 box.2.2.1 := hb2Tab subi.toNat hsub_lt
        have ⟨_, _, hB2t⟩ := hb2_bounds subi.toNat hsub_lt
        have hdisj : (jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ⊓
            jetBoxSubmodule k box.1 box.2.1 box.2.2.1 = ⊥ := by
          rw [eq_bot_iff]
          intro f ⟨⟨_, hfr⟩, hfb⟩
          by_contra hf0
          have hbox_f := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 _ _ _ hfb)
          have hlt := ctx.canFitN_sound hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by omega) hex halpha hcf
            hf0 hbox_f.1 hbox_f.2.1 hbox_f.2.2
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [M, mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by
                have hvi := ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi)
                rw [min_eq_right hvi]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        letI : Module.Finite k (jetSubmodule8000 k) := jetSubmodule8000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule8000 k)
          (W := jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)
          (B₂ := jetBoxSubmodule k box.1 box.2.1 box.2.2.1)
          inf_le_left (jetBoxSubmodule_le_jetSubmodule8000 _ _ _)
        rw [hdisj, finrank_bot, add_zero, jetSubmodule8000_finrank, jetBoxSubmodule_finrank, ← hbox_card] at hgr
        omega
      rw [if_neg hsubi] at hbranch
      by_cases hNr0 : (Nr == 0) = true
      · -- `Nr == 0` full-box `canFitN = false` kill!
        rw [if_pos hNr0] at hbranch
        have hcf : canFitN tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
            B_MAX8000 J_MAX8000 T_MAX8000 (4 * r) r = false := by
          simpa [Bool.not_eq_true'] using hbranch
        have hbot : jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ := by
          rw [eq_bot_iff]
          intro f ⟨hfB, hfr⟩
          by_contra hf0
          have hfb : (shape4 f).b ≤ B_MAX8000 := by
            simp only [shape4, MvPolynomial.totalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
            have hg : m.sum (fun _ e => e) = m.weight gradeWeight := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
            rw [hg]; exact this
          have hfj : (shape4 f).j ≤ J_MAX8000 := by
            simp only [shape4, MvPolynomial.weightedTotalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
            have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
              rw [finsupp_weight_old_eq, finsupp_weight_oldWeight_eq]
            rw [ho]; exact this
          have hft : (shape4 f).t ≤ T_MAX8000 := by
            simp only [shape4, MvPolynomial.degreeOf_eq_sup]
            exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
          have hlt := ctx.canFitN_sound hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by decide) hex halpha hcf hf0 hfb hfj hft
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [M, mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by
                rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        rw [hbot, finrank_bot]; exact Nat.zero_le _
      · -- Fallback `wCapCountN wSub r W_lo ≤ Nr`
        rw [if_neg hNr0] at hbranch
        exact (ctx.wCapCountN_sound hwSub hr1 hWlo_le).trans (of_decide_eq_true hbranch)
    have hS4_all : ∀ r ≥ 1, Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_8000 := by
      intro r _
      letI : Module.Finite k (jetSubmodule8000 k) := jetSubmodule8000_finite
      rw [← jetSubmodule8000_finrank (k := k)]
      exact Submodule.finrank_mono inf_le_left
    have hsum := ctx.typeBLoop_sound hwSub hWlo_le hbps_sound 400 1 S4_8000 0 le_rfl hS4_all hmain_chk.1
    rw [zero_add] at hsum
    exact hsum.trans_lt hmain_chk.2

/-- **Branch 1 Kill (`W ≥ 560`):** Pure `wCapCountN` sum over `r = 1 .. 170` kills EVERY prime family
with `560 ≤ ctx.CW` with ZERO `h`-tree leaves! -/
def checkBranch1Kill (wSub : WSubTable) (CW_kill : ℕ) : Bool :=
  let (tot, stopped) := (List.range 200).foldl (fun (st : ℕ × Bool) idx =>
    if st.2 then st
    else
      let wc := wCapCountN wSub (idx + 1) CW_kill
      if wc == 0 then (st.1, true) else (st.1 + wc, false)) (0, false)
  stopped && (tot < NEED_8000)

private def branch1Loop (wSub : WSubTable) (CW_kill : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, tot => (tot, false)
  | fuel + 1, r, tot =>
    let wc := wCapCountN wSub r CW_kill
    if wc == 0 then (tot, true)
    else branch1Loop wSub CW_kill fuel (r + 1) (tot + wc)

def checkBranch1KillFast (wSub : WSubTable) (CW_kill : ℕ) : Bool :=
  let (tot, stopped) := branch1Loop wSub CW_kill 200 1 0
  stopped && (tot < NEED_8000)

private theorem branch1Loop_sound {wSub : WSubTable} (hwSub : WSubValid wSub)
    {CW_kill : ℕ} (hCW : CW_kill ≤ ctx.CW) :
    ∀ fuel r0 acc, 1 ≤ r0 →
      (branch1Loop wSub CW_kill fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder8000,
        Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (branch1Loop wSub CW_kill fuel r0 acc).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [branch1Loop] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold branch1Loop at hstop ⊢
    dsimp only at hstop ⊢
    have hwc := ctx.wCapCountN_sound hwSub hr0 hCW
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN wSub r0 CW_kill = 0 := beq_iff_eq.mp hwc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder8000,
          Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        letI : Module.Finite k (jetSubmodule8000 k) := jetSubmodule8000_finite
        have hmono : Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
            Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
          Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
        omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (acc + wCapCountN wSub r0 CW_kill) (by omega) hstop
      by_cases hleM : r0 ≤ maxOrder8000
      · have hsplit : Finset.Icc r0 maxOrder8000 = insert r0 (Finset.Icc (r0 + 1) maxOrder8000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        omega
      · have hemp : Finset.Icc r0 maxOrder8000 = ∅ := Finset.Icc_eq_empty (by omega)
        have hemp2 : Finset.Icc (r0 + 1) maxOrder8000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        rw [hemp2, Finset.sum_empty, add_zero] at hrec
        omega

theorem branch1_kill_sound {wSub : WSubTable} (hwSub : WSubValid wSub)
    {CW_kill : ℕ} (hCW : CW_kill ≤ ctx.CW) (hchk : checkBranch1KillFast wSub CW_kill = true) :
    ∑ r ∈ Finset.Icc 1 maxOrder8000,
      Module.finrank k ↥(jetSubmodule8000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < layerNeed8000 := by
  unfold checkBranch1KillFast at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum := ctx.branch1Loop_sound hwSub hCW 200 1 0 le_rfl hchk.1
  rw [zero_add] at hsum
  exact hsum.trans_lt hchk.2

end Subcase2bCtx

end

end Koala6978.Jet4.Subcase2bSound
