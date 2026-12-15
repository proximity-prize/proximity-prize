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

theorem jetSubmodule8000_finite : Module.Finite k (jetSubmodule8000 k) :=
  MvPolynomial.restrictSupport_finite jetExponents8000_finite

theorem jetSubmodule8000_finrank : Module.finrank k (jetSubmodule8000 k) = S4_8000 := by
  have heq : jetExponents8000 = (jetColumns8000 : Set JetExp) := by
    ext m; simp [jetColumns8000]
  unfold jetSubmodule8000
  rw [heq, MvPolynomial.finrank_restrictSupport_finset, jetColumns8000_card]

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

/-! ### Theorem 6.3: `checkAlphaAllN_sound` -/

/-! ### Theorem 6.4: `canFitN_sound` -/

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

/-! ### Theorem 6.7: `checkTypeAN_sound`, `checkTypeBN_sound`, `checkTileCert_sound`, `branch1_kill_sound` -/

theorem symPowSubmodule_antitone {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    symPowSubmodule ctx.T ctx.P ctx.hP r₂ ≤ symPowSubmodule ctx.T ctx.P ctx.hP r₁ := by
  intro f hf i hi
  have h1 := hf i hi
  unfold MemSymbolicPower at h1 ⊢
  exact Ideal.pow_le_pow_right h h1

end Subcase2bCtx

end

end Koala6978.Jet4.Subcase2bSound
