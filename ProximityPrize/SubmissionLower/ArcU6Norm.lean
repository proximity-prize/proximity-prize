import ProximityPrize.SubmissionLower.Arc029
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Content

set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# ArcU6Norm — Quadratic Normalization & Scale-1197 Rational Transfer for `u = 6`

Self-contained formalization of the `u = 6` (`weightedTotalDegree Fin.val H = 6`)
decomposition and Branch 2B normalization:
1. `u6_deg3_split`: degree-3 split `H.degreeOf 3 = 1 ∨ H.degreeOf 3 = 2` and quadratic normal form.
2. `deg3_one_scene` & `scalar_pole_scene`: `rate = 88500` (≤ `89100`) surface bounds for
   `Coast.simple` (`deg_3 = 1`, `s = b - 1, t = 4`) and `scalarMotion` (`deg_3 = 2, Mult2`,
   `s = 2b - 2, t = 7`).
3. `invariant_or_pair`: exact field dichotomy (`Multiplicity φ δ 2` vs invariant generator `z`).
4. `quadratic_normalize`: `J = G^2 * F`, `U * Z F = L * F`, `idx U = 0` (Milestone 2).
5. `normalized_motion`: `Motion.Small ω_S (3*b - 5)`, `Motion.Small ω_T 1`, sample regularity.
6. `normalized_curve` & `normalized_scene`: scale-1197 rational transfer to
   `B.Scene H I_norm J 1 (117100^2 / 1200^2) (117100 / 1200)` with `≤ b - 2` discarded `c(x)=0` samples.
-/

section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.U6Norm
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open Aster71 Aster71.Layers Aster71.Census Aster71.Deck Aster71.Gauge Aster71.Plane
open Koala73.Protocol
open scoped Classical Pointwise

local notation "Coord" => Fin 4
local notation "MX" => MvPolynomial.X

/-! ## Section 1: Degree-3 Split and Quadratic Normal Form -/
section Split

variable {E : Type} [Field E] {H P Q : MvPolynomial Coord E} {b : ℕ}

/-- If a monomial `ν` is in `P.support`, its exponent `ν i` is bounded by `P.degreeOf i`. -/
theorem mem_support_le_degreeOf (i : Coord) {ν : Coord →₀ ℕ} (hν : ν ∈ P.support) :
    ν i ≤ P.degreeOf i := by
  rw [degreeOf_eq_sup]
  exact Finset.le_sup (f := fun μ : Coord →₀ ℕ => μ i) hν

/-- Extract the coefficient of `(MX 3)^k` in `P` as a polynomial in `X 0, X 1, X 2`. -/
def slice3 (P : MvPolynomial Coord E) (k : ℕ) : MvPolynomial Coord E :=
  ∑ ν ∈ P.support.filter (fun ν => ν 3 = k), monomial (ν.erase 3) (P.coeff ν)

theorem slice3_coeff (P : MvPolynomial Coord E) (k : ℕ) (μ : Coord →₀ ℕ) :
    (slice3 P k).coeff μ =
      if μ 3 = 0 then P.coeff (μ + Finsupp.single 3 k) else 0 := by
  rw [slice3, coeff_sum]
  by_cases hμ : μ 3 = 0
  · rw [ite_eq_left hμ]
    by_cases hm : μ + Finsupp.single 3 k ∈ P.support
    · rw [Finset.sum_eq_single (μ + Finsupp.single 3 k)]
      · have he : (μ + Finsupp.single 3 k).erase 3 = μ := by
          ext i
          by_cases hi : i = 3
          · subst hi; simp [hμ]
          · simp [Finsupp.erase_ne hi]
        rw [coeff_monomial, ite_eq_left he]
      · intro ν hν hne
        rw [mem_filter] at hν
        rw [coeff_monomial, ite_eq_right]
        intro he
        apply hne
        ext i
        by_cases hi : i = 3
        · subst hi; simp [hν.2, hμ]
        · have h1 := congrArg (fun f : Coord →₀ ℕ => f i) he
          rw [Finsupp.erase_ne hi] at h1
          simp [h1, Ne.symm hi]
      · intro hnot
        exfalso
        apply hnot
        rw [mem_filter]
        exact ⟨hm, by simp [hμ]⟩
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hm).symm
      · intro ν hν
        rw [mem_filter] at hν
        rw [coeff_monomial, ite_eq_right]
        intro he
        apply hm
        have hνeq : ν = μ + Finsupp.single 3 k := by
          ext i
          by_cases hi : i = 3
          · subst hi; simp [hν.2, hμ]
          · have h1 := congrArg (fun f : Coord →₀ ℕ => f i) he
            rw [Finsupp.erase_ne hi] at h1
            simp [h1, Ne.symm hi]
        exact hνeq ▸ hν.1
  · rw [ite_eq_right hμ]
    apply Finset.sum_eq_zero
    intro ν _
    rw [coeff_monomial, ite_eq_right]
    intro he
    apply hμ
    rw [← he, Finsupp.erase_same]

theorem slice3_active (P : MvPolynomial Coord E) (k : ℕ) : active (slice3 P k) 2 := by
  intro i hi
  obtain ⟨μ, hμ, hiμ⟩ := (mem_vars_iff_mem_support i).mp hi
  have h3 : μ 3 = 0 := by
    by_contra h
    rw [MvPolynomial.mem_support_iff, slice3_coeff, ite_eq_right h] at hμ
    exact hμ rfl
  have hne : i ≠ 3 := by
    intro h
    subst h
    exact Finsupp.mem_support_iff.mp hiμ h3
  omega

theorem slice3_deg3 (P : MvPolynomial Coord E) (k : ℕ) : (slice3 P k).degreeOf 3 = 0 := by
  by_contra h
  have hv := mem_vars_iff_degreeOf_ne_zero.mpr h
  have := slice3_active P k 3 hv
  omega

theorem slice3_weightCap {w : Coord → ℕ} {m : ℕ} (h : WeightCap w m P) (k : ℕ) :
    WeightCap w (m - k * w 3) (slice3 P k) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, slice3_coeff] at hμ
  split_ifs at hμ with h3
  · have hmem : μ + Finsupp.single 3 k ∈ P.support := MvPolynomial.mem_support_iff.mpr hμ
    have hw := h _ hmem
    rw [map_add, Finsupp.weight_single, smul_eq_mul] at hw
    omega
  · exact (hμ rfl).elim

theorem slice3_totalDegree (P : MvPolynomial Coord E) (k : ℕ) :
    (slice3 P k).totalDegree ≤ P.totalDegree - k := by
  have hw := slice3_weightCap (WeightCap.of_total (le_refl P.totalDegree)) k
  simp only [mul_one] at hw
  exact total_of_cap hw

theorem slice3_index (P : MvPolynomial Coord E) (k : ℕ) :
    weightedTotalDegree Fin.val (slice3 P k) ≤ weightedTotalDegree Fin.val P - 3 * k := by
  have hw := slice3_weightCap (highest Fin.val P) k
  rw [mul_comm] at hw
  exact cap_equiv.mpr hw

theorem slice3_decomp (hdeg : P.degreeOf 3 ≤ 2) :
    P = slice3 P 2 * MX 3 ^ 2 + slice3 P 1 * MX 3 + slice3 P 0 := by
  have hterm (k : ℕ) : slice3 P k * MX 3 ^ k =
      ∑ ν ∈ P.support.filter (fun ν => ν 3 = k), monomial ν (P.coeff ν) := by
    rw [slice3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    congr 1
    rw [← (mem_filter.mp hν).2, Finsupp.erase_add_single]
  have hpow0 : slice3 P 0 = slice3 P 0 * MX 3 ^ 0 := by simp
  have hpow1 : slice3 P 1 * MX 3 = slice3 P 1 * MX 3 ^ 1 := by simp
  rw [hpow1, hpow0, hterm 2, hterm 1, hterm 0]
  conv_lhs => rw [as_sum P]
  have hpart : P.support =
      (P.support.filter (fun ν => ν 3 = 2)) ∪
      (P.support.filter (fun ν => ν 3 = 1)) ∪
      (P.support.filter (fun ν => ν 3 = 0)) := by
    ext ν
    simp only [mem_union, mem_filter]
    constructor
    · intro hν
      have hle : ν 3 ≤ 2 := (mem_support_le_degreeOf 3 hν).trans hdeg
      rcases Nat.le_succ_iff.mp hle with h1 | h2
      · rcases Nat.le_succ_iff.mp h1 with h0 | h1'
        · exact Or.inr ⟨hν, Nat.eq_zero_of_le_zero h0⟩
        · exact Or.inl (Or.inr ⟨hν, h1'⟩)
      · exact Or.inl (Or.inl ⟨hν, h2⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd21 : Disjoint (P.support.filter (fun ν => ν 3 = 2)) (P.support.filter (fun ν => ν 3 = 1)) := by
    rw [disjoint_filter]; intro ν _ h2 h1; omega
  have hd210 : Disjoint
      ((P.support.filter (fun ν => ν 3 = 2)) ∪ (P.support.filter (fun ν => ν 3 = 1)))
      (P.support.filter (fun ν => ν 3 = 0)) := by
    rw [disjoint_union_left]
    constructor <;> (rw [disjoint_filter]; intro ν _ ha hb; omega)
  conv_lhs => rw [hpart, sum_union hd210, sum_union hd21]

theorem slice3_ne_zero_of_degreeOf {k : ℕ} (hdeg : P.degreeOf 3 = k) (hk : 0 < k) :
    slice3 P k ≠ 0 := by
  have hne : P ≠ 0 := by
    intro h0; rw [h0, degreeOf_zero] at hdeg; omega
  have hmem : ∃ ν ∈ P.support, ν 3 = k := by
    rw [degreeOf_eq_sup] at hdeg
    obtain ⟨ν, hν, hνeq⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hne)
      (fun ν : Coord →₀ ℕ => ν 3)
    exact ⟨ν, hν, hνeq.symm.trans hdeg⟩
  obtain ⟨ν, hν, hν3⟩ := hmem
  intro h0
  have hc := congrArg (fun f : MvPolynomial Coord E => f.coeff (ν.erase 3)) h0
  rw [AddMonoidAlgebra.coeff_zero, slice3_coeff, ite_eq_left (Finsupp.erase_same ..)] at hc
  have heq : ν.erase 3 + Finsupp.single 3 k = ν := by
    rw [← hν3, Finsupp.erase_add_single]
  rw [heq] at hc
  exact MvPolynomial.mem_support_iff.mp hν hc

theorem degreeOf_three_le_two (hu : weightedTotalDegree Fin.val H ≤ 6) :
    H.degreeOf 3 ≤ 2 := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro ν hν
  have hw : Finsupp.weight Fin.val ν ≤ 6 := (cap_equiv.mp hu) ν hν
  have h3 : 3 * ν 3 ≤ Finsupp.weight Fin.val ν := by
    rw [Finsupp.weight_eq_sum]
    calc 3 * ν 3 = ν 3 • (3 : Coord).val := by simp [mul_comm]
      _ ≤ ∑ i : Coord, ν i • i.val :=
          Finset.single_le_sum (f := fun i : Coord => ν i • i.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (3 : Coord))
  omega

/-- For `H` with `weightedTotalDegree Fin.val H = 6` and `3 ∈ H.vars`, either
`H.degreeOf 3 = 1` (linear in `MX 3`, so `pderiv 3 (pderiv 3 H) = 0`) or
`H.degreeOf 3 = 2` (quadratic `H = c * MX 3^2 - 2 * M * MX 3 + B` with `c ∈ E[X 0]`). -/
theorem u6_deg3_split [CharP E 2130706433]
    (hu : weightedTotalDegree Fin.val H = 6) (h3 : 3 ∈ H.vars) :
    (H.degreeOf 3 = 1 ∧ pderiv 3 (pderiv 3 H) = 0) ∨
    (H.degreeOf 3 = 2 ∧
      ∃ c M B : MvPolynomial Coord E,
        c ≠ 0 ∧
        H = c * MX 3 ^ 2 - 2 * M * MX 3 + B ∧
        active c 0 ∧
        active M 2 ∧
        active B 2 ∧
        weightedTotalDegree Fin.val c = 0 ∧
        c.totalDegree ≤ H.totalDegree - 2 ∧
        M.totalDegree ≤ H.totalDegree - 1 ∧
        B.totalDegree ≤ H.totalDegree ∧
        weightedTotalDegree Fin.val M ≤ 3 ∧
        weightedTotalDegree Fin.val B ≤ 6) := by
  have hle : H.degreeOf 3 ≤ 2 := degreeOf_three_le_two hu.le
  have hpos : 0 < H.degreeOf 3 := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp h3)
  have h2ne : (2 : E) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff E 2130706433 2).mp (by simpa using h)
    omega
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · left
    have hd1 : H.degreeOf 3 = 1 := by omega
    refine ⟨hd1, ?_⟩
    have hdec := slice3_decomp (P := H) hle
    have hs2 : slice3 H 2 = 0 := by
      ext μ
      rw [AddMonoidAlgebra.coeff_zero, slice3_coeff]
      split_ifs with hμ
      · by_contra hne
        have hle' := mem_support_le_degreeOf 3 (MvPolynomial.mem_support_iff.mpr hne)
        simp [hμ, hd1] at hle'
      · rfl
    rw [hs2, zero_mul, zero_add] at hdec
    have h1 := (slice3_active H 1).silent (by decide : (2 : Coord) < 3)
    have h0 := (slice3_active H 0).silent (by decide : (2 : Coord) < 3)
    conv_lhs => rw [hdec]
    simp [Derivation.leibniz, h1, h0]
  · right
    refine ⟨heq, slice3 H 2, C (-(2 : E)⁻¹) * slice3 H 1, slice3 H 0,
      slice3_ne_zero_of_degreeOf heq (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hdec := slice3_decomp (P := H) hle
      have hmul : (2 : MvPolynomial Coord E) * (C (-(2 : E)⁻¹) * slice3 H 1) = -slice3 H 1 := by
        rw [← mul_assoc, show (2 : MvPolynomial Coord E) = C (2 : E) by rw [map_ofNat],
          ← map_mul, mul_neg, mul_inv_cancel₀ h2ne, map_neg, map_one, neg_one_mul]
      conv_lhs => rw [hdec]
      rw [hmul]; ring
    · have hw0 : weightedTotalDegree Fin.val (slice3 H 2) = 0 :=
        Nat.eq_zero_of_le_zero ((slice3_index H 2).trans (by omega))
      exact active_of_cap (cap_equiv.mp hw0.le)
    · exact kept_iff.mp ((kept_iff.mpr (slice3_active H 1)).scal _)
    · exact slice3_active H 0
    · exact Nat.eq_zero_of_le_zero ((slice3_index H 2).trans (by omega))
    · exact slice3_totalDegree H 2
    · exact total_of_cap ((WeightCap.of_total (slice3_totalDegree H 1)).scal _)
    · exact (slice3_totalDegree H 0).trans (Nat.sub_le _ _)
    · exact cap_equiv.mpr (((highest Fin.val (slice3 H 1)).scal _).mono
        ((slice3_index H 1).trans (by omega)))
    · exact (slice3_index H 0).trans (by omega)

theorem quad_square_identity (c M B : MvPolynomial Coord E) :
    (c * MX 3 - M) ^ 2 - (M ^ 2 - c * B) = c * (c * MX 3 ^ 2 - 2 * M * MX 3 + B) := by
  ring

theorem quad_pderiv3 {c M B : MvPolynomial Coord E}
    (hc : active c 2) (hM : active M 2) (hB : active B 2) :
    pderiv 3 (c * MX 3 ^ 2 - 2 * M * MX 3 + B) = 2 * (c * MX 3 - M) := by
  have hc3 : pderiv 3 c = 0 := hc.silent (by decide)
  have hM3 : pderiv 3 M = 0 := hM.silent (by decide)
  have hB3 : pderiv 3 B = 0 := hB.silent (by decide)
  have h2 : pderiv (R := E) (3 : Coord) (2 : MvPolynomial Coord E) = 0 := by
    rw [show (2 : MvPolynomial Coord E) = C (2 : E) by rw [map_ofNat], pderiv_C]
  simp only [map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_X_self, hc3, hM3, hB3, h2]
  ring

end Split

/-! ## Section 2: General Motion Pole Surface Bound (`88500`, covering `deg_3 = 1` and `Mult2`) -/
section PoleSurface

variable {E F : Type} [Field E] [Field F]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {d : Derivation ℤ E E} {n s v₀ l b₀ w₀ : ℕ}
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {r : Rate}
  {D : Ideal (MvPolynomial Coord E)} {R : MvPolynomial Coord E}
  {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord}
  [Infinite E] [CharP E 2130706433]

local notation "ν" => algebraMap (Polynomial k) E

theorem pole_bound_88500 (h : r.Valid b.d) :
    ((r.c + 1 : ℚ) / l) * ((↑(r.surface + 820 : ℕ) : ℚ) / l) ≤ (88500 : ℚ) ^ 2 / (l : ℚ) ^ 2 := by
  rw [div_mul_div_comm, pow_two (l : ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := h.charges.2.2.1
  have hc := h.tight
  have h' : (r.c + 1) * (r.surface + 820) ≤ 88500 ^ 2 := by
    rw [mul_add]; omega
  exact_mod_cast h'

theorem pole_bound_88500_simple (h : r.Valid b.d) :
    ((r.c : ℚ) / l) * ((↑(r.surface + 820 : ℕ) : ℚ) / l) ≤ (88500 : ℚ) ^ 2 / (l : ℚ) ^ 2 := by
  refine le_trans ?_ (pole_bound_88500 (l := l) h)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem pole_check_88500 (h : r.Valid b.d) :
    r.wt b.d + 10120000 ≤ (r.x - 18639) * (r.surface + 820) := by
  have he := h.charges.1
  have hx := h.bounds.2.1
  rw [mul_add, mul_comm _ r.surface]; omega

theorem pole_deg_cap (h : r.Valid b.d) {smax : ℕ} (hs : s ≤ smax) :
    r.wt b.d * s ≤ (37278 * 37278 + 2 * 37278) * smax := by
  have hx := h.bounds.2.2.1
  exact Nat.mul_le_mul ((Nat.sub_le _ _).trans
    (Nat.add_le_add (Nat.mul_le_mul hx hx) (Nat.mul_le_mul_left _ hx))) hs

theorem heavy_weaker_820 {c : ℚ} (h : Heavy B₀ D T j₀ s v₀ l c (r.surface + 820)) :
    Heavy B₀ D T j₀ s v₀ l c r.surface := by
  refine ⟨h.prime, h.dim_eq, h.sites, h.scale, h.left, h.right, h.pos, h.curves, ?_⟩
  intro h'
  apply h.excess
  exact cap_mono h' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))

/-- Lower-jet formula for any motion whose first 3 velocities satisfy `v i = D * X_{i+1}`. -/
theorem motion_orbit_lower {M : Motion E Coord} {φ : MvPolynomial Coord E →+* F}
    {δ₀ : Derivation ℤ F F}
    (hnext : ∀ i : Coord, (hi : i < 3) → M.v i = M.D * MX ⟨i.val + 1, Nat.succ_lt_succ hi⟩)
    (h : Orbit φ M d δ₀) :
    ∀ i : Coord, φ (MX i) = δ₀^[i.val] (φ (MX 0)) := by
  have he (i : Coord) (hi : i < 3) :
      φ (MX ⟨i.val + 1, Nat.succ_lt_succ hi⟩) = δ₀ (φ (MX i)) := by
    have hh := h.coeff (MX i)
    rw [Motion.differential, dr_X, hnext i hi, map_mul] at hh
    exact mul_left_cancel₀ h.denom hh
  intro i
  fin_cases i
  · rfl
  · exact he 0 (by decide)
  · exact (he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
  · exact (he 2 (by decide)).trans (congrArg δ₀
      ((he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))))

/-- Generalization of `Reconstruction.scalar_rank` to any motion `M` whose first 3 velocities
are `D * X_{i+1}`, preserves `R`, and satisfies `M.differential d M.D = M.D * M.R`. -/
theorem motion_scalar_rank [Algebra k F]
    {M : Motion E Coord} {φ : MvPolynomial Coord E →+* F} {W : Coord → ℕ}
    {m : ℕ} {κ₀ : K →+* k} {a e : ℚ}
    (g : Reconstruction φ b ι (ν Polynomial.X) M d n r.x)
    (hM0 : M.value = 0)
    (hnext : ∀ i : Coord, (hi : i < 3) → M.v i = M.D * MX ⟨i.val + 1, Nat.succ_lt_succ hi⟩)
    (hfix : M.differential d R = 0)
    (hrate : M.differential d M.D = M.D * M.R)
    (hsep : φ (pderiv 3 R) ≠ 0)
    (hc : ∀ c : k, baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i, nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ, i + 1 < 2130706433 → (i + 1 : E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2 * r.x + 1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : M.Small W s) (hw : ∀ j, j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : R ∈ RingHom.ker φ) (hR' : ShortEq k R)
    (hcut : ChartBound k (RingHom.ker φ) (M.check d b ι (ν Polynomial.X) n r.x) m)
    (hm : dim (RingHom.ker φ) = m + 1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e * 2 ^ (m + 1) * ((51000 * s : ℕ) : ℚ) ^ m ≤ ((m + 1 : ℕ) : ℚ) * a) :
    Cap (coeffRank k g.A g.B) (m + 1) a := by
  let H := FractionRing (Polynomial F)
  let _ := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ, hδ⟩ := natural_exists F H
  let θ := newPoint E H g.num g.den
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi, RingHom.comp_apply, hd.constant]
  have hphys : Physical g.deriv (baseMap φ (ν Polynomial.X)) (φ (MX 0)) g.num g.den := by
    rw [← hM0]; exact g.physical hι hd.var hf hp hr.bounds.2.2.1
  have ho : OldPoint k φ g.deriv g.num g.den := by
    refine ⟨hphys, hc, ?_, motion_orbit_lower hnext g.orbit⟩
    intro c
    have hd' : g.deriv (baseMap φ (lifted E c)) = baseMap φ (d (lifted E c)) := g.orbit.base _
    rw [← hc, hd', hd.constant, map_zero]
  have hker := ho.specialize h
  have hgen : ∀ S ∈ RingHom.ker φ, ShortEq k S → S ∈ RingHom.ker θ.toRingHom :=
    fun _ => ho.extend h hchar
  have hor : Orbit θ.toRingHom M d δ := by
    have hp' : θ (pderiv 3 R) ≠ 0 := fun h' => hsep (hker h')
    have hD' : θ M.D ≠ 0 := fun h' => g.orbit.denom (hker h')
    refine orbit_last ?_ ?_ (hgen _ hR hR') hp' hfix hD' hrate
    · intro c
      change δ (θ (C c)) = θ (C (d c))
      have hcc (a : E) : θ (C a) = algebraMap E H a := θ.commutes a
      rw [hcc, hcc, h.deriv hd hδ]
    · intro i hi'
      change θ (M.v i) = θ M.D * δ (θ (MX i))
      rw [hnext i hi', map_mul]
      congr 1
      unfold θ
      rw [newPoint_var, newPoint_var, ho.old.new_value hδ, ho.old.new_value hδ]
      exact Function.iterate_succ_apply' _ _ _
  have hθ : θ (MX M.value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    rw [hM0]
    change newPoint E H _ _ (MX 0) = _
    rw [newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet, rawJet, pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h', Polynomial.eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW (by rwa [hM0]) hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))

/-- Generalized invariant closure for any motion `M` whose denominator avoids `D`. -/
theorem motion_heavy_closed
    {M : Motion E Coord} {c : ℚ}
    (hH : Heavy B₀ D T j₀ s v₀ l c r.surface)
    (hc_lo : ((r.c : ℚ) / l) ≤ c)
    (hJ : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hM0 : M.value = 0)
    (hnext : ∀ i : Coord, (hi : i < 3) → M.v i = M.D * MX ⟨i.val + 1, Nat.succ_lt_succ hi⟩)
    (hfix : M.differential d R = 0)
    (hrate_eq : M.differential d M.D = M.D * M.R)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (hD_ne : M.D ∉ D)
    (hsep_ker : pderiv 3 R ∉ D)
    (hD_sep : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hM_tan : Tangent (M.differential d) D)
    (hM_sing : M.check d b ι (ν Polynomial.X) n r.x ∈ D)
    (hM_T : M.Small B₀.T v₀)
    (hR_mem : R ∈ D)
    (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hi : B₀.T = Fin.val) (ha : ∀ i, l * v₀ * B₀.S i ≤ B₀.a) (hvb : l * v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D (M.check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  obtain ⟨κ₀, hι⟩ := hb.inclusion
  have hc_ge := hr.bounds.2.2.2.1
  have ht_ge := hr.bounds.2.2.2.2.2.1
  have hn := hb.length
  have hx := hr.bounds.2.2.1
  obtain ⟨F, inst, φ, rfl, hh⟩ := fraction_point D hH.prime
  have hD : φ M.D ≠ 0 := hD_ne
  have hrate : φ (M.differential d M.D) = φ M.D * φ M.R := by rw [hrate_eq, map_mul]
  obtain ⟨δ, hδ⟩ := Orbit.exists_orbit hh hM_tan hD hrate
  have hl' := hH.scale
  have h1 : 1 ≤ c := hc_lo.trans' (by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (show l ≤ r.c by omega))
  have h2 : 1 ≤ (r.surface : ℚ) / l := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (show l ≤ r.surface by omega)
  have hm := hH.moving (one_le_mul_of_one_le_of_one_le h1 h2) hJ.values
  obtain ⟨hd, hx', _⟩ := hr.bounds
  obtain ⟨y, hy, hy', q, hq, hq'⟩ := hδ.pair (b := b) hJ.constant hJ.unit
    hJ.char hJ.fresh (by rwa [hM0]) (by omega : b.d < r.x) (by omega)
    (RingHom.mem_ker.mp hM_sing)
  let g : Reconstruction φ b ι (ν Polynomial.X) M d n r.x :=
    ⟨δ, hδ, by rwa [hM0], hh, y, hy, hy', q, hq, hq'⟩
  let _ := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ a : k, baseMap φ (lifted E a) = algebraMap k F a := fun _ => rfl
  have hs : ∀ z ∈ T, Sees φ M g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (by rw [hM0]; exact motion_orbit_lower hnext g.orbit i)
  have hg := g.covered (lifted E) hbase hJ hM0 hreg hs hH.sites hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hH.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000 * v₀ * L) := by
    refine motion_scalar_rank g hM0 hnext hfix hrate_eq hsep_ker hbase hι hb.deriv hJ.fresh
      hb.char hr (by omega) hb.upper hM_T
      (fun j hj => by rw [hi]; exact Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0)))
      hv hR_mem hR hcut hH.dim_eq
      (e := 2 * L) (by change L < 2 * L; linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t, ReducedBy (RingHom.ker φ) (j₀ z) 2 t :=
    regular_two hH.prime hH.dim_eq (hH.sites z hz) hR_mem (hD_sep z hz)
  have hmass := hg.mass hH.prime hH.dim_eq (by decide) he hu
    (b := 30000000 * v₀ * L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀ : ℚ) * L by positivity])
  apply hH.excess
  refine cap_mono hmass (fun _ => le_rfl) ?_
  obtain ⟨q₀, hq₀⟩ := h3
  have hq₀' : 0 < q₀ := by omega
  have hsc : 30000000 * (v₀ : ℚ) * L ≤
      ((r.c : ℚ) / l) * ((r.surface : ℚ) / l) * coeff (B₀.chart E) (RingHom.ker φ) 2 := by
    have hgrown : L * (q₀ : ℚ) ^ 2 * v₀ ^ 2 ≤ coeff (B₀.chart E) (RingHom.ker φ) 2 := by
      have hbox := Box.grow_coeff (B := B₀) (P := RingHom.ker φ) (q := q₀ * v₀) (d := 2)
        (by positivity)
        (fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q₀ ≤ l))).trans (ha i))
        (fun i => by
          rw [hi, mul_comm (q₀ * v₀)]
          refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
          rwa [← mul_assoc, ← hq₀])
        hH.dim_eq
      push_cast at hbox
      convert hbox using 1; ring
    have hmul : 30000000 * (v₀ : ℚ) * L ≤
        ((r.c : ℚ) / l) * ((r.surface : ℚ) / l) * (L * (q₀ : ℚ) ^ 2 * v₀ ^ 2) := by
      rw [div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hlq : (l : ℚ) = 3 * q₀ := by exact_mod_cast hq₀
      rw [hlq]
      have hc' : (100000 : ℚ) ≤ r.c := by exact_mod_cast hc_ge
      have hr' : (49584 : ℚ) ≤ r.surface := by exact_mod_cast ht_ge
      have hv' : (1 : ℚ) ≤ v₀ := by exact_mod_cast hv
      have hh : (270000000 : ℚ) ≤ (r.c : ℚ) * r.surface * v₀ := by
        calc (270000000 : ℚ) ≤ 100000 * 49584 * 1 := by norm_num
          _ ≤ _ := mul_le_mul (mul_le_mul hc' hr' (by norm_num) (by positivity))
              hv' (by norm_num) (by positivity)
      have hnonneg : (0 : ℚ) ≤ L * q₀ ^ 2 * v₀ := by positivity
      calc 30000000 * (v₀ : ℚ) * L * (3 * q₀ * (3 * q₀))
          = 270000000 * (L * q₀ ^ 2 * v₀) := by ring
        _ ≤ ((r.c : ℚ) * r.surface * v₀) * (L * q₀ ^ 2 * v₀) :=
            mul_le_mul_of_nonneg_right hh hnonneg
        _ = _ := by ring
    exact hmul.trans (mul_le_mul_of_nonneg_left hgrown (by positivity))
  refine hsc.trans (mul_le_mul_of_nonneg_right ?_ (coeff_nonneg hH.dim_eq.le))
  exact mul_le_mul_of_nonneg_right hc_lo (by positivity)

/-- Generalized non-vanishing of `M.check` on `Ideal.span {R}` for any `M`. -/
theorem motion_ambient
    {M : Motion E Coord}
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 90000000000000000 ≤ T.card)
    (hq : Prime R) (hdeg : R.totalDegree ≤ 21) (hR : ShortEq k R)
    (hv : ∀ z ∈ T, eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hM0 : M.value = 0)
    (hnext : ∀ i : Coord, (hi : i < 3) → M.v i = M.D * MX ⟨i.val + 1, Nat.succ_lt_succ hi⟩)
    (hfix : M.differential d R = 0)
    (hrate_eq : M.differential d M.D = M.D * M.R)
    (hm : ∀ z ∈ T, M.Regular d (j₀ z))
    (htan : Tangent (M.differential d) (Ideal.span {R}))
    (hW : M.Small Fin.val v₀) (hv₀ : 0 < v₀) (hmax : v₀ ≤ 11) :
    M.check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  intro hc
  have hp := Ideal.isPrime_span_singleton_of_prime hq
  have hd : dim (Ideal.span {R}) = 3 := by
    have hh := natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hh
    exact Nat.succ.inj hh
  have hs (z : K) (hz : z ∈ T) : j₀ z ∈ zeroLocus E (Ideal.span {R}) := by
    intro F hF
    rw [aeval_eq_eval]
    exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
  have hn := hb.length
  have hx := hr.bounds.2.2.1
  have hrate_mem : M.differential d M.D - M.D * M.R ∈ Ideal.span {R} := by
    rw [hrate_eq, sub_self]; exact Ideal.zero_mem _
  obtain ⟨F, inst, φ, he, ⟨g⟩⟩ := h.assemble hM0 hm hr (by omega) hp (by omega) hs htan hrate_mem hc
  let _ := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k, baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T, Sees φ M g.deriv (j₀ z) := by
    intro z _ A _ _ e
    exact point_le fun i => e i (by rw [hM0]; exact motion_orbit_lower hnext g.orbit i)
  have hG : R ∈ RingHom.ker φ := he ▸ Ideal.mem_span_singleton_self R
  have hd' : dim (RingHom.ker φ) = 3 := he ▸ hd
  have hsep_ker : φ (pderiv 3 R) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hz0 := hs z hz (pderiv 3 R) (he ▸ h0)
    rw [aeval_eq_eval] at hz0
    exact ha z hz hz0
  have hg := g.covered (lifted E) hbase h hM0 hm hseen (by rwa [← he]) hx (by omega)
  let L := (affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hl : 0 < L := leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
  obtain ⟨κ₀, hι⟩ := hb.inclusion
  have hu := motion_scalar_rank g hM0 hnext hfix hrate_eq hsep_ker (m := 2) hbase hι hb.deriv
    h.fresh hb.char hr (by omega) hb.upper hW
    (fun j hj => Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0)))
    hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
    (e := 2 * L) (by change L < 2 * L; linarith)
    (a := 15000000000 * (v₀ : ℚ) ^ 2 * L) (by
      push_cast; norm_num
      linarith only [show 0 < (v₀ : ℚ) ^ 2 * L by positivity])
  have hu' := hg.mass (RingHom.ker_isPrime φ) hd' (by decide)
    (fun z hz => ⟨0, regular_three (by rw [← he]; exact hs z hz) hG (ha z hz)⟩) hu
    (b := 27000000000000 * (v₀ : ℚ) ^ 2 * L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀ : ℚ) ^ 2 * L by positivity])
  rw [← he] at hu'
  have hh := cap_points (by simp) hs hu'
  have he' : (6 : ℚ) * L = R.totalDegree := by
    have hh' := affineDegree_span_singleton hq.ne_zero
    rw [he, affineDegree, show (affineHilbertPolynomial (RingHom.ker φ)).natDegree = 3 from hd'] at hh'
    simpa [Nat.factorial, L] using hh'
  have ht'' : (90000000000000000 : ℚ) ≤ T.card := by exact_mod_cast ht
  have hm' : (v₀ : ℚ) ^ 2 * R.totalDegree ≤ 11 ^ 2 * 21 := by
    exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg
  rw [← he'] at hm'
  norm_num [Nat.factorial] at hh
  linarith only [ht'', hh, hm']

/-- `Coast.simple` differential properties when `pderiv 3 (pderiv 3 R) = 0`. -/
theorem simple_next (R : MvPolynomial Coord E) (d : Derivation ℤ E E) (i : Coord) (hi : i < 3) :
    (Coast.simple R d).v i = (Coast.simple R d).D * MX ⟨i.val + 1, by omega⟩ := by
  simp only [Coast.simple, Implicit.W, ite_eq_right hi.ne, sub_zero, after, dite_eq_left hi]

theorem simple_fixed (R : MvPolynomial Coord E) (d : Derivation ℤ E E) :
    (Coast.simple R d).differential d R = 0 :=
  Implicit.delta_Q d (after 3) R 3

theorem simple_rate (hv : pderiv 3 (pderiv 3 R) = 0) (d : Derivation ℤ E E) :
    (Coast.simple R d).differential d (Coast.simple R d).D =
      (Coast.simple R d).D * (Coast.simple R d).R := by
  change Implicit.delta d (after 3) R 3 (pderiv 3 R) =
    pderiv 3 R * dr d 1 (after 3) (pderiv 3 R)
  rw [Implicit.delta_formula, hv, mul_zero, sub_zero]

/-- Surface rate `88500` (hence `≤ 89100`) for `deg_3 = 1` using `Coast.simple` with
`s = b - 1`, `v₀ = 4`, `l = 6`. -/
theorem deg3_one_surface
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 90000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T, eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hlin : pderiv 3 (pderiv 3 R) = 0)
    (hs : Speeds B₀ l s 4) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hdeg : Law R 3 b₀ 6) (hmax : b₀ ≤ 21) (hb₀ : b₀ - 1 ≤ s) (hs4 : 4 ≤ s) (hsmax : s ≤ 20) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (88500 ^ 2 / (l : ℚ) ^ 2) := by
  let M₀ := Coast.simple R d
  have h1 : M₀.Small B₀.S s := by
    rw [hs.first]
    exact Coast.simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
  have h2 : M₀.Small B₀.T 4 := by
    rw [hs.second]
    exact Coast.simple_small hdeg.index (after_index 3) (by decide) (by decide)
  have hreg_all (z : K) (hz : z ∈ T) : M₀.Regular d (j₀ z) :=
    Coast.simple_regular (h.aligned z hz) (hv z hz) (ha z hz) hlin
  have htan0 : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [simple_fixed]; exact Ideal.zero_mem _)
  have hf := motion_ambient h hb hr ht hq (hdeg.ordinary.trans hmax) hR hv ha rfl
    (simple_next R d) (simple_fixed R d) (simple_rate hlin d) hreg_all
    htan0 (by rw [← hs.second]; exact h2) (by decide) (by decide)
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hxlo := hr.bounds.2.1
  have hx := hr.bounds.2.2.1
  have hbeta := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve : RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 ((r.c : ℚ) / l) := by
    have hon := M₀.onCurve hreg_all h.init h.constant h.unit h.char h.fresh h.inside h.inj
      hs.pos h1 h2 hs.horizontal hs.vertical
    exact hon.all hr (by omega) (by omega) (by simpa only [Motion.flow, M₀, Coast.simple, eval_X] using h.values)
  refine RateCap.mono ?_ (pole_bound_88500_simple (l := l) hr)
  intro D hD hp hd
  rw [← load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hregU (z : K) (hz : z ∈ U) : M₀.Regular d (j₀ z) := hreg_all z (hu hz)
  by_contra hh
  have hH : Heavy B₀ D U j₀ s 4 l ((r.c : ℚ) / l) (r.surface + 820) :=
    ⟨hp, hd, hsites, hs.pos, hs.horizontal, hs.vertical, by positivity,
      (hcurve.restrict hD).sub hu, hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [← aeval_eq_eval]; exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he, Nat.cast_zero]; positivity))
  let Q := M₀.check d b ι (ν Polynomial.X) n r.x
  have h' : b.d ≤ r.x := by have := hr.bounds.1; omega
  have hfee : Tariff B₀ s 4 Q (r.wt b.d) := ⟨h1.check _ _ _ _ h' (by omega), h2.check _ _ _ _ h' (by omega)⟩
  have hw : 18639 < r.x := by omega
  have he := pole_check_88500 hr
  generalize hδ : (18639 : ℕ) = δ₁ at hw he
  have hctrl := Motion.controlled h1 h2 hregU
  have hQ : Still (M₀.differential d) D 10120000 Q := hH.still hfee
    (t := r.x - δ₁) (by omega) he ((h.sub hu le_rfl).check hregU rfl b hδ hw.le (by omega))
    (fun z hz => Tangent.thickened (hregU z hz).velocity _) hctrl.deriv
  have hT := htan0.inside ((Ideal.span_singleton_le_iff_mem _).mpr hD')
    (Ideal.mem_span_singleton_self R)
  have htanD : Tangent (M₀.differential d) D := by
    by_cases hlow : affineDegree D ≤ 66000
    · refine Tangent.low hH.prime hH.dim_eq hq hD' hsep (hT 100)
        (p := 2130706433) (by decide) (by have := hdeg.ordinary; omega) ?_
      intro F hF hF'
      have hFd : F.totalDegree ≤ 66000 := by exact_mod_cast hF'.trans hlow
      have htf : Tariff B₀ s 4 F 49500 := by
        constructor
        · rw [hs.first]
          exact (WeightCap.of_total hFd).mono (by omega)
        · rw [hs.second]
          exact (weight_ordinary (k := 3) (fun i => by omega) _).mono (by omega)
      have hsurf : 49584 ≤ r.surface := hr.bounds.2.2.2.2.2.1
      exact hH.still htf (t := 1) (by decide) (by omega)
        (fun z hz => thick_one.mpr (hH.sites z hz _ hF)) hctrl.samples hctrl.deriv
    · apply Tangent.test hH.prime hH.dim_eq hq hf (hT 10120000) hQ (p := 2130706433) (by decide)
      have hQd : Q.totalDegree ≤ (37278 * 37278 + 2 * 37278) * 20 := by
        have ht' := hfee.first
        rw [hs.first] at ht'
        exact (total_of_cap ht').trans (pole_deg_cap hr hsmax)
      have hq' : (R.totalDegree : ℚ) * Q.totalDegree ≤ 21 * ((37278 * 37278 + 2 * 37278) * 20) := by
        exact_mod_cast Nat.mul_le_mul (hdeg.ordinary.trans hmax) hQd
      change (R.totalDegree : ℚ) * Q.totalDegree < _
      norm_num
      linarith only [hq', hlow]
  have hsing : Q ∈ D := hQ 0 (by decide)
  exact motion_heavy_closed (heavy_weaker_820 hH) le_rfl (h.sub hu le_rfl) rfl
    (simple_next R d) (simple_fixed R d) (simple_rate hlin d) hregU hsep hsep
    (fun z hz => ha z (hu hz)) htanD hsing h2 hD' hb hr (by decide) hl h3 hs.second
    (fun i => by rw [hs.first, mul_one]; exact (Nat.mul_le_mul_left _ hs4).trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hsing (Or.inr rfl))

/-- Full `Box.Scene` for `deg_3 = 1` with `s = b - 1, t = 4, l = 6, rate = 88500` (≤ `89100`). -/
theorem deg3_one_scene
    {family : Family} {J : K → Coord → E} {I₀ : Finset K}
    (hh : Full family J R b₀ 6 I₀) (g : Concrete k family J)
    (ht : 90000000000000000 ≤ I₀.card) (hR : ShortEq k R)
    (hsep : ∀ z ∈ I₀, eval (J z) (pderiv 3 R) ≠ 0)
    (hlin : pderiv 3 (pderiv 3 R) = 0)
    (hb1 : 6 ≤ b₀) (hb2 : b₀ ≤ 21) :
    let s := b₀ - 1
    let B := scalarBox (6 * s) 4 (by decide) (by omega)
    B.Scene R I₀ J (fun _ => 1) (88500 ^ 2 / (6 : ℚ) ^ 2) (116800 / (6 : ℚ)) ∧
    Model B R b₀ 6 := by
  intro s B
  have hstd : B.Standard := standard (by decide) (by omega)
  have hroom : Room B := ⟨hstd, by change 24 < 6 * (b₀ - 1); omega, by change 6 ∣ 24; decide⟩
  have hspd : Speeds B 6 s 4 :=
    ⟨hstd.first, hstd.second, by decide, by omega, by decide, le_rfl, by change 6 * 4 ≤ 24; decide⟩
  have hmod : Model B R b₀ 6 := hh.model hroom
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have hsurf := deg3_one_surface hj g.properties g.rates ht hh.prime hR hh.vanishes hsep hlin
    hspd (by decide) (by decide) hmod.law hb2 le_rfl (by omega) (by omega)
  have hcurve : RateCap (B.chart E) (Ideal.span {R}) I₀ J (fun _ => 1) 1 (116800 / (6 : ℚ)) := by
    have hreg (z : K) (hz : z ∈ I₀) : (Coast.simple R g.d).Regular g.d (J z) :=
      Coast.simple_regular (hj.aligned z hz) (hh.vanishes z hz) (hsep z hz) hlin
    have h1 : (Coast.simple R g.d).Small B.S s := by
      rw [hspd.first]
      exact Coast.simple_small (WeightCap.of_total hmod.law.ordinary) (after_one 3) le_rfl hspd.ordinary
    have h2 : (Coast.simple R g.d).Small B.T 4 := by
      rw [hspd.second]
      exact Coast.simple_small hmod.law.index (after_index 3) (by decide) (by decide)
    have hon := (Coast.simple R g.d).onCurve hreg hj.init hj.constant hj.unit hj.char hj.fresh
      hj.inside hj.inj hspd.pos h1 h2 hspd.horizontal hspd.vertical
    have hbeta := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
    have hrc := g.rates.bounds.2.2.2.1
    have hrc2 := g.rates.bounds.2.2.2.2.1
    refine (hon.all g.rates (by omega) (by omega)
      (by simpa only [Motion.flow, Coast.simple, eval_X] using hj.values)).mono ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show g.rate.c ≤ 116800 by omega)) (by positivity)
  have hord : ∀ z ∈ I₀, R ∈ thick (J z) 1 := fun z hz => by
    rw [thick_one, aeval_eq_eval]; exact hh.vanishes z hz
  have hwt : 0 < ∑ _z ∈ I₀, (1 : ℕ) := by simpa using card_pos.mpr hh.nonempty
  exact ⟨⟨hh.prime, hstd, hord, hwt, by simpa only [Nat.cast_ofNat] using hsurf, hcurve,
    by positivity, by positivity⟩, hmod⟩

/-- Surface rate `88500` (≤ `89100`) for `scalarMotion` with `s = 2*(b-1)`, `v₀ = 7`, `l = 6`
(used in Branch 2A `Multiplicity 2`). -/
theorem scalar_pole_surface
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 90000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T, eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ l s 7) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hdeg : Law R 3 b₀ 6) (hi : 3 ∈ R.vars) (hmax : b₀ ≤ 21)
    (hb₀ : 2 * (b₀ - 1) ≤ s) (hs7 : 7 ≤ s) (hsmax : s ≤ 40) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (88500 ^ 2 / (l : ℚ) ^ 2) := by
  let M₀ := scalarMotion d R
  have h1 : M₀.Small B₀.S s := by rw [hs.first]; exact hdeg.first hs.ordinary hb₀
  have h2 : M₀.Small B₀.T 7 := by rw [hs.second]; exact hdeg.second (by decide)
  have hreg_all (z : K) (hz : z ∈ T) : M₀.Regular d (j₀ z) :=
    (h.aligned z hz).full_regular (hv z hz) (ha z hz)
  have htan0 : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by unfold M₀; rw [scalar_fixed]; exact Ideal.zero_mem _)
  have hf := motion_ambient h hb hr ht hq (hdeg.ordinary.trans hmax) hR hv ha rfl
    (scalar_next d R) (scalar_fixed d R) (scalar_rate d R) hreg_all
    htan0 (by rw [← hs.second]; exact h2) (by decide) (by decide)
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hxlo := hr.bounds.2.1
  have hx := hr.bounds.2.2.1
  have hbeta := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := h.curve hdeg hi (p := 2130706433) (by omega) hs hb₀ (by decide) hr (by omega) (by omega)
  refine RateCap.mono ?_ (pole_bound_88500 (l := l) hr)
  intro D hD hp hd
  rw [← load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hregU (z : K) (hz : z ∈ U) : M₀.Regular d (j₀ z) := hreg_all z (hu hz)
  by_contra hh
  have hH : Heavy B₀ D U j₀ s 7 l ((r.c + 1 : ℚ) / l) (r.surface + 820) :=
    ⟨hp, hd, hsites, hs.pos, hs.horizontal, hs.vertical, by positivity,
      (hcurve.restrict hD).sub hu, hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [← aeval_eq_eval]; exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he, Nat.cast_zero]; positivity))
  let Q := M₀.check d b ι (ν Polynomial.X) n r.x
  have h' : b.d ≤ r.x := by have := hr.bounds.1; omega
  have hfee : Tariff B₀ s 7 Q (r.wt b.d) := ⟨h1.check _ _ _ _ h' (by omega), h2.check _ _ _ _ h' (by omega)⟩
  have hw : 18639 < r.x := by omega
  have he := pole_check_88500 hr
  generalize hδ : (18639 : ℕ) = δ₁ at hw he
  have hctrl := Motion.controlled h1 h2 hregU
  have hQ : Still (M₀.differential d) D 10120000 Q := hH.still hfee
    (t := r.x - δ₁) (by omega) he ((h.sub hu le_rfl).check hregU rfl b hδ hw.le (by omega))
    (fun z hz => Tangent.thickened (hregU z hz).velocity _) hctrl.deriv
  have hT := htan0.inside ((Ideal.span_singleton_le_iff_mem _).mpr hD')
    (Ideal.mem_span_singleton_self R)
  have htanD : Tangent (M₀.differential d) D := by
    by_cases hlow : affineDegree D ≤ 115500
    · refine Tangent.low hH.prime hH.dim_eq hq hD' hsep (hT 100)
        (p := 2130706433) (by decide) (by have := hdeg.ordinary; omega) ?_
      intro F hF hF'
      have hFd : F.totalDegree ≤ 115500 := by exact_mod_cast hF'.trans hlow
      have htf : Tariff B₀ s 7 F 49500 := by
        constructor
        · rw [hs.first]
          exact (WeightCap.of_total hFd).mono (by omega)
        · rw [hs.second]
          exact (weight_ordinary (k := 3) (fun i => by omega) _).mono (by omega)
      have hsurf : 49584 ≤ r.surface := hr.bounds.2.2.2.2.2.1
      exact hH.still htf (t := 1) (by decide) (by omega)
        (fun z hz => thick_one.mpr (hH.sites z hz _ hF)) hctrl.samples hctrl.deriv
    · apply Tangent.test hH.prime hH.dim_eq hq hf (hT 10120000) hQ (p := 2130706433) (by decide)
      have hQd : Q.totalDegree ≤ (37278 * 37278 + 2 * 37278) * 40 := by
        have ht' := hfee.first
        rw [hs.first] at ht'
        exact (total_of_cap ht').trans (pole_deg_cap hr hsmax)
      have hq' : (R.totalDegree : ℚ) * Q.totalDegree ≤ 21 * ((37278 * 37278 + 2 * 37278) * 40) := by
        exact_mod_cast Nat.mul_le_mul (hdeg.ordinary.trans hmax) hQd
      change (R.totalDegree : ℚ) * Q.totalDegree < _
      norm_num
      linarith only [hq', hlow]
  have hsing : Q ∈ D := hQ 0 (by decide)
  have hD_ne : M₀.D ∉ D := fun hmem => hsep (hp.mem_or_mem hmem |>.elim id id)
  exact motion_heavy_closed (heavy_weaker_820 hH)
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
    (h.sub hu le_rfl) rfl (scalar_next d R) (scalar_fixed d R) (scalar_rate d R)
    hregU hD_ne hsep (fun z hz => ha z (hu hz))
    htanD hsing h2 hD' hb hr (by decide) hl h3 hs.second
    (fun i => by rw [hs.first, mul_one]; exact (Nat.mul_le_mul_left _ hs7).trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hsing (Or.inr rfl))

/-- Full `Box.Scene` for Branch 2A (`s = 2b - 2, t = 7, l = 6, rate = 88500 ≤ 89100`). -/
theorem scalar_pole_scene
    {family : Family} {J : K → Coord → E} {I₀ : Finset K}
    (hh : Full family J R b₀ 6 I₀) (g : Concrete k family J)
    (ht : 90000000000000000 ≤ I₀.card) (hR : ShortEq k R)
    (hsep : ∀ z ∈ I₀, eval (J z) (pderiv 3 R) ≠ 0)
    (hb1 : 5 ≤ b₀) (hb2 : b₀ ≤ 21) :
    let s := 2 * (b₀ - 1)
    let B := scalarBox (6 * s) 7 (by decide) (by omega)
    B.Scene R I₀ J (fun _ => 1) (88500 ^ 2 / (6 : ℚ) ^ 2) (116800 / (6 : ℚ)) ∧
    Model B R b₀ 6 := by
  intro s B
  have hstd : B.Standard := standard (by decide) (by omega)
  have hroom : Room B := ⟨hstd, by change 42 < 6 * (2 * (b₀ - 1)); omega, by change 6 ∣ 42; decide⟩
  have hspd : Speeds B 6 s 7 :=
    ⟨hstd.first, hstd.second, by decide, by omega, by decide, le_rfl, by change 6 * 7 ≤ 42; decide⟩
  have hmod : Model B R b₀ 6 := hh.model hroom
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have hsurf := scalar_pole_surface hj g.properties g.rates ht hh.prime hR hh.vanishes hsep
    hspd (by decide) (by decide) hmod.law hh.active hb2 le_rfl (by omega) (by omega)
  have hB : Band B R b₀ 6 s 7 6 := ⟨hmod, hh.active, hh.small, hspd, by decide, by decide, le_rfl, by decide⟩
  have hord : ∀ z ∈ I₀, R ∈ thick (J z) 1 := fun z hz => by
    rw [thick_one, aeval_eq_eval]; exact hh.vanishes z hz
  have hwt : 0 < ∑ _z ∈ I₀, (1 : ℕ) := by simpa using card_pos.mpr hh.nonempty
  exact ⟨hB.scene g.rates (by decide) hj hord hwt (by positivity) (by simpa only [Nat.cast_ofNat] using hsurf), hmod⟩

end PoleSurface

/-! ## Section 3: Exact Field Dichotomy (`invariant_or_pair`) -/
section Dichotomy

theorem invariant_or_pair
    {K L : Type} [Field K] [Field L] [Algebra K L]
    (δ : Derivation ℤ L L) :
    (∀ z : L, δ z = 0 → Transcendental K z →
      ∃ u : Fin 2 → L,
        LinearIndependent (IntermediateField.adjoin K {z}) u) ∨
    ∃ z : L, δ z = 0 ∧ Transcendental K z ∧
      IntermediateField.adjoin K {z} = ⊤ := by
  refine or_iff_not_imp_right.mpr ?_
  intro h z hz ht
  have hn : IntermediateField.adjoin K {z} ≠ ⊤ :=
    fun he => h ⟨z, hz, ht, he⟩
  have : ∃ v : L, v ∉ IntermediateField.adjoin K {z} := by
    by_contra! h'
    exact hn (eq_top_iff.mpr (fun x _ => h' x))
  obtain ⟨v, hv⟩ := this
  refine ⟨fun i => if i = 0 then v else 1, linearIndependent_fin2.mpr ?_⟩
  simp only [one_ne_zero, ↓reduceIte]
  refine ⟨one_ne_zero, fun a ha => hv ?_⟩
  rw [← ha, Algebra.smul_def, mul_one]
  exact a.property

theorem multiplicity_or_invariant
    {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
    (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ) :
    Plane.Multiplicity φ δ 2 ∨
    ∃ z : Φ, δ z = 0 ∧ Transcendental (Plane.base φ 2) z ∧
      IntermediateField.adjoin (Plane.base φ 2) {z} = ⊤ :=
  invariant_or_pair (K := ↥(Plane.base φ 2)) δ

end Dichotomy

/-! ## Section 5: Normalized Motion and Weights (`normalized_motion`) -/
section NormMotion

variable {E : Type} [Field E] {d₀ : Derivation ℤ E E}

/-- Data packaged from `quadratic_normalize`, ready for `normalized_motion` and `normalized_curve`. -/
structure NormData (d₀ : Derivation ℤ E E) (H : MvPolynomial Coord E) (b : ℕ) where
  c : MvPolynomial Coord E
  M : MvPolynomial Coord E
  B : MvPolynomial Coord E
  G : MvPolynomial Coord E
  F : MvPolynomial Coord E
  U : MvPolynomial Coord E
  L : MvPolynomial Coord E
  hc : c ≠ 0
  hG : G ≠ 0
  hF : F ≠ 0
  hU : U ≠ 0
  hH : H = c * MX 3 ^ 2 - 2 * M * MX 3 + B
  hJ : M ^ 2 - c * B = G ^ 2 * F
  hU_dvd : U ∣ F
  h_ac : active c 0
  h_aM : active M 2
  h_aB : active B 2
  h_aG : active G 2
  h_aF : active F 2
  h_aU : active U 0
  h_aL : active L 2
  hdeg_c : c.totalDegree ≤ b - 2
  hdeg_M : M.totalDegree ≤ b - 1
  hdeg_B : B.totalDegree ≤ b
  hdeg_G : G.totalDegree ≤ b - 2
  hdeg_F : F.totalDegree + 2 * G.totalDegree ≤ 2 * b - 2
  hdeg_U : U.totalDegree ≤ 2 * b - 3
  hdeg_L : L.totalDegree ≤ U.totalDegree + (b - 2)
  hidx_c : weightedTotalDegree Fin.val c = 0
  hidx_M : weightedTotalDegree Fin.val M ≤ 3
  hidx_B : weightedTotalDegree Fin.val B ≤ 6
  hidx_G : weightedTotalDegree Fin.val G ≤ 2
  hidx_F : weightedTotalDegree Fin.val F + 2 * weightedTotalDegree Fin.val G ≤ 6
  hidx_U : weightedTotalDegree Fin.val U = 0
  hidx_L : weightedTotalDegree Fin.val L ≤ 1
  hdiv : U * dr d₀ c ![c * MX 1, c * MX 2, M, 0] F = L * F

namespace NormData
variable {H : MvPolynomial Coord E} {b : ℕ} (nd : NormData d₀ H b)

def yPoly : MvPolynomial Coord E := nd.c * MX 3 - nd.M
def ωS : Coord → ℕ := ![1, 1, 1, b - 1 - nd.G.totalDegree]
def ωT : Coord → ℕ := ![0, 1, 2, 3 - weightedTotalDegree Fin.val nd.G]

@[simp] theorem ωS_0 : nd.ωS 0 = 1 := rfl
@[simp] theorem ωS_1 : nd.ωS 1 = 1 := rfl
@[simp] theorem ωS_2 : nd.ωS 2 = 1 := rfl
@[simp] theorem ωS_3 : nd.ωS 3 = b - 1 - nd.G.totalDegree := rfl

@[simp] theorem ωT_0 : nd.ωT 0 = 0 := rfl
@[simp] theorem ωT_1 : nd.ωT 1 = 1 := rfl
@[simp] theorem ωT_2 : nd.ωT 2 = 2 := rfl
@[simp] theorem ωT_3 : nd.ωT 3 = 3 - weightedTotalDegree Fin.val nd.G := rfl

def motion : Motion E Coord where
  D := nd.c * nd.U
  R := dr d₀ 1 ![MX 1, 0, 0, 0] (nd.c * nd.U)
  v := ![nd.c * nd.U * MX 1,
         nd.c * nd.U * MX 2,
         nd.U * (nd.M + nd.G * MX 3),
         C (2 : E)⁻¹ * (nd.L * MX 3 + nd.U * nd.G * pderiv 2 nd.F)]
  value := 0

def point (u : Coord → E) : Coord → E :=
  ![u 0, u 1, u 2, eval u nd.yPoly / eval u nd.G]

theorem active_weightCap_ωS {P : MvPolynomial Coord E} {m : ℕ}
    (ha : active P 2) (h : P.totalDegree ≤ m) : WeightCap nd.ωS m P := by
  intro ν hν
  have h3 : ν 3 = 0 := by
    by_contra hne
    have hv : (3 : Coord) ∈ P.vars :=
      (mem_vars_iff_mem_support 3).mpr ⟨ν, hν, Finsupp.mem_support_iff.mpr hne⟩
    exact absurd (ha 3 hv) (by decide)
  have hdeg : Finsupp.weight (fun _ => 1) ν ≤ m := (WeightCap.of_total h) ν hν
  rw [Finsupp.weight_eq_sum] at hdeg ⊢
  calc ∑ i : Coord, ν i • nd.ωS i
      = ∑ i : Coord, ν i • (1 : ℕ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        fin_cases i
        · simp
        · simp
        · simp
        · simp [h3]
    _ ≤ m := hdeg

theorem active_weightCap_ωT {P : MvPolynomial Coord E} {m : ℕ}
    (ha : active P 2) (h : weightedTotalDegree Fin.val P ≤ m) : WeightCap nd.ωT m P := by
  intro ν hν
  have h3 : ν 3 = 0 := by
    by_contra hne
    have hv : (3 : Coord) ∈ P.vars :=
      (mem_vars_iff_mem_support 3).mpr ⟨ν, hν, Finsupp.mem_support_iff.mpr hne⟩
    exact absurd (ha 3 hv) (by decide)
  have hw : Finsupp.weight Fin.val ν ≤ m := (cap_equiv.mp h) ν hν
  rw [Finsupp.weight_eq_sum] at hw ⊢
  calc ∑ i : Coord, ν i • nd.ωT i
      = ∑ i : Coord, ν i • i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        fin_cases i
        · simp
        · simp
        · simp
        · simp [h3]
    _ ≤ m := hw

theorem active_cU0 : active (nd.c * nd.U) 0 :=
  kept_iff.mp ((kept_iff.mpr nd.h_ac).mul (kept_iff.mpr nd.h_aU))

theorem active_cU2 : active (nd.c * nd.U) 2 :=
  nd.active_cU0.weaken (by decide)

theorem deg_cU : (nd.c * nd.U).totalDegree ≤ 3 * b - 5 := by
  refine (totalDegree_mul _ _).trans ?_
  have := nd.hdeg_c; have := nd.hdeg_U; omega

theorem idx_cU : weightedTotalDegree Fin.val (nd.c * nd.U) = 0 := by
  rw [weight_mul Fin.val nd.hc nd.hU, nd.hidx_c, nd.hidx_U]

theorem deg_yPoly (hb : 2 ≤ b) : nd.yPoly.totalDegree ≤ b - 1 := by
  have h1 : (nd.c * MX 3).totalDegree ≤ b - 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_X]; have := nd.hdeg_c; omega)
  exact (totalDegree_sub _ _).trans (max_le h1 nd.hdeg_M)

theorem idx_yPoly : weightedTotalDegree Fin.val nd.yPoly ≤ 3 := by
  have h1 : WeightCap Fin.val 3 (nd.c * MX 3) := by
    have := (cap_equiv.mp nd.hidx_c.le).mul (WeightCap.var (w := Fin.val) (3 : Coord))
    simpa using this
  exact cap_equiv.mpr (h1.sub (cap_equiv.mp nd.hidx_M))

theorem small_S (hb : 2 ≤ b) : nd.motion.Small nd.ωS (3 * b - 5) := by
  have hD : WeightCap nd.ωS (3 * b - 5) (nd.c * nd.U) :=
    nd.active_weightCap_ωS nd.active_cU2 nd.deg_cU
  have hR : WeightCap nd.ωS (3 * b - 5) (dr d₀ 1 ![MX 1, 0, 0, 0] (nd.c * nd.U)) := by
    have h := dr_cap d₀ 1 ![MX 1, 0, 0, 0] (WeightCap.one) (fun i => ?_) hD
    · simpa only [add_zero] using h
    · fin_cases i
      · exact (WeightCap.var (w := nd.ωS) (1 : Coord)).mono (by simp)
      · exact WeightCap.zero
      · exact WeightCap.zero
      · exact WeightCap.zero
  have hv : ∀ i : Coord, WeightCap nd.ωS (nd.ωS i + (3 * b - 5)) (nd.motion.v i) := by
    intro i
    fin_cases i
    · change WeightCap nd.ωS (nd.ωS 0 + (3 * b - 5)) (nd.c * nd.U * MX 1)
      exact (hD.mul (WeightCap.var (w := nd.ωS) (1 : Coord))).mono (by simp)
    · change WeightCap nd.ωS (nd.ωS 1 + (3 * b - 5)) (nd.c * nd.U * MX 2)
      exact (hD.mul (WeightCap.var (w := nd.ωS) (2 : Coord))).mono (by simp)
    · change WeightCap nd.ωS (nd.ωS 2 + (3 * b - 5)) (nd.U * (nd.M + nd.G * MX 3))
      have hU := nd.active_weightCap_ωS (nd.h_aU.weaken (by decide)) nd.hdeg_U
      have hM := nd.active_weightCap_ωS nd.h_aM nd.hdeg_M
      have hG := nd.active_weightCap_ωS nd.h_aG le_rfl
      have hGX : WeightCap nd.ωS (b - 1) (nd.G * MX 3) :=
        (hG.mul (WeightCap.var (w := nd.ωS) (3 : Coord))).mono (by rw [nd.ωS_3]; have := nd.hdeg_G; omega)
      have hsum : WeightCap nd.ωS (b - 1) (nd.M + nd.G * MX 3) := hM.add hGX
      exact (hU.mul hsum).mono (by rw [nd.ωS_2]; omega)
    · change WeightCap nd.ωS (nd.ωS 3 + (3 * b - 5))
        (C (2 : E)⁻¹ * (nd.L * MX 3 + nd.U * nd.G * pderiv 2 nd.F))
      apply WeightCap.scal
      have hL := nd.active_weightCap_ωS (m := 3 * b - 5) nd.h_aL
        (nd.hdeg_L.trans (by have := nd.hdeg_U; omega))
      have h1 : WeightCap nd.ωS (nd.ωS 3 + (3 * b - 5)) (nd.L * MX 3) :=
        (hL.mul (WeightCap.var (w := nd.ωS) (3 : Coord))).mono (by omega)
      have hU := nd.active_weightCap_ωS (nd.h_aU.weaken (by decide)) nd.hdeg_U
      have hG := nd.active_weightCap_ωS nd.h_aG le_rfl
      have hF := nd.active_weightCap_ωS nd.h_aF le_rfl
      have hFpd : WeightCap nd.ωS (nd.F.totalDegree - 1) (pderiv 2 nd.F) := by
        have := hF.pd 2; rwa [nd.ωS_2] at this
      have h2 : WeightCap nd.ωS (nd.ωS 3 + (3 * b - 5)) (nd.U * nd.G * pderiv 2 nd.F) :=
        ((hU.mul hG).mul hFpd).mono (by rw [nd.ωS_3]; have := nd.hdeg_G; have := nd.hdeg_F; omega)
      exact h1.add h2
  exact ⟨hD, hR, hv, by change nd.ωS 0 ≤ 3 * b - 5; rw [nd.ωS_0]; omega⟩

theorem small_T : nd.motion.Small nd.ωT 1 := by
  have hD0 : WeightCap nd.ωT 0 (nd.c * nd.U) :=
    nd.active_weightCap_ωT nd.active_cU2 nd.idx_cU.le
  have hD : WeightCap nd.ωT 1 (nd.c * nd.U) := hD0.mono (by decide)
  have hR : WeightCap nd.ωT 1 (dr d₀ 1 ![MX 1, 0, 0, 0] (nd.c * nd.U)) := by
    have h := dr_cap d₀ 1 ![MX 1, 0, 0, 0] (WeightCap.one.mono (by decide : 0 ≤ 1)) (fun i => ?_) hD0
    · simpa only [zero_add] using h
    · fin_cases i
      · exact (WeightCap.var (w := nd.ωT) (1 : Coord)).mono (by simp)
      · exact WeightCap.zero
      · exact WeightCap.zero
      · exact WeightCap.zero
  have hv : ∀ i : Coord, WeightCap nd.ωT (nd.ωT i + 1) (nd.motion.v i) := by
    intro i
    fin_cases i
    · change WeightCap nd.ωT (nd.ωT 0 + 1) (nd.c * nd.U * MX 1)
      exact (hD0.mul (WeightCap.var (w := nd.ωT) (1 : Coord))).mono (by simp)
    · change WeightCap nd.ωT (nd.ωT 1 + 1) (nd.c * nd.U * MX 2)
      exact (hD0.mul (WeightCap.var (w := nd.ωT) (2 : Coord))).mono (by simp)
    · change WeightCap nd.ωT (nd.ωT 2 + 1) (nd.U * (nd.M + nd.G * MX 3))
      have hU := nd.active_weightCap_ωT (nd.h_aU.weaken (by decide)) nd.hidx_U.le
      have hM := nd.active_weightCap_ωT nd.h_aM nd.hidx_M
      have hG := nd.active_weightCap_ωT nd.h_aG le_rfl
      have hGX : WeightCap nd.ωT 3 (nd.G * MX 3) :=
        (hG.mul (WeightCap.var (w := nd.ωT) (3 : Coord))).mono (by rw [nd.ωT_3]; have := nd.hidx_G; omega)
      have hsum : WeightCap nd.ωT 3 (nd.M + nd.G * MX 3) := hM.add hGX
      exact (hU.mul hsum).mono (by rw [nd.ωT_2])
    · change WeightCap nd.ωT (nd.ωT 3 + 1)
        (C (2 : E)⁻¹ * (nd.L * MX 3 + nd.U * nd.G * pderiv 2 nd.F))
      apply WeightCap.scal
      have hL := nd.active_weightCap_ωT nd.h_aL nd.hidx_L
      have h1 : WeightCap nd.ωT (nd.ωT 3 + 1) (nd.L * MX 3) :=
        (hL.mul (WeightCap.var (w := nd.ωT) (3 : Coord))).mono (by omega)
      have hU := nd.active_weightCap_ωT (nd.h_aU.weaken (by decide)) nd.hidx_U.le
      have hG := nd.active_weightCap_ωT nd.h_aG le_rfl
      have hF := nd.active_weightCap_ωT nd.h_aF le_rfl
      have hFpd : WeightCap nd.ωT (weightedTotalDegree Fin.val nd.F - 2) (pderiv 2 nd.F) := by
        have := hF.pd 2; rwa [nd.ωT_2] at this
      have h2 : WeightCap nd.ωT (nd.ωT 3 + 1) (nd.U * nd.G * pderiv 2 nd.F) :=
        ((hU.mul hG).mul hFpd).mono (by rw [nd.ωT_3]; have := nd.hidx_G; have := nd.hidx_F; omega)
      exact h1.add h2
  exact ⟨hD, hR, hv, by change nd.ωT 0 ≤ 1; simp⟩

theorem normalized_last {K : Type} [Field K]
    (c u G s M w f tF fv q ds : K)
    (hs : s ≠ 0) (hF : f = s ^ 2)
    (hw : c * w = M + G * s)
    (hq : u * (c * tF + M * fv) = q * f)
    (hd : 2 * s * ds = tF + w * fv) :
    2 * (c * u * ds) = q * s + u * G * fv := by
  apply mul_left_cancel₀ hs
  rw [hF] at hq
  linear_combination c * u * hd + u * fv * hw + hq

theorem eval_point_active {P : MvPolynomial Coord E} (ha : active P 2) (u : Coord → E) :
    eval (nd.point u) P = eval u P := by
  apply hom_congr_vars _ _ rfl
  · ext a; simp
  · intro i hi _
    have hle := ha i hi
    have hne : i ≠ 3 := by omega
    fin_cases i <;> simp_all [point]

theorem eval_yPoly_ne [CharP E 2130706433] {u : Coord → E}
    (hsep : eval u (pderiv 3 H) ≠ 0) : eval u nd.yPoly ≠ 0 := by
  have hpd := quad_pderiv3 (nd.h_ac.weaken (by decide)) nd.h_aM nd.h_aB
  rw [← nd.hH] at hpd
  rw [hpd, map_mul] at hsep
  exact right_ne_zero_of_mul hsep

theorem eval_G_F_U_ne [CharP E 2130706433] {u : Coord → E}
    (hH0 : eval u H = 0) (hsep : eval u (pderiv 3 H) ≠ 0) :
    eval u nd.G ≠ 0 ∧ eval u nd.F ≠ 0 ∧ eval u nd.U ≠ 0 ∧
      (eval u nd.yPoly / eval u nd.G) ^ 2 = eval u nd.F := by
  have hY := nd.eval_yPoly_ne hsep
  have hsq : eval u nd.yPoly ^ 2 = eval u nd.G ^ 2 * eval u nd.F := by
    have hid := congrArg (eval u) (quad_square_identity nd.c nd.M nd.B)
    rw [← nd.hH, nd.hJ] at hid
    simp only [map_sub, map_mul, map_pow, hH0, mul_zero, sub_eq_zero] at hid
    simpa only [yPoly, map_sub, map_mul] using hid
  have hGF : eval u nd.G ^ 2 * eval u nd.F ≠ 0 := by
    rw [← hsq]; exact pow_ne_zero 2 hY
  have hG : eval u nd.G ≠ 0 := fun h0 => hGF (by simp [h0])
  have hF : eval u nd.F ≠ 0 := right_ne_zero_of_mul hGF
  have hU : eval u nd.U ≠ 0 := by
    obtain ⟨Q, hQ⟩ := nd.hU_dvd
    intro h0
    apply hF
    rw [hQ, map_mul, h0, zero_mul]
  refine ⟨hG, hF, hU, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hG), mul_comm]
  exact hsq

theorem regular [CharP E 2130706433] {u : Coord → E}
    (ha : Aligned d₀ u 3) (hH0 : eval u H = 0)
    (hsep : eval u (pderiv 3 H) ≠ 0) (hc0 : eval u nd.c ≠ 0) :
    nd.motion.Regular d₀ (nd.point u) := by
  obtain ⟨hG, hF, hU, hs2⟩ := nd.eval_G_F_U_ne hH0 hsep
  have hY := nd.eval_yPoly_ne hsep
  have h2ne : (2 : E) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff E 2130706433 2).mp (by simpa using h)
    omega
  have hcU_pt : eval (nd.point u) (nd.c * nd.U) = eval u (nd.c * nd.U) :=
    nd.eval_point_active nd.active_cU2 u
  have hunit : eval (nd.point u) nd.motion.D ≠ 0 := by
    change eval (nd.point u) (nd.c * nd.U) ≠ 0
    rw [hcU_pt, map_mul]
    exact mul_ne_zero hc0 hU
  have hrate : eval (nd.point u) nd.motion.R = d₀ (eval (nd.point u) nd.motion.D) := by
    change eval (nd.point u) (dr d₀ 1 ![MX 1, 0, 0, 0] (nd.c * nd.U)) =
      d₀ (eval (nd.point u) (nd.c * nd.U))
    rw [hcU_pt]
    have hact0 : active (dr d₀ 1 ![MX 1, 0, 0, 0] (nd.c * nd.U)) 2 := by
      rw [dr_apply, one_mul, Fin.sum_univ_four]
      have hvec : (![MX 1, 0, 0, 0] : Coord → MvPolynomial Coord E) 0 = MX 1 ∧
          (![MX 1, 0, 0, 0] : Coord → MvPolynomial Coord E) 1 = 0 ∧
          (![MX 1, 0, 0, 0] : Coord → MvPolynomial Coord E) 2 = 0 ∧
          (![MX 1, 0, 0, 0] : Coord → MvPolynomial Coord E) 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
      rw [hvec.1, hvec.2.1, hvec.2.2.1, hvec.2.2.2]
      simp only [zero_mul, add_zero]
      have hsh : active (Aster71.shift d₀ (nd.c * nd.U)) 2 :=
        kept_iff.mp (shift_cap d₀ (kept_iff.mpr nd.active_cU2))
      have hpd : active (MX 1 * pderiv 0 (nd.c * nd.U)) 2 :=
        kept_iff.mp ((WeightCap.var (w := mask 2) (1 : Coord) |>.mono (by simp [mask])).mul
          (kept_iff.mpr (active_pd nd.active_cU2)))
      exact kept_iff.mp ((kept_iff.mpr hsh).add (kept_iff.mpr hpd))
    rw [nd.eval_point_active hact0 u]
    have h0 := nd.active_cU0
    have hder := dr_eval d₀ 1 (fun i => C (d₀ (u i))) u (fun i => by simp) (nd.c * nd.U)
    rw [map_one, one_mul] at hder
    rw [← hder, dr_apply, dr_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    have h1 : pderiv 1 (nd.c * nd.U) = 0 := h0.silent (by decide)
    have h2 : pderiv 2 (nd.c * nd.U) = 0 := h0.silent (by decide)
    have h3 : pderiv 3 (nd.c * nd.U) = 0 := h0.silent (by decide)
    simp [h1, h2, h3, ha 0 (by decide)]
  refine ⟨hunit, hrate, fun i => ?_⟩
  fin_cases i
  · change eval (nd.point u) (nd.c * nd.U * MX 1) = eval (nd.point u) (nd.c * nd.U) * d₀ (u 0)
    rw [map_mul, eval_X, point, ha 0 (by decide)]
    rfl
  · change eval (nd.point u) (nd.c * nd.U * MX 2) = eval (nd.point u) (nd.c * nd.U) * d₀ (u 1)
    rw [map_mul, eval_X, point, ha 1 (by decide)]
    rfl
  · change eval (nd.point u) (nd.U * (nd.M + nd.G * MX 3)) =
      eval (nd.point u) (nd.c * nd.U) * d₀ (u 2)
    rw [hcU_pt, map_mul, map_add, map_mul, eval_X,
      nd.eval_point_active (nd.h_aU.weaken (by decide)) u,
      nd.eval_point_active nd.h_aM u,
      nd.eval_point_active nd.h_aG u, map_mul, ha 2 (by decide)]
    change eval u nd.U * (eval u nd.M + eval u nd.G * (eval u nd.yPoly / eval u nd.G)) =
      eval u nd.c * eval u nd.U * u 3
    rw [mul_div_cancel₀ _ hG]
    have hYdef : eval u nd.yPoly = eval u nd.c * u 3 - eval u nd.M := by
      simp [yPoly]
    rw [hYdef]; ring
  · change eval (nd.point u) (C (2 : E)⁻¹ * (nd.L * MX 3 + nd.U * nd.G * pderiv 2 nd.F)) =
      eval (nd.point u) (nd.c * nd.U) * d₀ (nd.point u 3)
    rw [hcU_pt, map_mul, map_add, map_mul, map_mul, map_mul, eval_C, eval_X,
      nd.eval_point_active nd.h_aL u,
      nd.eval_point_active (nd.h_aU.weaken (by decide)) u,
      nd.eval_point_active nd.h_aG u,
      nd.eval_point_active (active_pd nd.h_aF) u, map_mul]
    set s := eval u nd.yPoly / eval u nd.G
    have hsne : s ≠ 0 := div_ne_zero hY hG
    have hw : eval u nd.c * u 3 = eval u nd.M + eval u nd.G * s := by
      rw [mul_div_cancel₀ _ hG]; simp [yPoly]
    let tF : E := eval u (Aster71.shift d₀ nd.F) + u 1 * eval u (pderiv 0 nd.F) +
      u 2 * eval u (pderiv 1 nd.F)
    have hFder : d₀ (eval u nd.F) = tF + u 3 * eval u (pderiv 2 nd.F) := by
      have hdr := dr_eval d₀ 1 (fun i => C (d₀ (u i))) u (fun i => by simp) nd.F
      rw [map_one, one_mul] at hdr
      rw [← hdr, dr_apply, one_mul, map_add, map_sum, Fin.sum_univ_four]
      have hF3 : pderiv 3 nd.F = 0 := nd.h_aF.silent (by decide)
      have h01 : d₀ (u 0) = u 1 := ha 0 (by decide)
      have h12 : d₀ (u 1) = u 2 := ha 1 (by decide)
      have h23 : d₀ (u 2) = u 3 := ha 2 (by decide)
      simp only [map_mul, eval_C, hF3, map_zero, mul_zero, add_zero, h01, h12, h23, tF]
      ring
    have hd : 2 * s * d₀ s = tF + u 3 * eval u (pderiv 2 nd.F) := by
      rw [← hFder, ← hs2, d₀.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
      ring
    have hq : eval u nd.U * (eval u nd.c * tF + eval u nd.M * eval u (pderiv 2 nd.F)) =
        eval u nd.L * eval u nd.F := by
      have hdiv := congrArg (eval u) nd.hdiv
      rw [map_mul, map_mul, dr_apply, map_add, map_mul, map_sum, Fin.sum_univ_four] at hdiv
      have hv : (![nd.c * MX 1, nd.c * MX 2, nd.M, 0] : Coord → MvPolynomial Coord E) 0 = nd.c * MX 1 ∧
          (![nd.c * MX 1, nd.c * MX 2, nd.M, 0] : Coord → MvPolynomial Coord E) 1 = nd.c * MX 2 ∧
          (![nd.c * MX 1, nd.c * MX 2, nd.M, 0] : Coord → MvPolynomial Coord E) 2 = nd.M ∧
          (![nd.c * MX 1, nd.c * MX 2, nd.M, 0] : Coord → MvPolynomial Coord E) 3 = 0 :=
        ⟨rfl, rfl, rfl, rfl⟩
      rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2] at hdiv
      simp only [map_mul, eval_X, map_zero, zero_mul, add_zero] at hdiv
      convert hdiv using 1
      dsimp only [tF]; ring
    have hlast := normalized_last (eval u nd.c) (eval u nd.U) (eval u nd.G) s (eval u nd.M)
      (u 3) (eval u nd.F) tF (eval u (pderiv 2 nd.F)) (eval u nd.L) (d₀ s)
      hsne hs2.symm hw hq hd
    change (2 : E)⁻¹ * (eval u nd.L * s + eval u nd.U * eval u nd.G * eval u (pderiv 2 nd.F)) =
      eval u nd.c * eval u nd.U * d₀ s
    rw [← hlast, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

end NormData
end NormMotion

/-! ## Section 5: Quadratic Normalization (`quadratic_normalize`) -/
section QuadraticNormalize

local notation "R2" => MvPolynomial (Fin 2)

section PartA_RingBridge
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]

/-- Embed `E[X 0, X 1]` into `E[X 0, X 1, X 2, X 3]`. -/
def emb2 (E : Type) [Field E] : R2 E →ₐ[E] MvPolynomial Coord E :=
  MvPolynomial.rename (fun i : Fin 2 => ⟨i.val, by omega⟩)

theorem emb2_X0 : emb2 E (MvPolynomial.X 0) = MX 0 := by simp [emb2]
theorem emb2_X1 : emb2 E (MvPolynomial.X 1) = MX 1 := by simp [emb2]

theorem emb2_active (P : R2 E) : active (emb2 E P) 1 := by
  intro i hi
  have hi' := MvPolynomial.vars_rename _ _ hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi'
  fin_cases j <;> decide

theorem emb2_injective : Function.Injective (emb2 E) :=
  MvPolynomial.rename_injective _ (fun _ _ h => Fin.ext (congrArg (Fin.val : Coord → ℕ) h))

/-- View a polynomial in `E[X 0, X 1, X 2, X 3]` (ignoring `X 3`) as a univariate polynomial
in `X 2` over `E[X 0, X 1]`. -/
def toPolyR2 (E : Type) [Field E] : MvPolynomial Coord E →ₐ[E] Polynomial (R2 E) :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
    Polynomial.X, 0]

/-- Inverse of `toPolyR2` on polynomials with `active P 2`. -/
def fromPolyR2 (E : Type) [Field E] : Polynomial (R2 E) →ₐ[E] MvPolynomial Coord E :=
  Polynomial.eval₂AlgHom (emb2 E) (MX 2) (fun _ => Commute.all _ _)

theorem fromPolyR2_C (a : R2 E) : fromPolyR2 E (Polynomial.C a) = emb2 E a := by
  simp [fromPolyR2]

theorem fromPolyR2_X : fromPolyR2 E Polynomial.X = MX 2 := by
  simp [fromPolyR2]

theorem fromPolyR2_active (f : Polynomial (R2 E)) : active (fromPolyR2 E f) 2 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact kept_iff.mp ((kept_iff.mpr hp).add (kept_iff.mpr hq))
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fromPolyR2_C, fromPolyR2_X]
    have ha2 : active (emb2 E a) 2 := fun i hi => (emb2_active a i hi).trans (by decide)
    have hX2 : WeightCap (mask 2) 0 (MX (2 : Coord) : MvPolynomial Coord E) := fun ν hν => by
      rw [support_X] at hν; rw [Finset.mem_singleton.mp hν, Finsupp.weight_single]; simp [mask]
    have hpow : WeightCap (mask 2) 0 (MX (2 : Coord) ^ n : MvPolynomial Coord E) := by
      simpa only [mul_zero] using hX2.pow n
    exact kept_iff.mp (by simpa only [add_zero] using (kept_iff.mpr ha2).mul hpow)

theorem toPolyR2_fromPolyR2 (f : Polynomial (R2 E)) : toPolyR2 E (fromPolyR2 E f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fromPolyR2_C, fromPolyR2_X,
      map_mul, map_pow]
    have hX : toPolyR2 E (MX 2) = Polynomial.X := by simp [toPolyR2]
    have hC : toPolyR2 E (emb2 E a) = Polynomial.C a := by
      induction a using MvPolynomial.induction_on with
      | C e => simp [emb2, toPolyR2]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i
        · simp [emb2, toPolyR2]
        · simp [emb2, toPolyR2]
    rw [hC, hX]

theorem fromPolyR2_toPolyR2 {P : MvPolynomial Coord E} (hP : active P 2) :
    fromPolyR2 E (toPolyR2 E P) = P := by
  have hact : ∀ i ∈ P.vars, i ≠ 3 := fun i hi he => by have := hP i hi; omega
  have heq : ((fromPolyR2 E).comp (toPolyR2 E)).toRingHom P = (AlgHom.id E (MvPolynomial Coord E)).toRingHom P := by
    apply hom_congr_vars _ _ rfl
    · ext e; simp [toPolyR2, fromPolyR2, emb2]
    · intro i hi _
      have hi3 := hact i hi
      fin_cases i <;> simp_all [toPolyR2, fromPolyR2, emb2]
  exact heq

theorem toPolyR2_injective_on_active {P Q : MvPolynomial Coord E}
    (hP : active P 2) (hQ : active Q 2) (he : toPolyR2 E P = toPolyR2 E Q) : P = Q := by
  rw [← fromPolyR2_toPolyR2 hP, ← fromPolyR2_toPolyR2 hQ, he]

theorem toPolyR2_coeff_y_deg_le {P : MvPolynomial Coord E} {w : ℕ}
    (ha : active P 2) (hw : weightedTotalDegree Fin.val P ≤ w) {i : ℕ}
    (hne : (toPolyR2 E P).coeff i ≠ 0) :
    ((toPolyR2 E P).coeff i).degreeOf 1 + 2 * i ≤ w := by
  have hsupp : ∀ ν ∈ P.support, ν 1 + 2 * ν 2 ≤ w := by
    intro ν hν
    have h := (cap_equiv.mp hw) ν hν
    rw [Finsupp.weight_eq_sum, Fin.sum_univ_four] at h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul, mul_zero, mul_one, zero_add] at h
    omega
  have h1 : ∀ P₀ : MvPolynomial Coord E, (∀ ν ∈ P₀.support, ν 3 = 0 ∧ ν 1 + 2 * ν 2 ≤ w) →
      ((toPolyR2 E P₀).coeff i).degreeOf 1 + 2 * i ≤ w ∨ (toPolyR2 E P₀).coeff i = 0 := by
    intro P₀ hP₀
    rw [as_sum P₀, map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ ν ∈ P₀.support,
        ((toPolyR2 E (monomial ν (P₀.coeff ν))).coeff i).degreeOf 1 + 2 * i ≤ w ∨
          (toPolyR2 E (monomial ν (P₀.coeff ν))).coeff i = 0 := by
      intro ν hν
      obtain ⟨h3, h12⟩ := hP₀ ν hν
      have hmon : toPolyR2 E (monomial ν (P₀.coeff ν)) =
          Polynomial.C (monomial (Finsupp.single 0 (ν 0) + Finsupp.single 1 (ν 1)) (P₀.coeff ν)) *
            Polynomial.X ^ (ν 2) := by
        rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        unfold Finsupp.prod
        rw [map_prod]
        simp_rw [map_pow]
        have hprod : ∏ j ∈ ν.support, (toPolyR2 E (MX j)) ^ (ν j) =
            Polynomial.C (MvPolynomial.X (0 : Fin 2) ^ (ν 0) * MvPolynomial.X (1 : Fin 2) ^ (ν 1)) *
              Polynomial.X ^ (ν 2) := by
          have hsub : ν.support ⊆ Finset.univ := Finset.subset_univ _
          rw [Finset.prod_subset hsub (fun j _ hj => by
            rw [Finsupp.notMem_support_iff.mp hj, pow_zero])]
          rw [Fin.prod_univ_four, h3, pow_zero, mul_one]
          simp [toPolyR2, map_mul, map_pow]
        rw [hprod, ← mul_assoc, IsScalarTower.algebraMap_apply E (R2 E) (Polynomial (R2 E)),
          Polynomial.algebraMap_eq, ← Polynomial.C_mul]
        congr 2
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          monomial_mul_monomial, mul_one, MvPolynomial.algebraMap_eq,
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hmon, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hi
      · left
        subst hi
        have hd : (monomial (Finsupp.single (0 : Fin 2) (ν 0) + Finsupp.single 1 (ν 1))
            (P₀.coeff ν)).degreeOf 1 ≤ ν 1 := by
          rw [degreeOf_eq_sup]
          refine Finset.sup_le fun μ hμ => ?_
          have hμeq : μ = Finsupp.single 0 (ν 0) + Finsupp.single 1 (ν 1) := by
            by_contra hne
            rw [MvPolynomial.mem_support_iff, coeff_monomial, ite_eq_right (Ne.symm hne)] at hμ
            exact hμ rfl
          rw [hμeq]; simp
        omega
      · exact Or.inr rfl
    by_cases hzero : (∑ ν ∈ P₀.support, (toPolyR2 E (monomial ν (P₀.coeff ν))).coeff i) = 0
    · exact Or.inr hzero
    · left
      rw [degreeOf_eq_sup]
      have hsub : (∑ ν ∈ P₀.support, (toPolyR2 E (monomial ν (P₀.coeff ν))).coeff i).support ⊆
          P₀.support.biUnion (fun ν => ((toPolyR2 E (monomial ν (P₀.coeff ν))).coeff i).support) := by
        intro μ hμ
        rw [MvPolynomial.mem_support_iff, coeff_sum] at hμ
        obtain ⟨ν, hν, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
        exact Finset.mem_biUnion.mpr ⟨ν, hν, MvPolynomial.mem_support_iff.mpr hne⟩
      have hle : ∀ μ ∈ (∑ ν ∈ P₀.support, (toPolyR2 E (monomial ν (P₀.coeff ν))).coeff i).support,
          μ 1 + 2 * i ≤ w := by
        intro μ hμ
        obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.mp (hsub hμ)
        rcases hterm ν hν with hdeg | h0
        · have hμ1 : μ 1 ≤ ((toPolyR2 E (monomial ν (P₀.coeff ν))).coeff i).degreeOf 1 := by
            rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun τ : Fin 2 →₀ ℕ => τ 1) hμν
          omega
        · rw [h0, support_zero] at hμν; exact (Finset.notMem_empty _ hμν).elim
      obtain ⟨μ₀, hμ₀, hmax⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hzero)
        (fun μ : Fin 2 →₀ ℕ => μ 1)
      calc (∑ ν ∈ P₀.support, (toPolyR2 E (monomial ν (P₀.coeff ν))).coeff i).support.sup (fun m => m 1) + 2 * i
          = μ₀ 1 + 2 * i := congrArg (· + 2 * i) hmax
        _ ≤ w := hle μ₀ hμ₀
  rcases h1 P (fun ν hν => ⟨by
    by_contra h3
    exact absurd (ha 3 ((mem_vars_iff_mem_support 3).mpr ⟨ν, hν, Finsupp.mem_support_iff.mpr h3⟩))
      (by decide), hsupp ν hν⟩) with hle | h0
  · exact hle
  · exact (hne h0).elim

theorem toPolyR2_natDegree_le {P : MvPolynomial Coord E} {w : ℕ}
    (ha : active P 2) (hw : weightedTotalDegree Fin.val P ≤ w) :
    (toPolyR2 E P).natDegree ≤ w / 2 := by
  by_cases h0 : toPolyR2 E P = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · have hlc : (toPolyR2 E P).coeff (toPolyR2 E P).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr h0
    have := toPolyR2_coeff_y_deg_le ha hw hlc
    omega

theorem active_zero_iff_y_deg_zero {p : R2 E} :
    active (emb2 E p) 0 ↔ p.degreeOf 1 = 0 := by
  let f : Fin 2 → Coord := fun i => ⟨i.val, by omega⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (congrArg (Fin.val : Coord → ℕ) h)
  constructor
  · intro ha
    by_contra h
    have hv : (1 : Fin 2) ∈ p.vars := mem_vars_iff_degreeOf_ne_zero.mpr h
    obtain ⟨ν, hν, hν1⟩ := (mem_vars_iff_mem_support (1 : Fin 2)).mp hv
    have hmem : Finsupp.mapDomain f ν ∈ (emb2 E p).support := by
      rw [MvPolynomial.mem_support_iff, emb2, MvPolynomial.coeff_rename_mapDomain f hf]
      exact MvPolynomial.mem_support_iff.mp hν
    have h1 : (Finsupp.mapDomain f ν) (1 : Coord) ≠ 0 := by
      have hval : (Finsupp.mapDomain f ν) (f 1) = ν 1 := by
        rw [Finsupp.mapDomain, Finsupp.sum_apply]
        unfold Finsupp.sum
        rw [Finset.sum_eq_single (1 : Fin 2)]
        · simp
        · intro b _ hb; simp [hf.ne hb]
        · intro hnot; exact (hnot hν1).elim
      change (Finsupp.mapDomain f ν) (f 1) ≠ 0
      rw [hval]
      exact Finsupp.mem_support_iff.mp hν1
    have hv' : (1 : Coord) ∈ (emb2 E p).vars :=
      (mem_vars_iff_mem_support (1 : Coord)).mpr ⟨_, hmem, Finsupp.mem_support_iff.mpr h1⟩
    exact absurd (ha 1 hv') (by decide)
  · intro hd i hi
    have hi' := MvPolynomial.vars_rename _ _ hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
    fin_cases j
    · decide
    · exact (mem_vars_iff_degreeOf_ne_zero.mp hj hd).elim

theorem emb2_index_zero {p : R2 E} (hd : p.degreeOf 1 = 0) :
    weightedTotalDegree Fin.val (emb2 E p) = 0 := by
  have ha := active_zero_iff_y_deg_zero.mpr hd
  apply Nat.eq_zero_of_le_zero
  rw [cap_equiv]
  intro ν hν
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_four]
  have hzero (j : Coord) (hj : j ≠ 0) : ν j = 0 := by
    by_contra hne
    have hv : j ∈ (emb2 E p).vars := (mem_vars_iff_mem_support j).mpr
      ⟨ν, hν, Finsupp.mem_support_iff.mpr hne⟩
    have := ha j hv; omega
  simp [hzero 1 (by decide), hzero 2 (by decide), hzero 3 (by decide)]

theorem phi_eq_zero_of_active {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
    (hp : Banner.principal φ H) (hn : φ (pderiv 3 H) ≠ 0)
    {P : MvPolynomial Coord E} (hP : active P 2) : φ P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    have hind := Plane.independent hp hn
    rw [algebraicIndependent_iff] at hind
    let ψ3 : MvPolynomial Coord E →ₐ[E] MvPolynomial (Fin 3) E :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, (0 : MvPolynomial (Fin 3) E)]
    let Q : MvPolynomial (Fin 3) E := ψ3 P
    have hlow : Projection.lower E Q = P := by
      change ((Projection.lower E).comp ψ3).toRingHom P = (AlgHom.id E (MvPolynomial Coord E)).toRingHom P
      apply hom_congr_vars _ _ rfl
      · ext e; simp [ψ3, Projection.lower]
      · intro i hi _
        have hi3 : i ≠ 3 := fun he => by have := hP i hi; omega
        fin_cases i <;> simp_all [ψ3, Projection.lower]
    have haeval : MvPolynomial.aeval (Plane.first φ) Q = φ P := by
      have he : MvPolynomial.aeval (Plane.first φ) = φ.comp (Projection.lower E) := by
        ext i; simp [Plane.first, Plane.axis, Projection.lower]
      rw [he, AlgHom.comp_apply, hlow]
    have hQ0 : Q = 0 := hind Q (haeval.trans h0)
    rw [← hlow, hQ0, map_zero]
  · intro h0; rw [h0, map_zero]

/-- Build `IsFractionRing R K` from injectivity + `Fractions`. -/
theorem isFractionRing_of_fractions {R K : Type} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K))
    (hfrac : Fractions (algebraMap R K)) : IsFractionRing R K :=
  { map_units := fun y => isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero y.2))
    surj := fun z => by
      obtain ⟨a, b, hb, he⟩ := hfrac z
      have hb0 : b ∈ nonZeroDivisors R :=
        mem_nonZeroDivisors_of_ne_zero (fun h0 => hb (by rw [h0, map_zero]))
      exact ⟨(a, ⟨b, hb0⟩), he.symm⟩
    exists_of_eq := fun h => ⟨1, by rw [hinj h]⟩ }

/-- Map `R2 E = E[X 0, X 1]` into `K = Plane.base φ 2`. -/
def baseMap2 (φ : MvPolynomial Coord E →ₐ[E] Φ) : R2 E →ₐ[E] ↥(Plane.base φ 2) :=
  MvPolynomial.aeval ![⟨Plane.axis φ 0, Plane.base_axis φ ⟨by decide, by decide⟩⟩,
                       ⟨Plane.axis φ 1, Plane.base_axis φ ⟨by decide, by decide⟩⟩]

theorem baseMap2_val (φ : MvPolynomial Coord E →ₐ[E] Φ) (p : R2 E) :
    (baseMap2 φ p : Φ) = φ (emb2 E p) := by
  induction p using MvPolynomial.induction_on with
  | C e =>
    rw [emb2, rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
    rfl
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, IntermediateField.coe_mul, hp]
    fin_cases i <;> simp [baseMap2, emb2, Plane.axis]

theorem baseMap2_injective {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
    (hp : Banner.principal φ H) (hn : φ (pderiv 3 H) ≠ 0) :
    Function.Injective (baseMap2 φ) := by
  intro p q h
  have hsub : (baseMap2 φ (p - q) : Φ) = 0 := by rw [map_sub, h, sub_self]; rfl
  rw [baseMap2_val] at hsub
  have he : emb2 E (p - q) = 0 :=
    (phi_eq_zero_of_active hp hn ((emb2_active (p - q)).weaken (by decide))).mp hsub
  exact sub_eq_zero.mp (emb2_injective (he.trans (map_zero _).symm))

theorem baseMap2_fractions (φ : MvPolynomial Coord E →ₐ[E] Φ) :
    Fractions (baseMap2 φ).toRingHom := by
  intro z
  have hmem : ∀ x ∈ Plane.base φ 2, ∃ a b : R2 E,
      (baseMap2 φ b : Φ) ≠ 0 ∧ (baseMap2 φ a : Φ) = x * (baseMap2 φ b : Φ) := by
    intro x hx
    refine IntermediateField.adjoin_induction (F := E)
      (motive := fun x _ => ∃ a b : R2 E, (baseMap2 φ b : Φ) ≠ 0 ∧ (baseMap2 φ a : Φ) = x * (baseMap2 φ b : Φ))
      ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, ⟨hi2, hi3⟩, rfl⟩
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact ⟨MvPolynomial.X 0, 1, by simp, by simp [baseMap2]⟩
      · exact ⟨MvPolynomial.X 1, 1, by simp, by simp [baseMap2]⟩
    · intro e
      exact ⟨MvPolynomial.C e, 1, by simp, by
        rw [map_one, OneMemClass.coe_one, mul_one, baseMap2_val, emb2, rename_C,
          ← MvPolynomial.algebraMap_eq, φ.commutes]⟩
    · rintro x y _ _ ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
      refine ⟨a * d + c * b, b * d, by rw [map_mul, IntermediateField.coe_mul]; exact mul_ne_zero hb hd, ?_⟩
      simp only [map_add, map_mul, IntermediateField.coe_add, IntermediateField.coe_mul, hx, hy]; ring
    · rintro x _ ⟨a, b, hb, hx⟩
      by_cases hx0 : x = 0
      · subst hx0; exact ⟨0, 1, by simp, by simp⟩
      · refine ⟨b, a, by rw [hx]; exact mul_ne_zero hx0 hb, ?_⟩
        rw [hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
    · rintro x y _ _ ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
      refine ⟨a * c, b * d, by rw [map_mul, IntermediateField.coe_mul]; exact mul_ne_zero hb hd, ?_⟩
      simp only [map_mul, IntermediateField.coe_mul, hx, hy]; ring
  obtain ⟨a, b, hb, he⟩ := hmem z.val z.property
  exact ⟨a, b, fun h0 => hb (by change baseMap2 φ b = 0 at h0; rw [h0]; rfl), Subtype.ext he⟩

theorem phi_fromPolyR2 (φ : MvPolynomial Coord E →ₐ[E] Φ) (f : Polynomial (R2 E)) :
    φ (fromPolyR2 E f) = Polynomial.aeval (Plane.axis φ 2) (f.map (baseMap2 φ).toRingHom) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fromPolyR2_C, fromPolyR2_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      ← baseMap2_val]
    rfl

end PartA_RingBridge

section PartB_AlgebraHelpers

/-- Factor a nonzero element of a UFD as `g^2 * u` with `u` squarefree. -/
theorem ufd_sq_mul_sqfree {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {r : R} (hr : r ≠ 0) : ∃ g u : R, r = g ^ 2 * u ∧ Squarefree u := by
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hr rfl).elim
  | h₂ u hu => exact ⟨1, u, by simp, hu.squarefree⟩
  | h₃ a p ha hp ih =>
    obtain ⟨g, u, rfl, hu⟩ := ih ha
    by_cases hpu : p ∣ u
    · obtain ⟨u', rfl⟩ := hpu
      refine ⟨g * p, u', by ring, ?_⟩
      intro x hx
      exact hu x (hx.trans (dvd_mul_left _ _))
    · refine ⟨g, p * u, by ring, ?_⟩
      intro x hx
      by_cases hpx : p ∣ x
      · obtain ⟨x', rfl⟩ := hpx
        have h1 : p * (p * x' * x') ∣ p * u := by
          convert hx using 1; ring
        have h2 : p * x' * x' ∣ u := (mul_dvd_mul_iff_left hp.ne_zero).mp h1
        exact (hpu (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) h2))).elim
      · obtain ⟨q, hq⟩ := hx
        have hpq : p ∣ q := by
          have h1 : p ∣ x * x * q := ⟨u, hq.symm⟩
          have h2 : p ∣ x * x ∨ p ∣ q := hp.dvd_or_dvd h1
          rcases h2 with hxx | hq'
          · exact ((hp.dvd_or_dvd hxx).elim hpx hpx).elim
          · exact hq'
        obtain ⟨q', rfl⟩ := hpq
        have huq : u = x * x * q' := mul_left_cancel₀ hp.ne_zero (by rw [hq]; ring)
        exact hu x ⟨q', huq⟩

/-- In `Polynomial K`, `B^2 ∣ A^2 * P` with `P` squarefree implies `B ∣ A`. -/
theorem poly_dvd_of_sq_dvd_sq_mul_sqfree {K : Type*} [Field K]
    {A B P : Polynomial K} (hP : Squarefree P) (hB : B ≠ 0) (hdvd : B ^ 2 ∣ A ^ 2 * P) :
    B ∣ A := by
  generalize hg_eq : EuclideanDomain.gcd A B = g
  have hg_ne : g ≠ 0 := fun h0 => hB (by
    have h1 : g ∣ B := hg_eq ▸ EuclideanDomain.gcd_dvd_right A B
    rw [h0, zero_dvd_iff] at h1; exact h1)
  obtain ⟨A₁, hA⟩ := hg_eq ▸ EuclideanDomain.gcd_dvd_left A B
  obtain ⟨B₁, hB₁⟩ := hg_eq ▸ EuclideanDomain.gcd_dvd_right A B
  have hcop : IsCoprime A₁ B₁ := by
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    have hbez : g = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
      hg_eq ▸ EuclideanDomain.gcd_eq_gcd_ab A B
    have h1 : g * (EuclideanDomain.gcdA A B * A₁ + EuclideanDomain.gcdB A B * B₁) = g * 1 := by
      calc g * (EuclideanDomain.gcdA A B * A₁ + EuclideanDomain.gcdB A B * B₁)
          = (g * A₁) * EuclideanDomain.gcdA A B + (g * B₁) * EuclideanDomain.gcdB A B := by ring
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hA, ← hB₁]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne h1
  have hdvd1 : B₁ ^ 2 ∣ A₁ ^ 2 * P := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, mul_left_cancel₀ (pow_ne_zero 2 hg_ne) ?_⟩
    rw [hA, hB₁, mul_pow, mul_pow] at hc
    linear_combination hc
  have hcop2 : IsCoprime (B₁ ^ 2) (A₁ ^ 2) := by
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨3 * u * v ^ 2 * A₁ + v ^ 3 * B₁, u ^ 3 * A₁ + 3 * u ^ 2 * v * B₁, ?_⟩
    have hcube := congrArg (· ^ 3) huv
    rw [one_pow] at hcube
    linear_combination hcube
  have hB1P : B₁ ^ 2 ∣ P := by
    obtain ⟨a, b, hab⟩ := hcop2
    obtain ⟨k, hk⟩ := hdvd1
    refine ⟨a * P + b * k, ?_⟩
    linear_combination P * hab.symm + b * hk
  have hunit : IsUnit B₁ := hP B₁ (by rwa [sq] at hB1P)
  rw [hA, hB₁]
  exact mul_dvd_mul_left g (hunit.dvd.trans (one_dvd A₁))

theorem poly_dvd_of_sq_dvd_sq {K : Type*} [Field K] {A B : Polynomial K} (hdvd : B ^ 2 ∣ A ^ 2) :
    B ∣ A := by
  by_cases hB : B = 0
  · subst hB; simp only [zero_pow (by decide : 2 ≠ 0), zero_dvd_iff, sq_eq_zero_iff] at hdvd; rw [hdvd]
  · exact poly_dvd_of_sq_dvd_sq_mul_sqfree (P := 1) squarefree_one hB (by simpa using hdvd)

theorem poly_isSquare_of_sq_eq_sq_mul {K : Type*} [Field K]
    {A B P : Polynomial K} (hB : B ≠ 0) (heq : A ^ 2 = B ^ 2 * P) :
    ∃ W : Polynomial K, P = W ^ 2 := by
  obtain ⟨W, hW⟩ := poly_dvd_of_sq_dvd_sq ⟨P, heq⟩
  refine ⟨W, mul_left_cancel₀ (pow_ne_zero 2 hB) ?_⟩
  rw [← heq, hW, mul_pow]

theorem poly_coprime_deriv_of_squarefree {K : Type*} [Field K] [CharP K 2130706433]
    {U : Polynomial K} (hsq : Squarefree U) (hdeg : U.natDegree < 2130706433) :
    IsCoprime U U.derivative := by
  by_contra hnot
  let g := EuclideanDomain.gcd U U.derivative
  have hg_not_unit : ¬ IsUnit g := by
    intro hu
    apply hnot
    obtain ⟨u, hu⟩ := hu
    refine ⟨EuclideanDomain.gcdA U U.derivative * ↑u⁻¹,
            EuclideanDomain.gcdB U U.derivative * ↑u⁻¹, ?_⟩
    have hbez : g = U * EuclideanDomain.gcdA U U.derivative +
        U.derivative * EuclideanDomain.gcdB U U.derivative :=
      EuclideanDomain.gcd_eq_gcd_ab U U.derivative
    calc EuclideanDomain.gcdA U U.derivative * ↑u⁻¹ * U +
         EuclideanDomain.gcdB U U.derivative * ↑u⁻¹ * U.derivative
        = (U * EuclideanDomain.gcdA U U.derivative +
           U.derivative * EuclideanDomain.gcdB U U.derivative) * ↑u⁻¹ := by ring
      _ = (u : Polynomial K) * ↑u⁻¹ := by rw [← hbez, ← hu]
      _ = 1 := Units.mul_inv u
  have hg_ne : g ≠ 0 := fun h0 => by
    have hU0 : U = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left U U.derivative)
    exact (hsq.ne_zero) hU0
  obtain ⟨π, hπ_irr, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
  have hπU : π ∣ U := hπg.trans (EuclideanDomain.gcd_dvd_left U U.derivative)
  have hπU' : π ∣ U.derivative := hπg.trans (EuclideanDomain.gcd_dvd_right U U.derivative)
  obtain ⟨Q, hQ⟩ := hπU
  have hπ_pos : 0 < π.natDegree := by
    by_contra h0
    have h0' : π.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0'
    exact hπ_irr.not_isUnit (hC ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc =>
      hπ_irr.ne_zero (by rw [hC, hc, map_zero]))))
  have hπ_lt : π.natDegree < 2130706433 := by
    have hQne : Q ≠ 0 := fun h0 => hsq.ne_zero (by rw [hQ, h0, mul_zero])
    rw [hQ, Polynomial.natDegree_mul hπ_irr.ne_zero hQne] at hdeg
    omega
  have hπ'_ne : π.derivative ≠ 0 := by
    intro h0
    have hsucc : (π.natDegree - 1) + 1 = π.natDegree := Nat.sub_add_cancel hπ_pos
    have hc := congrArg (fun p : Polynomial K => p.coeff (π.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, hsucc,
      show ((π.natDegree - 1 : ℕ) : K) + 1 = (π.natDegree : K) by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hsucc]] at hc
    have hcast : (π.natDegree : K) ≠ 0 := by
      intro hcz
      have := (CharP.cast_eq_zero_iff K 2130706433 π.natDegree).mp hcz
      exact Nat.not_dvd_of_pos_of_lt hπ_pos hπ_lt this
    have hlc : π.coeff π.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hπ_irr.ne_zero
    exact mul_ne_zero hlc hcast hc
  have hπ_ndvd_π' : ¬ π ∣ π.derivative := by
    intro hd
    have hle := Polynomial.natDegree_le_of_dvd hd hπ'_ne
    have hlt := Polynomial.natDegree_derivative_lt hπ_pos.ne'
    omega
  have hπ_dvd_prod : π ∣ π.derivative * Q := by
    rw [hQ, Polynomial.derivative_mul] at hπU'
    have h1 := dvd_sub hπU' (dvd_mul_right π Q.derivative)
    rwa [add_sub_cancel_right] at h1
  have hπQ : π ∣ Q := (hπ_irr.prime.dvd_or_dvd hπ_dvd_prod).resolve_left hπ_ndvd_π'
  obtain ⟨R, rfl⟩ := hπQ
  exact hπ_irr.not_isUnit (hsq π ⟨R, by rw [hQ]; ring⟩)

/-- Exact discriminant square identity for `v = d + R(z)/Q(z)`. -/
theorem poly_sq_identity {K : Type*} [CommRing K] (q₁ q₀ r₁ r₀ : K) :
    let Q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
    let R : Polynomial K := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
    let N_S : Polynomial K :=
      Polynomial.C r₁ * Polynomial.X ^ 2 + Polynomial.C (2 * r₀) * Polynomial.X +
        Polynomial.C (r₀ * q₁ - r₁ * q₀)
    Polynomial.C (q₁ ^ 2 - 4 * q₀) * R ^ 2 +
      Polynomial.C (4 * r₀ - 2 * r₁ * q₁) * R * Q +
      Polynomial.C (r₁ ^ 2) * Q ^ 2 = N_S ^ 2 := by
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- Denominator-cleared substitution `X ↦ d + R/Q` of degree `k` in `Polynomial K`. -/
def homSub {K : Type*} [CommRing K] (Q R : Polynomial K) (d : K) (k : ℕ)
    (A : Polynomial K) : Polynomial K :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.C (A.coeff i) * (Polynomial.C d * Q + R) ^ i * Q ^ (k - i)

theorem homSub_aeval {K Φ : Type*} [Field K] [Field Φ] [Algebra K Φ]
    {Q R A : Polynomial K} {d : K} {z' : Φ} {k : ℕ}
    (hk : A.natDegree ≤ k) (hQ : Polynomial.aeval z' Q ≠ 0) :
    Polynomial.aeval z' (homSub Q R d k A) =
      (Polynomial.aeval z' Q) ^ k *
        Polynomial.aeval (algebraMap K Φ d + Polynomial.aeval z' R / Polynomial.aeval z' Q) A := by
  unfold homSub
  rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hk), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, map_add, Polynomial.aeval_C, Algebra.smul_def]
  have hpow : (Polynomial.aeval z' Q) ^ k =
      (Polynomial.aeval z' Q) ^ i * (Polynomial.aeval z' Q) ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le hik]
  have hsum : algebraMap K Φ d * Polynomial.aeval z' Q + Polynomial.aeval z' R =
      Polynomial.aeval z' Q * (algebraMap K Φ d + Polynomial.aeval z' R / Polynomial.aeval z' Q) := by
    field_simp [hQ]
  rw [hsum, mul_pow, hpow]; ring

theorem homSub_add {K : Type*} [CommRing K] (Q R : Polynomial K) (d : K) (k : ℕ)
    (A B : Polynomial K) :
    homSub Q R d k (A + B) = homSub Q R d k A + homSub Q R d k B := by
  unfold homSub
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_add, map_add]; ring

theorem homSub_C {K : Type*} [CommRing K] (Q R : Polynomial K) (d : K) (k : ℕ) (a : K) :
    homSub Q R d k (Polynomial.C a) = Polynomial.C a * Q ^ k := by
  unfold homSub
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Polynomial.coeff_C, hi]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos k))).elim

theorem homSub_shift {K : Type*} [CommRing K] (Q R : Polynomial K) (d : K) {k m : ℕ}
    {A : Polynomial K} (hk : A.natDegree ≤ k) :
    homSub Q R d (k + m) A = Q ^ m * homSub Q R d k A := by
  unfold homSub
  rw [Finset.mul_sum]
  have hsub : Finset.range (k + 1) ⊆ Finset.range (k + m + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun i _ hi => by
    have hlt : A.natDegree < i := by
      have : k + 1 ≤ i := by simpa [Finset.mem_range] using hi
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, zero_mul, zero_mul])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show k + m - i = m + (k - i) by omega, pow_add]; ring

theorem homSub_sum {K ι : Type*} [CommRing K] (Q R : Polynomial K) (d : K) (k : ℕ)
    (s : Finset ι) (f : ι → Polynomial K) :
    homSub Q R d k (∑ i ∈ s, f i) = ∑ i ∈ s, homSub Q R d k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [homSub]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homSub_add, ih]

theorem homSub_monomial {K : Type*} [CommRing K] (Q R : Polynomial K) (d : K) {k n : ℕ}
    (hn : n ≤ k) (a : K) :
    homSub Q R d k (Polynomial.monomial n a) =
      Polynomial.C a * (Polynomial.C d * Q + R) ^ n * Q ^ (k - n) := by
  unfold homSub
  rw [Finset.sum_eq_single n]
  · simp
  · intro i _ hi; simp [Polynomial.coeff_monomial, Ne.symm hi]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim

theorem homSub_mul {K : Type*} [CommRing K] (Q R : Polynomial K) (d : K) {k₁ k₂ : ℕ}
    {A B : Polynomial K} (hA : A.natDegree ≤ k₁) (hB : B.natDegree ≤ k₂) :
    homSub Q R d (k₁ + k₂) (A * B) = homSub Q R d k₁ A * homSub Q R d k₂ B := by
  have hAs : A = ∑ i ∈ Finset.range (k₁ + 1), Polynomial.monomial i (A.coeff i) := by
    conv_lhs => rw [Polynomial.as_sum_range' A (k₁ + 1) (Nat.lt_succ_of_le hA)]
  have hBs : B = ∑ j ∈ Finset.range (k₂ + 1), Polynomial.monomial j (B.coeff j) := by
    conv_lhs => rw [Polynomial.as_sum_range' B (k₂ + 1) (Nat.lt_succ_of_le hB)]
  conv_lhs => rw [hAs, hBs, Finset.sum_mul]
  rw [homSub_sum]
  conv_rhs => rw [hAs, hBs, homSub_sum, homSub_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.mul_sum, homSub_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.monomial_mul_monomial, homSub_monomial _ _ _ (by omega),
    homSub_monomial _ _ _ hik, homSub_monomial _ _ _ hjk,
    map_mul, pow_add, show k₁ + k₂ - (i + j) = (k₁ - i) + (k₂ - j) by omega, pow_add]
  ring

end PartB_AlgebraHelpers

section PartC_Mobius
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [CharP E 2130706433] [CharP Φ 2130706433]

/-- Degree-2 reciprocal `rev2 P = C (P.coeff 0) * X^2 + C (P.coeff 1) * X + C (P.coeff 2)`. -/
def rev2 {K : Type*} [CommRing K] (P : Polynomial K) : Polynomial K :=
  Polynomial.C (P.coeff 0) * Polynomial.X ^ 2 +
    Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 2)

theorem rev2_aeval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {P : Polynomial K} (hdeg : P.natDegree ≤ 2) {t : L} (ht : t ≠ 0) :
    Polynomial.aeval t (rev2 P) = t ^ 2 * Polynomial.aeval t⁻¹ P := by
  have hP : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 := by
    ext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | n + 3 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  conv_rhs => rw [hP]
  simp only [rev2, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  field_simp [ht]

theorem rev2_eval {K : Type*} [Field K]
    {P : Polynomial K} (hdeg : P.natDegree ≤ 2) {t : K} (ht : t ≠ 0) :
    (rev2 P).eval t = t ^ 2 * P.eval t⁻¹ := by
  have hP : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 := by
    ext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | n + 3 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  conv_rhs => rw [hP]
  simp only [rev2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  field_simp [ht]

private theorem isCoprime_linear_of_eval_ne_zero {K : Type*} [Field K]
    {r₁ r₀ : K} (hr₁ : r₁ ≠ 0) {Q : Polynomial K} (hQev : Q.eval (-r₀ / r₁) ≠ 0) :
    IsCoprime (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀) Q := by
  let α := -r₀ / r₁
  set c := Q.eval α with hc_def
  have hRα : Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀ =
      Polynomial.C r₁ * (Polynomial.X - Polynomial.C α) := by
    simp only [α, mul_sub, ← map_mul]
    have : r₁ * (-r₀ / r₁) = -r₀ := by field_simp [hr₁]
    rw [this, map_neg, sub_neg_eq_add]
  obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp [hc_def] : (Q - Polynomial.C c).IsRoot α)
  refine ⟨Polynomial.C (r₁⁻¹ * c⁻¹) * (-S), Polynomial.C c⁻¹, ?_⟩
  rw [hRα]
  have h1 : Q = (Polynomial.X - Polynomial.C α) * S + Polynomial.C c := by
    linear_combination hS
  rw [h1]
  have hc1 : Polynomial.C (r₁⁻¹ * c⁻¹) * Polynomial.C r₁ = Polynomial.C c⁻¹ := by
    rw [← map_mul]; congr 1; field_simp [hr₁]
  have hc2 : Polynomial.C c⁻¹ * Polynomial.C c = (1 : Polynomial K) := by
    rw [← map_mul, inv_mul_cancel₀ hQev, map_one]
  linear_combination (-(Polynomial.X - Polynomial.C α) * S) * hc1 + hc2

private theorem finrank_adjoin_eq_of_algEquiv {K A B : Type*} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (x : A)
    (h : Module.finrank ↥(IntermediateField.adjoin K ({e x} : Set B)) B = 2) :
    Module.finrank ↥(IntermediateField.adjoin K ({x} : Set A)) A = 2 := by
  have hmap : (IntermediateField.adjoin K ({x} : Set A)).map e.toAlgHom =
      IntermediateField.adjoin K ({e x} : Set B) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let L₁ := ↥(IntermediateField.adjoin K ({x} : Set A))
  let L₂ := ↥(IntermediateField.adjoin K ({e x} : Set B))
  let e_sub : L₁ ≃ₐ[K] L₂ :=
    ((IntermediateField.adjoin K ({x} : Set A)).equivMap e.toAlgHom).trans
      (IntermediateField.equivOfEq hmap)
  have he_val (a : L₁) : (e_sub a : B) = e a.val := rfl
  have he_symm_val (b : L₂) : (e_sub.symm b : A) = e.symm b.val := by
    apply e.injective
    rw [e.apply_symm_apply, ← he_val, e_sub.apply_symm_apply]
  have hpos : 0 < Module.finrank L₂ B := by
    change 0 < Module.finrank ↥(IntermediateField.adjoin K ({e x} : Set B)) B; omega
  have : Module.Finite L₂ B := Module.finite_of_finrank_pos hpos
  let bas : Basis (Fin 2) L₂ B := Module.finBasisOfFinrankEq L₂ B h
  let v : Fin 2 → A := fun i => e.symm (bas i)
  have hli : LinearIndependent L₁ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∑ j : Fin 2, (e_sub (g j)) • bas j = 0 := by
      have := congrArg e hg
      rw [map_sum, map_zero] at this
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun j _ => ?_
      change (e_sub (g j) : B) * bas j = e ((g j : A) * e.symm (bas j))
      rw [map_mul, e.apply_symm_apply, he_val]
    have hgi : e_sub (g i) = 0 := Fintype.linearIndependent_iff.mp bas.linearIndependent _ h0 i
    exact e_sub.injective (hgi.trans (map_zero e_sub).symm)
  have hsp : (⊤ : Submodule L₁ A) ≤ Submodule.span L₁ (Set.range v) := by
    intro a _
    have hrepr : e a = ∑ i : Fin 2, (bas.repr (e a) i) • bas i :=
      (bas.sum_repr (e a)).symm
    have ha : a = ∑ i : Fin 2, (e_sub.symm (bas.repr (e a) i)) • v i := by
      apply e.injective
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (bas.repr (e a) i : B) * bas i =
        e ((e_sub.symm (bas.repr (e a) i) : A) * e.symm (bas i))
      rw [map_mul, e.apply_symm_apply, he_symm_val, e.apply_symm_apply]
    rw [ha]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Basis.mk hli hsp), Fintype.card_fin]

/-- The quadratic extension `Φ / roofField φ` has degree 2 when `H.degreeOf 3 = 2`. -/
theorem finrank_roofField_eq_two
    {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
    (hp : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0) (hu : weightedTotalDegree Fin.val H = 6)
    (hc : H.degreeOf 3 = 2) :
    Module.finrank ↥(Plane.roofField φ) Φ = 2 := by
  have h3 : (3 : Coord) ∈ H.vars := mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
  rcases u6_deg3_split hu h3 with ⟨h1, _⟩ | ⟨_, c, M, B, hc_ne, hH, hac, haM, haB, _, _, _, _, _, _⟩
  · omega
  let L := Plane.roofField φ
  let Y_Φ : Φ := φ (c * MX 3 - M)
  have hJ_mem : φ (M ^ 2 - c * B) ∈ L :=
    Plane.floor_le (Plane.floor_active φ (kept_iff.mp
      (((kept_iff.mpr haM).pow 2).sub ((kept_iff.mpr (hac.weaken (by decide))).mul (kept_iff.mpr haB)))))
  have hc_mem : φ c ∈ L := Plane.floor_le (Plane.floor_active φ (hac.weaken (by decide)))
  have hM_mem : φ M ∈ L := Plane.floor_le (Plane.floor_active φ haM)
  have hc_phi_ne : φ c ≠ 0 := by
    intro h0; exact hc_ne ((phi_eq_zero_of_active hp hn (hac.weaken (by decide))).mp h0)
  have hY_sq : Y_Φ ^ 2 = φ (M ^ 2 - c * B) := by
    have hid := congrArg φ (quad_square_identity c M B)
    rw [← hH, map_sub, map_mul, map_pow, (hp H).mpr dvd_rfl, mul_zero, sub_eq_zero] at hid
    exact hid
  have hY_not_L : Y_Φ ∉ L := by
    intro hY_L
    have hw_L : Plane.axis φ 3 ∈ L := by
      have heq : Plane.axis φ 3 = (Y_Φ + φ M) / φ c := by
        rw [eq_div_iff hc_phi_ne]; simp [Y_Φ, Plane.axis]; ring
      rw [heq]; exact div_mem (add_mem hY_L hM_mem) hc_mem
    -- Every element of L = K(v) has the form φ P / φ Q with active P 2, active Q 2
    have hchart : ∀ x ∈ L, ∃ P Q : MvPolynomial Coord E,
        active P 2 ∧ active Q 2 ∧ φ Q ≠ 0 ∧ φ P = x * φ Q := by
      intro x hx
      refine IntermediateField.adjoin_induction (F := ↥(Plane.base φ 2))
        (motive := fun x _ => ∃ P Q : MvPolynomial Coord E,
          active P 2 ∧ active Q 2 ∧ φ Q ≠ 0 ∧ φ P = x * φ Q)
        ?_ ?_ ?_ ?_ ?_ hx
      · rintro _ rfl
        exact ⟨MX 2, 1, by intro i hi; simp at hi; subst hi; decide,
          kept_iff.mp WeightCap.one, by simp, by simp [Plane.axis]⟩
      · intro e
        obtain ⟨P, Q, hP, hQ, hQne, he⟩ := Plane.chart_base e.property
        exact ⟨P, Q, hP.weaken (by decide), hQ.weaken (by decide), hQne, he⟩
      · rintro _ _ _ _ ⟨P, Q, hP, hQ, hQne, h1⟩ ⟨A, B', hA, hB', hBne, h2⟩
        refine ⟨P * B' + A * Q, Q * B',
          kept_iff.mp (((kept_iff.mpr hP).mul (kept_iff.mpr hB')).add
            ((kept_iff.mpr hA).mul (kept_iff.mpr hQ))),
          kept_iff.mp ((kept_iff.mpr hQ).mul (kept_iff.mpr hB')),
          by rw [map_mul]; exact mul_ne_zero hQne hBne, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
      · rintro x _ ⟨P, Q, hP, hQ, hQne, h1⟩
        by_cases hx0 : x = 0
        · subst hx0; exact ⟨0, 1, kept_iff.mp WeightCap.zero, kept_iff.mp WeightCap.one, by simp, by simp⟩
        · exact ⟨Q, P, hQ, hP, by rw [h1]; exact mul_ne_zero hx0 hQne,
            by rw [h1, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]⟩
      · rintro _ _ _ _ ⟨P, Q, hP, hQ, hQne, h1⟩ ⟨A, B', hA, hB', hBne, h2⟩
        exact ⟨P * A, Q * B',
          kept_iff.mp ((kept_iff.mpr hP).mul (kept_iff.mpr hA)),
          kept_iff.mp ((kept_iff.mpr hQ).mul (kept_iff.mpr hB')),
          by rw [map_mul]; exact mul_ne_zero hQne hBne,
          by rw [map_mul, map_mul, h1, h2]; ring⟩
    obtain ⟨P, Q, hP, hQ, hQne, hPQ⟩ := hchart _ hw_L
    have hdvd : H ∣ MX 3 * Q - P := (hp _).mp (by
      rw [map_sub, map_mul, ← Plane.axis, ← hPQ, sub_self])
    have hQ0 : Q ≠ 0 := fun h0 => hQne (by rw [h0, map_zero])
    have hPdeg : P.degreeOf 3 = 0 := by
      by_contra h; exact absurd (hP 3 (mem_vars_iff_degreeOf_ne_zero.mpr h)) (by decide)
    have hQdeg : Q.degreeOf 3 = 0 := by
      by_contra h; exact absurd (hQ 3 (mem_vars_iff_degreeOf_ne_zero.mpr h)) (by decide)
    have hlin_ne : MX 3 * Q - P ≠ 0 := by
      intro h0
      have hpd := congrArg (pderiv 3) h0
      rw [map_sub, pderiv_mul, pderiv_X_self, one_mul, hQ.silent (by decide),
        hP.silent (by decide), mul_zero, add_zero, sub_zero, map_zero] at hpd
      exact hQ0 hpd
    have hlin_deg : (MX 3 * Q - P).degreeOf 3 ≤ 1 := by
      refine (degreeOf_sub_le 3 _ _).trans (max_le ((degreeOf_mul_le 3 _ _).trans ?_) ?_)
      · rw [degreeOf_X_self, hQdeg]
      · omega
    obtain ⟨R, hR⟩ := hdvd
    have hH0 : H ≠ 0 := fun h0 => by rw [h0, degreeOf_zero] at hc; omega
    have hR0 : R ≠ 0 := fun h0 => hlin_ne (by rw [hR, h0, mul_zero])
    rw [hR, degreeOf_mul_eq hH0 hR0] at hlin_deg
    omega
  have hadj_top : IntermediateField.adjoin L ({Y_Φ} : Set Φ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hax : ∀ i : Coord, Plane.axis φ i ∈ IntermediateField.adjoin L ({Y_Φ} : Set Φ) := by
      intro i
      by_cases hi : i = 3
      · subst hi
        have heq : Plane.axis φ 3 = (Y_Φ + φ M) / φ c := by
          rw [eq_div_iff hc_phi_ne]; simp [Y_Φ, Plane.axis]; ring
        rw [heq]
        exact div_mem (add_mem (IntermediateField.mem_adjoin_simple_self L Y_Φ)
          (IntermediateField.algebraMap_mem (IntermediateField.adjoin L ({Y_Φ} : Set Φ))
            (⟨φ M, hM_mem⟩ : L)))
          (IntermediateField.algebraMap_mem (IntermediateField.adjoin L ({Y_Φ} : Set Φ))
            (⟨φ c, hc_mem⟩ : L))
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin L ({Y_Φ} : Set Φ))
          (⟨Plane.axis φ i, Plane.floor_le (Plane.floor_axis φ (by omega))⟩ : L)
    have hpoly : ∀ P : MvPolynomial Coord E, φ P ∈ IntermediateField.adjoin L ({Y_Φ} : Set Φ) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C e =>
        rw [← MvPolynomial.algebraMap_eq, φ.commutes]
        exact IntermediateField.algebraMap_mem (IntermediateField.adjoin L ({Y_Φ} : Set Φ))
          (⟨algebraMap E Φ e, Plane.floor_le (Plane.floor_base ((Plane.base φ 2).algebraMap_mem e))⟩ : L)
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hax i)
    obtain ⟨P, Q, hQne, he⟩ := hf x
    have hx : x = φ P / φ Q := (eq_div_iff hQne).mpr he.symm
    rw [hx]; exact div_mem (hpoly P) (hpoly Q)
  -- Exhibit explicit L-basis `![Y_Φ, 1]` of `Φ` over `L`
  have hY_ne : Y_Φ ≠ 0 := fun h0 => hY_not_L (h0 ▸ L.zero_mem)
  have hli : LinearIndependent L ![Y_Φ, (1 : Φ)] := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, fun a ha => hY_not_L ?_⟩
    change a.val * 1 = Y_Φ at ha
    rw [mul_one] at ha
    exact ha ▸ a.property
  let S : Submodule L Φ := Submodule.span L (Set.range ![Y_Φ, (1 : Φ)])
  have hmem_S (x : Φ) : x ∈ S ↔ ∃ a b : L, x = a.val + b.val * Y_Φ := by
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun x _ => ∃ a b : L, x = a.val + b.val * Y_Φ)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨0, 1, by simp⟩
        · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 0, by simp⟩
      · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by simp; ring⟩
      · rintro c _ _ ⟨a, b, rfl⟩
        exact ⟨c * a, c * b, by change c.val * _ = _; simp; ring⟩
    · rintro ⟨a, b, rfl⟩
      have h1 : (1 : Φ) ∈ S := Submodule.subset_span ⟨1, rfl⟩
      have hY : Y_Φ ∈ S := Submodule.subset_span ⟨0, rfl⟩
      exact S.add_mem (by simpa [Algebra.smul_def] using S.smul_mem a h1)
        (by simpa [Algebra.smul_def] using S.smul_mem b hY)
  let K_S : IntermediateField L Φ :=
    { S with
      one_mem' := (hmem_S 1).mpr ⟨1, 0, by simp⟩
      mul_mem' := by
        intro x y hx hy
        obtain ⟨a₁, b₁, rfl⟩ := (hmem_S x).mp hx
        obtain ⟨a₂, b₂, rfl⟩ := (hmem_S y).mp hy
        let jL : L := ⟨φ (M ^ 2 - c * B), hJ_mem⟩
        refine (hmem_S _).mpr ⟨a₁ * a₂ + b₁ * b₂ * jL, a₁ * b₂ + b₁ * a₂, ?_⟩
        have hY2 : Y_Φ * Y_Φ = jL.val := by rw [← sq, hY_sq]
        change _ = (a₁.val * a₂.val + b₁.val * b₂.val * jL.val) +
          (a₁.val * b₂.val + b₁.val * a₂.val) * Y_Φ
        linear_combination b₁.val * b₂.val * hY2
      algebraMap_mem' := fun a => (hmem_S _).mpr ⟨a, 0, by simp⟩
      inv_mem' := by
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]; exact S.zero_mem
        obtain ⟨a, b, rfl⟩ := (hmem_S x).mp hx
        let jL : L := ⟨φ (M ^ 2 - c * B), hJ_mem⟩
        let denom : L := a ^ 2 - b ^ 2 * jL
        have hden_ne : denom ≠ 0 := by
          intro hd0
          have hval : (a.val + b.val * Y_Φ) * (a.val - b.val * Y_Φ) = 0 := by
            have hd' : a.val ^ 2 - b.val ^ 2 * jL.val = 0 := congrArg Subtype.val hd0
            linear_combination hd' - b.val ^ 2 * hY_sq
          have hsub0 : a.val - b.val * Y_Φ = 0 := (mul_eq_zero.mp hval).resolve_left hx0
          by_cases hb0 : b = 0
          · have ha0 : a.val = 0 := by rw [hb0] at hsub0; simpa using hsub0
            exact hx0 (by rw [ha0, hb0]; simp)
          · apply hY_not_L
            have heq : Y_Φ = (a / b).val := by
              change Y_Φ = a.val / b.val
              rw [eq_div_iff (fun h => hb0 (Subtype.ext h))]
              linear_combination -hsub0
            rw [heq]; exact (a / b).property
        refine (hmem_S _).mpr ⟨a / denom, -b / denom, ?_⟩
        have hdv : denom.val ≠ 0 := fun h => hden_ne (Subtype.ext h)
        have hmul : (a.val + b.val * Y_Φ) * (a.val - b.val * Y_Φ) = denom.val := by
          change _ = a.val ^ 2 - b.val ^ 2 * jL.val
          linear_combination -b.val ^ 2 * hY_sq
        change (a.val + b.val * Y_Φ)⁻¹ = a.val / denom.val + (-b.val / denom.val) * Y_Φ
        apply mul_left_cancel₀ hx0
        rw [mul_inv_cancel₀ hx0]
        field_simp [hdv]
        linear_combination -hmul }
  have hS_top : S = ⊤ := by
    have hK_top : K_S = ⊤ := eq_top_iff.mpr (hadj_top ▸ IntermediateField.adjoin_simple_le_iff.mpr
      ((hmem_S Y_Φ).mpr ⟨0, 1, by simp⟩))
    rw [eq_top_iff]; intro x _; exact (hK_top ▸ IntermediateField.mem_top : x ∈ K_S)
  let bas : Basis (Fin 2) L Φ := Basis.mk hli hS_top.ge
  rw [Module.finrank_eq_card_basis bas, Fintype.card_fin]

theorem aeval_taylor_sub {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (z : L) (a : K) (P : Polynomial K) :
    Polynomial.aeval (z - algebraMap K L a) (Polynomial.taylor a P) = Polynomial.aeval z P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map,
    Polynomial.map_taylor, Polynomial.taylor_eval, sub_add_cancel]

private theorem frac_sub_eq {L : Type*} [Field L] {c r q n d' t d0 : L}
    (hc : c ≠ 0) (hq : q ≠ 0) (hd : d' ≠ 0)
    (hQ : c * q = t * d') (hR : c * r = t * (n - d0 * d')) :
    r / q = n / d' - d0 := by
  rw [div_eq_iff hq]
  apply mul_left_cancel₀ hc
  rw [hR, show c * ((n / d' - d0) * q) = (n / d' - d0) * (c * q) by ring, hQ]
  field_simp [hd]

/-- Prime-field Möbius shift giving `v = d + R(z') / Q(z')` with `Q` monic deg 2, `R` deg 1,
`IsCoprime R Q`, `D₀ z' = 0`, `Transcendental K z'`, `adjoin K {z'} = ⊤`. -/
theorem exists_good_generator
    {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
    {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
    (hp : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0) (hd : Follows φ H d₀ δ)
    (hu : weightedTotalDegree Fin.val H = 6) (hc : H.degreeOf 3 = 2)
    (hbad : ¬ Plane.Multiplicity φ δ 2) :
    ∃ (D₀ : Derivation ℤ Φ Φ), Plane.Flow φ d₀ D₀ ∧
      ∃ (z' : Φ) (d q₁ q₀ r₁ r₀ : ↥(Plane.base φ 2)),
        D₀ z' = 0 ∧
        Transcendental ↥(Plane.base φ 2) z' ∧
        IntermediateField.adjoin ↥(Plane.base φ 2) ({z'} : Set Φ) = ⊤ ∧
        r₁ ≠ 0 ∧
        let Q : Polynomial ↥(Plane.base φ 2) :=
          Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
        let R : Polynomial ↥(Plane.base φ 2) :=
          Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
        IsCoprime R Q ∧
        Polynomial.aeval z' Q ≠ 0 ∧
        Plane.axis φ 2 = algebraMap ↥(Plane.base φ 2) Φ d +
          Polynomial.aeval z' R / Polynomial.aeval z' Q := by
  let K := ↥(Plane.base φ 2)
  have _ : CharP K 2130706433 := charP_of_injective_ringHom (algebraMap E K).injective 2130706433
  obtain ⟨D₀, hFlow, hD₀_kill⟩ := Plane.has_flow hd hn
  obtain ⟨z, hz_δ, hz_tr, hz_top⟩ := (multiplicity_or_invariant φ δ).resolve_left hbad
  have hz_D : D₀ z = 0 := hD₀_kill z hz_δ
  obtain ⟨Rmap, hRmap⟩ := Plane.transfer_rat hz_tr
  have hRsurj : Function.Surjective Rmap := by
    intro y
    have hy : y ∈ IntermediateField.adjoin K ({z} : Set Φ) := hz_top ▸ IntermediateField.mem_top
    refine IntermediateField.adjoin_induction (F := K)
      (motive := fun y _ => ∃ u : RatFunc K, Rmap u = y)
      ?_ ?_ ?_ ?_ ?_ hy
    · rintro _ rfl; exact ⟨RatFunc.X, hRmap⟩
    · intro a; exact ⟨algebraMap K (RatFunc K) a, Rmap.commutes a⟩
    · rintro _ _ _ _ ⟨u, rfl⟩ ⟨w, rfl⟩; exact ⟨u + w, map_add ..⟩
    · rintro _ _ ⟨u, rfl⟩; exact ⟨u⁻¹, map_inv₀ ..⟩
    · rintro _ _ _ _ ⟨u, rfl⟩ ⟨w, rfl⟩; exact ⟨u * w, map_mul ..⟩
  let Requiv : RatFunc K ≃ₐ[K] Φ := AlgEquiv.ofBijective Rmap ⟨Rmap.injective, hRsurj⟩
  let f : RatFunc K := Requiv.symm (Plane.axis φ 2)
  have hf_eq : Requiv f = Plane.axis φ 2 := Requiv.apply_symm_apply _
  -- Compute finrank [RatFunc K : K(f)] = [Φ : roofField φ] = 2
  have hfin2 : Module.finrank ↥(IntermediateField.adjoin K ({f} : Set (RatFunc K))) (RatFunc K) = 2 :=
    finrank_adjoin_eq_of_algEquiv Requiv f (by rw [hf_eq]; exact finrank_roofField_eq_two hp hf hn hu hc)
  have hmax2 : max f.num.natDegree f.denom.natDegree = 2 := by
    rw [← f.finrank_eq_max_natDegree, hfin2]
  -- Reduce N = f.num, D = f.denom by their gcd so IsCoprime N D
  let g_nd := EuclideanDomain.gcd f.num f.denom
  have hD_ne : f.denom ≠ 0 := f.denom_ne_zero
  have hg_ne : g_nd ≠ 0 := fun h0 => hD_ne (by
    have h1 : g_nd ∣ f.denom := EuclideanDomain.gcd_dvd_right _ _
    rw [h0, zero_dvd_iff] at h1; exact h1)
  obtain ⟨N, hN_eq⟩ := EuclideanDomain.gcd_dvd_left f.num f.denom
  obtain ⟨D, hD_eq⟩ := EuclideanDomain.gcd_dvd_right f.num f.denom
  change f.num = g_nd * N at hN_eq
  change f.denom = g_nd * D at hD_eq
  have hD_ne' : D ≠ 0 := fun h0 => hD_ne (by rw [hD_eq, h0, mul_zero])
  have hcop_ND : IsCoprime N D := by
    refine ⟨EuclideanDomain.gcdA f.num f.denom, EuclideanDomain.gcdB f.num f.denom, ?_⟩
    have hbez : g_nd = f.num * EuclideanDomain.gcdA f.num f.denom +
        f.denom * EuclideanDomain.gcdB f.num f.denom := EuclideanDomain.gcd_eq_gcd_ab f.num f.denom
    apply mul_left_cancel₀ hg_ne
    calc g_nd * (EuclideanDomain.gcdA f.num f.denom * N + EuclideanDomain.gcdB f.num f.denom * D)
        = (g_nd * N) * EuclideanDomain.gcdA f.num f.denom +
          (g_nd * D) * EuclideanDomain.gcdB f.num f.denom := by ring
      _ = f.num * EuclideanDomain.gcdA f.num f.denom +
          f.denom * EuclideanDomain.gcdB f.num f.denom := by rw [← hN_eq, ← hD_eq]
      _ = g_nd * 1 := by rw [← hbez, mul_one]
  have hv_ND : Plane.axis φ 2 = Polynomial.aeval z N / Polynomial.aeval z D := by
    have hRnum : Rmap (algebraMap (Polynomial K) (RatFunc K) f.num) = Polynomial.aeval z f.num := by
      rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algHom_apply, hRmap]
    have hRden : Rmap (algebraMap (Polynomial K) (RatFunc K) f.denom) = Polynomial.aeval z f.denom := by
      rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algHom_apply, hRmap]
    have hv1 : Plane.axis φ 2 = Polynomial.aeval z f.num / Polynomial.aeval z f.denom := by
      conv_lhs => rw [← hf_eq, show Requiv f = Rmap f from rfl, ← RatFunc.num_div_denom f,
        map_div₀, hRnum, hRden]
    have hg_z : Polynomial.aeval z g_nd ≠ 0 :=
      (map_ne_zero_iff _ (transcendental_iff_injective.mp hz_tr)).mpr hg_ne
    rw [hv1, hN_eq, hD_eq, map_mul, map_mul, mul_div_mul_left _ _ hg_z]
  have hN_le : N.natDegree ≤ 2 := by
    by_cases hN0 : N = 0
    · rw [hN0, Polynomial.natDegree_zero]; omega
    · have := congrArg Polynomial.natDegree hN_eq
      rw [Polynomial.natDegree_mul hg_ne hN0] at this; omega
  have hD_le : D.natDegree ≤ 2 := by
    have := congrArg Polynomial.natDegree hD_eq
    rw [Polynomial.natDegree_mul hg_ne hD_ne'] at this; omega
  have hND_max2 : max N.natDegree D.natDegree = 2 := by
    have hle : max N.natDegree D.natDegree ≤ 2 := max_le hN_le hD_le
    by_contra hlt
    have hle1 : N.natDegree ≤ 1 ∧ D.natDegree ≤ 1 := by omega
    obtain ⟨a, b', hNa⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hle1.1
    obtain ⟨c', d', hDa⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hle1.2
    have hDz : Polynomial.aeval z D ≠ 0 :=
      (map_ne_zero_iff _ (transcendental_iff_injective.mp hz_tr)).mpr hD_ne'
    have hlin : Plane.axis φ 2 * (algebraMap K Φ c' * z + algebraMap K Φ d') =
        algebraMap K Φ a * z + algebraMap K Φ b' := by
      have h1 := (eq_div_iff hDz).mp hv_ND
      rw [hNa, hDa] at h1
      simpa only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using h1
    have hden_ne : algebraMap K Φ a - Plane.axis φ 2 * algebraMap K Φ c' ≠ 0 := by
      have hv_tr : Transcendental K (Plane.axis φ 2) :=
        Plane.axis_trans (Plane.independent hp hn) 2
      exact Plane.denom_ne hv_tr hlin (by
        rw [hDa] at hDz; simpa only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using hDz)
    have hz_in_L : z ∈ Plane.roofField φ := by
      have heq : z = (Plane.axis φ 2 * algebraMap K Φ d' - algebraMap K Φ b') /
          (algebraMap K Φ a - Plane.axis φ 2 * algebraMap K Φ c') := by
        rw [eq_div_iff hden_ne]; linear_combination -hlin
      rw [heq]
      have hv_in : Plane.axis φ 2 ∈ Plane.roofField φ :=
        IntermediateField.mem_adjoin_simple_self K (Plane.axis φ 2)
      exact div_mem (sub_mem (mul_mem hv_in (IntermediateField.algebraMap_mem _ d'))
        (IntermediateField.algebraMap_mem _ b'))
        (sub_mem (IntermediateField.algebraMap_mem _ a)
          (mul_mem hv_in (IntermediateField.algebraMap_mem _ c')))
    have htop_le : (⊤ : IntermediateField K Φ) ≤ Plane.roofField φ := by
      rw [← hz_top, IntermediateField.adjoin_simple_le_iff]
      exact hz_in_L
    have hfin1 : Module.finrank ↥(Plane.roofField φ) Φ = 1 :=
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (eq_top_iff.mpr htop_le)
    exact absurd (hfin1.symm.trans (finrank_roofField_eq_two hp hf hn hu hc)) (by decide)
  -- Wronskian N' * D - N * D' ≠ 0
  have hW_ne : N.derivative * D - N * D.derivative ≠ 0 := by
    intro h0
    have heq : N.derivative * D = N * D.derivative := sub_eq_zero.mp h0
    have hD_dvd : D ∣ D.derivative :=
      hcop_ND.symm.dvd_of_dvd_mul_left ⟨N.derivative, by rw [← heq, mul_comm]⟩
    have hN_dvd : N ∣ N.derivative :=
      hcop_ND.dvd_of_dvd_mul_right ⟨D.derivative, by rw [heq]⟩
    have hD'_zero : D.derivative = 0 := by
      by_contra hne
      have hpos : D.natDegree ≠ 0 := fun h0 => hne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
      have h1 := Polynomial.natDegree_le_of_dvd hD_dvd hne
      have h2 := Polynomial.natDegree_derivative_lt hpos
      omega
    have hN'_zero : N.derivative = 0 := by
      by_cases hN0 : N = 0
      · rw [hN0, Polynomial.derivative_zero]
      · by_contra hne
        have hpos : N.natDegree ≠ 0 := fun h0 => hne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
        have h1 := Polynomial.natDegree_le_of_dvd hN_dvd hne
        have h2 := Polynomial.natDegree_derivative_lt hpos
        omega
    have hD0 : D.natDegree = 0 := by
      by_contra hpos
      have hpos' : 0 < D.natDegree := Nat.pos_of_ne_zero hpos
      have hsucc : (D.natDegree - 1) + 1 = D.natDegree := Nat.sub_add_cancel hpos'
      have hc := congrArg (fun p : Polynomial K => p.coeff (D.natDegree - 1)) hD'_zero
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, hsucc,
        show ((D.natDegree - 1 : ℕ) : K) + 1 = (D.natDegree : K) by
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, hsucc]] at hc
      have hcast : (D.natDegree : K) ≠ 0 := fun h =>
        Nat.not_dvd_of_pos_of_lt hpos' (by omega) ((CharP.cast_eq_zero_iff K 2130706433 _).mp h)
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD_ne') hcast hc
    have hN0 : N.natDegree = 0 := by
      by_cases hNz : N = 0
      · rw [hNz, Polynomial.natDegree_zero]
      · by_contra hpos
        have hpos' : 0 < N.natDegree := Nat.pos_of_ne_zero hpos
        have hsucc : (N.natDegree - 1) + 1 = N.natDegree := Nat.sub_add_cancel hpos'
        have hc := congrArg (fun p : Polynomial K => p.coeff (N.natDegree - 1)) hN'_zero
        rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, hsucc,
          show ((N.natDegree - 1 : ℕ) : K) + 1 = (N.natDegree : K) by
            rw [← Nat.cast_succ, Nat.succ_eq_add_one, hsucc]] at hc
        have hcast : (N.natDegree : K) ≠ 0 := fun h =>
          Nat.not_dvd_of_pos_of_lt hpos' (by omega) ((CharP.cast_eq_zero_iff K 2130706433 _).mp h)
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hNz) hcast hc
    omega
  -- Pick k ∈ Fin 6 where W_poly := D * (N' D - N D') doesn't vanish
  let W_poly : Polynomial K := D * (N.derivative * D - N * D.derivative)
  have hWp_ne : W_poly ≠ 0 := mul_ne_zero hD_ne' hW_ne
  have hWp_deg : W_poly.natDegree ≤ 5 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (N.derivative * D).natDegree ≤ 3 :=
      (Polynomial.natDegree_mul_le).trans (by
        have := Polynomial.natDegree_derivative_le (p := N); omega)
    have h2 : (N * D.derivative).natDegree ≤ 3 :=
      (Polynomial.natDegree_mul_le).trans (by
        have := Polynomial.natDegree_derivative_le (p := D); omega)
    have h3 : (N.derivative * D - N * D.derivative).natDegree ≤ 3 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
    omega
  have hex_k : ∃ k : Fin 6, W_poly.eval (k.val : K) ≠ 0 := by
    by_contra! hall
    have hinj : Function.Injective (fun k : Fin 6 => (k.val : K)) := by
      intro i j hij
      apply Fin.ext
      have hsub : (((i.val : ℤ) - (j.val : ℤ) : ℤ) : K) = 0 := by
        push_cast; exact sub_eq_zero.mpr hij
      have hdvd : (2130706433 : ℤ) ∣ (i.val : ℤ) - (j.val : ℤ) :=
        (CharP.intCast_eq_zero_iff K 2130706433 _).mp hsub
      omega
    have hcard := Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (s := Finset.univ)
      hWp_ne hinj.injOn (fun k _ => hall k)
    simp at hcard
    omega
  obtain ⟨k0, hk0⟩ := hex_k
  let a₀ : K := (k0.val : K)
  have hDa0 : D.eval a₀ ≠ 0 := left_ne_zero_of_mul (by simpa [W_poly] using hk0)
  have hWa0 : (N.derivative * D - N * D.derivative).eval a₀ ≠ 0 :=
    right_ne_zero_of_mul (by simpa [W_poly] using hk0)
  let z' : Φ := (z - algebraMap K Φ a₀)⁻¹
  have hza0_ne : z - algebraMap K Φ a₀ ≠ 0 := by
    intro h0
    have heq : z = algebraMap K Φ a₀ := sub_eq_zero.mp h0
    exact hz_tr (heq ▸ isAlgebraic_algebraMap a₀)
  have hz'_ne : z' ≠ 0 := inv_ne_zero hza0_ne
  have hz'_D : D₀ z' = 0 := by
    rw [Derivation.leibniz_inv, map_sub, hz_D]
    have ha0_D : D₀ (algebraMap K Φ a₀) = 0 := by
      rw [show algebraMap K Φ a₀ = (k0.val : ℤ) • (1 : Φ) by simp [a₀],
        map_zsmul, Derivation.map_one_eq_zero, smul_zero]
    simp [ha0_D]
  have hz'_top : IntermediateField.adjoin K ({z'} : Set Φ) = ⊤ := by
    rw [eq_top_iff, ← hz_top, IntermediateField.adjoin_simple_le_iff]
    have hz_eq : z = z'⁻¹ + algebraMap K Φ a₀ := by simp [z']
    rw [hz_eq]
    exact add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self K z'))
      (IntermediateField.algebraMap_mem _ a₀)
  have hz'_tr : Transcendental K z' := by
    intro halg
    have hfin : Module.Finite K ↥(IntermediateField.adjoin K ({z'} : Set Φ)) :=
      IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have hfinΦ : Module.Finite K Φ :=
      Module.Finite.equiv ((IntermediateField.equivOfEq hz'_top).trans IntermediateField.topEquiv).toLinearEquiv
    exact hz_tr ((Algebra.IsIntegral.of_finite K Φ).isIntegral z).isAlgebraic
  -- Define shifted polynomials D₀_p = taylor a₀ D, N₀ = taylor a₀ N - C d * D₀_p
  let d : K := N.eval a₀ / D.eval a₀
  let D₀_p : Polynomial K := Polynomial.taylor a₀ D
  let N₀ : Polynomial K := Polynomial.taylor a₀ N - Polynomial.C d * D₀_p
  have hD0_deg : D₀_p.natDegree ≤ 2 := by rw [Polynomial.natDegree_taylor]; exact hD_le
  have hN0_deg : N₀.natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      (by rw [Polynomial.natDegree_taylor]; exact hN_le)
      ((Polynomial.natDegree_C_mul_le _ _).trans hD0_deg))
  have hD0_c0 : D₀_p.coeff 0 = D.eval a₀ := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.taylor_eval, zero_add]
  have hN0_c0 : N₀.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.taylor_eval, Polynomial.taylor_eval, zero_add]
    simp only [d]; field_simp [hDa0]; ring
  have hN0_c1 : N₀.coeff 1 ≠ 0 := by
    have h1 : (Polynomial.taylor a₀ N).coeff 1 = N.derivative.eval a₀ := by
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_one]
    have h2 : D₀_p.coeff 1 = D.derivative.eval a₀ := by
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_one]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, h1, h2]
    intro h0
    apply hWa0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    have h3 : D.eval a₀ * (N.derivative.eval a₀ - d * D.derivative.eval a₀) = 0 := by
      rw [h0, mul_zero]
    simp only [d] at h3
    have h4 : D.eval a₀ * (N.derivative.eval a₀ - N.eval a₀ / D.eval a₀ * D.derivative.eval a₀) =
        N.derivative.eval a₀ * D.eval a₀ - N.eval a₀ * D.derivative.eval a₀ := by
      field_simp [hDa0]
    exact h4 ▸ h3
  have hcop_0 : IsCoprime N₀ D₀_p := by
    obtain ⟨u, w, huw⟩ := hcop_ND
    have htay : Polynomial.taylor a₀ u * Polynomial.taylor a₀ N +
        Polynomial.taylor a₀ w * D₀_p = 1 := by
      have h := congrArg (Polynomial.taylorAlgHom a₀) huw
      simpa only [D₀_p, map_add, map_mul, map_one, Polynomial.taylorAlgHom_apply] using h
    refine ⟨Polynomial.taylor a₀ u, Polynomial.taylor a₀ w + Polynomial.taylor a₀ u * Polynomial.C d, ?_⟩
    calc Polynomial.taylor a₀ u * (Polynomial.taylor a₀ N - Polynomial.C d * D₀_p) +
         (Polynomial.taylor a₀ w + Polynomial.taylor a₀ u * Polynomial.C d) * D₀_p
        = Polynomial.taylor a₀ u * Polynomial.taylor a₀ N + Polynomial.taylor a₀ w * D₀_p := by ring
      _ = 1 := htay
  let ctop : K := D.eval a₀
  have hctop : ctop ≠ 0 := hDa0
  let q₁ : K := D₀_p.coeff 1 / ctop
  let q₀ : K := D₀_p.coeff 2 / ctop
  let r₁ : K := N₀.coeff 1 / ctop
  let r₀ : K := N₀.coeff 2 / ctop
  have hr₁_ne : r₁ ≠ 0 := div_ne_zero hN0_c1 hDa0
  let Q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  let R : Polynomial K := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
  have hQ_rev : Polynomial.C ctop * Q = rev2 D₀_p := by
    simp only [Q, rev2, hD0_c0, q₁, q₀]
    ext i
    match i with
    | 0 => simp [mul_div_cancel₀ _ hctop]
    | 1 => simp [mul_div_cancel₀ _ hctop]
    | 2 => simp [ctop]
    | n + 3 => simp [Polynomial.coeff_X_pow]
  have hR_rev : Polynomial.C ctop * R = rev2 N₀ := by
    simp only [R, rev2, hN0_c0, r₁, r₀, map_zero, zero_mul, zero_add]
    ext i
    match i with
    | 0 => simp [mul_div_cancel₀ _ hctop]
    | 1 => simp [mul_div_cancel₀ _ hctop]
    | n + 2 => simp
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial K => p.coeff 2) h0
    simp [Q] at this
  have hQz'_ne : Polynomial.aeval z' Q ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hz'_tr)).mpr hQ_ne
  have hcop_RQ : IsCoprime R Q := by
    have hQev : Q.eval (-r₀ / r₁) ≠ 0 := by
      intro h0
      by_cases hr0 : r₀ = 0
      · rw [hr0, neg_zero, zero_div] at h0
        have hq0 : q₀ = 0 := by simpa [Q] using h0
        have hD2 : D₀_p.coeff 2 = 0 := (div_eq_zero_iff.mp hq0).resolve_right hctop
        have hN2 : N₀.coeff 2 = 0 := (div_eq_zero_iff.mp hr0).resolve_right hctop
        have hD1 : D.natDegree ≤ 1 := by
          rw [← Polynomial.natDegree_taylor (r := a₀) D]
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
          rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hgt
          · exact hD2
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
              change D₀_p.natDegree < n; omega)
        have hN1 : N.natDegree ≤ 1 := by
          rw [← Polynomial.natDegree_taylor (r := a₀) N]
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
          rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hgt
          · have h1 : N₀.coeff 2 = (Polynomial.taylor a₀ N).coeff 2 - d * D₀_p.coeff 2 := by
              simp [N₀]
            rw [hN2, hD2, mul_zero, sub_zero] at h1
            exact h1.symm
          · have hlt : (Polynomial.taylor a₀ N).natDegree < n := by
              rw [Polynomial.natDegree_taylor]; omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        omega
      · let u : K := -r₁ / r₀
        have hu_ne : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr hr₁_ne) hr0
        have hu_inv : u⁻¹ = -r₀ / r₁ := by simp only [u]; field_simp [hr₁_ne, hr0]
        have hD_u : D₀_p.eval u = 0 := by
          have hrev := rev2_eval hD0_deg (inv_ne_zero hu_ne)
          rw [inv_inv, ← hQ_rev, Polynomial.eval_mul, Polynomial.eval_C, hu_inv, h0, mul_zero] at hrev
          exact (mul_eq_zero.mp hrev.symm).resolve_left (pow_ne_zero 2 (hu_inv ▸ inv_ne_zero hu_ne))
        have hN_u : N₀.eval u = 0 := by
          have hrev := rev2_eval hN0_deg (inv_ne_zero hu_ne)
          have hRev0 : R.eval (-r₀ / r₁) = 0 := by
            simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            field_simp [hr₁_ne]; ring
          rw [inv_inv, ← hR_rev, Polynomial.eval_mul, Polynomial.eval_C, hu_inv, hRev0, mul_zero] at hrev
          exact (mul_eq_zero.mp hrev.symm).resolve_left (pow_ne_zero 2 (hu_inv ▸ inv_ne_zero hu_ne))
        obtain ⟨A, B', hAB⟩ := hcop_0
        have hev := congrArg (Polynomial.eval u) hAB
        simp [hN_u, hD_u] at hev
    exact isCoprime_linear_of_eval_ne_zero hr₁_ne hQev
  have hv_eq : Plane.axis φ 2 = algebraMap K Φ d + Polynomial.aeval z' R / Polynomial.aeval z' Q := by
    have hctop_ne : algebraMap K Φ ctop ≠ 0 := (map_ne_zero_iff _ (algebraMap K Φ).injective).mpr hctop
    have hDz : Polynomial.aeval z D ≠ 0 :=
      (map_ne_zero_iff _ (transcendental_iff_injective.mp hz_tr)).mpr hD_ne'
    have hD_eval : Polynomial.aeval z' (rev2 D₀_p) = z' ^ 2 * Polynomial.aeval z D := by
      rw [rev2_aeval hD0_deg hz'_ne, inv_inv]
      exact congrArg (z' ^ 2 * ·) (aeval_taylor_sub z a₀ D)
    have hN_eval : Polynomial.aeval z' (rev2 N₀) =
        z' ^ 2 * (Polynomial.aeval z N - algebraMap K Φ d * Polynomial.aeval z D) := by
      rw [rev2_aeval hN0_deg hz'_ne, inv_inv]
      congr 1
      simp only [N₀, D₀_p, map_sub, map_mul, Polynomial.aeval_C, aeval_taylor_sub]
    have hRQ : Polynomial.aeval z' R / Polynomial.aeval z' Q =
        Polynomial.aeval z N / Polynomial.aeval z D - algebraMap K Φ d := by
      have hQ1 : algebraMap K Φ ctop * Polynomial.aeval z' Q = z' ^ 2 * Polynomial.aeval z D := by
        rw [← hD_eval, ← hQ_rev, map_mul, Polynomial.aeval_C]
      have hR1 : algebraMap K Φ ctop * Polynomial.aeval z' R =
          z' ^ 2 * (Polynomial.aeval z N - algebraMap K Φ d * Polynomial.aeval z D) := by
        rw [← hN_eval, ← hR_rev, map_mul, Polynomial.aeval_C]
      exact frac_sub_eq hctop_ne hQz'_ne hDz hQ1 hR1
    rw [hv_ND, hRQ]; ring
  exact ⟨D₀, hFlow, z', d, q₁, q₀, r₁, r₀, hz'_D, hz'_tr, hz'_top, hr₁_ne, hcop_RQ, hQz'_ne, hv_eq⟩

end PartC_Mobius

section PartD_Derivations
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]

/-- Derivations `T_R2`, `∂y_R2`, `∂x_R2` on `R2 E = E[X 0, X 1]`. -/
def T_R2 (d₀ : Derivation ℤ E E) : Derivation ℤ (R2 E) (R2 E) :=
  dr d₀ 1 ![MvPolynomial.X 1, 0]

def dy_R2 (E : Type) [Field E] : Derivation ℤ (R2 E) (R2 E) :=
  (pderiv (R := E) (σ := Fin 2) 1).restrictScalars ℤ

def dx_R2 (E : Type) [Field E] : Derivation ℤ (R2 E) (R2 E) :=
  (pderiv (R := E) (σ := Fin 2) 0).restrictScalars ℤ

theorem T_R2_C (d₀ : Derivation ℤ E E) (e : E) : T_R2 d₀ (MvPolynomial.C e) = MvPolynomial.C (d₀ e) := by
  simp [T_R2, dr_C]

theorem T_R2_X0 (d₀ : Derivation ℤ E E) : T_R2 d₀ (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [T_R2, dr_X]

theorem T_R2_X1 (d₀ : Derivation ℤ E E) : T_R2 d₀ (MvPolynomial.X 1) = 0 := by
  simp [T_R2, dr_X]

theorem dy_R2_comm_T_R2 (d₀ : Derivation ℤ E E) (p : R2 E) :
    dy_R2 E (T_R2 d₀ p) - T_R2 d₀ (dy_R2 E p) = dx_R2 E p := by
  induction p using MvPolynomial.induction_on with
  | C e => simp [T_R2_C, dy_R2, dx_R2]
  | add p q hp hq =>
    simp only [map_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    have hX : dy_R2 E (T_R2 d₀ (MvPolynomial.X i)) - T_R2 d₀ (dy_R2 E (MvPolynomial.X i)) =
        dx_R2 E (MvPolynomial.X i) := by
      fin_cases i
      · simp [T_R2_X0, dy_R2, dx_R2, pderiv_X]
      · simp [T_R2_X1, dy_R2, dx_R2, pderiv_X]
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    linear_combination MvPolynomial.X i * hp + p * hX

theorem dy_R2_comm_dx_R2 (p : R2 E) :
    dy_R2 E (dx_R2 E p) = dx_R2 E (dy_R2 E p) := by
  induction p using MvPolynomial.induction_on with
  | C e => simp [dy_R2, dx_R2]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : dy_R2 E (dx_R2 E (MvPolynomial.X i)) = dx_R2 E (dy_R2 E (MvPolynomial.X i)) := by
      fin_cases i <;> simp [dy_R2, dx_R2, pderiv_X]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp, hX]
    ring

/-- Package the three extended derivations `T_K`, `∂_K`, `∂x_K` on `K = Plane.base φ 2`. -/
structure BaseDerivs (φ : MvPolynomial Coord E →ₐ[E] Φ) (d₀ : Derivation ℤ E E)
    (D₀ : Derivation ℤ Φ Φ) where
  T : Derivation ℤ ↥(Plane.base φ 2) ↥(Plane.base φ 2)
  dy : Derivation ℤ ↥(Plane.base φ 2) ↥(Plane.base φ 2)
  dx : Derivation ℤ ↥(Plane.base φ 2) ↥(Plane.base φ 2)
  T_map : ∀ p : R2 E, T (baseMap2 φ p) = baseMap2 φ (T_R2 d₀ p)
  dy_map : ∀ p : R2 E, dy (baseMap2 φ p) = baseMap2 φ (dy_R2 E p)
  dx_map : ∀ p : R2 E, dx (baseMap2 φ p) = baseMap2 φ (dx_R2 E p)
  D_base : ∀ a : ↥(Plane.base φ 2),
    D₀ (algebraMap ↥(Plane.base φ 2) Φ a) =
      algebraMap ↥(Plane.base φ 2) Φ (T a) +
        Plane.axis φ 2 * algebraMap ↥(Plane.base φ 2) Φ (dy a)
  comm_dy_T : ∀ a : ↥(Plane.base φ 2), dy (T a) - T (dy a) = dx a
  comm_dy_dx : ∀ a : ↥(Plane.base φ 2), dy (dx a) = dx (dy a)

theorem mk_baseDerivs
    {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
    {d₀ : Derivation ℤ E E} {D₀ : Derivation ℤ Φ Φ}
    (hp : Banner.principal φ H) (hn : φ (pderiv 3 H) ≠ 0)
    (hFlow : Plane.Flow φ d₀ D₀) :
    Nonempty (BaseDerivs φ d₀ D₀) := by
  have hinj := baseMap2_injective hp hn
  have hfrac := baseMap2_fractions φ
  have hker : RingHom.ker (baseMap2 φ).toRingHom = ⊥ := by
    ext p; rw [RingHom.mem_ker, Ideal.mem_bot]
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  have htan (D : Derivation ℤ (R2 E) (R2 E)) : Tangent D (RingHom.ker (baseMap2 φ).toRingHom) := by
    rw [hker]; intro p hp0; rw [Ideal.mem_bot.mp hp0, map_zero]; exact Ideal.zero_mem _
  obtain ⟨T_K, hT_map0⟩ := hfrac.extend (htan (T_R2 d₀))
  obtain ⟨dy_K, hdy_map0⟩ := hfrac.extend (htan (dy_R2 E))
  obtain ⟨dx_K, hdx_map0⟩ := hfrac.extend (htan (dx_R2 E))
  have hT_map (p : R2 E) : T_K (baseMap2 φ p) = baseMap2 φ (T_R2 d₀ p) := hT_map0 p
  have hdy_map (p : R2 E) : dy_K (baseMap2 φ p) = baseMap2 φ (dy_R2 E p) := hdy_map0 p
  have hdx_map (p : R2 E) : dx_K (baseMap2 φ p) = baseMap2 φ (dx_R2 E p) := hdx_map0 p
  have hD_map : ∀ p : R2 E,
      D₀ (algebraMap ↥(Plane.base φ 2) Φ (baseMap2 φ p)) =
        algebraMap ↥(Plane.base φ 2) Φ (T_K (baseMap2 φ p)) +
          Plane.axis φ 2 * algebraMap ↥(Plane.base φ 2) Φ (dy_K (baseMap2 φ p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C e =>
      rw [hT_map, hdy_map, T_R2_C]
      have hdy0 : dy_R2 E (MvPolynomial.C e) = 0 := by simp [dy_R2]
      rw [hdy0, map_zero, map_zero, mul_zero, add_zero]
      change D₀ (baseMap2 φ (MvPolynomial.C e) : Φ) = (baseMap2 φ (MvPolynomial.C (d₀ e)) : Φ)
      rw [baseMap2_val, baseMap2_val, emb2, rename_C, rename_C, ← MvPolynomial.algebraMap_eq,
        φ.commutes, φ.commutes]
      exact hFlow.start e
    | add p q hp' hq' =>
      simp only [map_add] at hp' hq' ⊢
      linear_combination hp' + hq'
    | mul_X p i hp' =>
      have hXi : D₀ (algebraMap ↥(Plane.base φ 2) Φ (baseMap2 φ (MvPolynomial.X i))) =
          algebraMap ↥(Plane.base φ 2) Φ (T_K (baseMap2 φ (MvPolynomial.X i))) +
            Plane.axis φ 2 * algebraMap ↥(Plane.base φ 2) Φ (dy_K (baseMap2 φ (MvPolynomial.X i))) := by
        rw [hT_map, hdy_map]
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · rw [T_R2_X0]
          have hdy0 : dy_R2 E (MvPolynomial.X 0) = 0 := by simp [dy_R2, pderiv_X]
          rw [hdy0, map_zero, map_zero, mul_zero, add_zero]
          change D₀ (baseMap2 φ (MvPolynomial.X 0) : Φ) = (baseMap2 φ (MvPolynomial.X 1) : Φ)
          rw [baseMap2_val, baseMap2_val, emb2_X0, emb2_X1]
          exact hFlow.next 0 (by decide)
        · rw [T_R2_X1]
          have hdy1 : dy_R2 E (MvPolynomial.X 1) = 1 := by simp [dy_R2, pderiv_X]
          rw [hdy1, map_zero, map_zero, zero_add, map_one, map_one, mul_one]
          change D₀ (baseMap2 φ (MvPolynomial.X 1) : Φ) = Plane.axis φ 2
          rw [baseMap2_val, emb2_X1]
          exact hFlow.next 1 (by decide)
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
      linear_combination (algebraMap ↥(Plane.base φ 2) Φ (baseMap2 φ (MvPolynomial.X i))) * hp' +
        (algebraMap ↥(Plane.base φ 2) Φ (baseMap2 φ p)) * hXi
  have hD_base : ∀ a : ↥(Plane.base φ 2),
      D₀ (algebraMap ↥(Plane.base φ 2) Φ a) =
        algebraMap ↥(Plane.base φ 2) Φ (T_K a) +
          Plane.axis φ 2 * algebraMap ↥(Plane.base φ 2) Φ (dy_K a) := by
    intro a
    obtain ⟨p, q, hq, he⟩ := hfrac a
    change baseMap2 φ q ≠ 0 at hq
    change baseMap2 φ p = a * baseMap2 φ q at he
    have hqΦ : algebraMap ↥(Plane.base φ 2) Φ (baseMap2 φ q) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap _ Φ).injective).mpr hq
    have h1 := hD_map p
    have h2 := hD_map q
    have hT := congrArg T_K he
    have hdy := congrArg dy_K he
    have hD := congrArg (fun x => D₀ (algebraMap ↥(Plane.base φ 2) Φ x)) he
    simp only [map_mul, Derivation.leibniz, smul_eq_mul] at hT hdy hD
    rw [h1, h2] at hD
    apply mul_left_cancel₀ hqΦ
    have hT' := congrArg (algebraMap ↥(Plane.base φ 2) Φ) hT
    have hdy' := congrArg (algebraMap ↥(Plane.base φ 2) Φ) hdy
    simp only [map_add, map_mul] at hT' hdy'
    linear_combination hD.symm + hT' + Plane.axis φ 2 * hdy'
  have hcomm_eq (δ₁ δ₂ : Derivation ℤ ↥(Plane.base φ 2) ↥(Plane.base φ 2))
      (heq : ∀ p : R2 E, δ₁ (baseMap2 φ p) = δ₂ (baseMap2 φ p)) :
      ∀ a, δ₁ a = δ₂ a := by
    intro a
    obtain ⟨p, q, hq, he⟩ := hfrac a
    change baseMap2 φ q ≠ 0 at hq
    change baseMap2 φ p = a * baseMap2 φ q at he
    have h1 := congrArg δ₁ he
    have h2 := congrArg δ₂ he
    simp only [Derivation.leibniz, smul_eq_mul, heq p, heq q] at h1 h2
    apply mul_left_cancel₀ hq
    linear_combination h1.symm + h2
  have hcomm1 : ∀ a, dy_K (T_K a) - T_K (dy_K a) = dx_K a := by
    have h := hcomm_eq ⁅dy_K, T_K⁆ dx_K fun p => by
      rw [Derivation.commutator_apply, hT_map, hdy_map, hdy_map, hT_map, hdx_map, ← map_sub,
        dy_R2_comm_T_R2]
    intro a; exact h a
  have hcomm2 : ∀ a, dy_K (dx_K a) = dx_K (dy_K a) := by
    have h := hcomm_eq ⁅dy_K, dx_K⁆ 0 fun p => by
      rw [Derivation.commutator_apply, hdx_map, hdy_map, hdy_map, hdx_map, dy_R2_comm_dx_R2,
        sub_self]
      rfl
    intro a; exact sub_eq_zero.mp (h a)
  exact ⟨⟨T_K, dy_K, dx_K, hT_map, hdy_map, hdx_map, hD_base, hcomm1, hcomm2⟩⟩

namespace BaseDerivs
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {d₀ : Derivation ℤ E E} {D₀ : Derivation ℤ Φ Φ}
  (bd : BaseDerivs φ d₀ D₀)

/-- Action of `D₀` on `Polynomial.aeval (axis φ 2) A` for `A : Polynomial K`. -/
theorem D_aeval_v (hFlow : Plane.Flow φ d₀ D₀) (A : Polynomial ↥(Plane.base φ 2)) :
    D₀ (Polynomial.aeval (Plane.axis φ 2) A) =
      Polynomial.aeval (Plane.axis φ 2) (coeffDer bd.T A + Polynomial.X * coeffDer bd.dy A) +
        Plane.axis φ 3 * Polynomial.aeval (Plane.axis φ 2) A.derivative := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add] at hp hq ⊢
    linear_combination hp + hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hCT : coeffDer bd.T (Polynomial.C a * Polynomial.X ^ n) =
        Polynomial.C (bd.T a) * Polynomial.X ^ n := by
      ext i; rw [coeffDer_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp
    have hCdy : coeffDer bd.dy (Polynomial.C a * Polynomial.X ^ n) =
        Polynomial.C (bd.dy a) * Polynomial.X ^ n := by
      ext i; rw [coeffDer_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp
    have h23 : D₀ (Plane.axis φ 2) = Plane.axis φ 3 := hFlow.next 2 (by decide)
    rw [hCT, hCdy, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    simp only [map_mul, map_add, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, bd.D_base,
      h23, map_natCast]
    ring

/-- Action of `D₀` on `Polynomial.aeval z' A` when `D₀ z' = 0`. -/
theorem D_aeval_z' {z' : Φ} (hz' : D₀ z' = 0) (A : Polynomial ↥(Plane.base φ 2)) :
    D₀ (Polynomial.aeval z' A) =
      Polynomial.aeval z' (coeffDer bd.T A) +
        Plane.axis φ 2 * Polynomial.aeval z' (coeffDer bd.dy A) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add] at hp hq ⊢
    linear_combination hp + hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hCT : coeffDer bd.T (Polynomial.C a * Polynomial.X ^ n) =
        Polynomial.C (bd.T a) * Polynomial.X ^ n := by
      ext i; rw [coeffDer_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp
    have hCdy : coeffDer bd.dy (Polynomial.C a * Polynomial.X ^ n) =
        Polynomial.C (bd.dy a) * Polynomial.X ^ n := by
      ext i; rw [coeffDer_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp
    rw [hCT, hCdy]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Derivation.leibniz, Derivation.leibniz_pow, hz', smul_eq_mul, nsmul_eq_mul, mul_zero,
      bd.D_base]
    ring

/-- The operator `Z_K A = C c_K * (coeffDer T A + X * coeffDer dy A) + M_K * A'` on `Polynomial K`. -/
def Z_op (c_K : ↥(Plane.base φ 2)) (M_K : Polynomial ↥(Plane.base φ 2))
    (A : Polynomial ↥(Plane.base φ 2)) : Polynomial ↥(Plane.base φ 2) :=
  Polynomial.C c_K * (coeffDer bd.T A + Polynomial.X * coeffDer bd.dy A) + M_K * A.derivative

theorem Z_op_mul (c_K : ↥(Plane.base φ 2)) (M_K A B : Polynomial ↥(Plane.base φ 2)) :
    bd.Z_op c_K M_K (A * B) = bd.Z_op c_K M_K A * B + A * bd.Z_op c_K M_K B := by
  unfold Z_op
  rw [Derivation.leibniz, Derivation.leibniz, Polynomial.derivative_mul]
  simp only [smul_eq_mul]
  ring

theorem Z_op_add (c_K : ↥(Plane.base φ 2)) (M_K A B : Polynomial ↥(Plane.base φ 2)) :
    bd.Z_op c_K M_K (A + B) = bd.Z_op c_K M_K A + bd.Z_op c_K M_K B := by
  unfold Z_op
  rw [map_add, map_add, Polynomial.derivative_add]
  ring

theorem toPolyR2_Z_op {c M P : MvPolynomial Coord E}
    (hac : active c 0) (_haM : active M 2) (haP : active P 2) :
    let c_K : ↥(Plane.base φ 2) := ⟨φ c, by
      rw [as_sum c, map_sum]
      refine (Plane.base φ 2).sum_mem fun ν hν => ?_
      have h2 : ν 2 = 0 := by
        by_contra h; exact absurd (hac 2 ((mem_vars_iff_mem_support 2).mpr
          ⟨ν, hν, Finsupp.mem_support_iff.mpr h⟩)) (by decide)
      have h3 : ν 3 = 0 := by
        by_contra h; exact absurd (hac 3 ((mem_vars_iff_mem_support 3).mpr
          ⟨ν, hν, Finsupp.mem_support_iff.mpr h⟩)) (by decide)
      exact Plane.base_coeff φ h2 h3 _⟩
    let M_K := (toPolyR2 E M).map (baseMap2 φ).toRingHom
    (toPolyR2 E (dr d₀ c ![c * MX 1, c * MX 2, M, 0] P)).map (baseMap2 φ).toRingHom =
      bd.Z_op c_K M_K ((toPolyR2 E P).map (baseMap2 φ).toRingHom) := by
  intro c_K M_K
  let Z_mv := dr d₀ c ![c * MX 1, c * MX 2, M, 0]
  let ψ : MvPolynomial Coord E →+* Polynomial ↥(Plane.base φ 2) :=
    (Polynomial.mapRingHom (baseMap2 φ).toRingHom).comp (toPolyR2 E).toRingHom
  have hc_ψ : ψ c = Polynomial.C c_K := by
    have h0 : (toPolyR2 E c).natDegree = 0 := by
      have hidx : weightedTotalDegree Fin.val c = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [cap_equiv]; intro ν hν
        rw [Finsupp.weight_eq_sum, Fin.sum_univ_four]
        have hz (j : Coord) (hj : j ≠ 0) : ν j = 0 := by
          by_contra h; exact absurd (hac j ((mem_vars_iff_mem_support j).mpr
            ⟨ν, hν, Finsupp.mem_support_iff.mpr h⟩)) (by omega)
        simp [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide)]
      exact Nat.eq_zero_of_le_zero ((toPolyR2_natDegree_le (hac.weaken (by decide)) hidx.le))
    have hc_C := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hval : baseMap2 φ ((toPolyR2 E c).coeff 0) = c_K := by
      apply Subtype.ext
      rw [baseMap2_val, ← fromPolyR2_C, ← hc_C, fromPolyR2_toPolyR2 (hac.weaken (by decide))]
    change (toPolyR2 E c).map (baseMap2 φ).toRingHom = Polynomial.C c_K
    rw [hc_C, Polynomial.map_C]
    exact congrArg Polynomial.C hval
  have hM_ψ : ψ M = M_K := rfl
  -- Check by induction on `fromPolyR2 E f` where `f = toPolyR2 E P`
  suffices hmain : ∀ f : Polynomial (R2 E),
      ψ (Z_mv (fromPolyR2 E f)) = bd.Z_op c_K M_K (ψ (fromPolyR2 E f)) by
    have h := hmain (toPolyR2 E P)
    rw [fromPolyR2_toPolyR2 haP] at h
    exact h
  intro f
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, bd.Z_op_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fromPolyR2_C, fromPolyR2_X]
    have hX2 : ψ (Z_mv (MX 2)) = bd.Z_op c_K M_K (ψ (MX 2)) := by
      have h1 : Z_mv (MX 2) = M := by simp [Z_mv, dr_X]
      have h2 : ψ (MX 2) = Polynomial.X := by simp [ψ, toPolyR2]
      rw [h1, h2, hM_ψ, Z_op]
      have hXT : coeffDer bd.T (Polynomial.X : Polynomial ↥(Plane.base φ 2)) = 0 := by
        ext i; rw [coeffDer_coeff, Polynomial.coeff_X]; split_ifs <;> simp
      have hXdy : coeffDer bd.dy (Polynomial.X : Polynomial ↥(Plane.base φ 2)) = 0 := by
        ext i; rw [coeffDer_coeff, Polynomial.coeff_X]; split_ifs <;> simp
      rw [hXT, hXdy, mul_zero, add_zero, mul_zero, zero_add, Polynomial.derivative_X, mul_one]
    have hemb : ∀ q : R2 E, ψ (Z_mv (emb2 E q)) = bd.Z_op c_K M_K (ψ (emb2 E q)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C e =>
        have h1 : emb2 E (MvPolynomial.C e) = MvPolynomial.C e := by simp [emb2]
        rw [h1]
        have h2 : Z_mv (MvPolynomial.C e) = c * MvPolynomial.C (d₀ e) := by simp [Z_mv, dr_C]
        rw [h2, map_mul, hc_ψ]
        have hCe (x : E) : ψ (MvPolynomial.C x) = Polynomial.C (baseMap2 φ (MvPolynomial.C x)) := by
          simp [ψ, toPolyR2, baseMap2]
        rw [hCe e, hCe (d₀ e), Z_op, coeffDer_C, coeffDer_C, Polynomial.derivative_C,
          mul_zero, add_zero, bd.T_map, bd.dy_map, T_R2_C]
        have hdy0 : dy_R2 E (MvPolynomial.C e) = 0 := by simp [dy_R2]
        rw [hdy0, map_zero, map_zero, mul_zero, add_zero]
      | add p q hp' hq' =>
        simp only [map_add, bd.Z_op_add, hp', hq']
      | mul_X p i hp' =>
        have hXi : ψ (Z_mv (emb2 E (MvPolynomial.X i))) =
            bd.Z_op c_K M_K (ψ (emb2 E (MvPolynomial.X i))) := by
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
          · rw [emb2_X0]
            have h1 : Z_mv (MX 0) = c * MX 1 := by simp [Z_mv, dr_X]
            have h2 : ψ (MX 0) = Polynomial.C (baseMap2 φ (MvPolynomial.X 0)) := by simp [ψ, toPolyR2]
            have h3 : ψ (MX 1) = Polynomial.C (baseMap2 φ (MvPolynomial.X 1)) := by simp [ψ, toPolyR2]
            rw [h1, map_mul, hc_ψ, h2, h3, Z_op, coeffDer_C, coeffDer_C, Polynomial.derivative_C,
              mul_zero, add_zero, bd.T_map, bd.dy_map, T_R2_X0]
            have hdy0 : dy_R2 E (MvPolynomial.X 0) = 0 := by simp [dy_R2, pderiv_X]
            rw [hdy0, map_zero, map_zero, mul_zero, add_zero]
          · rw [emb2_X1]
            have h1 : Z_mv (MX 1) = c * MX 2 := by simp [Z_mv, dr_X]
            have h2 : ψ (MX 1) = Polynomial.C (baseMap2 φ (MvPolynomial.X 1)) := by simp [ψ, toPolyR2]
            have h3 : ψ (MX 2) = Polynomial.X := by simp [ψ, toPolyR2]
            rw [h1, map_mul, hc_ψ, h2, h3, Z_op, coeffDer_C, coeffDer_C, Polynomial.derivative_C,
              mul_zero, add_zero, bd.T_map, bd.dy_map, T_R2_X1]
            have hdy1 : dy_R2 E (MvPolynomial.X 1) = 1 := by simp [dy_R2, pderiv_X]
            rw [hdy1, map_zero, map_zero, zero_add, map_one, map_one, mul_one]
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, bd.Z_op_mul, hp', hXi]
        ring
    have hpow : ψ (Z_mv (MX 2 ^ n)) = bd.Z_op c_K M_K (ψ (MX 2 ^ n)) := by
      induction n with
      | zero =>
        rw [pow_zero, Derivation.map_one_eq_zero, map_zero, map_one, Z_op]
        simp
      | succ k ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          map_mul, ih, hX2, bd.Z_op_mul]
        ring
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      hemb a, hpow, bd.Z_op_mul]
    ring

end BaseDerivs
end PartD_Derivations

section PartE_BranchAndTangency

section UFDHelpers
variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

private theorem dvd_coeff_iff_C_dvd {r : R} {p : Polynomial R} :
    Polynomial.C r ∣ p ↔ ∀ i, r ∣ p.coeff i := by
  constructor
  · rintro ⟨q, rfl⟩ i; rw [Polynomial.coeff_C_mul]; exact dvd_mul_right r _
  · intro h
    choose g hg using h
    refine ⟨∑ i ∈ p.support, Polynomial.monomial i (g i), ?_⟩
    ext i
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single i]
      · simp [Polynomial.coeff_monomial, ← hg i]
      · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
      · intro hnot; exact (hnot hi).elim
    · rw [Finset.sum_eq_zero (fun j hj => by
        simp [Polynomial.coeff_monomial, show j ≠ i from fun he => hi (he ▸ hj)]), mul_zero]
      exact Polynomial.notMem_support_iff.mp hi

/-- Every nonzero polynomial over a UFD factors as `C c * p` with `p.IsPrimitive`. -/
theorem exists_primitive_of_ufd {f : Polynomial R} (hf : f ≠ 0) :
    ∃ (c : R) (p : Polynomial R), c ≠ 0 ∧ p.IsPrimitive ∧ f = Polynomial.C c * p := by
  have hmain : ∀ a : R, ∀ f : Polynomial R, f ≠ 0 → f.leadingCoeff = a →
      ∃ (c : R) (p : Polynomial R), c ≠ 0 ∧ p.IsPrimitive ∧ f = Polynomial.C c * p := by
    intro a
    refine (⟨(inferInstance : WfDvdMonoid R).1⟩ : WellFounded (DvdNotUnit (α := R))).induction
      (C := fun a => ∀ f : Polynomial R, f ≠ 0 → f.leadingCoeff = a →
        ∃ (c : R) (p : Polynomial R), c ≠ 0 ∧ p.IsPrimitive ∧ f = Polynomial.C c * p) a ?_
    intro a ih f hf hlc
    by_cases hprim : f.IsPrimitive
    · exact ⟨1, f, one_ne_zero, hprim, by simp⟩
    · rw [Polynomial.IsPrimitive] at hprim
      push_neg at hprim
      obtain ⟨r, hr_dvd, hr_nu⟩ := hprim
      have hr0 : r ≠ 0 := fun h0 => hf (by
        obtain ⟨q, hq⟩ := hr_dvd; rw [h0, map_zero, zero_mul] at hq; exact hq)
      obtain ⟨π, hπ_irr, hπr⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr0
      have hπf : Polynomial.C π ∣ f := (map_dvd Polynomial.C hπr).trans hr_dvd
      obtain ⟨f₁, hf₁⟩ := hπf
      have hf₁_ne : f₁ ≠ 0 := fun h0 => hf (by rw [hf₁, h0, mul_zero])
      have hlc1 : f.leadingCoeff = π * f₁.leadingCoeff := by
        rw [hf₁, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hdvd_nu : DvdNotUnit f₁.leadingCoeff a := by
        refine ⟨Polynomial.leadingCoeff_ne_zero.mpr hf₁_ne, π, hπ_irr.not_isUnit, ?_⟩
        rw [← hlc, hlc1, mul_comm]
      obtain ⟨c₁, p, hc₁, hp, rfl⟩ := ih f₁.leadingCoeff hdvd_nu f₁ hf₁_ne rfl
      refine ⟨π * c₁, p, mul_ne_zero hπ_irr.ne_zero hc₁, hp, ?_⟩
      rw [hf₁, map_mul, mul_assoc]
  exact hmain f.leadingCoeff f hf rfl

/-- Gauss's lemma over any UFD: the product of primitive polynomials is primitive. -/
theorem isPrimitive_mul_of_ufd {p q : Polynomial R}
    (hp : p.IsPrimitive) (hq : q.IsPrimitive) : (p * q).IsPrimitive := by
  intro r hr
  by_contra hnu
  have hr0 : r ≠ 0 := by
    intro h0
    have hp0 : p ≠ 0 := fun h => by
      have : IsUnit (0 : R) := hp 0 (by rw [h, map_zero])
      exact not_isUnit_zero this
    have hq0 : q ≠ 0 := fun h => by
      have : IsUnit (0 : R) := hq 0 (by rw [h, map_zero])
      exact not_isUnit_zero this
    obtain ⟨t, ht⟩ := hr
    rw [h0, map_zero, zero_mul] at ht
    exact mul_ne_zero hp0 hq0 ht
  obtain ⟨π, hπ_irr, hπr⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr0
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hπ_pq : ∀ k, π ∣ (p * q).coeff k := dvd_coeff_iff_C_dvd.mp ((map_dvd Polynomial.C hπr).trans hr)
  have hex_p : ∃ i, ¬ π ∣ p.coeff i := by
    by_contra! hall
    exact hπ_irr.not_isUnit (hp π (dvd_coeff_iff_C_dvd.mpr hall))
  have hex_q : ∃ j, ¬ π ∣ q.coeff j := by
    by_contra! hall
    exact hπ_irr.not_isUnit (hq π (dvd_coeff_iff_C_dvd.mpr hall))
  let i := Nat.find hex_p
  let j := Nat.find hex_q
  have hi : ¬ π ∣ p.coeff i := Nat.find_spec hex_p
  have hj : ¬ π ∣ q.coeff j := Nat.find_spec hex_q
  have hi_min : ∀ a < i, π ∣ p.coeff a := fun a ha => of_not_not (Nat.find_min hex_p ha)
  have hj_min : ∀ b < j, π ∣ q.coeff b := fun b hb => of_not_not (Nat.find_min hex_q hb)
  have hsum := hπ_pq (i + j)
  rw [Polynomial.coeff_mul] at hsum
  have hmem : (i, j) ∈ Finset.antidiagonal (i + j) := Finset.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hmem] at hsum
  have hrest : π ∣ ∑ x ∈ (Finset.antidiagonal (i + j)).erase (i, j), p.coeff x.1 * q.coeff x.2 := by
    refine Finset.dvd_sum fun x hx => ?_
    obtain ⟨hne, hadd⟩ := Finset.mem_erase.mp hx
    have hadd' : x.1 + x.2 = i + j := Finset.mem_antidiagonal.mp hadd
    rcases lt_or_ge x.1 i with hlt | hge
    · exact dvd_mul_of_dvd_left (hi_min x.1 hlt) _
    · have hlt2 : x.2 < j := by
        by_contra hge2
        have h1 : x.1 = i := by omega
        have h2 : x.2 = j := by omega
        exact hne (Prod.ext h1 h2)
      exact dvd_mul_of_dvd_right (hj_min x.2 hlt2) _
  have hprod : π ∣ p.coeff i * q.coeff j := (dvd_add_left hrest).mp hsum
  exact (hπ_prime.dvd_or_dvd hprod).elim hi hj

/-- Over a UFD, `C a * p = C b * q` with `p, q` primitive and `a ≠ 0` implies `b = a * u` for a unit `u`. -/
theorem unit_of_C_mul_eq_C_mul_of_isPrimitive {a b : R} {p q : Polynomial R}
    (hp : p.IsPrimitive) (hq : q.IsPrimitive) (ha : a ≠ 0)
    (heq : Polynomial.C a * p = Polynomial.C b * q) :
    ∃ u : Rˣ, b = a * (u : R) ∧ p = Polynomial.C (u : R) * q := by
  refine (⟨(inferInstance : WfDvdMonoid R).1⟩ : WellFounded (DvdNotUnit (α := R))).induction
    (C := fun a => ∀ (b : R), a ≠ 0 → Polynomial.C a * p = Polynomial.C b * q →
      ∃ u : Rˣ, b = a * (u : R) ∧ p = Polynomial.C (u : R) * q) a
    (fun a ih b ha heq => ?_) b ha heq
  by_cases hua : IsUnit a
  · obtain ⟨ua, rfl⟩ := hua
    have hp_eq : p = Polynomial.C (((ua⁻¹ : Rˣ) : R) * b) * q := by
      have h1 := congrArg (Polynomial.C ((ua⁻¹ : Rˣ) : R) * ·) heq
      simp only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h1
      exact h1
    have hu_val : IsUnit (((ua⁻¹ : Rˣ) : R) * b) := hp _ ⟨q, hp_eq⟩
    obtain ⟨u, hu⟩ := hu_val
    refine ⟨u, ?_, ?_⟩
    · have h1 := congrArg ((ua : R) * ·) hu.symm
      rw [← mul_assoc, Units.mul_inv, one_mul] at h1
      exact h1
    · rw [hp_eq, hu]
  · obtain ⟨π, hπ_irr, hπa⟩ := WfDvdMonoid.exists_irreducible_factor hua ha
    have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
    obtain ⟨a', rfl⟩ := hπa
    have ha' : a' ≠ 0 := right_ne_zero_of_mul ha
    have hπb : π ∣ b := by
      have hex : ∃ j, ¬ π ∣ q.coeff j := by
        by_contra! hall
        exact hπ_irr.not_isUnit (hq π (dvd_coeff_iff_C_dvd.mpr hall))
      obtain ⟨j, hj⟩ := hex
      have hc := congrArg (fun f : Polynomial R => f.coeff j) heq
      simp only [Polynomial.coeff_C_mul] at hc
      have hd : π ∣ b * q.coeff j := ⟨a' * p.coeff j, by rw [← hc]; ring⟩
      exact (hπ_prime.dvd_or_dvd hd).resolve_right hj
    obtain ⟨b', rfl⟩ := hπb
    have hCπ_ne : (Polynomial.C π : Polynomial R) ≠ 0 :=
      (map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr hπ_irr.ne_zero
    have heq' : Polynomial.C a' * p = Polynomial.C b' * q := by
      apply mul_left_cancel₀ hCπ_ne
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      exact heq
    have hdvd_nu : DvdNotUnit a' (π * a') := ⟨ha', π, hπ_irr.not_isUnit, mul_comm π a'⟩
    obtain ⟨u, hb', hp'⟩ := ih a' hdvd_nu b' ha' heq'
    exact ⟨u, by rw [hb']; ring, hp'⟩

/-- Clear denominators of a polynomial `f : Polynomial K` over a fraction ring map `ι : R →+* K`. -/
theorem clear_denom_poly {R K : Type} [CommRing R] [IsDomain R] [Field K] {ι : R →+* K}
    (hfrac : Fractions ι) (f : Polynomial K) :
    ∃ (s : R) (f₀ : Polynomial R), s ≠ 0 ∧ f₀.map ι = Polynomial.C (ι s) * f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨s₁, p₀, hs₁, hp₀⟩ := hp
    obtain ⟨s₂, q₀, hs₂, hq₀⟩ := hq
    refine ⟨s₁ * s₂, Polynomial.C s₂ * p₀ + Polynomial.C s₁ * q₀, mul_ne_zero hs₁ hs₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp₀, hq₀, map_mul]
    ring
  | monomial n a =>
    obtain ⟨num, den, hden_ne, he⟩ := hfrac a
    have hden0 : den ≠ 0 := fun h0 => hden_ne (by rw [h0, map_zero])
    refine ⟨den, Polynomial.monomial n num, hden0, ?_⟩
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, he, mul_comm a]

end UFDHelpers

section PolyBranchHelpers
variable {K : Type*} [Field K] [CharP K 2130706433]

private theorem two_ne_zero_K : (2 : K) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff K 2130706433 2).mp (by simpa using h)
  omega

private theorem homSub_X_sub_C (Q R : Polynomial K) (d : K) :
    homSub Q R d 1 (Polynomial.X - Polynomial.C d) = R := by
  unfold homSub
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_one, Polynomial.coeff_C_succ, zero_sub, sub_zero, map_neg, map_one,
    pow_zero, pow_one, one_mul, mul_one, Nat.sub_zero, Nat.sub_self]
  ring

private theorem homSub_quad_comp (Q R : Polynomial K) (d a b c : K) :
    homSub Q R d 2 ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
        Polynomial.C c).comp (Polynomial.X - Polynomial.C d)) =
      Polynomial.C a * R ^ 2 + Polynomial.C b * R * Q + Polynomial.C c * Q ^ 2 := by
  have hcomp : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).comp (Polynomial.X - Polynomial.C d) =
      Polynomial.C a * (Polynomial.X - Polynomial.C d) ^ 2 +
      Polynomial.C b * (Polynomial.X - Polynomial.C d) + Polynomial.C c := by
    simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.pow_comp]
  rw [hcomp, homSub_add, homSub_add, homSub_C]
  have hXdeg : (Polynomial.X - Polynomial.C d).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · simp
  have h2deg : ((Polynomial.X - Polynomial.C d) ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_pow_le).trans (by omega)
  have hterm1 : homSub Q R d 2 (Polynomial.C a * (Polynomial.X - Polynomial.C d) ^ 2) =
      Polynomial.C a * R ^ 2 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl,
      homSub_mul Q R d (by simp : (Polynomial.C a).natDegree ≤ 0) h2deg,
      homSub_C, pow_zero, mul_one, sq, show (2 : ℕ) = 1 + 1 from rfl,
      homSub_mul Q R d hXdeg hXdeg, homSub_X_sub_C, ← sq]
  have hterm2 : homSub Q R d 2 (Polynomial.C b * (Polynomial.X - Polynomial.C d)) =
      Polynomial.C b * R * Q := by
    have hdeg1 : (Polynomial.C b * (Polynomial.X - Polynomial.C d)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le b _).trans hXdeg
    rw [show (2 : ℕ) = 1 + 1 from rfl, homSub_shift Q R d hdeg1, pow_one,
      show (1 : ℕ) = 0 + 1 from rfl,
      homSub_mul Q R d (by simp : (Polynomial.C b).natDegree ≤ 0) hXdeg,
      homSub_C, pow_zero, mul_one, homSub_X_sub_C]
    ring
  rw [hterm1, hterm2]

private theorem resultant_ne_zero {q₁ q₀ r₁ r₀ : K} (hr₁ : r₁ ≠ 0)
    (hcop : IsCoprime (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)
      (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀)) :
    r₀ ^ 2 - r₁ * r₀ * q₁ + r₁ ^ 2 * q₀ ≠ 0 := by
  let Q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  let R : Polynomial K := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
  have hRev : R.eval (-r₀ / r₁) = 0 := by
    simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hr₁]; ring
  have hQev : Q.eval (-r₀ / r₁) ≠ 0 := by
    intro h0
    obtain ⟨u, w, huw⟩ := hcop
    have hev := congrArg (Polynomial.eval (-r₀ / r₁)) huw
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one] at hev
    change u.eval (-r₀ / r₁) * R.eval (-r₀ / r₁) + w.eval (-r₀ / r₁) * Q.eval (-r₀ / r₁) = 1 at hev
    rw [hRev, h0, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hid : r₁ ^ 2 * Q.eval (-r₀ / r₁) = r₀ ^ 2 - r₁ * r₀ * q₁ + r₁ ^ 2 * q₀ := by
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hr₁]; ring
  rw [← hid]
  exact mul_ne_zero (pow_ne_zero 2 hr₁) hQev

private theorem squarefree_of_isCoprime_deriv {P : Polynomial K}
    (hcop : IsCoprime P P.derivative) : Squarefree P := by
  intro x hx
  obtain ⟨q, hq⟩ := hx
  have hxP : x ∣ P := ⟨x * q, by rw [hq]; ring⟩
  have hxP' : x ∣ P.derivative := by
    rw [hq, mul_assoc, Polynomial.derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right x q) _) (dvd_mul_right x _)
  obtain ⟨u, v, huv⟩ := hcop
  have hx1 : x ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hxP u) (dvd_mul_of_dvd_right hxP' v)
  exact isUnit_of_dvd_one hx1

private theorem P_star_props {d q₁ q₀ r₁ r₀ : K} (hr₁ : r₁ ≠ 0)
    (hcop : IsCoprime (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)
      (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀)) :
    let ε : K := q₁ ^ 2 - 4 * q₀
    let η : K := 4 * r₀ - 2 * r₁ * q₁
    let P_star : Polynomial K :=
      (Polynomial.C ε * Polynomial.X ^ 2 + Polynomial.C η * Polynomial.X +
        Polynomial.C (r₁ ^ 2)).comp (Polynomial.X - Polynomial.C d)
    (ε = 0 → P_star.natDegree = 1) ∧ (ε ≠ 0 → P_star.natDegree = 2) ∧ Squarefree P_star := by
  intro ε η P_star
  have h2 : (2 : K) ≠ 0 := two_ne_zero_K
  have hres : r₀ ^ 2 - r₁ * r₀ * q₁ + r₁ ^ 2 * q₀ ≠ 0 := resultant_ne_zero hr₁ hcop
  let P₀ : Polynomial K :=
    Polynomial.C ε * Polynomial.X ^ 2 + Polynomial.C η * Polynomial.X + Polynomial.C (r₁ ^ 2)
  have hPstar_eq : P_star = Polynomial.taylor (-d) P₀ := by
    have hX : Polynomial.taylorAlgHom (-d) (Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C d := by
      rw [Polynomial.taylorAlgHom_apply, Polynomial.taylor_X, map_neg, sub_eq_add_neg]
    have hC (a : K) : Polynomial.taylorAlgHom (-d) (Polynomial.C a) = Polynomial.C a := by
      rw [Polynomial.taylorAlgHom_apply, Polynomial.taylor_C]
    change P₀.comp (Polynomial.X - Polynomial.C d) = Polynomial.taylorAlgHom (-d) P₀
    simp only [P₀, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.pow_comp, map_add, map_mul, map_pow, hX, hC]
  have hdeg_eq : P_star.natDegree = P₀.natDegree := by
    rw [hPstar_eq, Polynomial.natDegree_taylor]
  have hsq_iff : Squarefree P_star ↔ Squarefree P₀ := by
    have hcomp1 (f : Polynomial K) :
        Polynomial.taylorAlgHom d (Polynomial.taylorAlgHom (-d) f) = f := by
      simp only [Polynomial.taylorAlgHom_apply, Polynomial.taylor_taylor, add_neg_cancel,
        Polynomial.taylor_zero', LinearMap.id_apply]
    have hcomp2 (f : Polynomial K) :
        Polynomial.taylorAlgHom (-d) (Polynomial.taylorAlgHom d f) = f := by
      simp only [Polynomial.taylorAlgHom_apply, Polynomial.taylor_taylor, neg_add_cancel,
        Polynomial.taylor_zero', LinearMap.id_apply]
    constructor
    · intro h x hx
      have hx' : Polynomial.taylorAlgHom (-d) x * Polynomial.taylorAlgHom (-d) x ∣ P_star := by
        obtain ⟨q, hq⟩ := hx
        refine ⟨Polynomial.taylorAlgHom (-d) q, ?_⟩
        rw [hPstar_eq, ← Polynomial.taylorAlgHom_apply, hq, map_mul, map_mul]
      have hu := h _ hx'
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.taylorAlgHom d y, ?_⟩
      have h2 := congrArg (Polynomial.taylorAlgHom d) hy
      rw [map_mul, map_one, hcomp1] at h2
      exact h2
    · intro h x hx
      have hx' : Polynomial.taylorAlgHom d x * Polynomial.taylorAlgHom d x ∣ P₀ := by
        obtain ⟨q, hq⟩ := hx
        refine ⟨Polynomial.taylorAlgHom d q, ?_⟩
        rw [← hcomp1 P₀, Polynomial.taylorAlgHom_apply (-d) P₀, ← hPstar_eq, hq, map_mul, map_mul]
      have hu := h _ hx'
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.taylorAlgHom (-d) y, ?_⟩
      have h2 := congrArg (Polynomial.taylorAlgHom (-d)) hy
      rw [map_mul, map_one, hcomp2] at h2
      exact h2
  rw [hdeg_eq, hsq_iff]
  by_cases hε : ε = 0
  · have hη : η ≠ 0 := by
      intro hη0
      apply hres
      have h1 : η ^ 2 - 4 * r₁ ^ 2 * ε = 16 * (r₀ ^ 2 - r₁ * r₀ * q₁ + r₁ ^ 2 * q₀) := by
        simp only [ε, η]; ring
      rw [hη0, hε] at h1
      have h16 : (16 : K) ≠ 0 := by
        have : (16 : K) = (2 : K) ^ 4 := by norm_num
        rw [this]; exact pow_ne_zero 4 h2
      exact (mul_eq_zero.mp (by linear_combination -h1)).resolve_left h16
    have hP0_lin : P₀ = Polynomial.C η * Polynomial.X + Polynomial.C (r₁ ^ 2) := by
      simp [P₀, hε]
    refine ⟨fun _ => ?_, fun h => (h hε).elim, ?_⟩
    · rw [hP0_lin]
      have h1 : (Polynomial.C η * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul hη, Polynomial.natDegree_X]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [h1]), h1]
    · apply squarefree_of_isCoprime_deriv
      rw [hP0_lin]
      have hd : (Polynomial.C η * Polynomial.X + Polynomial.C (r₁ ^ 2)).derivative = Polynomial.C η := by
        rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one]
      rw [hd]
      exact ⟨0, Polynomial.C η⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hη, map_one]⟩
  · have hdeg2 : P₀.natDegree = 2 := by
      have h1 : (Polynomial.C ε * Polynomial.X ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul_X_pow 2 ε hε]
      have h2' : (Polynomial.C η * Polynomial.X + Polynomial.C (r₁ ^ 2)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      have hadd : P₀ = Polynomial.C ε * Polynomial.X ^ 2 +
          (Polynomial.C η * Polynomial.X + Polynomial.C (r₁ ^ 2)) := by simp [P₀, add_assoc]
      rw [hadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
    refine ⟨fun h => (hε h).elim, fun _ => hdeg2, squarefree_of_isCoprime_deriv ?_⟩
    have hP0' : P₀.derivative = Polynomial.C (2 * ε) * Polynomial.X + Polynomial.C η := by
      simp only [P₀, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X_pow, Polynomial.derivative_X, zero_mul, zero_add, mul_one,
        add_zero, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    have h2ε : 2 * ε ≠ 0 := mul_ne_zero h2 hε
    have hev : P₀.eval (-η / (2 * ε)) ≠ 0 := by
      intro h0
      apply hres
      have h1 : (4 * ε) * P₀.eval (-η / (2 * ε)) =
          4 * ε * r₁ ^ 2 - η ^ 2 := by
        simp only [P₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        field_simp [h2ε]; ring
      rw [h0, mul_zero] at h1
      have h2' : η ^ 2 - 4 * ε * r₁ ^ 2 = 16 * (r₀ ^ 2 - r₁ * r₀ * q₁ + r₁ ^ 2 * q₀) := by
        simp only [ε, η]; ring
      have h16 : (16 : K) ≠ 0 := by
        have : (16 : K) = (2 : K) ^ 4 := by norm_num
        rw [this]; exact pow_ne_zero 4 h2
      exact (mul_eq_zero.mp (by linear_combination -h2' + h1)).resolve_left h16
    exact (isCoprime_linear_of_eval_ne_zero h2ε hev).symm.of_isCoprime_of_dvd_right (by rw [hP0'])

/-- Core tangency lemma in `Polynomial K`: if `A.natDegree ≤ 3` and
`N_S ∣ Q * homSub Q R d 3 A`, then `P_star ∣ A`. -/
private theorem tangency_dvd_P_star {d q₁ q₀ r₁ r₀ : K} (hr₁ : r₁ ≠ 0)
    (hcop : IsCoprime (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)
      (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀))
    {A : Polynomial K} (hA : A.natDegree ≤ 3)
    (hdvd : (Polynomial.C r₁ * Polynomial.X ^ 2 + Polynomial.C (2 * r₀) * Polynomial.X +
        Polynomial.C (r₀ * q₁ - r₁ * q₀)) ∣
      (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) *
        homSub (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀)
          (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀) d 3 A) :
    ((Polynomial.C (q₁ ^ 2 - 4 * q₀) * Polynomial.X ^ 2 +
      Polynomial.C (4 * r₀ - 2 * r₁ * q₁) * Polynomial.X +
      Polynomial.C (r₁ ^ 2)).comp (Polynomial.X - Polynomial.C d)) ∣ A := by
  let Q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  let R : Polynomial K := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
  let ε : K := q₁ ^ 2 - 4 * q₀
  let η : K := 4 * r₀ - 2 * r₁ * q₁
  let P_star : Polynomial K :=
    (Polynomial.C ε * Polynomial.X ^ 2 + Polynomial.C η * Polynomial.X +
      Polynomial.C (r₁ ^ 2)).comp (Polynomial.X - Polynomial.C d)
  let N_S : Polynomial K :=
    Polynomial.C r₁ * Polynomial.X ^ 2 + Polynomial.C (2 * r₀) * Polynomial.X +
      Polynomial.C (r₀ * q₁ - r₁ * q₀)
  have h2 : (2 : K) ≠ 0 := two_ne_zero_K
  have hres : r₀ ^ 2 - r₁ * r₀ * q₁ + r₁ ^ 2 * q₀ ≠ 0 := resultant_ne_zero hr₁ hcop
  have hP_hom : homSub Q R d 2 P_star = N_S ^ 2 := by
    rw [homSub_quad_comp]
    exact poly_sq_identity q₁ q₀ r₁ r₀
  obtain ⟨hP_deg1, hP_deg2, hP_sq⟩ := P_star_props (d := d) hr₁ hcop
  change ε = 0 → P_star.natDegree = 1 at hP_deg1
  change ε ≠ 0 → P_star.natDegree = 2 at hP_deg2
  change Squarefree P_star at hP_sq
  change N_S ∣ Q * homSub Q R d 3 A at hdvd
  have hP_ne : P_star ≠ 0 := hP_sq.ne_zero
  -- Euclidean division `A = q_P * P_star + ρ` via monic `P_monic = C (lc P_star)⁻¹ * P_star`
  have hP_lc : P_star.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let P_monic : Polynomial K := Polynomial.C P_star.leadingCoeff⁻¹ * P_star
  have hPm_monic : P_monic.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hP_lc]
  have hPm_deg : P_monic.natDegree = P_star.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hP_lc)]
  let q_P : Polynomial K := Polynomial.C P_star.leadingCoeff⁻¹ * (A /ₘ P_monic)
  let ρ : Polynomial K := A %ₘ P_monic
  have hdiv_eq : A = q_P * P_star + ρ := by
    have h := Polynomial.modByMonic_add_div A P_monic
    have hmul : P_monic * (A /ₘ P_monic) = q_P * P_star := by simp [P_monic, q_P]; ring
    linear_combination h.symm - hmul
  have hρ_lt : ρ = 0 ∨ ρ.natDegree < P_star.natDegree := by
    by_cases hρ0 : ρ = 0
    · exact Or.inl hρ0
    · right
      have hlt := Polynomial.degree_modByMonic_lt A hPm_monic
      rw [Polynomial.degree_eq_natDegree hρ0, Polynomial.degree_eq_natDegree hPm_monic.ne_zero,
        Nat.cast_lt, hPm_deg] at hlt
      exact hlt
  have hρ_le2 : ρ.natDegree ≤ 2 := by
    rcases hρ_lt with hρ0 | hlt
    · rw [hρ0]; simp
    · by_cases hε' : ε = 0
      · have := hP_deg1 hε'; omega
      · have := hP_deg2 hε'; omega
  suffices hρ0 : ρ = 0 by
    rw [hρ0, add_zero] at hdiv_eq
    exact ⟨q_P, by rw [hdiv_eq, mul_comm]⟩
  by_cases hε : ε = 0
  · -- Case 2: ε = 0, deg P_star = 1, Q = (X - α)^2, N_S = (X - α) * N₁
    have hP_deg : P_star.natDegree = 1 := hP_deg1 hε
    have hρ_deg0 : ρ.natDegree = 0 := by
      rcases hρ_lt with hρ0 | hlt
      · rw [hρ0]; simp
      · omega
    let ρ₀ : K := ρ.coeff 0
    have hρC : ρ = Polynomial.C ρ₀ := Polynomial.eq_C_of_natDegree_eq_zero hρ_deg0
    have hq_deg : q_P.natDegree ≤ 2 := by
      by_cases hq0 : q_P = 0
      · rw [hq0, Polynomial.natDegree_zero]; omega
      · have hmul_deg : (q_P * P_star).natDegree ≤ 3 := by
          have hsub : q_P * P_star = A - ρ := by linear_combination -hdiv_eq
          rw [hsub]
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le hA (by omega))
        rw [Polynomial.natDegree_mul hq0 hP_ne, hP_deg] at hmul_deg
        omega
    let α : K := -q₁ / 2
    have hq0_eq : q₀ = α ^ 2 := by
      have : q₁ ^ 2 = 4 * q₀ := sub_eq_zero.mp hε
      simp only [α]; field_simp [h2]; linear_combination -this
    have hq1_eq : q₁ = -2 * α := by simp only [α]; field_simp [h2]
    have hQ_fac : Q = (Polynomial.X - Polynomial.C α) ^ 2 := by
      simp only [Q, hq1_eq, hq0_eq, map_neg, map_mul, map_ofNat, map_pow]
      ring
    let N₁ : Polynomial K := Polynomial.C r₁ * Polynomial.X + Polynomial.C (2 * r₀ + r₁ * α)
    have hNS_fac : N_S = (Polynomial.X - Polynomial.C α) * N₁ := by
      simp only [N_S, N₁, hq1_eq, hq0_eq, map_add, map_sub, map_mul, map_neg, map_ofNat, map_pow]
      ring
    have hη_ne : η ≠ 0 := by
      intro hη0
      apply hres
      have h1 : η ^ 2 - 4 * r₁ ^ 2 * ε = 16 * (r₀ ^ 2 - r₁ * r₀ * q₁ + r₁ ^ 2 * q₀) := by
        simp only [ε, η]; ring
      rw [hη0, hε] at h1
      have h16 : (16 : K) ≠ 0 := by
        have : (16 : K) = (2 : K) ^ 4 := by norm_num
        rw [this]; exact pow_ne_zero 4 h2
      exact (mul_eq_zero.mp (by linear_combination -h1)).resolve_left h16
    have hQ_ne : Q ≠ 0 := by
      rw [hQ_fac]; exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero α)
    have hP_hom1 : homSub Q R d 1 P_star = N₁ ^ 2 := by
      have hshift : homSub Q R d 2 P_star = Q * homSub Q R d 1 P_star := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, homSub_shift Q R d hP_deg.le, pow_one]
      apply mul_left_cancel₀ hQ_ne
      rw [← hshift, hP_hom, hNS_fac, mul_pow, ← hQ_fac]
    have hhomA : homSub Q R d 3 A = homSub Q R d 2 q_P * N₁ ^ 2 + Polynomial.C ρ₀ * Q ^ 3 := by
      rw [hdiv_eq, homSub_add, show (3 : ℕ) = 2 + 1 from rfl,
        homSub_mul Q R d hq_deg hP_deg.le, hP_hom1, hρC, homSub_C]
    let β : K := -(2 * r₀ + r₁ * α) / r₁
    have hN1_β : N₁.eval β = 0 := by
      simp only [N₁, β, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hr₁]; ring
    have hQ_β : Q.eval β ≠ 0 := by
      rw [hQ_fac, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hdiff : β - α = -η / (2 * r₁) := by
        simp only [β, α, η]; field_simp [h2, hr₁]; ring
      rw [hdiff]
      exact pow_ne_zero 2 (div_ne_zero (neg_ne_zero.mpr hη_ne) (mul_ne_zero h2 hr₁))
    have hN1_dvd : N₁ ∣ Q * homSub Q R d 3 A :=
      (dvd_mul_left N₁ (Polynomial.X - Polynomial.C α)).trans (hNS_fac ▸ hdvd)
    obtain ⟨T, hT⟩ := hN1_dvd
    have hev := congrArg (Polynomial.eval β) hT
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hN1_β, zero_mul] at hev
    have hhom_β : (homSub Q R d 3 A).eval β = 0 := (mul_eq_zero.mp hev).resolve_left hQ_β
    rw [hhomA, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, hN1_β,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow] at hhom_β
    have hρ₀0 : ρ₀ = 0 := (mul_eq_zero.mp hhom_β).resolve_right (pow_ne_zero 3 hQ_β)
    rw [hρC, hρ₀0, map_zero]
  · -- Case 1: ε ≠ 0, deg P_star = 2, IsCoprime N_S Q
    have hP_deg : P_star.natDegree = 2 := hP_deg2 hε
    have hq_deg : q_P.natDegree ≤ 1 := by
      by_cases hq0 : q_P = 0
      · rw [hq0, Polynomial.natDegree_zero]; omega
      · have hmul_deg : (q_P * P_star).natDegree ≤ 3 := by
          have hsub : q_P * P_star = A - ρ := by linear_combination -hdiv_eq
          rw [hsub]
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le hA (by omega))
        rw [Polynomial.natDegree_mul hq0 hP_ne, hP_deg] at hmul_deg
        omega
    have hρ_deg1 : ρ.natDegree ≤ 1 := by
      rcases hρ_lt with hρ0 | hlt
      · rw [hρ0]; simp
      · omega
    -- Write ρ = C ρ₁ * (X - C d) + C ρ₀
    let ρ₁ : K := ρ.coeff 1
    let ρ₀ : K := ρ.coeff 0 + ρ₁ * d
    have hρ_form : ρ = Polynomial.C ρ₁ * (Polynomial.X - Polynomial.C d) + Polynomial.C ρ₀ := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hρ_deg1
      conv_lhs => rw [hlin]
      simp only [ρ₁, ρ₀, map_add, map_mul]
      ring
    have hhomρ : homSub Q R d 3 ρ = Q ^ 2 * (Polynomial.C ρ₁ * R + Polynomial.C ρ₀ * Q) := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, homSub_shift Q R d hρ_deg1]
      congr 1
      rw [hρ_form, homSub_add, homSub_C, pow_one, show (1 : ℕ) = 0 + 1 from rfl,
        homSub_mul Q R d (by simp : (Polynomial.C ρ₁).natDegree ≤ 0)
          ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))),
        homSub_C, pow_zero, mul_one, homSub_X_sub_C]
    have hhomA : homSub Q R d 3 A =
        homSub Q R d 1 q_P * N_S ^ 2 + Q ^ 2 * (Polynomial.C ρ₁ * R + Polynomial.C ρ₀ * Q) := by
      rw [hdiv_eq, homSub_add, show (3 : ℕ) = 1 + 2 from rfl,
        homSub_mul Q R d hq_deg hP_deg.le, hP_hom, hhomρ]
    -- IsCoprime N_S Q from `N_S^2 - (C η * R + C (r₁^2) * Q) * Q = C ε * R^2`
    have hcop_NS_Q : IsCoprime N_S Q := by
      obtain ⟨u, v, huv⟩ := hcop
      have huv2 : (u ^ 2) * R ^ 2 + (2 * u * v * R + v ^ 2 * Q) * Q = 1 := by
        have hsq := congrArg (· ^ 2) huv
        rw [one_pow] at hsq
        linear_combination hsq
      have hsqid : Polynomial.C ε * R ^ 2 =
          N_S ^ 2 - (Polynomial.C η * R + Polynomial.C (r₁ ^ 2) * Q) * Q := by
        have h := poly_sq_identity q₁ q₀ r₁ r₀
        change Polynomial.C ε * R ^ 2 + Polynomial.C η * R * Q +
          Polynomial.C (r₁ ^ 2) * Q ^ 2 = N_S ^ 2 at h
        linear_combination h
      refine ⟨u ^ 2 * Polynomial.C ε⁻¹ * N_S,
        (2 * u * v * R + v ^ 2 * Q) - u ^ 2 * Polynomial.C ε⁻¹ *
          (Polynomial.C η * R + Polynomial.C (r₁ ^ 2) * Q), ?_⟩
      have hε1 : Polynomial.C ε⁻¹ * Polynomial.C ε = (1 : Polynomial K) := by
        rw [← map_mul, inv_mul_cancel₀ hε, map_one]
      linear_combination huv2 - u ^ 2 * Polynomial.C ε⁻¹ * hsqid + u ^ 2 * R ^ 2 * hε1
    have hNS_dvd_rem : N_S ∣ Q ^ 3 * (Polynomial.C ρ₁ * R + Polynomial.C ρ₀ * Q) := by
      rw [hhomA, mul_add] at hdvd
      have hd1 : N_S ∣ Q * (homSub Q R d 1 q_P * N_S ^ 2) :=
        ⟨Q * homSub Q R d 1 q_P * N_S, by ring⟩
      have hd2 := dvd_sub hdvd hd1
      rw [add_sub_cancel_left] at hd2
      simpa only [show Q * (Q ^ 2 * (Polynomial.C ρ₁ * R + Polynomial.C ρ₀ * Q)) =
        Q ^ 3 * (Polynomial.C ρ₁ * R + Polynomial.C ρ₀ * Q) by ring] using hd2
    -- Cancel Q^3 using IsCoprime N_S Q (iterate 3 times explicitly to avoid whnf)
    have cancelQ : ∀ P : Polynomial K, N_S ∣ Q * P → N_S ∣ P := by
      intro P ⟨k, hk⟩
      obtain ⟨a, b, hab⟩ := hcop_NS_Q
      refine ⟨a * P + b * k, ?_⟩
      linear_combination P * hab.symm + b * hk
    have hNS_dvd_lin : N_S ∣ Polynomial.C ρ₁ * R + Polynomial.C ρ₀ * Q := by
      have h1 : N_S ∣ Q * (Q * (Q * (Polynomial.C ρ₁ * R + Polynomial.C ρ₀ * Q))) := by
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hNS_dvd_rem
      exact cancelQ _ (cancelQ _ (cancelQ _ h1))
    -- Compare coefficients: `deg (C ρ₁ * R + C ρ₀ * Q) ≤ 2 = deg N_S`
    have hNS_deg : N_S.natDegree = 2 := by
      have h1 : (Polynomial.C r₁ * Polynomial.X ^ 2).natDegree = 2 :=
        Polynomial.natDegree_C_mul_X_pow 2 r₁ hr₁
      have h2' : (Polynomial.C (2 * r₀) * Polynomial.X + Polynomial.C (r₀ * q₁ - r₁ * q₀)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
          ((Polynomial.natDegree_C _).le.trans (by omega)))
      have hadd : N_S = Polynomial.C r₁ * Polynomial.X ^ 2 +
          (Polynomial.C (2 * r₀) * Polynomial.X + Polynomial.C (r₀ * q₁ - r₁ * q₀)) := by
        simp [N_S, add_assoc]
      rw [hadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
    have hNS_ne : N_S ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hNS_deg; omega
    obtain ⟨S, hS⟩ := hNS_dvd_lin
    have hlin_deg : (Polynomial.C ρ₁ * R + Polynomial.C ρ₀ * Q).natDegree ≤ 2 := by
      have hRdeg : R.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      have hQdeg : Q.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by omega))
          ((Polynomial.natDegree_C_mul_le _ _).trans hQdeg))
    have hS_deg0 : S.natDegree = 0 := by
      by_cases hS0 : S = 0
      · rw [hS0, Polynomial.natDegree_zero]
      · rw [hS, Polynomial.natDegree_mul hNS_ne hS0, hNS_deg] at hlin_deg
        omega
    let lam : K := S.coeff 0
    have hSC : S = Polynomial.C lam := Polynomial.eq_C_of_natDegree_eq_zero hS_deg0
    rw [hSC] at hS
    have hc2 := congrArg (fun p : Polynomial K => p.coeff 2) hS
    have hc1 := congrArg (fun p : Polynomial K => p.coeff 1) hS
    have hc0 := congrArg (fun p : Polynomial K => p.coeff 0) hS
    simp only [R, Q, N_S, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    -- hc2 : ρ₀ = r₁ * lam
    -- hc1 : ρ₁ * r₁ + ρ₀ * q₁ = 2 * r₀ * lam
    -- hc0 : ρ₁ * r₀ + ρ₀ * q₀ = (r₀ * q₁ - r₁ * q₀) * lam
    have hlam0 : lam = 0 := by
      have hdet : 2 * (r₀ ^ 2 - r₁ * r₀ * q₁ + r₁ ^ 2 * q₀) * lam = 0 := by
        linear_combination (r₀ * q₁ - r₁ * q₀) * hc2 - r₀ * hc1 + r₁ * hc0
      exact (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero h2 hres)
    have hρ₀0 : ρ₀ = 0 := by rw [hc2, hlam0, mul_zero]
    have hρ₁0 : ρ₁ = 0 := by
      rw [hρ₀0, hlam0, zero_mul, add_zero, mul_zero] at hc1
      exact (mul_eq_zero.mp hc1).resolve_right hr₁
    rw [hρ_form, hρ₁0, hρ₀0, map_zero, zero_mul, zero_add]

/-- In a degree-2 field extension `Φ / L`, any element `S ∉ L` forms an `L`-basis `![S, 1]`,
so every `x : Φ` decomposes as `x = a + b * S` with `a, b ∈ L`. -/
private theorem decomp_of_finrank_two {L Φ : Type*} [Field L] [Field Φ] [Algebra L Φ]
    (hfin : Module.finrank L Φ = 2) {S : Φ} (hS : ∀ a : L, algebraMap L Φ a ≠ S)
    (x : Φ) : ∃ a b : L, x = algebraMap L Φ a + algebraMap L Φ b * S := by
  have hli : LinearIndependent L ![S, (1 : Φ)] := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, fun a ha => hS a ?_⟩
    simpa [Algebra.smul_def] using ha
  have : FiniteDimensional L Φ := Module.finite_of_finrank_pos (by omega)
  have hcard : Fintype.card (Fin 2) = Module.finrank L Φ := by rw [Fintype.card_fin, hfin]
  let bas : Basis (Fin 2) L Φ := basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨bas.repr x 1, bas.repr x 0, ?_⟩
  have hsum := (bas.sum_repr x).symm
  rw [Fin.sum_univ_two] at hsum
  have hb0 : bas 0 = S := by simp [bas]
  have hb1 : bas 1 = 1 := by simp [bas]
  rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
  conv_lhs => rw [hsum]
  rw [add_comm]

/-- Represent any element of `IntermediateField.adjoin K {v}` as `aeval v A / aeval v B`. -/
private theorem adjoin_simple_fractions {K Φ : Type*} [Field K] [Field Φ] [Algebra K Φ]
    {v : Φ} (hv : Transcendental K v) {x : Φ} (hx : x ∈ IntermediateField.adjoin K ({v} : Set Φ)) :
    ∃ A B : Polynomial K, B ≠ 0 ∧ x = Polynomial.aeval v A / Polynomial.aeval v B := by
  have hne (B : Polynomial K) (hB : B ≠ 0) : Polynomial.aeval v B ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hv)).mpr hB
  refine IntermediateField.adjoin_induction (F := K)
    (motive := fun x _ => ∃ A B : Polynomial K, B ≠ 0 ∧
      x = Polynomial.aeval v A / Polynomial.aeval v B)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ rfl; exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  · intro a; exact ⟨Polynomial.C a, 1, one_ne_zero, by simp⟩
  · rintro _ _ _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
    refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ?_⟩
    simp only [map_add, map_mul]
    have h1 := hne B₁ hB₁; have h2 := hne B₂ hB₂
    field_simp [h1, h2]
  · rintro x _ ⟨A, B, hB, hx⟩
    by_cases hA : A = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hx, hA]; simp
    · refine ⟨B, A, hA, ?_⟩; rw [hx, inv_div]
  · rintro _ _ _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
    refine ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ?_⟩
    simp only [map_mul]; ring

end PolyBranchHelpers

section PartE_Main
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [CharP E 2130706433] [CharP Φ 2130706433]

/-- In `R2 E` (char 2130706433), if `p ∣ c * ∂y p` with `c ≠ 0`, `c.degreeOf 1 = 0`, `p ≠ 0`,
and `p.degreeOf 1 < 2130706433`, then `p.degreeOf 1 = 0`. -/
theorem y_deg_zero_of_dvd_mul_dy {c p : R2 E}
    (hc : c ≠ 0) (hc0 : c.degreeOf 1 = 0) (hp : p ≠ 0) (hlt : p.degreeOf 1 < 2130706433)
    (hdvd : p ∣ c * dy_R2 E p) : p.degreeOf 1 = 0 := by
  by_contra hne0
  have hpos : 0 < p.degreeOf 1 := Nat.pos_of_ne_zero hne0
  have hdy_ne : dy_R2 E p ≠ 0 := by
    intro h0
    have hmem : ∃ ν ∈ p.support, ν 1 = p.degreeOf 1 := by
      rw [degreeOf_eq_sup]
      obtain ⟨ν, hν, hνeq⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
        (fun ν : Fin 2 →₀ ℕ => ν 1)
      exact ⟨ν, hν, hνeq.symm⟩
    obtain ⟨ν, hν, hν1⟩ := hmem
    let μ : Fin 2 →₀ ℕ := ν - Finsupp.single 1 1
    have hμ_add : μ + Finsupp.single 1 1 = ν := by
      ext i; by_cases hi : i = 1
      · subst hi; simp [μ, hν1]; omega
      · simp [μ, hi]
    have hμ1 : μ 1 + 1 = p.degreeOf 1 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hμ_add
      simpa [hν1] using this
    have hcoeff := congrArg (fun f : R2 E => f.coeff μ) h0
    change (pderiv (1 : Fin 2) p).coeff μ = 0 at hcoeff
    rw [coeff_pderiv, hμ_add, show ((μ 1 : ℕ) + 1 : E) = (p.degreeOf 1 : E) by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, hμ1]] at hcoeff
    have hcast : (p.degreeOf 1 : E) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt hpos hlt ((CharP.cast_eq_zero_iff E 2130706433 _).mp h)
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hν) hcast hcoeff
  have hdy_lt : (dy_R2 E p).degreeOf 1 < p.degreeOf 1 := by
    rw [degreeOf_eq_sup]
    have hsupp_ne : (dy_R2 E p).support.Nonempty := support_nonempty.mpr hdy_ne
    obtain ⟨μ, hμ, hmax⟩ := Finset.exists_mem_eq_sup _ hsupp_ne (fun ν : Fin 2 →₀ ℕ => ν 1)
    rw [hmax]
    rw [MvPolynomial.mem_support_iff] at hμ
    change (pderiv (1 : Fin 2) p).coeff μ ≠ 0 at hμ
    rw [coeff_pderiv] at hμ
    have hmem : μ + Finsupp.single 1 1 ∈ p.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hμ)
    have hle : ((μ + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ)) (1 : Fin 2) ≤ p.degreeOf 1 := by
      rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun ν : Fin 2 →₀ ℕ => ν 1) hmem
    simp at hle; omega
  obtain ⟨q, hq⟩ := hdvd
  have hprod_ne : c * dy_R2 E p ≠ 0 := mul_ne_zero hc hdy_ne
  have hq_ne : q ≠ 0 := fun h0 => hprod_ne (by rw [hq, h0, mul_zero])
  have hdeg_eq := congrArg (degreeOf (1 : Fin 2)) hq
  rw [degreeOf_mul_eq hc hdy_ne, degreeOf_mul_eq hp hq_ne, hc0, zero_add] at hdeg_eq
  omega

/-- Part E master theorem: branch polynomial `P_star`, Gauss descent `J_R2 = G_R2^2 * C U_R2 * P_R2`,
tangency `P_R2 ∣ toPolyR2 E (Z P)`, and leading coefficient `(P_R2.coeff m).degreeOf 1 = 0`. -/
theorem step2_branch_and_tangency
    {φ : MvPolynomial Coord E →ₐ[E] Φ} {H c M B : MvPolynomial Coord E}
    {d₀ : Derivation ℤ E E} {D₀ : Derivation ℤ Φ Φ}
    (hp : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0)
    (hu : weightedTotalDegree Fin.val H = 6) (hc : H.degreeOf 3 = 2)
    (hc_ne : c ≠ 0) (hH : H = c * MX 3 ^ 2 - 2 * M * MX 3 + B)
    (hac : active c 0) (haM : active M 2) (haB : active B 2)
    (hidx_c : weightedTotalDegree Fin.val c = 0)
    (hidx_M : weightedTotalDegree Fin.val M ≤ 3)
    (hidx_B : weightedTotalDegree Fin.val B ≤ 6)
    (hFlow : Plane.Flow φ d₀ D₀) (bd : BaseDerivs φ d₀ D₀)
    {z' : Φ} {d q₁ q₀ r₁ r₀ : ↥(Plane.base φ 2)}
    (hz'_D : D₀ z' = 0) (hz'_tr : Transcendental ↥(Plane.base φ 2) z')
    (hz'_top : IntermediateField.adjoin ↥(Plane.base φ 2) ({z'} : Set Φ) = ⊤)
    (hr₁ : r₁ ≠ 0)
    (hcop_RQ : IsCoprime (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)
      (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀))
    (hQz'_ne : Polynomial.aeval z'
      (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) ≠ 0)
    (hv_eq : Plane.axis φ 2 = algebraMap ↥(Plane.base φ 2) Φ d +
      Polynomial.aeval z' (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀) /
        Polynomial.aeval z' (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀)) :
    let K := ↥(Plane.base φ 2)
    let ε : K := q₁ ^ 2 - 4 * q₀
    let η : K := 4 * r₀ - 2 * r₁ * q₁
    let P_star : Polynomial K :=
      (Polynomial.C ε * Polynomial.X ^ 2 + Polynomial.C η * Polynomial.X +
        Polynomial.C (r₁ ^ 2)).comp (Polynomial.X - Polynomial.C d)
    let J := M ^ 2 - c * B
    ∃ (G_R2 P_R2 Q_R2 : Polynomial (R2 E)) (U_R2 : R2 E) (h_K : Polynomial K) (lam_P : K),
      G_R2 ≠ 0 ∧ P_R2 ≠ 0 ∧ U_R2 ≠ 0 ∧ lam_P ≠ 0 ∧
      toPolyR2 E J = G_R2 ^ 2 * Polynomial.C U_R2 * P_R2 ∧
      P_R2.IsPrimitive ∧ Squarefree U_R2 ∧
      P_R2.map (baseMap2 φ).toRingHom = Polynomial.C lam_P * P_star ∧
      (toPolyR2 E J).map (baseMap2 φ).toRingHom = h_K ^ 2 * P_star ∧
      1 ≤ P_R2.natDegree ∧ P_R2.natDegree ≤ 2 ∧
      toPolyR2 E (dr d₀ c ![c * MX 1, c * MX 2, M, 0] (fromPolyR2 E P_R2)) = Q_R2 * P_R2 ∧
      (P_R2.coeff P_R2.natDegree).degreeOf 1 = 0 := by
  intro K ε η P_star J
  have : CharP K 2130706433 := charP_of_injective_ringHom (algebraMap E K).injective 2130706433
  have h2K : (2 : K) ≠ 0 := two_ne_zero_K
  have h2Φ : (2 : Φ) ≠ 0 := by
    intro h; exact h2K ((algebraMap K Φ).injective (by rw [map_ofNat, map_zero]; exact h))
  let ι₂ : R2 E →+* K := (baseMap2 φ).toRingHom
  have hinj : Function.Injective ι₂ := baseMap2_injective hp hn
  have hfrac : Fractions ι₂ := baseMap2_fractions φ
  have hmap_inj : Function.Injective (Polynomial.mapRingHom ι₂) := Polynomial.map_injective ι₂ hinj
  let Q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  let R : Polynomial K := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
  let N_S : Polynomial K :=
    Polynomial.C r₁ * Polynomial.X ^ 2 + Polynomial.C (2 * r₀) * Polynomial.X +
      Polynomial.C (r₀ * q₁ - r₁ * q₀)
  change Polynomial.aeval z' Q ≠ 0 at hQz'_ne
  -- Active & weight bounds for J, M, c
  have haJ : active J 2 := kept_iff.mp
    (((kept_iff.mpr haM).pow 2).sub ((kept_iff.mpr (hac.weaken (by decide))).mul (kept_iff.mpr haB)))
  have hidx_J : weightedTotalDegree Fin.val J ≤ 6 := by
    have hM2 : WeightCap Fin.val 6 (M ^ 2) := by
      simpa only [show 2 * 3 = 6 by decide] using (cap_equiv.mp hidx_M).pow 2
    have hcB : WeightCap Fin.val 6 (c * B) := by
      simpa only [zero_add] using (cap_equiv.mp hidx_c.le).mul (cap_equiv.mp hidx_B)
    exact cap_equiv.mpr (hM2.sub hcB)
  let J_R2 : Polynomial (R2 E) := toPolyR2 E J
  let M_R2 : Polynomial (R2 E) := toPolyR2 E M
  let J_K : Polynomial K := J_R2.map ι₂
  let M_K : Polynomial K := M_R2.map ι₂
  have hJ_deg : J_R2.natDegree ≤ 3 := toPolyR2_natDegree_le haJ hidx_J
  have hM_deg : M_R2.natDegree ≤ 1 := toPolyR2_natDegree_le haM hidx_M
  have hJK_deg : J_K.natDegree ≤ 3 := Polynomial.natDegree_map_le.trans hJ_deg
  have hMK_deg : M_K.natDegree ≤ 1 := Polynomial.natDegree_map_le.trans hM_deg
  have hc_deg0 : (toPolyR2 E c).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (toPolyR2_natDegree_le (hac.weaken (by decide)) hidx_c.le)
  let c_R2 : R2 E := (toPolyR2 E c).coeff 0
  have hc_R2_eq : toPolyR2 E c = Polynomial.C c_R2 := Polynomial.eq_C_of_natDegree_eq_zero hc_deg0
  have hc_emb : emb2 E c_R2 = c := by
    rw [← fromPolyR2_C, ← hc_R2_eq, fromPolyR2_toPolyR2 (hac.weaken (by decide))]
  have hc_R2_ne : c_R2 ≠ 0 := fun h0 => hc_ne (by rw [← hc_emb, h0, map_zero])
  have hc_R2_y0 : c_R2.degreeOf 1 = 0 := active_zero_iff_y_deg_zero.mp (hc_emb.symm ▸ hac)
  let c_K : K := ι₂ c_R2
  have hc_K_val : (c_K : Φ) = φ c := by
    change (baseMap2 φ c_R2 : Φ) = φ c; rw [baseMap2_val, hc_emb]
  have hc_K_ne : c_K ≠ 0 := (map_ne_zero_iff ι₂ hinj).mpr hc_R2_ne
  have hc_phi_ne : φ c ≠ 0 := by rw [← hc_K_val]; exact fun h => hc_K_ne (Subtype.ext h)
  -- Y_Φ and S₀
  let v : Φ := Plane.axis φ 2
  change v = algebraMap K Φ d + Polynomial.aeval z' R / Polynomial.aeval z' Q at hv_eq
  let Y_Φ : Φ := φ (c * MX 3 - M)
  have hY_ne : Y_Φ ≠ 0 := by
    intro h0; apply hn
    rw [hH, quad_pderiv3 (hac.weaken (by decide)) haM haB, map_mul, map_ofNat]
    exact mul_eq_zero_of_right 2 h0
  have hY_sq : Y_Φ ^ 2 = Polynomial.aeval v J_K := by
    have hid := congrArg φ (quad_square_identity c M B)
    rw [← hH, map_mul, (hp H).mpr dvd_rfl, mul_zero, map_sub, map_pow, sub_eq_zero] at hid
    rw [hid]
    have hfr := phi_fromPolyR2 φ J_R2
    rw [fromPolyR2_toPolyR2 haJ] at hfr
    exact hfr
  have hJ_K_ne : J_K ≠ 0 := fun h0 => hY_ne (by
    have h1 := hY_sq; rw [h0, map_zero] at h1; exact eq_zero_of_pow_eq_zero h1)
  have hJ_R2_ne : J_R2 ≠ 0 := fun h0 => hJ_K_ne (by simp [J_K, h0])
  have hP_hom : homSub Q R d 2 P_star = N_S ^ 2 := by
    rw [homSub_quad_comp]; exact poly_sq_identity q₁ q₀ r₁ r₀
  obtain ⟨hP_deg1, hP_deg2, hP_sq⟩ := P_star_props (d := d) hr₁ hcop_RQ
  change ε = 0 → P_star.natDegree = 1 at hP_deg1
  change ε ≠ 0 → P_star.natDegree = 2 at hP_deg2
  change Squarefree P_star at hP_sq
  have hP_deg_le2 : P_star.natDegree ≤ 2 := by
    by_cases hε : ε = 0
    · have := hP_deg1 hε; omega
    · have := hP_deg2 hε; omega
  have hP_deg_ge1 : 1 ≤ P_star.natDegree := by
    by_cases hε : ε = 0
    · have := hP_deg1 hε; omega
    · have := hP_deg2 hε; omega
  have hP_ne : P_star ≠ 0 := hP_sq.ne_zero
  let S₀ : Φ := Polynomial.aeval z' N_S / Polynomial.aeval z' Q
  have hS0_sq : S₀ ^ 2 = Polynomial.aeval v P_star := by
    have haev := homSub_aeval (Q := Q) (R := R) (d := d) (z' := z') hP_deg_le2 hQz'_ne
    rw [hP_hom, ← hv_eq, map_pow] at haev
    rw [show S₀ ^ 2 = (Polynomial.aeval z' N_S) ^ 2 / (Polynomial.aeval z' Q) ^ 2 by
      simp [S₀, div_pow], haev, mul_div_cancel_left₀ _ (pow_ne_zero 2 hQz'_ne)]
  have hv_tr : Transcendental K v := Plane.axis_trans (Plane.independent hp hn) 2
  have hS0_ne : S₀ ≠ 0 := by
    intro h0
    have h1 : Polynomial.aeval v P_star = 0 := by rw [← hS0_sq, h0, zero_pow (by decide)]
    exact hP_ne (transcendental_iff_injective.mp hv_tr (h1.trans (map_zero _).symm))
  -- S₀ = (v - d) * (2 * z' + q₁) - r₁, so S₀ ∉ Plane.roofField φ
  have hS0_expr : S₀ = (v - algebraMap K Φ d) * (2 * z' + algebraMap K Φ q₁) - algebraMap K Φ r₁ := by
    have hvd : v - algebraMap K Φ d = Polynomial.aeval z' R / Polynomial.aeval z' Q := by
      rw [hv_eq]; ring
    rw [hvd]
    have hpoly : R * (2 * Polynomial.X + Polynomial.C q₁) - Polynomial.C r₁ * Q = N_S := by
      simp only [R, Q, N_S, map_sub, map_mul, map_ofNat]
      ring
    have hev := congrArg (Polynomial.aeval z') hpoly
    simp only [map_sub, map_mul, map_add, map_ofNat, Polynomial.aeval_X] at hev
    rw [Polynomial.aeval_C, Polynomial.aeval_C] at hev
    simp only [S₀]
    rw [← hev]; field_simp [hQz'_ne]
  have hfin2 : Module.finrank ↥(Plane.roofField φ) Φ = 2 :=
    finrank_roofField_eq_two hp hf hn hu hc
  have hS0_not_L : ∀ a : ↥(Plane.roofField φ), algebraMap ↥(Plane.roofField φ) Φ a ≠ S₀ := by
    intro a ha
    have hS0_in : S₀ ∈ Plane.roofField φ := ha ▸ a.property
    have hv_in : v ∈ Plane.roofField φ := IntermediateField.mem_adjoin_simple_self K v
    have hvd_ne : v - algebraMap K Φ d ≠ 0 := fun h0 =>
      hv_tr ((sub_eq_zero.mp h0) ▸ isAlgebraic_algebraMap d)
    have hz'_eq : z' = ((S₀ + algebraMap K Φ r₁) / (v - algebraMap K Φ d) - algebraMap K Φ q₁) / 2 := by
      apply mul_left_cancel₀ h2Φ
      rw [mul_div_cancel₀ _ h2Φ]
      apply mul_left_cancel₀ hvd_ne
      have h1 : (v - algebraMap K Φ d) * ((S₀ + algebraMap K Φ r₁) / (v - algebraMap K Φ d) -
          algebraMap K Φ q₁) = S₀ + algebraMap K Φ r₁ - (v - algebraMap K Φ d) * algebraMap K Φ q₁ := by
        field_simp [hvd_ne]
      rw [h1, hS0_expr]; ring
    have hz'_in : z' ∈ Plane.roofField φ := by
      rw [hz'_eq]
      exact div_mem (sub_mem (div_mem (add_mem hS0_in (IntermediateField.algebraMap_mem _ r₁))
        (sub_mem hv_in (IntermediateField.algebraMap_mem _ d)))
        (IntermediateField.algebraMap_mem _ q₁)) (ofNat_mem _ 2)
    have htop_le : (⊤ : IntermediateField K Φ) ≤ Plane.roofField φ := by
      rw [← hz'_top, IntermediateField.adjoin_simple_le_iff]; exact hz'_in
    have hfin1 : Module.finrank ↥(Plane.roofField φ) Φ = 1 :=
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (eq_top_iff.mpr htop_le)
    omega
  -- Decompose Y_Φ = a + b * S₀ over L = roofField φ and deduce a = 0
  obtain ⟨a_L, b_L, hY_dec⟩ := decomp_of_finrank_two hfin2 hS0_not_L Y_Φ
  have hY_not_L : Y_Φ ∉ Plane.roofField φ := by
    intro hY_in
    have hM_in : φ M ∈ Plane.roofField φ := Plane.floor_le (Plane.floor_active φ haM)
    have hc_in : φ c ∈ Plane.roofField φ := Plane.floor_le (Plane.floor_active φ (hac.weaken (by decide)))
    have hw_in : Plane.axis φ 3 ∈ Plane.roofField φ := by
      have heq : Plane.axis φ 3 = (Y_Φ + φ M) / φ c := by
        rw [eq_div_iff hc_phi_ne]; simp [Y_Φ, Plane.axis]; ring
      rw [heq]; exact div_mem (add_mem hY_in hM_in) hc_in
    have hpoly : ∀ P : MvPolynomial Coord E, φ P ∈ Plane.roofField φ := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C e =>
        rw [← MvPolynomial.algebraMap_eq, φ.commutes]
        exact Plane.floor_le (Plane.floor_base ((Plane.base φ 2).algebraMap_mem e))
      | add p q hp' hq' => rw [map_add]; exact add_mem hp' hq'
      | mul_X p i hp' =>
        rw [map_mul]; refine mul_mem hp' ?_
        by_cases hi : i = 3
        · subst hi; exact hw_in
        · exact Plane.floor_le (Plane.floor_axis φ (by omega))
    have htop_le : (⊤ : IntermediateField K Φ) ≤ Plane.roofField φ := by
      intro x _
      obtain ⟨P, Q', hQ'ne, he⟩ := hf x
      have hx : x = φ P / φ Q' := (eq_div_iff hQ'ne).mpr he.symm
      rw [hx]; exact div_mem (hpoly P) (hpoly Q')
    have hfin1 : Module.finrank ↥(Plane.roofField φ) Φ = 1 :=
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (eq_top_iff.mpr htop_le)
    omega
  have ha_zero : a_L = 0 := by
    change Y_Φ = a_L.val + b_L.val * S₀ at hY_dec
    have hsq := congrArg (· ^ 2) hY_dec
    have haev_in (P : Polynomial K) : Polynomial.aeval v P ∈ Plane.roofField φ := by
      induction P using Polynomial.induction_on' with
      | add p q hp' hq' => rw [map_add]; exact add_mem hp' hq'
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X]
        exact mul_mem (IntermediateField.algebraMap_mem _ a)
          (pow_mem (IntermediateField.mem_adjoin_simple_self K v) n)
    have hS0_sq_in : S₀ ^ 2 ∈ Plane.roofField φ := hS0_sq ▸ haev_in P_star
    have hY_sq_in : Y_Φ ^ 2 ∈ Plane.roofField φ := hY_sq ▸ haev_in J_K
    by_contra ha_ne
    have hb_ne : b_L ≠ 0 := by
      intro hb0; apply hY_not_L
      rw [hY_dec, hb0]; simp [a_L.property]
    have h2ab_ne : 2 * a_L.val * b_L.val ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2Φ (fun h => ha_ne (Subtype.ext h))) (fun h => hb_ne (Subtype.ext h))
    have hS0_in : S₀ ∈ Plane.roofField φ := by
      have heq : S₀ = (Y_Φ ^ 2 - a_L.val ^ 2 - b_L.val ^ 2 * S₀ ^ 2) / (2 * a_L.val * b_L.val) := by
        rw [eq_div_iff h2ab_ne]
        linear_combination -hsq
      rw [heq]
      exact div_mem (sub_mem (sub_mem hY_sq_in (pow_mem a_L.property 2))
        (mul_mem (pow_mem b_L.property 2) hS0_sq_in))
        (mul_mem (mul_mem (ofNat_mem _ 2) a_L.property) b_L.property)
    exact hS0_not_L ⟨S₀, hS0_in⟩ rfl
  have hY_eq_bS : Y_Φ = b_L.val * S₀ := by
    change Y_Φ = a_L.val + b_L.val * S₀ at hY_dec
    rw [hY_dec, ha_zero]; simp
  -- Represent b_L ∈ K(v) as A(v) / B(v) and deduce J_K = h_K^2 * P_star
  obtain ⟨A_p, B_p, hB_ne, hb_frac⟩ := adjoin_simple_fractions hv_tr b_L.property
  have hBv_ne : Polynomial.aeval v B_p ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hv_tr)).mpr hB_ne
  have hpoly_eq : B_p ^ 2 * J_K = A_p ^ 2 * P_star := by
    apply transcendental_iff_injective.mp hv_tr
    simp only [map_mul, map_pow, ← hY_sq, ← hS0_sq, hY_eq_bS, hb_frac, mul_pow, div_pow]
    field_simp [hBv_ne]
  obtain ⟨h_K, hh_K⟩ := poly_dvd_of_sq_dvd_sq_mul_sqfree hP_sq hB_ne ⟨J_K, by rw [← hpoly_eq]⟩
  have hJK_fac : J_K = h_K ^ 2 * P_star := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hB_ne)
    rw [hpoly_eq, hh_K, mul_pow]; ring
  have hY_hK : Y_Φ = Polynomial.aeval v h_K * S₀ := by
    rw [hY_eq_bS, hb_frac, hh_K, map_mul, mul_div_cancel_left₀ _ hBv_ne]
  have hhK_ne : h_K ≠ 0 := fun h0 => hJ_K_ne (by rw [hJK_fac, h0, zero_pow (by decide), zero_mul])
  have hhK_deg : h_K.natDegree ≤ 1 := by
    have hd := congrArg Polynomial.natDegree hJK_fac
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 hhK_ne) hP_ne, Polynomial.natDegree_pow] at hd
    omega
  -- Tangency: P_star ∣ bd.Z_op c_K M_K P_star
  have hP_tan : P_star ∣ bd.Z_op c_K M_K P_star := by
    -- Compute Q(z')^3 * D₀ S₀ = aeval z' M_S
    let M_S : Polynomial K :=
      Q * (Q * coeffDer bd.T N_S + (Polynomial.C d * Q + R) * coeffDer bd.dy N_S) -
      N_S * (Q * coeffDer bd.T Q + (Polynomial.C d * Q + R) * coeffDer bd.dy Q)
    have hQv_eq : Polynomial.aeval z' Q * v =
        Polynomial.aeval z' (Polynomial.C d * Q + R) := by
      conv_rhs => rw [map_add, map_mul, Polynomial.aeval_C]
      rw [hv_eq]
      field_simp [hQz'_ne]; ring
    have hD_S0 : (Polynomial.aeval z' Q) ^ 3 * D₀ S₀ = Polynomial.aeval z' M_S := by
      have hQS : Polynomial.aeval z' Q * S₀ = Polynomial.aeval z' N_S :=
        mul_div_cancel₀ _ hQz'_ne
      have hdQS := congrArg D₀ hQS
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, bd.D_aeval_z' hz'_D Q,
        bd.D_aeval_z' hz'_D N_S] at hdQS
      have hmul := congrArg ((Polynomial.aeval z' Q) ^ 2 * ·) hdQS
      have hmul2 : (Polynomial.aeval z' Q) ^ 2 *
          (Polynomial.aeval z' Q * D₀ S₀ +
            S₀ * (Polynomial.aeval z' (coeffDer bd.T Q) + v * Polynomial.aeval z' (coeffDer bd.dy Q))) =
          (Polynomial.aeval z' Q) ^ 3 * D₀ S₀ +
          Polynomial.aeval z' N_S * (Polynomial.aeval z' Q * Polynomial.aeval z' (coeffDer bd.T Q) +
            (Polynomial.aeval z' Q * v) * Polynomial.aeval z' (coeffDer bd.dy Q)) := by
        linear_combination (Polynomial.aeval z' Q * Polynomial.aeval z' (coeffDer bd.T Q) +
          Polynomial.aeval z' Q * v * Polynomial.aeval z' (coeffDer bd.dy Q)) * hQS
      have hmul3 : (Polynomial.aeval z' Q) ^ 2 *
          (Polynomial.aeval z' (coeffDer bd.T N_S) + v * Polynomial.aeval z' (coeffDer bd.dy N_S)) =
          Polynomial.aeval z' Q * (Polynomial.aeval z' Q * Polynomial.aeval z' (coeffDer bd.T N_S) +
            (Polynomial.aeval z' Q * v) * Polynomial.aeval z' (coeffDer bd.dy N_S)) := by ring
      rw [hmul2, hmul3, hQv_eq] at hmul
      simp only [M_S, map_sub, map_mul, map_add] at hmul ⊢
      linear_combination hmul
    -- Differentiate S₀^2 = aeval v P_star
    have hD_Pstar : 2 * φ c * S₀ * D₀ S₀ =
        Polynomial.aeval v (bd.Z_op c_K M_K P_star) + Y_Φ * Polynomial.aeval v P_star.derivative := by
      have hd := congrArg D₀ hS0_sq
      rw [Derivation.leibniz_pow, bd.D_aeval_v hFlow P_star] at hd
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at hd
      have hcw : φ c * Plane.axis φ 3 = Y_Φ + Polynomial.aeval v M_K := by
        have hMφ : Polynomial.aeval v M_K = φ M := by
          have := phi_fromPolyR2 φ M_R2; rw [fromPolyR2_toPolyR2 haM] at this; exact this.symm
        rw [hMφ]; simp [Y_Φ, Plane.axis]
      have hZ : Polynomial.aeval v (bd.Z_op c_K M_K P_star) =
          φ c * Polynomial.aeval v (coeffDer bd.T P_star + Polynomial.X * coeffDer bd.dy P_star) +
          Polynomial.aeval v M_K * Polynomial.aeval v P_star.derivative := by
        simp only [BaseDerivs.Z_op, map_add, map_mul, Polynomial.aeval_C, ← hc_K_val]; rfl
      rw [hZ]
      linear_combination φ c * hd + Polynomial.aeval v P_star.derivative * hcw
    -- Degree bounds for homSub
    have hZ_deg : (bd.Z_op c_K M_K P_star).natDegree ≤ 3 := by
      unfold BaseDerivs.Z_op
      have hT_deg : (coeffDer bd.T P_star).natDegree ≤ 2 :=
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
          rw [coeffDer_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero])
      have hdy_deg : (coeffDer bd.dy P_star).natDegree ≤ 2 :=
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
          rw [coeffDer_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero])
      have h1 : (Polynomial.C c_K * (coeffDer bd.T P_star + Polynomial.X * coeffDer bd.dy P_star)).natDegree ≤ 3 :=
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by omega)
            ((Polynomial.natDegree_mul_le).trans (by simp; omega))))
      have h2 : (M_K * P_star.derivative).natDegree ≤ 2 :=
        (Polynomial.natDegree_mul_le).trans (by
          have := Polynomial.natDegree_derivative_le (p := P_star); omega)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 (by omega))
    have hhP'_deg : (h_K * P_star.derivative).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_le).trans (by
        have := Polynomial.natDegree_derivative_le (p := P_star); omega)
    -- Clear Q(z')^4 and pull back to Polynomial K
    have hpoly_tan : Q * homSub Q R d 3 (bd.Z_op c_K M_K P_star) =
        N_S * (Polynomial.C (2 * c_K) * M_S - Q * homSub Q R d 2 (h_K * P_star.derivative)) := by
      apply transcendental_iff_injective.mp hz'_tr
      have haevZ := homSub_aeval (Q := Q) (R := R) (d := d) (z' := z') hZ_deg hQz'_ne
      have haevhP := homSub_aeval (Q := Q) (R := R) (d := d) (z' := z') hhP'_deg hQz'_ne
      rw [← hv_eq] at haevZ haevhP
      have hQS : Polynomial.aeval z' Q * S₀ = Polynomial.aeval z' N_S := mul_div_cancel₀ _ hQz'_ne
      rw [Polynomial.aeval_mul, Polynomial.aeval_mul, map_sub, Polynomial.aeval_mul,
        Polynomial.aeval_mul, Polynomial.aeval_C, haevZ, haevhP]
      have h2c : (algebraMap K Φ) (2 * c_K) = 2 * φ c := by
        rw [map_mul, map_ofNat, ← hc_K_val]; rfl
      rw [h2c, ← hD_S0, ← hQS]
      have hprod : Polynomial.aeval v (h_K * P_star.derivative) =
          Polynomial.aeval v h_K * Polynomial.aeval v P_star.derivative := map_mul ..
      rw [hprod]
      linear_combination -(Polynomial.aeval z' Q) ^ 4 * hD_Pstar -
        (Polynomial.aeval z' Q) ^ 4 * Polynomial.aeval v P_star.derivative * hY_hK
    exact tangency_dvd_P_star hr₁ hcop_RQ hZ_deg ⟨_, hpoly_tan⟩
  -- Gauss descent: P_star → primitive P_R2 : Polynomial (R2 E)
  obtain ⟨s_P, P₀, hs_P, hP₀_map⟩ := clear_denom_poly hfrac P_star
  have hP₀_ne : P₀ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hP₀_map
    have hCne : (Polynomial.C (ι₂ s_P) : Polynomial K) ≠ 0 :=
      (map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr ((map_ne_zero_iff ι₂ hinj).mpr hs_P)
    exact mul_ne_zero hCne hP_ne hP₀_map.symm
  obtain ⟨c_P, P_R2, hc_P, hP_prim, hP₀_fac⟩ := exists_primitive_of_ufd hP₀_ne
  have hP_R2_ne : P_R2 ≠ 0 := fun h0 => hP₀_ne (by rw [hP₀_fac, h0, mul_zero])
  let lam_P : K := ι₂ s_P / ι₂ c_P
  have hlam_ne : lam_P ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff ι₂ hinj).mpr hs_P) ((map_ne_zero_iff ι₂ hinj).mpr hc_P)
  have hP_R2_map : P_R2.map ι₂ = Polynomial.C lam_P * P_star := by
    have hc_ne_K : (Polynomial.C (ι₂ c_P) : Polynomial K) ≠ 0 :=
      (map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr ((map_ne_zero_iff ι₂ hinj).mpr hc_P)
    apply mul_left_cancel₀ hc_ne_K
    rw [← Polynomial.map_C, ← Polynomial.map_mul, ← hP₀_fac, hP₀_map, Polynomial.map_C,
      ← mul_assoc, ← map_mul]
    congr 1; congr 1
    exact (mul_div_cancel₀ _ ((map_ne_zero_iff ι₂ hinj).mpr hc_P)).symm
  have hP_R2_deg : P_R2.natDegree = P_star.natDegree := by
    have h1 : (P_R2.map ι₂).natDegree = P_R2.natDegree := Polynomial.natDegree_map_eq_of_injective hinj P_R2
    rw [← h1, hP_R2_map, Polynomial.natDegree_C_mul hlam_ne]
  -- Gauss descent: J_K = h_K^2 * P_star → J_R2 = G_R2^2 * C U_R2 * P_R2
  obtain ⟨s_h, h₀, hs_h, hh₀_map⟩ := clear_denom_poly hfrac h_K
  have hh₀_ne : h₀ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hh₀_map
    have hCne : (Polynomial.C (ι₂ s_h) : Polynomial K) ≠ 0 :=
      (map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr ((map_ne_zero_iff ι₂ hinj).mpr hs_h)
    exact mul_ne_zero hCne hhK_ne hh₀_map.symm
  obtain ⟨c_h, h_prim, hc_h, hh_prim, hh₀_fac⟩ := exists_primitive_of_ufd hh₀_ne
  obtain ⟨c_J, J_prim, hc_J, hJ_prim, hJ_fac⟩ := exists_primitive_of_ufd hJ_R2_ne
  have hJ_R2_eq : Polynomial.C (s_P * s_h ^ 2 * c_J) * J_prim =
      Polynomial.C (c_P * c_h ^ 2) * (h_prim ^ 2 * P_R2) := by
    apply hmap_inj
    change (Polynomial.C (s_P * s_h ^ 2 * c_J) * J_prim).map ι₂ =
      (Polynomial.C (c_P * c_h ^ 2) * (h_prim ^ 2 * P_R2)).map ι₂
    have hLHS : (Polynomial.C (s_P * s_h ^ 2 * c_J) * J_prim).map ι₂ =
        Polynomial.C (ι₂ s_P * (ι₂ s_h) ^ 2) * J_K := by
      have h1 : Polynomial.C (s_P * s_h ^ 2 * c_J) * J_prim =
          Polynomial.C (s_P * s_h ^ 2) * J_R2 := by
        rw [hJ_fac, ← mul_assoc, ← map_mul]
      rw [h1, Polynomial.map_mul, Polynomial.map_C, map_mul, map_pow]
    have hRHS : (Polynomial.C (c_P * c_h ^ 2) * (h_prim ^ 2 * P_R2)).map ι₂ =
        Polynomial.C (ι₂ s_P * (ι₂ s_h) ^ 2) * (h_K ^ 2 * P_star) := by
      have h1 : Polynomial.C (c_P * c_h ^ 2) * (h_prim ^ 2 * P_R2) = h₀ ^ 2 * P₀ := by
        rw [hh₀_fac, hP₀_fac, mul_pow, map_mul, map_pow]; ring
      rw [h1, Polynomial.map_mul, Polynomial.map_pow, hh₀_map, hP₀_map, mul_pow, ← map_pow]
      simp only [map_mul, map_pow]; ring
    rw [hLHS, hRHS, hJK_fac]
  have hhP_prim : (h_prim ^ 2 * P_R2).IsPrimitive := by
    rw [sq]; exact isPrimitive_mul_of_ufd (isPrimitive_mul_of_ufd hh_prim hh_prim) hP_prim
  have ha_ne : s_P * s_h ^ 2 * c_J ≠ 0 := mul_ne_zero (mul_ne_zero hs_P (pow_ne_zero 2 hs_h)) hc_J
  obtain ⟨u_J, _, hJ_prim_eq⟩ := unit_of_C_mul_eq_C_mul_of_isPrimitive hJ_prim hhP_prim ha_ne hJ_R2_eq
  obtain ⟨g₀, U_R2, hU_eq, hU_sq⟩ := ufd_sq_mul_sqfree (mul_ne_zero hc_J u_J.ne_zero)
  let G_R2 : Polynomial (R2 E) := Polynomial.C g₀ * h_prim
  have hJ_final : J_R2 = G_R2 ^ 2 * Polynomial.C U_R2 * P_R2 := by
    rw [hJ_fac, hJ_prim_eq, ← mul_assoc, ← map_mul, hU_eq, map_mul, map_pow]
    simp only [G_R2, mul_pow]; ring
  have hG_ne : G_R2 ≠ 0 := fun h0 => hJ_R2_ne (by rw [hJ_final, h0, zero_pow (by decide), zero_mul, zero_mul])
  have hU_ne : U_R2 ≠ 0 := fun h0 => hJ_R2_ne (by rw [hJ_final, h0, map_zero, mul_zero, zero_mul])
  -- Gauss descent of tangency: P_R2 ∣ toPolyR2 E (Z P)
  let P_mv : MvPolynomial Coord E := fromPolyR2 E P_R2
  have haP_mv : active P_mv 2 := fromPolyR2_active P_R2
  let Z_R2 : Polynomial (R2 E) := toPolyR2 E (dr d₀ c ![c * MX 1, c * MX 2, M, 0] P_mv)
  have hZ_map : Z_R2.map ι₂ = bd.Z_op c_K M_K (P_R2.map ι₂) := by
    have h := bd.toPolyR2_Z_op hac haM haP_mv
    have hP_to : toPolyR2 E P_mv = P_R2 := toPolyR2_fromPolyR2 P_R2
    rw [hP_to] at h
    convert h using 2
    exact Subtype.ext hc_K_val
  have hP_R2_dvd_ZK : P_R2.map ι₂ ∣ Z_R2.map ι₂ := by
    rw [hZ_map, hP_R2_map, bd.Z_op_mul]
    obtain ⟨Q_K, hQK⟩ := hP_tan
    refine ⟨Polynomial.C lam_P⁻¹ * bd.Z_op c_K M_K (Polynomial.C lam_P) + Q_K, ?_⟩
    have h1 : Polynomial.C lam_P * Polynomial.C lam_P⁻¹ = (1 : Polynomial K) := by
      rw [← map_mul, mul_inv_cancel₀ hlam_ne, map_one]
    rw [hQK]
    linear_combination bd.Z_op c_K M_K (Polynomial.C lam_P) * P_star * h1.symm
  obtain ⟨Q_K, hQK⟩ := hP_R2_dvd_ZK
  obtain ⟨Q_R2, hQ_R2⟩ : ∃ Q_R2 : Polynomial (R2 E), Z_R2 = Q_R2 * P_R2 := by
    by_cases hZ0 : Z_R2 = 0
    · exact ⟨0, by rw [hZ0, zero_mul]⟩
    · obtain ⟨s_Q, Q₀, hs_Q, hQ₀_map⟩ := clear_denom_poly hfrac Q_K
      have hCZ : Polynomial.C s_Q * Z_R2 = Q₀ * P_R2 := by
        apply hmap_inj
        change (Polynomial.C s_Q * Z_R2).map ι₂ = (Q₀ * P_R2).map ι₂
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hQ₀_map, hQK]
        ring
      have hQ₀_ne : Q₀ ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hCZ
        have hCne : (Polynomial.C s_Q : Polynomial (R2 E)) ≠ 0 :=
          (map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr hs_Q
        exact mul_ne_zero hCne hZ0 hCZ
      obtain ⟨c_Z, Z_prim, hc_Z, hZ_prim, hZ_fac⟩ := exists_primitive_of_ufd hZ0
      obtain ⟨c_Q, Q_prim, hc_Q, hQ_prim, hQ_fac⟩ := exists_primitive_of_ufd hQ₀_ne
      have heq_prim : Polynomial.C (s_Q * c_Z) * Z_prim =
          Polynomial.C c_Q * (Q_prim * P_R2) := by
        rw [map_mul, mul_assoc, ← hZ_fac, hCZ, hQ_fac, mul_assoc]
      obtain ⟨u_Z, _, hZ_eq⟩ := unit_of_C_mul_eq_C_mul_of_isPrimitive hZ_prim
        (isPrimitive_mul_of_ufd hQ_prim hP_prim) (mul_ne_zero hs_Q hc_Z) heq_prim
      exact ⟨Polynomial.C (c_Z * (u_Z : R2 E)) * Q_prim, by
        rw [hZ_fac, hZ_eq, map_mul]; ring⟩
  -- Leading coefficient (P_R2.coeff m).degreeOf 1 = 0
  have hpm_y0 : (P_R2.coeff P_R2.natDegree).degreeOf 1 = 0 := by
    let m := P_R2.natDegree
    let p_m : R2 E := P_R2.coeff m
    have hpm_ne : p_m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_R2_ne
    have hZ_deg_le : Z_R2.natDegree ≤ m + 1 := by
      have h1 : (Z_R2.map ι₂).natDegree = Z_R2.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj Z_R2
      rw [← h1, hZ_map]
      unfold BaseDerivs.Z_op
      have hPmap_deg : (P_R2.map ι₂).natDegree = m :=
        Polynomial.natDegree_map_eq_of_injective hinj P_R2
      have hT_deg : (coeffDer bd.T (P_R2.map ι₂)).natDegree ≤ m :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
          rw [coeffDer_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      have hdy_deg : (coeffDer bd.dy (P_R2.map ι₂)).natDegree ≤ m :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
          rw [coeffDer_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      have hterm1 : (Polynomial.C c_K * (coeffDer bd.T (P_R2.map ι₂) +
          Polynomial.X * coeffDer bd.dy (P_R2.map ι₂))).natDegree ≤ m + 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by omega)
            ((Polynomial.natDegree_mul_le).trans (by simp; omega))))
      have hterm2 : (M_K * (P_R2.map ι₂).derivative).natDegree ≤ m :=
        (Polynomial.natDegree_mul_le).trans (by
          have := Polynomial.natDegree_derivative_le (p := P_R2.map ι₂); omega)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le hterm1 (by omega))
    have hQR2_deg : Q_R2.natDegree ≤ 1 := by
      by_cases hQ0 : Q_R2 = 0
      · rw [hQ0, Polynomial.natDegree_zero]; omega
      · rw [hQ_R2, Polynomial.natDegree_mul hQ0 hP_R2_ne] at hZ_deg_le; omega
    have hcoeff_K : (Z_R2.map ι₂).coeff (m + 1) = ι₂ (c_R2 * dy_R2 E p_m) := by
      rw [hZ_map, BaseDerivs.Z_op, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_add, Polynomial.coeff_X_mul, coeffDer_coeff, coeffDer_coeff]
      have hPmap_deg : (P_R2.map ι₂).natDegree = m :=
        Polynomial.natDegree_map_eq_of_injective hinj P_R2
      have hcT : (P_R2.map ι₂).coeff (m + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hcMP' : (M_K * (P_R2.map ι₂).derivative).coeff (m + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have h1 : (M_K * (P_R2.map ι₂).derivative).natDegree ≤ m :=
            (Polynomial.natDegree_mul_le).trans (by
              have := Polynomial.natDegree_derivative_le (p := P_R2.map ι₂); omega)
          omega)
      rw [hcT, map_zero, zero_add, hcMP', add_zero, Polynomial.coeff_map]
      change c_K * bd.dy (baseMap2 φ p_m) = ι₂ (c_R2 * dy_R2 E p_m)
      rw [bd.dy_map, map_mul]; rfl
    have hcoeff_RHS : (Z_R2.map ι₂).coeff (m + 1) = ι₂ (Q_R2.coeff 1 * p_m) := by
      rw [hQ_R2, Polynomial.coeff_map, Polynomial.coeff_mul]
      have hsum : ∑ x ∈ Finset.antidiagonal (m + 1), Q_R2.coeff x.1 * P_R2.coeff x.2 =
          Q_R2.coeff 1 * p_m := by
        rw [Finset.sum_eq_single (1, m)]
        · intro x hx hne
          have hadd := Finset.mem_antidiagonal.mp hx
          by_cases hx1 : x.1 ≤ 1
          · have hx2 : m < x.2 := by
              by_contra hle
              apply hne; exact Prod.ext (by omega) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, mul_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q_R2.natDegree < x.1), zero_mul]
        · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim
      rw [hsum]
    have hdiv_pm : p_m ∣ c_R2 * dy_R2 E p_m :=
      ⟨Q_R2.coeff 1, (hinj (hcoeff_K.symm.trans hcoeff_RHS)).trans (mul_comm _ _)⟩
    have hpm_lt : p_m.degreeOf 1 < 2130706433 := by
      have hJ_lc : J_R2.leadingCoeff = G_R2.leadingCoeff ^ 2 * U_R2 * p_m := by
        rw [hJ_final, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
          Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_C]
        rfl
      have hJ_lc_ne : J_R2.coeff J_R2.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hJ_R2_ne
      have hJ_y := toPolyR2_coeff_y_deg_le haJ hidx_J hJ_lc_ne
      change J_R2.leadingCoeff.degreeOf 1 + 2 * J_R2.natDegree ≤ 6 at hJ_y
      have hpm_le : p_m.degreeOf 1 ≤ J_R2.leadingCoeff.degreeOf 1 := by
        rw [hJ_lc, degreeOf_mul_eq (mul_ne_zero (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hG_ne)) hU_ne) hpm_ne]
        omega
      omega
    exact y_deg_zero_of_dvd_mul_dy hc_R2_ne hc_R2_y0 hpm_ne hpm_lt hdiv_pm
  exact ⟨G_R2, P_R2, Q_R2, U_R2, h_K, lam_P, hG_ne, hP_R2_ne, hU_ne, hlam_ne,
    hJ_final, hP_prim, hU_sq, hP_R2_map, hJK_fac, by omega, by omega, hQ_R2, hpm_y0⟩

end PartE_Main
end PartE_BranchAndTangency

section PartF_VerticalIndexZero

section AbstractPoleAndSquare
variable {K : Type} [Field K] [CharP K 2130706433]

/-- Abstract pole classification when `J_K.natDegree ≤ 2` and `N_Y^2 = Q^4 * homSub Q R d 2 J_K`. -/
private theorem pole_class_of_sq_eq (T dy : Derivation ℤ K K)
    {c_K d q₁ q₀ r₁ r₀ M₁ M₀ : K} (hc : c_K ≠ 0)
    (hcop : IsCoprime (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)
      (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀))
    {J_K : Polynomial K}
    (hNY_sq :
      let Q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
      let R : Polynomial K := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
      let N_w : Polynomial K :=
        Q ^ 3 * Polynomial.C (T d) + Q ^ 2 * (Polynomial.C d * Q + R) * Polynomial.C (dy d) +
        Q * (Q * coeffDer T R + (Polynomial.C d * Q + R) * coeffDer dy R) -
        R * (Q * coeffDer T Q + (Polynomial.C d * Q + R) * coeffDer dy Q)
      let N_Y : Polynomial K :=
        Polynomial.C c_K * N_w - Q ^ 2 * (Polynomial.C M₁ * (Polynomial.C d * Q + R) + Polynomial.C M₀ * Q)
      N_Y ^ 2 = Q ^ 4 * homSub Q R d 2 J_K) :
    let Q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
    let R : Polynomial K := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
    let S_star : Polynomial K :=
      Polynomial.C c_K * (coeffDer T R + Polynomial.C d * coeffDer T Q) +
        Polynomial.C (c_K * dy d - M₁) * R
    let W_lin : Polynomial K :=
      Polynomial.C (c_K * T d + c_K * d * dy d - M₁ * d - M₀)
    dy q₁ = 0 ∧ dy q₀ = 0 ∧ dy r₁ = T q₁ ∧ dy r₀ = T q₀ ∧
      (S_star + Q * W_lin) ^ 2 = homSub Q R d 2 J_K := by
  intro Q R S_star W_lin
  let N_w : Polynomial K :=
    Q ^ 3 * Polynomial.C (T d) + Q ^ 2 * (Polynomial.C d * Q + R) * Polynomial.C (dy d) +
    Q * (Q * coeffDer T R + (Polynomial.C d * Q + R) * coeffDer dy R) -
    R * (Q * coeffDer T Q + (Polynomial.C d * Q + R) * coeffDer dy Q)
  let N_Y : Polynomial K :=
    Polynomial.C c_K * N_w - Q ^ 2 * (Polynomial.C M₁ * (Polynomial.C d * Q + R) + Polynomial.C M₀ * Q)
  change N_Y ^ 2 = Q ^ 4 * homSub Q R d 2 J_K at hNY_sq
  have hQ_deg : Q.natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have h2 : (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
        ((Polynomial.natDegree_C _).le.trans (by omega)))
    have hadd : Q = Polynomial.X ^ 2 + (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) := by
      simp [Q, add_assoc]
    rw [hadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  have hQ2_dvd_NY : Q ^ 2 ∣ N_Y :=
    poly_dvd_of_sq_dvd_sq ⟨homSub Q R d 2 J_K, by rw [← pow_mul]; exact hNY_sq⟩
  have hQ_dvd_NY : Q ∣ N_Y := (dvd_pow_self Q (by decide : 2 ≠ 0)).trans hQ2_dvd_NY
  have cancelR : ∀ A : Polynomial K, Q ∣ R * A → Q ∣ A := by
    intro A ⟨k, hk⟩
    obtain ⟨u, v, huv⟩ := hcop
    change u * R + v * Q = 1 at huv
    refine ⟨u * k + v * A, ?_⟩
    linear_combination A * huv.symm + u * hk
  have cancelC : ∀ A : Polynomial K, Q ∣ Polynomial.C c_K * A → Q ∣ A := by
    intro A ⟨k, hk⟩
    refine ⟨Polynomial.C c_K⁻¹ * k, ?_⟩
    have h1 : Polynomial.C c_K⁻¹ * Polynomial.C c_K = (1 : Polynomial K) := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    linear_combination Polynomial.C c_K⁻¹ * hk + A * h1.symm
  -- Compute coeffDer dy Q, coeffDer T Q, coeffDer dy R explicitly
  have hdyQ_eq : coeffDer dy Q = Polynomial.C (dy q₁) * Polynomial.X + Polynomial.C (dy q₀) := by
    ext i
    rw [coeffDer_coeff]
    match i with
    | 0 => simp [Q]
    | 1 => simp [Q]
    | 2 => simp [Q, Polynomial.coeff_X_pow]
    | n + 3 => simp [Q, Polynomial.coeff_X_pow]
  have hTQ_eq : coeffDer T Q = Polynomial.C (T q₁) * Polynomial.X + Polynomial.C (T q₀) := by
    ext i
    rw [coeffDer_coeff]
    match i with
    | 0 => simp [Q]
    | 1 => simp [Q]
    | 2 => simp [Q, Polynomial.coeff_X_pow]
    | n + 3 => simp [Q, Polynomial.coeff_X_pow]
  have hdyR_eq : coeffDer dy R = Polynomial.C (dy r₁) * Polynomial.X + Polynomial.C (dy r₀) := by
    ext i
    rw [coeffDer_coeff]
    match i with
    | 0 => simp [R]
    | 1 => simp [R]
    | n + 2 => simp [R]
  -- Step 1: Q ∣ N_Y → coeffDer dy Q = 0
  have hNY_modQ : Q ∣ Polynomial.C c_K * (R * (R * coeffDer dy Q)) := by
    have hsplit : N_Y + Polynomial.C c_K * (R * (R * coeffDer dy Q)) =
        Q * (Polynomial.C c_K * (Q ^ 2 * Polynomial.C (T d) +
          Q * (Polynomial.C d * Q + R) * Polynomial.C (dy d) +
          Q * coeffDer T R + (Polynomial.C d * Q + R) * coeffDer dy R -
          R * coeffDer T Q - R * Polynomial.C d * coeffDer dy Q) -
          Q * (Polynomial.C M₁ * (Polynomial.C d * Q + R) + Polynomial.C M₀ * Q)) := by
      simp only [N_Y, N_w]; ring
    have hd1 : Q ∣ N_Y + Polynomial.C c_K * (R * (R * coeffDer dy Q)) := ⟨_, hsplit⟩
    have hd2 := dvd_sub hd1 hQ_dvd_NY
    rwa [add_sub_cancel_left] at hd2
  have hQ_dvd_dyQ : Q ∣ coeffDer dy Q := cancelR _ (cancelR _ (cancelC _ hNY_modQ))
  have hdyQ_deg : (coeffDer dy Q).natDegree ≤ 1 := by
    rw [hdyQ_eq]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
      ((Polynomial.natDegree_C _).le.trans (by omega)))
  have hdyQ0 : coeffDer dy Q = 0 := by
    by_contra hne
    have := Polynomial.natDegree_le_of_dvd hQ_dvd_dyQ hne
    omega
  have hdyq1 : dy q₁ = 0 := by
    have := congrArg (fun p : Polynomial K => p.coeff 1) hdyQ0
    simpa [hdyQ_eq] using this
  have hdyq0 : dy q₀ = 0 := by
    have := congrArg (fun p : Polynomial K => p.coeff 0) hdyQ0
    simpa [hdyQ_eq] using this
  -- Step 2: Q^2 ∣ N_Y → coeffDer dy R = coeffDer T Q
  have hNY_group : N_Y =
      Q * (Polynomial.C c_K * (R * (coeffDer dy R - coeffDer T Q))) +
      Q ^ 2 * (Polynomial.C c_K * (coeffDer T R + Polynomial.C d * coeffDer dy R) +
        Polynomial.C (c_K * dy d - M₁) * R + Q * W_lin) := by
    simp only [N_Y, N_w, W_lin, hdyQ0, mul_zero, add_zero, map_sub, map_add, map_mul]
    ring
  have hQ_dvd_diff : Q ∣ coeffDer dy R - coeffDer T Q := by
    have hQ2_dvd_term : Q ^ 2 ∣ Q * (Polynomial.C c_K * (R * (coeffDer dy R - coeffDer T Q))) := by
      have h1 : Q * (Polynomial.C c_K * (R * (coeffDer dy R - coeffDer T Q))) =
          N_Y - Q ^ 2 * (Polynomial.C c_K * (coeffDer T R + Polynomial.C d * coeffDer dy R) +
            Polynomial.C (c_K * dy d - M₁) * R + Q * W_lin) := by
        linear_combination -hNY_group
      rw [h1]
      exact dvd_sub hQ2_dvd_NY (dvd_mul_right _ _)
    obtain ⟨k, hk⟩ := hQ2_dvd_term
    have hQ_dvd1 : Q ∣ Polynomial.C c_K * (R * (coeffDer dy R - coeffDer T Q)) := by
      refine ⟨k, mul_left_cancel₀ hQ_ne ?_⟩
      linear_combination hk
    exact cancelR _ (cancelC _ hQ_dvd1)
  have hdiff_eq : coeffDer dy R - coeffDer T Q =
      Polynomial.C (dy r₁ - T q₁) * Polynomial.X + Polynomial.C (dy r₀ - T q₀) := by
    rw [hdyR_eq, hTQ_eq]; simp only [map_sub]; ring
  have hdiff_deg : (coeffDer dy R - coeffDer T Q).natDegree ≤ 1 := by
    rw [hdiff_eq]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
      ((Polynomial.natDegree_C _).le.trans (by omega)))
  have hdiff0 : coeffDer dy R - coeffDer T Q = 0 := by
    by_contra hne
    have := Polynomial.natDegree_le_of_dvd hQ_dvd_diff hne
    omega
  have hdyR_eq_TQ : coeffDer dy R = coeffDer T Q := sub_eq_zero.mp hdiff0
  have hdyr1 : dy r₁ = T q₁ := sub_eq_zero.mp (by
    have := congrArg (fun p : Polynomial K => p.coeff 1) hdiff0
    simpa [hdiff_eq] using this)
  have hdyr0 : dy r₀ = T q₀ := sub_eq_zero.mp (by
    have := congrArg (fun p : Polynomial K => p.coeff 0) hdiff0
    simpa [hdiff_eq] using this)
  -- Step 3: Cancel Q^4 to obtain (S_star + Q * W_lin)^2 = homSub Q R d 2 J_K
  have hNY_fac : N_Y = Q ^ 2 * (S_star + Q * W_lin) := by
    rw [hNY_group, hdiff0, mul_zero, mul_zero, mul_zero, zero_add, hdyR_eq_TQ]
  have hsq : (S_star + Q * W_lin) ^ 2 = homSub Q R d 2 J_K := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hQ_ne)
    rw [← hNY_sq, hNY_fac, mul_pow, ← pow_mul]
  exact ⟨hdyq1, hdyq0, hdyr1, hdyr0, hsq⟩

/-- Abstract deg-2 square extraction in `Polynomial C₁` (`IsAlgClosed C₁`). -/
private theorem square_in_algClosed_deg2 {C₀ C₁ : Type*} [Field C₀] [Field C₁]
    [Algebra C₀ C₁] [IsAlgClosed C₁]
    {q₁ q₀ : C₀} {s₁ s₀ r₁ r₀ D_d J₂ : Polynomial C₀}
    (hDd : D_d ≠ 0)
    (hres : r₀ ^ 2 - r₁ * r₀ * Polynomial.C q₁ + r₁ ^ 2 * Polynomial.C q₀ ≠ 0)
    (h1 : 2 * s₁ * s₀ - 2 * D_d ^ 4 * J₂ * r₁ * r₀ =
      (s₁ ^ 2 - D_d ^ 4 * J₂ * r₁ ^ 2) * Polynomial.C q₁)
    (h0 : s₀ ^ 2 - D_d ^ 4 * J₂ * r₀ ^ 2 =
      (s₁ ^ 2 - D_d ^ 4 * J₂ * r₁ ^ 2) * Polynomial.C q₀) :
    ∃ W : Polynomial C₁, J₂.map (algebraMap C₀ C₁) = W ^ 2 := by
  let ι : C₀ →+* C₁ := algebraMap C₀ C₁
  let Q₁ : Polynomial C₁ := Polynomial.X ^ 2 + Polynomial.C (ι q₁) * Polynomial.X + Polynomial.C (ι q₀)
  have hQ1_deg : Q₁.natDegree = 2 := by
    have ha : (Polynomial.X ^ 2 : Polynomial C₁).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have hb : (Polynomial.C (ι q₁) * Polynomial.X + Polynomial.C (ι q₀)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
        ((Polynomial.natDegree_C _).le.trans (by omega)))
    have hadd : Q₁ = Polynomial.X ^ 2 + (Polynomial.C (ι q₁) * Polynomial.X + Polynomial.C (ι q₀)) := by
      simp [Q₁, add_assoc]
    rw [hadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), ha]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q₁
    (Polynomial.degree_ne_of_natDegree_ne (by rw [hQ1_deg]; decide : Q₁.natDegree ≠ 0))
  have hα_eq : α ^ 2 + ι q₁ * α + ι q₀ = 0 := by
    simpa [Q₁, Polynomial.IsRoot] using hα
  have hα_C : Polynomial.C α ^ 2 + Polynomial.C (ι q₁) * Polynomial.C α + Polynomial.C (ι q₀) =
      (0 : Polynomial C₁) := by
    rw [← map_pow, ← map_mul, ← map_add, ← map_add, hα_eq, map_zero]
  let s₁' := s₁.map ι
  let s₀' := s₀.map ι
  let r₁' := r₁.map ι
  let r₀' := r₀.map ι
  let D_d' := D_d.map ι
  let J₂' := J₂.map ι
  have h1' : 2 * s₁' * s₀' - 2 * D_d' ^ 4 * J₂' * r₁' * r₀' =
      (s₁' ^ 2 - D_d' ^ 4 * J₂' * r₁' ^ 2) * Polynomial.C (ι q₁) := by
    have := congrArg (Polynomial.mapRingHom ι) h1
    simpa only [map_sub, map_mul, map_pow, map_ofNat, Polynomial.coe_mapRingHom,
      Polynomial.map_C] using this
  have h0' : s₀' ^ 2 - D_d' ^ 4 * J₂' * r₀' ^ 2 =
      (s₁' ^ 2 - D_d' ^ 4 * J₂' * r₁' ^ 2) * Polynomial.C (ι q₀) := by
    have := congrArg (Polynomial.mapRingHom ι) h0
    simpa only [map_sub, map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_C] using this
  have hsq : (Polynomial.C α * s₁' + s₀') ^ 2 =
      (D_d' ^ 2 * (Polynomial.C α * r₁' + r₀')) ^ 2 * J₂' := by
    linear_combination (s₁' ^ 2 - D_d' ^ 4 * J₂' * r₁' ^ 2) * hα_C +
      Polynomial.C α * h1' + h0'
  have hB_ne : D_d' ^ 2 * (Polynomial.C α * r₁' + r₀') ≠ 0 := by
    have hDd' : D_d' ≠ 0 :=
      (map_ne_zero_iff (Polynomial.mapRingHom ι) (Polynomial.map_injective ι ι.injective)).mpr hDd
    refine mul_ne_zero (pow_ne_zero 2 hDd') ?_
    intro hlin
    have hres' : r₀' ^ 2 - r₁' * r₀' * Polynomial.C (ι q₁) + r₁' ^ 2 * Polynomial.C (ι q₀) ≠ 0 := by
      have hne := (map_ne_zero_iff (Polynomial.mapRingHom ι)
        (Polynomial.map_injective ι ι.injective)).mpr hres
      simpa only [map_add, map_sub, map_mul, map_pow, Polynomial.coe_mapRingHom,
        Polynomial.map_C] using hne
    apply hres'
    have hr0 : r₀' = -Polynomial.C α * r₁' := by linear_combination hlin
    rw [hr0]
    linear_combination r₁' ^ 2 * hα_C
  exact poly_isSquare_of_sq_eq_sq_mul hB_ne hsq

/-- Abstract deg-1 square extraction in `Polynomial C₁` (`IsAlgClosed C₁`). -/
private theorem square_in_algClosed_deg1 {C₀ C₁ : Type*} [Field C₀] [Field C₁]
    [Algebra C₀ C₁] [IsAlgClosed C₁]
    {γ : C₀} (hγ : γ ≠ 0) {s₁ D_d J₁ : Polynomial C₀} (hDd : D_d ≠ 0)
    (heq : s₁ ^ 2 = D_d ^ 4 * J₁ * Polynomial.C γ) :
    ∃ W : Polynomial C₁, J₁.map (algebraMap C₀ C₁) = W ^ 2 := by
  let ι : C₀ →+* C₁ := algebraMap C₀ C₁
  have hγ' : ι γ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hγ
  let P_t : Polynomial C₁ := Polynomial.X ^ 2 - Polynomial.C (ι γ)⁻¹
  have hPt_deg : P_t.natDegree = 2 := by
    rw [show P_t = Polynomial.X ^ 2 + Polynomial.C (-(ι γ)⁻¹) by simp [P_t, sub_eq_add_neg],
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P_t
    (Polynomial.degree_ne_of_natDegree_ne (by rw [hPt_deg]; decide : P_t.natDegree ≠ 0))
  have ht2 : t ^ 2 * ι γ = 1 := by
    have h1 : t ^ 2 = (ι γ)⁻¹ := sub_eq_zero.mp (by simpa [P_t, Polynomial.IsRoot] using ht)
    rw [h1, inv_mul_cancel₀ hγ']
  have htC : Polynomial.C t ^ 2 * Polynomial.C (ι γ) = (1 : Polynomial C₁) := by
    rw [← map_pow, ← map_mul, ht2, map_one]
  have heq' : (s₁.map ι) ^ 2 = (D_d.map ι) ^ 4 * (J₁.map ι) * Polynomial.C (ι γ) := by
    have := congrArg (Polynomial.mapRingHom ι) heq
    simpa only [map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_C] using this
  have hsq : (Polynomial.C t * s₁.map ι) ^ 2 = ((D_d.map ι) ^ 2) ^ 2 * J₁.map ι := by
    rw [mul_pow, heq']
    linear_combination (D_d.map ι) ^ 4 * J₁.map ι * htC
  have hDd' : (D_d.map ι) ^ 2 ≠ 0 := pow_ne_zero 2
    ((map_ne_zero_iff (Polynomial.mapRingHom ι) (Polynomial.map_injective ι ι.injective)).mpr hDd)
  exact poly_isSquare_of_sq_eq_sq_mul hDd' hsq

/-- Extract squareness of `U` from `g₀^2 * U * C c_pm = W^2` over an algebraically closed field. -/
private theorem isSquare_extract_coeff {C₁ : Type*} [Field C₁] [IsAlgClosed C₁]
    {c_pm : C₁} (hc : c_pm ≠ 0) {g₀ U W : Polynomial C₁} (hg₀ : g₀ ≠ 0)
    (heq : g₀ ^ 2 * U * Polynomial.C c_pm = W ^ 2) :
    ∃ V : Polynomial C₁, U = V ^ 2 := by
  let P_t : Polynomial C₁ := Polynomial.X ^ 2 - Polynomial.C c_pm⁻¹
  have hPt_deg : P_t.natDegree = 2 := by
    rw [show P_t = Polynomial.X ^ 2 + Polynomial.C (-c_pm⁻¹) by simp [P_t, sub_eq_add_neg],
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P_t
    (Polynomial.degree_ne_of_natDegree_ne (by rw [hPt_deg]; decide : P_t.natDegree ≠ 0))
  have ht2 : t ^ 2 * c_pm = 1 := by
    have h1 : t ^ 2 = c_pm⁻¹ := sub_eq_zero.mp (by simpa [P_t, Polynomial.IsRoot] using ht)
    rw [h1, inv_mul_cancel₀ hc]
  have htC : Polynomial.C t ^ 2 * Polynomial.C c_pm = (1 : Polynomial C₁) := by
    rw [← map_pow, ← map_mul, ht2, map_one]
  have hsq : (Polynomial.C t * W) ^ 2 = g₀ ^ 2 * U := by
    rw [mul_pow, ← heq]
    linear_combination g₀ ^ 2 * U * htC
  exact poly_isSquare_of_sq_eq_sq_mul hg₀ hsq

end AbstractPoleAndSquare

section PolyInYBridge
variable {E : Type} [Field E]

/-- View `R2 E = E[X 0, X 1]` as a univariate polynomial in `X 1` over `E[X 0]`. -/
def toPoly1 (E : Type) [Field E] : R2 E →ₐ[E] Polynomial (Polynomial E) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

/-- Inverse of `toPoly1`. -/
def fromPoly1 (E : Type) [Field E] : Polynomial (Polynomial E) →ₐ[E] R2 E :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)))
    (MvPolynomial.X (1 : Fin 2)) (fun _ => Commute.all _ _)

theorem fromPoly1_C (a : Polynomial E) :
    fromPoly1 E (Polynomial.C a) = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) a := by
  simp [fromPoly1]

theorem fromPoly1_X : fromPoly1 E Polynomial.X = MvPolynomial.X (1 : Fin 2) := by
  simp [fromPoly1]

theorem toPoly1_fromPoly1 (f : Polynomial (Polynomial E)) : toPoly1 E (fromPoly1 E f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fromPoly1_C, fromPoly1_X,
      map_mul, map_pow]
    have hX : toPoly1 E (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by simp [toPoly1]
    have hC : toPoly1 E (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) a) = Polynomial.C a := by
      induction a using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial k e =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [toPoly1, map_mul, map_pow]
    rw [hC, hX]

theorem fromPoly1_toPoly1 (p : R2 E) : fromPoly1 E (toPoly1 E p) = p := by
  induction p using MvPolynomial.induction_on with
  | C e => simp [toPoly1, fromPoly1]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp [toPoly1, fromPoly1]
    · simp [toPoly1, fromPoly1]

theorem toPoly1_natDegree_eq (p : R2 E) : (toPoly1 E p).natDegree = p.degreeOf 1 := by
  by_cases hp : p = 0
  · subst hp; simp
  have hle1 : (toPoly1 E p).natDegree ≤ p.degreeOf 1 := by
    conv_lhs => rw [as_sum p, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ν hν => ?_)
    have hmon : toPoly1 E (monomial ν (p.coeff ν)) =
        Polynomial.C (Polynomial.C (p.coeff ν) * Polynomial.X ^ (ν 0)) * Polynomial.X ^ (ν 1) := by
      rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      unfold Finsupp.prod; rw [map_prod]; simp_rw [map_pow]
      have hsub : ν.support ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.prod_subset hsub (fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]), Fin.prod_univ_two]
      simp [toPoly1, IsScalarTower.algebraMap_apply E (Polynomial E) (Polynomial (Polynomial E)),
        Polynomial.algebraMap_eq, map_mul, map_pow]
      ring
    dsimp only [Function.comp_apply]
    rw [hmon]
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun μ : Fin 2 →₀ ℕ => μ 1) hν
  have hle2 : p.degreeOf 1 ≤ (toPoly1 E p).natDegree := by
    have hfrom' (f : Polynomial (Polynomial E)) : (fromPoly1 E f).degreeOf 1 ≤ f.natDegree := by
      conv_lhs => rw [Polynomial.as_sum_range f, map_sum]
      have hsum_deg : ∀ (S : Finset ℕ) (g : ℕ → R2 E) (N : ℕ),
          (∀ i ∈ S, (g i).degreeOf 1 ≤ N) → (∑ i ∈ S, g i).degreeOf 1 ≤ N := by
        intro S g N hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha]
          exact (degreeOf_add_le 1 _ _).trans (max_le (hS a (Finset.mem_insert_self ..))
            (ih fun i hi => hS i (Finset.mem_insert_of_mem hi)))
      refine hsum_deg _ _ _ fun i hi => ?_
      have hik : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fromPoly1_C, fromPoly1_X]
      have hd0 : (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : R2 E) (f.coeff i)).degreeOf 1 = 0 := by
        induction f.coeff i using Polynomial.induction_on' with
        | add x y hx hy =>
          rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le 1 _ _).trans (by omega))
        | monomial m e =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X]
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le 1 _ _).trans ?_)
          have hC0 : (algebraMap E (R2 E) e).degreeOf 1 = 0 := by
            rw [MvPolynomial.algebraMap_eq]; simp
          have hX0 : (MvPolynomial.X (0 : Fin 2) ^ m : R2 E).degreeOf 1 = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le 1 (MvPolynomial.X (0 : Fin 2) : R2 E) m).trans ?_)
            simp [degreeOf_X]
          omega
      refine (degreeOf_mul_le 1 _ _).trans ?_
      rw [hd0, zero_add]
      exact (degreeOf_pow_le 1 _ i).trans (by rw [degreeOf_X_self, mul_one]; exact hik)
    simpa only [fromPoly1_toPoly1] using hfrom' (toPoly1 E p)
  omega

private theorem isUnit_of_isCoprime_sq_deriv {C : Type*} [CommRing C] {V : Polynomial C}
    (h : IsCoprime (V ^ 2) (V ^ 2).derivative) : IsUnit V := by
  obtain ⟨a, b, hab⟩ := h
  have hV_dvd1 : V ∣ 1 := by
    rw [← hab]
    refine dvd_add (dvd_mul_of_dvd_right (dvd_pow_self V (by decide)) a) ?_
    rw [sq, Polynomial.derivative_mul]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_left V _) (dvd_mul_right V _)) b
  exact isUnit_of_dvd_one hV_dvd1

private theorem isCoprime_map_deriv {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {P : Polynomial A} (h : IsCoprime P P.derivative) : IsCoprime (P.map f) (P.map f).derivative := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a.map f, b.map f, ?_⟩
  have h1 := congrArg (Polynomial.mapRingHom f) hab
  simp only [map_add, map_mul, map_one, Polynomial.coe_mapRingHom] at h1
  rwa [← Polynomial.derivative_map] at h1

/-- If `U : R2 E` is squarefree with `U.degreeOf 1 < p`, and its image in `Polynomial C₁`
under an injective `j_x : Polynomial E →+* C₁` is a square `V^2`, then `U.degreeOf 1 = 0`. -/
theorem R2_y_deg_zero_of_map_isSquare [CharP E 2130706433] {C₁ : Type} [Field C₁]
    (j_x : Polynomial E →+* C₁) (hj_inj : Function.Injective j_x)
    {U : R2 E} (hsq : Squarefree U) (hlt : U.degreeOf 1 < 2130706433)
    {V : Polynomial C₁} (hV : (toPoly1 E U).map j_x = V ^ 2) :
    U.degreeOf 1 = 0 := by
  let Fx := FractionRing (Polynomial E)
  let ι_Fx : Polynomial E →+* Fx := algebraMap (Polynomial E) Fx
  have hFx_inj : Function.Injective ι_Fx := IsFractionRing.injective (Polynomial E) Fx
  have : CharP Fx 2130706433 := charP_of_injective_ringHom
    (f := ι_Fx.comp Polynomial.C) (hFx_inj.comp Polynomial.C_injective) 2130706433
  have hFx_frac : Fractions ι_Fx := fun z => by
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial E)) z
    exact ⟨a, b.val, fun h0 => nonZeroDivisors.ne_zero b.2 (hFx_inj (h0.trans (map_zero _).symm)),
      h.symm⟩
  let U1 : Polynomial (Polynomial E) := toPoly1 E U
  have hU1_sq : Squarefree U1 := by
    intro x hx
    obtain ⟨q, hq⟩ := hx
    have hd : fromPoly1 E x * fromPoly1 E x ∣ U :=
      ⟨fromPoly1 E q, by rw [← fromPoly1_toPoly1 U, show toPoly1 E U = U1 from rfl, hq,
        map_mul, map_mul]⟩
    obtain ⟨y, hy⟩ := (hsq _ hd).exists_right_inv
    refine isUnit_iff_exists_inv.mpr ⟨toPoly1 E y, ?_⟩
    have h1 := congrArg (toPoly1 E) hy
    rwa [map_mul, map_one, toPoly1_fromPoly1] at h1
  let U_Fx : Polynomial Fx := U1.map ι_Fx
  have hU_Fx_ne : U_Fx ≠ 0 :=
    (map_ne_zero_iff (Polynomial.mapRingHom ι_Fx) (Polynomial.map_injective ι_Fx hFx_inj)).mpr hU1_sq.ne_zero
  have hU_Fx_sq : Squarefree U_Fx := by
    intro A hA
    obtain ⟨B, hB⟩ := hA
    have hA_ne : A ≠ 0 := fun h0 => hU_Fx_ne (by rw [hB, h0, zero_mul, zero_mul])
    have hB_ne : B ≠ 0 := fun h0 => hU_Fx_ne (by rw [hB, h0, mul_zero])
    obtain ⟨sA, A₀, hsA, hA₀⟩ := clear_denom_poly hFx_frac A
    obtain ⟨sB, B₀, hsB, hB₀⟩ := clear_denom_poly hFx_frac B
    have hA₀_ne : A₀ ≠ 0 := fun h0 => by
      rw [h0, Polynomial.map_zero] at hA₀
      exact mul_ne_zero ((map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
        ((map_ne_zero_iff ι_Fx hFx_inj).mpr hsA)) hA_ne hA₀.symm
    have hB₀_ne : B₀ ≠ 0 := fun h0 => by
      rw [h0, Polynomial.map_zero] at hB₀
      exact mul_ne_zero ((map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
        ((map_ne_zero_iff ι_Fx hFx_inj).mpr hsB)) hB_ne hB₀.symm
    obtain ⟨cA, Ap, hcA, hAp_prim, hAp_fac⟩ := exists_primitive_of_ufd hA₀_ne
    obtain ⟨cB, Bp, hcB, hBp_prim, hBp_fac⟩ := exists_primitive_of_ufd hB₀_ne
    obtain ⟨cU, Up, hcU, hUp_prim, hUp_fac⟩ := exists_primitive_of_ufd hU1_sq.ne_zero
    have heq : Polynomial.C (sA ^ 2 * sB * cU) * Up =
        Polynomial.C (cA ^ 2 * cB) * (Ap * Ap * Bp) := by
      apply Polynomial.map_injective ι_Fx hFx_inj
      have hL : (Polynomial.C (sA ^ 2 * sB * cU) * Up).map ι_Fx =
          Polynomial.C (ι_Fx sA ^ 2 * ι_Fx sB) * U_Fx := by
        have h1 : Polynomial.C (sA ^ 2 * sB * cU) * Up = Polynomial.C (sA ^ 2 * sB) * U1 := by
          rw [hUp_fac, ← mul_assoc, ← map_mul]
        rw [h1, Polynomial.map_mul, Polynomial.map_C, map_mul, map_pow]
      have hR : (Polynomial.C (cA ^ 2 * cB) * (Ap * Ap * Bp)).map ι_Fx =
          Polynomial.C (ι_Fx sA ^ 2 * ι_Fx sB) * (A * A * B) := by
        have h1 : Polynomial.C (cA ^ 2 * cB) * (Ap * Ap * Bp) = A₀ * A₀ * B₀ := by
          rw [hAp_fac, hBp_fac, map_mul, map_pow]; ring
        rw [h1, Polynomial.map_mul, Polynomial.map_mul, hA₀, hB₀, map_mul, map_pow]; ring
      rw [hL, hR, hB]
    have hprod_prim : (Ap * Ap * Bp).IsPrimitive :=
      isPrimitive_mul_of_ufd (isPrimitive_mul_of_ufd hAp_prim hAp_prim) hBp_prim
    obtain ⟨u, _, hUp_eq⟩ := unit_of_C_mul_eq_C_mul_of_isPrimitive hUp_prim hprod_prim
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsA) hsB) hcU) heq
    have hAp_dvd_U1 : Ap * Ap ∣ U1 := ⟨Polynomial.C (cU * (u : Polynomial E)) * Bp, by
      rw [hUp_fac, hUp_eq, map_mul]; ring⟩
    have hAp_unit : IsUnit Ap := hU1_sq Ap hAp_dvd_U1
    have hAp_deg0 : Ap.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hAp_unit
    have hA_deg0 : A.natDegree = 0 := by
      have h1 : (A₀.map ι_Fx).natDegree = A₀.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hFx_inj A₀
      have h2 : A₀.natDegree = Ap.natDegree := by
        rw [hAp_fac, Polynomial.natDegree_C_mul hcA]
      rw [hA₀, Polynomial.natDegree_C_mul ((map_ne_zero_iff ι_Fx hFx_inj).mpr hsA)] at h1
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hA_deg0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 =>
      hA_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hA_deg0, h0, map_zero]))
  have hU_Fx_deg : U_Fx.natDegree = U.degreeOf 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective hFx_inj U1, toPoly1_natDegree_eq]
  have hcop_Fx : IsCoprime U_Fx U_Fx.derivative :=
    poly_coprime_deriv_of_squarefree hU_Fx_sq (by omega)
  -- Lift j_x : Polynomial E →+* C₁ to ι_x : Fx →+* C₁
  let ι_x : Fx →+* C₁ := IsLocalization.lift (M := nonZeroDivisors (Polynomial E))
    (g := j_x) (fun y => isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff j_x hj_inj).mpr (nonZeroDivisors.ne_zero y.2)))
  have hι_comp : ι_x.comp ι_Fx = j_x := RingHom.ext fun p => IsLocalization.lift_eq _ p
  have hU_map : U_Fx.map ι_x = V ^ 2 := by
    rw [Polynomial.map_map, hι_comp]; exact hV
  have hcop_C1 : IsCoprime (V ^ 2) (V ^ 2).derivative := by
    rw [← hU_map]; exact isCoprime_map_deriv ι_x hcop_Fx
  have hV_unit : IsUnit V := isUnit_of_isCoprime_sq_deriv hcop_C1
  have hV_deg0 : V.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hV_unit
  have hdeg_map : ((toPoly1 E U).map j_x).natDegree = U.degreeOf 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective hj_inj, toPoly1_natDegree_eq]
  rw [← hdeg_map, hV, Polynomial.natDegree_pow, hV_deg0, mul_zero]

end PolyInYBridge

section PartF_Main
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [CharP E 2130706433] [CharP Φ 2130706433]

/-- Part F master theorem: the squarefree vertical factor `U_R2 : R2 E` satisfies `U_R2.degreeOf 1 = 0`. -/
theorem step3_vertical_index_zero
    {φ : MvPolynomial Coord E →ₐ[E] Φ} {H c M B : MvPolynomial Coord E}
    {d₀ : Derivation ℤ E E} {D₀ : Derivation ℤ Φ Φ}
    (hp : Banner.principal φ H) (hn : φ (pderiv 3 H) ≠ 0)
    (hc_ne : c ≠ 0) (hH : H = c * MX 3 ^ 2 - 2 * M * MX 3 + B)
    (hac : active c 0) (haM : active M 2) (haB : active B 2)
    (hidx_c : weightedTotalDegree Fin.val c = 0)
    (hidx_M : weightedTotalDegree Fin.val M ≤ 3)
    (hidx_B : weightedTotalDegree Fin.val B ≤ 6)
    (hFlow : Plane.Flow φ d₀ D₀) (bd : BaseDerivs φ d₀ D₀)
    {z' : Φ} {d q₁ q₀ r₁ r₀ : ↥(Plane.base φ 2)}
    (hz'_D : D₀ z' = 0) (hz'_tr : Transcendental ↥(Plane.base φ 2) z')
    (hr₁ : r₁ ≠ 0)
    (hcop_RQ : IsCoprime (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)
      (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀))
    (hQz'_ne : Polynomial.aeval z'
      (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) ≠ 0)
    (hv_eq : Plane.axis φ 2 = algebraMap ↥(Plane.base φ 2) Φ d +
      Polynomial.aeval z' (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀) /
        Polynomial.aeval z' (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀))
    {G_R2 P_R2 : Polynomial (R2 E)} {U_R2 : R2 E} {h_K : Polynomial ↥(Plane.base φ 2)}
    (hG_ne : G_R2 ≠ 0) (hP_ne : P_R2 ≠ 0) (hU_ne : U_R2 ≠ 0)
    (hJ_fac : toPolyR2 E (M ^ 2 - c * B) = G_R2 ^ 2 * Polynomial.C U_R2 * P_R2)
    (hU_sq : Squarefree U_R2)
    (hJK_fac : (toPolyR2 E (M ^ 2 - c * B)).map (baseMap2 φ).toRingHom =
      h_K ^ 2 * ((Polynomial.C (q₁ ^ 2 - 4 * q₀) * Polynomial.X ^ 2 +
        Polynomial.C (4 * r₀ - 2 * r₁ * q₁) * Polynomial.X +
        Polynomial.C (r₁ ^ 2)).comp (Polynomial.X - Polynomial.C d)))
    (hP_deg1 : 1 ≤ P_R2.natDegree) (hP_deg2 : P_R2.natDegree ≤ 2)
    (hpm_y0 : (P_R2.coeff P_R2.natDegree).degreeOf 1 = 0) :
    U_R2.degreeOf 1 = 0 := by
  let K := ↥(Plane.base φ 2)
  have : CharP K 2130706433 := charP_of_injective_ringHom (algebraMap E K).injective 2130706433
  have h2K : (2 : K) ≠ 0 := two_ne_zero_K
  let ι₂ : R2 E →+* K := (baseMap2 φ).toRingHom
  have hinj : Function.Injective ι₂ := baseMap2_injective hp hn
  let J := M ^ 2 - c * B
  have haJ : active J 2 := kept_iff.mp
    (((kept_iff.mpr haM).pow 2).sub ((kept_iff.mpr (hac.weaken (by decide))).mul (kept_iff.mpr haB)))
  have hidx_J : weightedTotalDegree Fin.val J ≤ 6 := by
    have hM2 : WeightCap Fin.val 6 (M ^ 2) := by
      simpa only [show 2 * 3 = 6 by decide] using (cap_equiv.mp hidx_M).pow 2
    have hcB : WeightCap Fin.val 6 (c * B) := by
      simpa only [zero_add] using (cap_equiv.mp hidx_c.le).mul (cap_equiv.mp hidx_B)
    exact cap_equiv.mpr (hM2.sub hcB)
  let J_R2 : Polynomial (R2 E) := toPolyR2 E J
  let M_R2 : Polynomial (R2 E) := toPolyR2 E M
  have hJ_deg_le3 : J_R2.natDegree ≤ 3 := toPolyR2_natDegree_le haJ hidx_J
  have hM_deg_le1 : M_R2.natDegree ≤ 1 := toPolyR2_natDegree_le haM hidx_M
  have hJ_ne : J_R2 ≠ 0 := by
    rw [show J_R2 = G_R2 ^ 2 * Polynomial.C U_R2 * P_R2 from hJ_fac]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hG_ne)
      ((map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr hU_ne)) hP_ne
  -- Case 1: J_R2.natDegree = 3 — immediate from index 6
  by_cases hJ3 : J_R2.natDegree = 3
  · have hJ_lc_ne : J_R2.coeff 3 ≠ 0 := hJ3 ▸ Polynomial.leadingCoeff_ne_zero.mpr hJ_ne
    have hJ3_y := toPolyR2_coeff_y_deg_le haJ hidx_J hJ_lc_ne
    change (J_R2.coeff 3).degreeOf 1 + 2 * 3 ≤ 6 at hJ3_y
    have hJ3_y0 : J_R2.leadingCoeff.degreeOf 1 = 0 := by
      change (J_R2.coeff J_R2.natDegree).degreeOf 1 = 0; rw [hJ3]; omega
    have hJ_lc_eq : J_R2.leadingCoeff = G_R2.leadingCoeff ^ 2 * U_R2 * P_R2.leadingCoeff := by
      rw [show J_R2 = G_R2 ^ 2 * Polynomial.C U_R2 * P_R2 from hJ_fac,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_C]
    have hU_le : U_R2.degreeOf 1 ≤ J_R2.leadingCoeff.degreeOf 1 := by
      rw [hJ_lc_eq, degreeOf_mul_eq (mul_ne_zero (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hG_ne)) hU_ne)
        (Polynomial.leadingCoeff_ne_zero.mpr hP_ne),
        degreeOf_mul_eq (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hG_ne)) hU_ne]
      omega
    omega
  -- Case 2: J_R2.natDegree ≤ 2
  have hJ_deg_le2 : J_R2.natDegree ≤ 2 := by omega
  have hJ_deg_sum : J_R2.natDegree = 2 * G_R2.natDegree + P_R2.natDegree := by
    have h1 := congrArg Polynomial.natDegree hJ_fac
    change J_R2.natDegree = (G_R2 ^ 2 * Polynomial.C U_R2 * P_R2).natDegree at h1
    rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero 2 hG_ne)
          ((map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr hU_ne)) hP_ne,
        Polynomial.natDegree_mul (pow_ne_zero 2 hG_ne)
          ((map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr hU_ne),
        Polynomial.natDegree_pow, Polynomial.natDegree_C, add_zero] at h1
    exact h1
  have hG_deg0 : G_R2.natDegree = 0 := by omega
  let g₀ : R2 E := G_R2.coeff 0
  have hG_C : G_R2 = Polynomial.C g₀ := Polynomial.eq_C_of_natDegree_eq_zero hG_deg0
  have hg₀_ne : g₀ ≠ 0 := fun h0 => hG_ne (by rw [hG_C, h0, map_zero])
  let m := P_R2.natDegree
  have hJ_deg_m : J_R2.natDegree = m := by omega
  let Q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  let R : Polynomial K := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
  let ε : K := q₁ ^ 2 - 4 * q₀
  let η : K := 4 * r₀ - 2 * r₁ * q₁
  let P_star : Polynomial K :=
    (Polynomial.C ε * Polynomial.X ^ 2 + Polynomial.C η * Polynomial.X +
      Polynomial.C (r₁ ^ 2)).comp (Polynomial.X - Polynomial.C d)
  let J_K : Polynomial K := J_R2.map ι₂
  let M_K : Polynomial K := M_R2.map ι₂
  change Polynomial.aeval z' Q ≠ 0 at hQz'_ne
  change Plane.axis φ 2 = algebraMap K Φ d + Polynomial.aeval z' R / Polynomial.aeval z' Q at hv_eq
  change J_K = h_K ^ 2 * P_star at hJK_fac
  have hJK_deg : J_K.natDegree = m := (Polynomial.natDegree_map_eq_of_injective hinj J_R2).trans hJ_deg_m
  have hJK_ne : J_K ≠ 0 := (map_ne_zero_iff (Polynomial.mapRingHom ι₂) (Polynomial.map_injective ι₂ hinj)).mpr hJ_ne
  obtain ⟨hPs1, hPs2, hPs_sq⟩ := P_star_props (d := d) hr₁ hcop_RQ
  change ε = 0 → P_star.natDegree = 1 at hPs1
  change ε ≠ 0 → P_star.natDegree = 2 at hPs2
  have hPs_ne : P_star ≠ 0 := hPs_sq.ne_zero
  have hhK_ne : h_K ≠ 0 := fun h0 => hJK_ne (by rw [hJK_fac, h0, zero_pow (by decide), zero_mul])
  have hhK_deg0 : h_K.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hJK_fac
    rw [hJK_deg, Polynomial.natDegree_mul (pow_ne_zero 2 hhK_ne) hPs_ne, Polynomial.natDegree_pow] at hd
    by_cases hε : ε = 0
    · have := hPs1 hε; omega
    · have := hPs2 hε; omega
  let h0 : K := h_K.coeff 0
  have hhK_C : h_K = Polynomial.C h0 := Polynomial.eq_C_of_natDegree_eq_zero hhK_deg0
  have hh0_ne : h0 ≠ 0 := fun h => hhK_ne (by rw [hhK_C, h, map_zero])
  have hPstar_deg_m : P_star.natDegree = m := by
    have hd := congrArg Polynomial.natDegree hJK_fac
    rw [hJK_deg, hhK_C, ← map_pow, Polynomial.natDegree_C_mul (pow_ne_zero 2 hh0_ne)] at hd
    exact hd.symm
  -- Build c_R2, c_K, M_1, M_0
  have hc_deg0 : (toPolyR2 E c).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (toPolyR2_natDegree_le (hac.weaken (by decide)) hidx_c.le)
  let c_R2 : R2 E := (toPolyR2 E c).coeff 0
  have hc_R2_eq : toPolyR2 E c = Polynomial.C c_R2 := Polynomial.eq_C_of_natDegree_eq_zero hc_deg0
  have hc_emb : emb2 E c_R2 = c := by
    rw [← fromPolyR2_C, ← hc_R2_eq, fromPolyR2_toPolyR2 (hac.weaken (by decide))]
  have hc_R2_ne : c_R2 ≠ 0 := fun h0 => hc_ne (by rw [← hc_emb, h0, map_zero])
  have hc_R2_y0 : c_R2.degreeOf 1 = 0 := active_zero_iff_y_deg_zero.mp (hc_emb.symm ▸ hac)
  let c_K : K := ι₂ c_R2
  have hc_K_val : (c_K : Φ) = φ c := by
    change (baseMap2 φ c_R2 : Φ) = φ c; rw [baseMap2_val, hc_emb]
  have hc_K_ne : c_K ≠ 0 := (map_ne_zero_iff ι₂ hinj).mpr hc_R2_ne
  let M_1 : K := M_K.coeff 1
  let M_0 : K := M_K.coeff 0
  have hMK_lin : M_K = Polynomial.C M_1 * Polynomial.X + Polynomial.C M_0 := by
    have hdeg : M_K.natDegree ≤ 1 := Polynomial.natDegree_map_le.trans hM_deg_le1
    exact Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  -- Compute N_Y^2 = Q^4 * homSub Q R d 2 J_K via w = D₀ v
  let N_w : Polynomial K :=
    Q ^ 3 * Polynomial.C (bd.T d) + Q ^ 2 * (Polynomial.C d * Q + R) * Polynomial.C (bd.dy d) +
    Q * (Q * coeffDer bd.T R + (Polynomial.C d * Q + R) * coeffDer bd.dy R) -
    R * (Q * coeffDer bd.T Q + (Polynomial.C d * Q + R) * coeffDer bd.dy Q)
  let N_Y : Polynomial K :=
    Polynomial.C c_K * N_w - Q ^ 2 * (Polynomial.C M_1 * (Polynomial.C d * Q + R) + Polynomial.C M_0 * Q)
  have hNY_sq : N_Y ^ 2 = Q ^ 4 * homSub Q R d 2 J_K := by
    let v : Φ := Plane.axis φ 2
    let w : Φ := Plane.axis φ 3
    let Y_Φ : Φ := φ (c * MX 3 - M)
    change v = algebraMap K Φ d + Polynomial.aeval z' R / Polynomial.aeval z' Q at hv_eq
    have hQv_exp : Polynomial.aeval z' Q * v =
        algebraMap K Φ d * Polynomial.aeval z' Q + Polynomial.aeval z' R := by
      rw [hv_eq]; field_simp [hQz'_ne]
    have hQ3w : (Polynomial.aeval z' Q) ^ 3 * w = Polynomial.aeval z' N_w := by
      have hQR : Polynomial.aeval z' Q * (v - algebraMap K Φ d) = Polynomial.aeval z' R := by
        rw [hv_eq, add_sub_cancel_left, mul_div_cancel₀ _ hQz'_ne]
      have hdQR := congrArg D₀ hQR
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, bd.D_aeval_z' hz'_D Q,
        bd.D_aeval_z' hz'_D R, bd.D_base d] at hdQR
      have hDv : D₀ v = w := hFlow.next 2 (by decide)
      rw [hDv, show Plane.axis φ 2 = v from rfl] at hdQR
      have hmul := congrArg ((Polynomial.aeval z' Q) ^ 2 * ·) hdQR
      have hsub_mul : (Polynomial.aeval z' Q) ^ 2 * (v - algebraMap K Φ d) =
          Polynomial.aeval z' Q * Polynomial.aeval z' R := by
        linear_combination Polynomial.aeval z' Q * hQR
      simp only [N_w, map_sub, map_add, map_mul, map_pow]
      repeat rw [Polynomial.aeval_C]
      rw [← hQv_exp]
      linear_combination hmul -
        (Polynomial.aeval z' (coeffDer bd.T Q) + v * Polynomial.aeval z' (coeffDer bd.dy Q)) * hsub_mul
    have hQ3Y : (Polynomial.aeval z' Q) ^ 3 * Y_Φ = Polynomial.aeval z' N_Y := by
      have hM_aeval : φ M = Polynomial.aeval v M_K := by
        have := phi_fromPolyR2 φ M_R2; rwa [fromPolyR2_toPolyR2 haM] at this
      have hY_def : Y_Φ = φ c * w - φ M := by simp [Y_Φ, w, Plane.axis]
      have hQM : Polynomial.aeval z' Q * φ M =
          Polynomial.aeval z' (Polynomial.C M_1 * (Polynomial.C d * Q + R) + Polynomial.C M_0 * Q) := by
        rw [hM_aeval, hMK_lin]
        simp only [map_add, map_mul, Polynomial.aeval_X]
        repeat rw [Polynomial.aeval_C]
        linear_combination (algebraMap K Φ M_1) * hQv_exp
      simp only [N_Y, map_sub, map_mul, map_pow]
      repeat rw [Polynomial.aeval_C]
      have hcK_eq : (algebraMap K Φ) c_K = φ c := hc_K_val
      rw [hcK_eq, ← hQ3w, ← hQM, hY_def]
      ring
    have hY_sq : Y_Φ ^ 2 = Polynomial.aeval v J_K := by
      have hid := congrArg φ (quad_square_identity c M B)
      rw [← hH, map_mul, (hp H).mpr dvd_rfl, mul_zero, map_sub, map_pow, sub_eq_zero] at hid
      rw [hid]
      have hfr := phi_fromPolyR2 φ J_R2; rwa [fromPolyR2_toPolyR2 haJ] at hfr
    apply transcendental_iff_injective.mp hz'_tr
    rw [map_pow, map_mul, map_pow, ← hQ3Y, mul_pow, ← pow_mul, hY_sq]
    have haevJ := homSub_aeval (Q := Q) (R := R) (d := d) (z' := z') (by omega : J_K.natDegree ≤ 2) hQz'_ne
    rw [← hv_eq] at haevJ
    rw [haevJ]; ring
  -- Apply abstract pole classification
  obtain ⟨hdyq1, hdyq0, hdyr1, hdyr0, hSstar_sq⟩ :=
    pole_class_of_sq_eq bd.T bd.dy hc_K_ne hcop_RQ hNY_sq
  let S_star : Polynomial K :=
    Polynomial.C c_K * (coeffDer bd.T R + Polynomial.C d * coeffDer bd.T Q) +
      Polynomial.C (c_K * bd.dy d - M_1) * R
  let W_lin : Polynomial K :=
    Polynomial.C (c_K * bd.T d + c_K * d * bd.dy d - M_1 * d - M_0)
  change (S_star + Q * W_lin) ^ 2 = homSub Q R d 2 J_K at hSstar_sq
  -- Define C_sub = ker(bd.dy) ⊆ K and ev_y : Polynomial C_sub →+* K
  let C_sub : Subfield K :=
    { carrier := {a : K | bd.dy a = 0}
      zero_mem' := map_zero _
      one_mem' := Derivation.map_one_eq_zero _
      add_mem' := fun {a b} ha hb => by
        change bd.dy a = 0 at ha; change bd.dy b = 0 at hb
        change bd.dy (a + b) = 0; rw [map_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha => by
        change bd.dy a = 0 at ha
        change bd.dy (-a) = 0; rw [map_neg, ha, neg_zero]
      mul_mem' := fun {a b} ha hb => by
        change bd.dy a = 0 at ha; change bd.dy b = 0 at hb
        change bd.dy (a * b) = 0
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      inv_mem' := fun {a} ha => by
        change bd.dy a = 0 at ha
        change bd.dy a⁻¹ = 0
        simp [Derivation.leibniz_inv, ha] }
  have : CharP C_sub 2130706433 := ⟨fun n => by
    rw [← (map_eq_zero_iff C_sub.subtype C_sub.subtype.injective), map_natCast,
      CharP.cast_eq_zero_iff K 2130706433]⟩
  let y_K : K := ι₂ (MvPolynomial.X 1)
  have hdy_y : bd.dy y_K = 1 := by
    change bd.dy (baseMap2 φ (MvPolynomial.X 1)) = 1
    rw [bd.dy_map]; have : dy_R2 E (MvPolynomial.X 1) = 1 := by simp [dy_R2, pderiv_X]
    rw [this, map_one]
  have hT_y : bd.T y_K = 0 := by
    change bd.T (baseMap2 φ (MvPolynomial.X 1)) = 0
    rw [bd.T_map, T_R2_X1, map_zero]
  let ev_y : Polynomial C_sub →+* K := Polynomial.eval₂RingHom C_sub.subtype y_K
  have ev_y_C (a : C_sub) : ev_y (Polynomial.C a) = a.val := Polynomial.eval₂_C _ _
  have ev_y_X : ev_y Polynomial.X = y_K := Polynomial.eval₂_X _ _
  have ev_y_inj : ∀ f : Polynomial C_sub, f.natDegree < 2130706433 → ev_y f = 0 → f = 0 := by
    intro f hlt h0
    have hQuiet : Plane.Quiet C_sub bd.dy := fun a => a.property
    have hli : LinearIndependent C_sub (fun i : Fin (f.natDegree + 1) => y_K ^ i.val) :=
      Plane.Quiet.powers (p := 2130706433) hQuiet (by rw [hdy_y]; exact one_ne_zero) (by omega)
    have hsum : ∑ i : Fin (f.natDegree + 1), f.coeff i.val • y_K ^ i.val = 0 := by
      have hf_ev := Polynomial.eval₂_eq_sum_range C_sub.subtype (x := y_K) (p := f)
      rw [← Fin.sum_univ_eq_sum_range] at hf_ev
      exact hf_ev.symm.trans h0
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli (fun i => f.coeff i.val) hsum
    apply Polynomial.ext_iff.mpr
    intro n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < f.natDegree + 1
    · exact hcoeff0 ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have dy_ev_y (f : Polynomial C_sub) : bd.dy (ev_y f) = ev_y f.derivative := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      have ha0 : bd.dy a.val = 0 := a.property
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X_pow]
      simp only [map_mul, map_pow, ev_y_C, ev_y_X, Derivation.leibniz, Derivation.leibniz_pow,
        ha0, hdy_y, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one, map_natCast]
  -- Explicit T-lift on Polynomial C_sub
  have lift_T_elem (a : C_sub) : ∃ p : Polynomial C_sub, p.natDegree ≤ 1 ∧ ev_y p = bd.T a.val := by
    have hdx_mem : bd.dx a.val ∈ C_sub := by
      change bd.dy (bd.dx a.val) = 0; rw [bd.comm_dy_dx, a.property, map_zero]
    have hc0_mem : bd.T a.val - y_K * bd.dx a.val ∈ C_sub := by
      change bd.dy (bd.T a.val - y_K * bd.dx a.val) = 0
      have hcomm := bd.comm_dy_T a.val
      rw [a.property, map_zero, sub_zero] at hcomm
      rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdy_y, hdx_mem, hcomm]
      ring
    refine ⟨Polynomial.C ⟨_, hc0_mem⟩ + Polynomial.C ⟨_, hdx_mem⟩ * Polynomial.X, ?_, ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C _).le.trans (by omega))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    · simp only [map_add, map_mul, ev_y_C, ev_y_X]; ring
  have lift_T_poly (f : Polynomial C_sub) :
      ∃ g : Polynomial C_sub, g.natDegree ≤ f.natDegree + 1 ∧ ev_y g = bd.T (ev_y f) := by
    choose lp hlp_deg hlp_ev using fun i : ℕ => lift_T_elem (f.coeff i)
    let g : Polynomial C_sub := ∑ i ∈ Finset.range (f.natDegree + 1), lp i * Polynomial.X ^ i
    refine ⟨g, ?_, ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_)
      have hik : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (Polynomial.natDegree_mul_le).trans (by
        have := hlp_deg i; rw [Polynomial.natDegree_X_pow]; omega)
    · conv_rhs => rw [Polynomial.as_sum_range f]
      simp only [g, map_sum, map_mul, map_pow, ev_y_X]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ev_y_C, ev_y_X,
        Derivation.leibniz, Derivation.leibniz_pow, hT_y]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, hlp_ev i]
      ring
  have lift_antideriv {r : K} {f : Polynomial C_sub} (hf_deg : f.natDegree ≤ 1)
      (hr : bd.dy r = ev_y f) :
      ∃ g : Polynomial C_sub, g.natDegree ≤ 2 ∧ ev_y g = r := by
    let a₀ : C_sub := f.coeff 0
    let a₁ : C_sub := f.coeff 1
    have hf_lin : f = Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hf_deg
    have hr_ev : bd.dy r = a₁.val * y_K + a₀.val := by
      rw [hr, hf_lin]; simp only [map_add, map_mul, ev_y_C, ev_y_X]
    have h2_inv_mem : (2 : K)⁻¹ * a₁.val ∈ C_sub := by
      have h2_mem : (2 : K) ∈ C_sub := ofNat_mem C_sub 2
      exact C_sub.mul_mem (C_sub.inv_mem h2_mem) a₁.property
    have hr0_mem : r - a₀.val * y_K - (2 : K)⁻¹ * a₁.val * y_K ^ 2 ∈ C_sub := by
      have ha0_dy : bd.dy a₀.val = 0 := a₀.property
      have h2a1_dy : bd.dy ((2 : K)⁻¹ * a₁.val) = 0 := h2_inv_mem
      change bd.dy _ = 0
      rw [map_sub, map_sub, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
        ha0_dy, h2a1_dy, hdy_y, hr_ev]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat, mul_one]
      have h2c : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2K
      linear_combination -a₁.val * y_K * h2c
    refine ⟨Polynomial.C ⟨_, hr0_mem⟩ + Polynomial.C a₀ * Polynomial.X +
        Polynomial.C ⟨_, h2_inv_mem⟩ * Polynomial.X ^ 2, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C _).le.trans (by omega))
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    · simp only [map_add, map_mul, map_pow, ev_y_C, ev_y_X]; ring
  -- Map R2 E →+* Polynomial C_sub via X 0 ↦ C (ι₂ (X 0)), X 1 ↦ X
  have hx0_mem : ι₂ (MvPolynomial.X 0) ∈ C_sub := by
    change bd.dy (baseMap2 φ (MvPolynomial.X 0)) = 0
    rw [bd.dy_map]; have : dy_R2 E (MvPolynomial.X 0) = 0 := by simp [dy_R2, pderiv_X]
    rw [this, map_zero]
  have hE_mem (e : E) : ι₂ (MvPolynomial.C e) ∈ C_sub := by
    change bd.dy (baseMap2 φ (MvPolynomial.C e)) = 0
    rw [bd.dy_map]; have : dy_R2 E (MvPolynomial.C e) = 0 := by simp [dy_R2]
    rw [this, map_zero]
  let j_E : E →+* C_sub :=
    { toFun := fun e => ⟨ι₂ (MvPolynomial.C e), hE_mem e⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  let j_x0 : Polynomial E →+* C_sub :=
    Polynomial.eval₂RingHom j_E ⟨ι₂ (MvPolynomial.X 0), hx0_mem⟩
  have hj_x0_inj : Function.Injective j_x0 := by
    have h_eq : ∀ q : Polynomial E, (j_x0 q : K) = ι₂ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, Subfield.coe_add, ha, hb, map_add, map_add]
      | monomial k e =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [j_x0, j_E, map_mul, map_pow, MvPolynomial.algebraMap_eq]
    have h2 : ∀ q : Polynomial E, toPoly1 E (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) q) = Polynomial.C q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
      | monomial k e =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [toPoly1, map_mul, map_pow]
    rw [injective_iff_map_eq_zero]
    intro p hp0
    have hval : (j_x0 p : K) = 0 := congrArg Subtype.val hp0
    rw [h_eq p] at hval
    have hmv0 : Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p = 0 := hinj (hval.trans (map_zero _).symm)
    have h1 := congrArg (toPoly1 E) hmv0
    rw [h2 p, map_zero] at h1
    exact Polynomial.C_injective (h1.trans (map_zero _).symm)
  let polyInY : R2 E →+* Polynomial C_sub :=
    (Polynomial.mapRingHom j_x0).comp (toPoly1 E).toRingHom
  have polyInY_ev (p : R2 E) : ev_y (polyInY p) = ι₂ p := by
    induction p using MvPolynomial.induction_on with
    | C e =>
      change ev_y ((toPoly1 E (MvPolynomial.C e)).map j_x0) = _
      simp [toPoly1, j_x0, j_E, ev_y_C]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · change _ * ev_y ((toPoly1 E (MvPolynomial.X 0)).map j_x0) = _
        simp [toPoly1, j_x0, ev_y_C]
      · change _ * ev_y ((toPoly1 E (MvPolynomial.X 1)).map j_x0) = _
        simp [toPoly1, ev_y_X, y_K]
  have polyInY_deg (p : R2 E) : (polyInY p).natDegree = p.degreeOf 1 := by
    change ((toPoly1 E p).map j_x0).natDegree = p.degreeOf 1
    rw [Polynomial.natDegree_map_eq_of_injective hj_x0_inj, toPoly1_natDegree_eq]
  -- Lift q₁, q₀, T q₁, T q₀, r₁, r₀, T r₁, T r₀, d = N_d / D_d, S_star
  let q₁c : C_sub := ⟨q₁, hdyq1⟩
  let q₀c : C_sub := ⟨q₀, hdyq0⟩
  obtain ⟨Tq₁_p, hTq1_deg, hTq1_ev⟩ := lift_T_elem q₁c
  obtain ⟨Tq₀_p, hTq0_deg, hTq0_ev⟩ := lift_T_elem q₀c
  obtain ⟨r₁_p, hr1_deg, hr1_ev⟩ := lift_antideriv hTq1_deg (hdyr1.trans hTq1_ev.symm)
  obtain ⟨r₀_p, hr0_deg, hr0_ev⟩ := lift_antideriv hTq0_deg (hdyr0.trans hTq0_ev.symm)
  obtain ⟨Tr₁_p, hTr1_deg, hTr1_ev⟩ := lift_T_poly r₁_p
  obtain ⟨Tr₀_p, hTr0_deg, hTr0_ev⟩ := lift_T_poly r₀_p
  rw [hr1_ev] at hTr1_ev
  rw [hr0_ev] at hTr0_ev
  -- Bound y-degrees of J_R2 coefficients and M_R2.coeff 1
  have hJ2_y : (J_R2.coeff 2).degreeOf 1 ≤ 2 := by
    by_cases h0 : J_R2.coeff 2 = 0
    · rw [h0, degreeOf_zero]; omega
    · have h := toPolyR2_coeff_y_deg_le haJ hidx_J h0
      change (J_R2.coeff 2).degreeOf 1 + 2 * 2 ≤ 6 at h; omega
  have hJ1_y : (J_R2.coeff 1).degreeOf 1 ≤ 4 := by
    by_cases h0 : J_R2.coeff 1 = 0
    · rw [h0, degreeOf_zero]; omega
    · have h := toPolyR2_coeff_y_deg_le haJ hidx_J h0
      change (J_R2.coeff 1).degreeOf 1 + 2 * 1 ≤ 6 at h; omega
  have hJ0_y : (J_R2.coeff 0).degreeOf 1 ≤ 6 := by
    by_cases h0 : J_R2.coeff 0 = 0
    · rw [h0, degreeOf_zero]; omega
    · have h := toPolyR2_coeff_y_deg_le haJ hidx_J h0
      change (J_R2.coeff 0).degreeOf 1 + 2 * 0 ≤ 6 at h; omega
  have hM1_y : (M_R2.coeff 1).degreeOf 1 ≤ 1 := by
    by_cases h0 : M_R2.coeff 1 = 0
    · rw [h0, degreeOf_zero]; omega
    · have h := toPolyR2_coeff_y_deg_le haM hidx_M h0
      change (M_R2.coeff 1).degreeOf 1 + 2 * 1 ≤ 3 at h; omega
  -- Lift d = ev_y N_d / ev_y D_d with deg N_d ≤ 8, deg D_d ≤ 6, ev_y D_d ≠ 0
  let η_p : Polynomial C_sub := 4 * r₀_p - 2 * r₁_p * Polynomial.C q₁c
  have hη_ev : ev_y η_p = η := by
    simp only [η_p, η, map_sub, map_mul, map_ofNat, ev_y_C, hr0_ev, hr1_ev]; ring
  have hη_deg : η_p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
    · exact (Polynomial.natDegree_mul_le).trans (by
        have h1 : (2 * r₁_p).natDegree ≤ 2 := (Polynomial.natDegree_mul_le).trans (by simp; omega)
        simp; omega)
  have hPstar_expand : P_star =
      Polynomial.C ε * Polynomial.X ^ 2 + Polynomial.C (η - 2 * ε * d) * Polynomial.X +
        Polynomial.C (ε * d ^ 2 - η * d + r₁ ^ 2) := by
    dsimp only [P_star]
    rw [Polynomial.add_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.X_comp]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hJK_coeff (i : ℕ) : ev_y (polyInY (J_R2.coeff i)) = J_K.coeff i :=
    (polyInY_ev (J_R2.coeff i)).trans (Polynomial.coeff_map ι₂ i).symm
  obtain ⟨N_d, D_d, hNd_deg, hDd_deg, hDd_ev_ne, hd_frac⟩ :
      ∃ N_d D_d : Polynomial C_sub, N_d.natDegree ≤ 8 ∧ D_d.natDegree ≤ 6 ∧
        ev_y D_d ≠ 0 ∧ d = ev_y N_d / ev_y D_d := by
    by_cases hε : ε = 0
    · have hm1 : m = 1 := hPstar_deg_m.symm.trans (hPs1 hε)
      have hJ1_ne : J_K.coeff 1 ≠ 0 := by
        have := Polynomial.leadingCoeff_ne_zero.mpr hJK_ne
        rwa [Polynomial.leadingCoeff, hJK_deg, hm1] at this
      have hc1 : J_K.coeff 1 = h0 ^ 2 * η := by
        have h := congrArg (fun p : Polynomial K => p.coeff 1) hJK_fac
        rw [hhK_C, hPstar_expand, hε, ← map_pow, Polynomial.coeff_C_mul] at h
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C] at h
        norm_num at h
        simpa using h
      have hη_ne : η ≠ 0 := by
        intro h0'; rw [h0', mul_zero] at hc1; exact hJ1_ne hc1
      have hc0 : J_K.coeff 0 = h0 ^ 2 * (r₁ ^ 2 - η * d) := by
        have h := congrArg (fun p : Polynomial K => p.coeff 0) hJK_fac
        rw [hhK_C, hPstar_expand, hε, ← map_pow, Polynomial.coeff_C_mul] at h
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C] at h
        norm_num at h
        linear_combination h
      let J₁_p := polyInY (J_R2.coeff 1)
      let J₀_p := polyInY (J_R2.coeff 0)
      have hJ1p_deg : J₁_p.natDegree ≤ 4 := (polyInY_deg (J_R2.coeff 1)).trans_le hJ1_y
      have hJ0p_deg : J₀_p.natDegree ≤ 6 := (polyInY_deg (J_R2.coeff 0)).trans_le hJ0_y
      refine ⟨J₁_p * r₁_p ^ 2 - J₀_p * η_p, η_p * J₁_p, ?_, ?_, ?_, ?_⟩
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_mul_le).trans (by
            have := Polynomial.natDegree_pow_le (p := r₁_p) (n := 2); omega)
        · exact (Polynomial.natDegree_mul_le).trans (by omega)
      · exact (Polynomial.natDegree_mul_le).trans (by omega)
      · rw [map_mul, hη_ev, hJK_coeff 1]
        exact mul_ne_zero hη_ne hJ1_ne
      · rw [map_sub, map_mul, map_mul, map_mul, map_pow, hη_ev, hr1_ev, hJK_coeff 1, hJK_coeff 0,
          eq_div_iff (mul_ne_zero hη_ne hJ1_ne), hc1, hc0]
        ring
    · have hm2 : m = 2 := hPstar_deg_m.symm.trans (hPs2 hε)
      have hJ2_ne : J_K.coeff 2 ≠ 0 := by
        have := Polynomial.leadingCoeff_ne_zero.mpr hJK_ne
        rwa [Polynomial.leadingCoeff, hJK_deg, hm2] at this
      have hc2 : J_K.coeff 2 = h0 ^ 2 * ε := by
        have h := congrArg (fun p : Polynomial K => p.coeff 2) hJK_fac
        rw [hhK_C, hPstar_expand, ← map_pow, Polynomial.coeff_C_mul] at h
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C] at h
        norm_num at h
        exact h
      have hc1 : J_K.coeff 1 = h0 ^ 2 * (η - 2 * ε * d) := by
        have h := congrArg (fun p : Polynomial K => p.coeff 1) hJK_fac
        rw [hhK_C, hPstar_expand, ← map_pow, Polynomial.coeff_C_mul] at h
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C] at h
        norm_num at h
        exact h
      have hε_mem : ε ∈ C_sub :=
        C_sub.sub_mem (C_sub.pow_mem q₁c.property 2) (C_sub.mul_mem (ofNat_mem C_sub 4) q₀c.property)
      let εc : C_sub := ⟨ε, hε_mem⟩
      let J₂_p := polyInY (J_R2.coeff 2)
      let J₁_p := polyInY (J_R2.coeff 1)
      have hJ2p_deg : J₂_p.natDegree ≤ 2 := (polyInY_deg (J_R2.coeff 2)).trans_le hJ2_y
      have hJ1p_deg : J₁_p.natDegree ≤ 4 := (polyInY_deg (J_R2.coeff 1)).trans_le hJ1_y
      refine ⟨J₂_p * η_p - J₁_p * Polynomial.C εc, 2 * Polynomial.C εc * J₂_p, ?_, ?_, ?_, ?_⟩
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_mul_le).trans (by omega)
        · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
      · exact (Polynomial.natDegree_mul_le).trans (by
          have h1 : (2 * Polynomial.C εc).natDegree ≤ 0 :=
            (Polynomial.natDegree_mul_le).trans (by simp)
          omega)
      · rw [map_mul, map_mul, map_ofNat, ev_y_C, hJK_coeff 2]
        exact mul_ne_zero (mul_ne_zero h2K hε) hJ2_ne
      · rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_ofNat, hη_ev, ev_y_C,
          hJK_coeff 2, hJK_coeff 1, eq_div_iff (mul_ne_zero (mul_ne_zero h2K hε) hJ2_ne), hc2, hc1]
        ring
  have hDd_ne : D_d ≠ 0 := fun h0 => hDd_ev_ne (by rw [h0, map_zero])
  -- Lift bd.dy d = ev_y (N_d' * D_d - N_d * D_d') / (ev_y D_d)^2
  let d_num_dy : Polynomial C_sub := N_d.derivative * D_d - N_d * D_d.derivative
  have hd_dy_eq : (ev_y D_d) ^ 2 * bd.dy d = ev_y d_num_dy := by
    have hmul : ev_y D_d * d = ev_y N_d := by rw [hd_frac, mul_div_cancel₀ _ hDd_ev_ne]
    have hd1 := congrArg bd.dy hmul
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dy_ev_y D_d, dy_ev_y N_d] at hd1
    simp only [d_num_dy, map_sub, map_mul]
    linear_combination ev_y D_d * hd1 - ev_y D_d.derivative * hmul
  have hd_num_deg : d_num_dy.natDegree ≤ 13 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by
        have := Polynomial.natDegree_derivative_le (p := N_d); omega)
    · exact (Polynomial.natDegree_mul_le).trans (by
        have := Polynomial.natDegree_derivative_le (p := D_d); omega)
  -- Lift S_star = C s₁ * X + C s₀ to ŝ₁, ŝ₀ (after multiplying by (ev_y D_d)^2)
  let c_p : Polynomial C_sub := polyInY c_R2
  let M₁_p : Polynomial C_sub := polyInY (M_R2.coeff 1)
  have hc_p_deg : c_p.natDegree = 0 := (polyInY_deg c_R2).trans hc_R2_y0
  have hM1_p_deg : M₁_p.natDegree ≤ 1 := (polyInY_deg (M_R2.coeff 1)).trans_le hM1_y
  let s₁_p : Polynomial C_sub :=
    c_p * (D_d ^ 2 * Tr₁_p + D_d * N_d * Tq₁_p) + (c_p * d_num_dy - D_d ^ 2 * M₁_p) * r₁_p
  let s₀_p : Polynomial C_sub :=
    c_p * (D_d ^ 2 * Tr₀_p + D_d * N_d * Tq₀_p) + (c_p * d_num_dy - D_d ^ 2 * M₁_p) * r₀_p
  have hs1_deg : s₁_p.natDegree ≤ 15 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans (by
        have h1 : (D_d ^ 2 * Tr₁_p).natDegree ≤ 15 := (Polynomial.natDegree_mul_le).trans (by
          have := Polynomial.natDegree_pow_le (p := D_d) (n := 2); omega)
        have h2 : (D_d * N_d * Tq₁_p).natDegree ≤ 15 := (Polynomial.natDegree_mul_le).trans (by
          have := Polynomial.natDegree_mul_le (p := D_d) (q := N_d); omega)
        have h3 := (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
        omega)
    · refine (Polynomial.natDegree_mul_le).trans (by
        have h1 : (c_p * d_num_dy).natDegree ≤ 13 := (Polynomial.natDegree_mul_le).trans (by omega)
        have h2 : (D_d ^ 2 * M₁_p).natDegree ≤ 13 := (Polynomial.natDegree_mul_le).trans (by
          have := Polynomial.natDegree_pow_le (p := D_d) (n := 2); omega)
        have h3 := (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
        omega)
  have hs0_deg : s₀_p.natDegree ≤ 15 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans (by
        have h1 : (D_d ^ 2 * Tr₀_p).natDegree ≤ 15 := (Polynomial.natDegree_mul_le).trans (by
          have := Polynomial.natDegree_pow_le (p := D_d) (n := 2); omega)
        have h2 : (D_d * N_d * Tq₀_p).natDegree ≤ 15 := (Polynomial.natDegree_mul_le).trans (by
          have := Polynomial.natDegree_mul_le (p := D_d) (q := N_d); omega)
        have h3 := (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
        omega)
    · refine (Polynomial.natDegree_mul_le).trans (by
        have h1 : (c_p * d_num_dy).natDegree ≤ 13 := (Polynomial.natDegree_mul_le).trans (by omega)
        have h2 : (D_d ^ 2 * M₁_p).natDegree ≤ 13 := (Polynomial.natDegree_mul_le).trans (by
          have := Polynomial.natDegree_pow_le (p := D_d) (n := 2); omega)
        have h3 := (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
        omega)
  let s₁ : K := S_star.coeff 1
  let s₀ : K := S_star.coeff 0
  have hTR_eq : coeffDer bd.T R = Polynomial.C (bd.T r₁) * Polynomial.X + Polynomial.C (bd.T r₀) := by
    apply Polynomial.ext_iff.mpr; intro i; rw [coeffDer_coeff]; match i with
    | 0 => simp [R] | 1 => simp [R] | n + 2 => simp [R]
  have hTQ_eq : coeffDer bd.T Q = Polynomial.C (bd.T q₁) * Polynomial.X + Polynomial.C (bd.T q₀) := by
    apply Polynomial.ext_iff.mpr; intro i; rw [coeffDer_coeff]; match i with
    | 0 => simp [Q] | 1 => simp [Q] | 2 => simp [Q, Polynomial.coeff_X_pow]
    | n + 3 => simp [Q, Polynomial.coeff_X_pow]
  have hSstar_lin : S_star = Polynomial.C s₁ * Polynomial.X + Polynomial.C s₀ := by
    have hdeg : S_star.natDegree ≤ 1 := by
      simp only [S_star, hTR_eq, hTQ_eq, R]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_))
        · exact (Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) ((Polynomial.natDegree_C _).le.trans (by omega)))
        · exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) ((Polynomial.natDegree_C _).le.trans (by omega))))
      · exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) ((Polynomial.natDegree_C _).le.trans (by omega))))
    exact Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have hcp_ev : ev_y c_p = c_K := polyInY_ev c_R2
  have hM1p_ev : ev_y M₁_p = M_1 := (polyInY_ev (M_R2.coeff 1)).trans (Polynomial.coeff_map ι₂ 1).symm
  have hSstar_exp : S_star =
      Polynomial.C (c_K * (bd.T r₁ + d * bd.T q₁) + (c_K * bd.dy d - M_1) * r₁) * Polynomial.X +
      Polynomial.C (c_K * (bd.T r₀ + d * bd.T q₀) + (c_K * bd.dy d - M_1) * r₀) := by
    simp only [S_star, hTR_eq, hTQ_eq, R, map_add, map_mul, map_sub]
    ring
  have hs1_ev : ev_y s₁_p = (ev_y D_d) ^ 2 * s₁ := by
    have hs1_def : s₁ = c_K * (bd.T r₁ + d * bd.T q₁) + (c_K * bd.dy d - M_1) * r₁ := by
      rw [show s₁ = S_star.coeff 1 from rfl, hSstar_exp, Polynomial.coeff_add,
        Polynomial.coeff_mul_X, Polynomial.coeff_C, Polynomial.coeff_C]
      simp
    have hmul_d : ev_y D_d * d = ev_y N_d := by rw [hd_frac, mul_div_cancel₀ _ hDd_ev_ne]
    simp only [s₁_p, map_add, map_sub, map_mul, map_pow, hcp_ev, hM1p_ev, hTr1_ev, hTq1_ev, hr1_ev,
      hs1_def]
    linear_combination -c_K * ev_y D_d * bd.T q₁ * hmul_d - c_K * r₁ * hd_dy_eq
  have hs0_ev : ev_y s₀_p = (ev_y D_d) ^ 2 * s₀ := by
    have hs0_def : s₀ = c_K * (bd.T r₀ + d * bd.T q₀) + (c_K * bd.dy d - M_1) * r₀ := by
      rw [show s₀ = S_star.coeff 0 from rfl, hSstar_exp, Polynomial.coeff_add,
        Polynomial.coeff_mul_X_zero, Polynomial.coeff_C]
      simp
    have hmul_d : ev_y D_d * d = ev_y N_d := by rw [hd_frac, mul_div_cancel₀ _ hDd_ev_ne]
    simp only [s₀_p, map_add, map_sub, map_mul, map_pow, hcp_ev, hM1p_ev, hTr0_ev, hTq0_ev, hr0_ev,
      hs0_def]
    linear_combination -c_K * ev_y D_d * bd.T q₀ * hmul_d - c_K * r₀ * hd_dy_eq
  -- Pass to C₁ := AlgebraicClosure C_sub and prove emb₁ (polyInY (J_R2.coeff m)) = W^2
  let C₁ := AlgebraicClosure C_sub
  let emb₁ : Polynomial C_sub →+* Polynomial C₁ := Polynomial.mapRingHom (algebraMap C_sub C₁)
  have hJm_sq : ∃ W : Polynomial C₁, emb₁ (polyInY (J_R2.coeff m)) = W ^ 2 := by
    by_cases hε : ε = 0
    · -- Subcase m = 1: Q = (X - α)^2, s₁^2 = J₁ * (r₁ * α + r₀)
      have hm1 : m = 1 := hPstar_deg_m.symm.trans (hPs1 hε)
      rw [hm1]
      let α : K := -q₁ / 2
      have hα_mem : α ∈ C_sub :=
        C_sub.div_mem (C_sub.neg_mem q₁c.property) (ofNat_mem C_sub 2)
      have hq1_eq : q₁ = -2 * α := by simp only [α]; field_simp [h2K]
      have hq0_eq : q₀ = α ^ 2 := by
        have : q₁ ^ 2 = 4 * q₀ := sub_eq_zero.mp hε
        simp only [α]; field_simp [h2K]; linear_combination -this
      have hQ_fac : Q = (Polynomial.X - Polynomial.C α) ^ 2 := by
        simp only [Q, hq1_eq, hq0_eq, map_neg, map_mul, map_ofNat, map_pow]; ring
      have hhomJ : homSub Q R d 2 J_K =
          Q * (Polynomial.C (J_K.coeff 1) * (Polynomial.C d * Q + R) + Polynomial.C (J_K.coeff 0) * Q) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, homSub_shift Q R d (by omega : J_K.natDegree ≤ 1), pow_one]
        congr 1
        unfold homSub
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self]; ring
      have hSstar_α : S_star.eval α = 0 := by
        have hev := congrArg (Polynomial.eval α) hSstar_sq
        rw [hhomJ, hQ_fac] at hev
        simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
          zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hev
        exact eq_zero_of_pow_eq_zero hev
      have hSstar_fac : S_star = Polynomial.C s₁ * (Polynomial.X - Polynomial.C α) := by
        rw [hSstar_lin] at hSstar_α ⊢
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hSstar_α
        have hs0_eq : s₀ = -(s₁ * α) := eq_neg_of_add_eq_zero_right hSstar_α
        rw [hs0_eq, map_neg, map_mul]; ring
      have hcancel : (Polynomial.C s₁ + (Polynomial.X - Polynomial.C α) * W_lin) ^ 2 =
          Polynomial.C (J_K.coeff 1) * (Polynomial.C d * Q + R) + Polynomial.C (J_K.coeff 0) * Q := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero α))
        have hL : (Polynomial.X - Polynomial.C α) ^ 2 *
            (Polynomial.C s₁ + (Polynomial.X - Polynomial.C α) * W_lin) ^ 2 =
            (S_star + Q * W_lin) ^ 2 := by
          rw [hSstar_fac, hQ_fac]; ring
        rw [hL, hSstar_sq, hhomJ, hQ_fac]
      have hs1_sq_K : s₁ ^ 2 = J_K.coeff 1 * (r₁ * α + r₀) := by
        have hev := congrArg (Polynomial.eval α) hcancel
        rw [hQ_fac] at hev
        simp only [R, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X] at hev
        repeat rw [Polynomial.eval_C] at hev
        linear_combination hev
      let γ : K := r₁ * α + r₀
      have hγ_mem : γ ∈ C_sub := by
        have hdyα : bd.dy α = 0 := hα_mem
        change bd.dy (r₁ * α + r₀) = 0
        have hT2 : bd.T (2 : K) = 0 := by
          rw [show (2 : K) = (2 : ℤ) • (1 : K) by norm_num, map_zsmul,
            Derivation.map_one_eq_zero, smul_zero]
        have hTq1 : bd.T q₁ = -2 * bd.T α := by
          rw [hq1_eq, show (-2 : K) * α = -(2 * α) by ring, map_neg, Derivation.leibniz,
            hT2, smul_zero, add_zero, smul_eq_mul]
          ring
        have hTq0 : bd.T q₀ = 2 * α * bd.T α := by
          rw [hq0_eq, Derivation.leibniz_pow]
          simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
          ring
        rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdyα, hdyr1, hdyr0, hTq1, hTq0]
        ring
      have hγ_ne : γ ≠ 0 := by
        intro h0
        obtain ⟨u, w, huw⟩ := hcop_RQ
        have hev := congrArg (Polynomial.eval α) huw
        have hQα : Q.eval α = 0 := by rw [hQ_fac]; simp
        have hRα : R.eval α = 0 := by
          simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
          repeat rw [Polynomial.eval_C]
          exact h0
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one] at hev
        change u.eval α * R.eval α + w.eval α * Q.eval α = 1 at hev
        rw [hRα, hQα, mul_zero, mul_zero, add_zero] at hev
        exact zero_ne_one hev
      let γc : C_sub := ⟨γ, hγ_mem⟩
      have hγc_ne : γc ≠ 0 := fun h => hγ_ne (congrArg Subtype.val h)
      have hlift1 : s₁_p ^ 2 = D_d ^ 4 * polyInY (J_R2.coeff 1) * Polynomial.C γc := by
        apply sub_eq_zero.mp
        apply ev_y_inj
        · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
          · exact (Polynomial.natDegree_pow_le).trans_lt (by omega)
          · refine (Polynomial.natDegree_mul_le).trans_lt ?_
            have h1 : (D_d ^ 4 * polyInY (J_R2.coeff 1)).natDegree ≤ 28 :=
              (Polynomial.natDegree_mul_le).trans (by
                have := Polynomial.natDegree_pow_le (p := D_d) (n := 4)
                have := polyInY_deg (J_R2.coeff 1)
                omega)
            simp; omega
        · simp only [map_sub, map_mul, map_pow, hs1_ev, hJK_coeff 1, ev_y_C]
          change ((ev_y D_d) ^ 2 * s₁) ^ 2 - (ev_y D_d) ^ 4 * J_K.coeff 1 * γ = 0
          rw [mul_pow, ← pow_mul, hs1_sq_K]; ring
      exact square_in_algClosed_deg1 hγc_ne hDd_ne hlift1
    · -- Subcase m = 2: Q ∣ S_star^2 - C J₂ * R^2
      have hm2 : m = 2 := hPstar_deg_m.symm.trans (hPs2 hε)
      rw [hm2]
      have hQ_deg : Q.natDegree = 2 := by
        have ha : (Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := Polynomial.natDegree_X_pow 2
        have hb : (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
            ((Polynomial.natDegree_C _).le.trans (by omega)))
        have hadd : Q = Polynomial.X ^ 2 + (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) := by
          simp [Q, add_assoc]
        rw [hadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), ha]
      have hQ_dvd_S2 : Q ∣ S_star ^ 2 - Polynomial.C (J_K.coeff 2) * R ^ 2 := by
        have hhomJ : homSub Q R d 2 J_K - Polynomial.C (J_K.coeff 2) * R ^ 2 =
            Q * (Polynomial.C (J_K.coeff 2) * (Polynomial.C d ^ 2 * Q + 2 * Polynomial.C d * R) +
              Polynomial.C (J_K.coeff 1) * (Polynomial.C d * Q + R) +
              Polynomial.C (J_K.coeff 0) * Q) := by
          unfold homSub
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self,
            show 2 - 1 = 1 by decide]
          ring
        refine ⟨(Polynomial.C (J_K.coeff 2) * (Polynomial.C d ^ 2 * Q + 2 * Polynomial.C d * R) +
            Polynomial.C (J_K.coeff 1) * (Polynomial.C d * Q + R) +
            Polynomial.C (J_K.coeff 0) * Q) - (2 * S_star * W_lin + Q * W_lin ^ 2), ?_⟩
        linear_combination hSstar_sq + hhomJ
      let Δ : Polynomial K :=
        (S_star ^ 2 - Polynomial.C (J_K.coeff 2) * R ^ 2) -
          Polynomial.C (s₁ ^ 2 - J_K.coeff 2 * r₁ ^ 2) * Q
      have hQ_dvd_Δ : Q ∣ Δ := dvd_sub hQ_dvd_S2 (dvd_mul_left Q _)
      have hΔ_eq : Δ =
          Polynomial.C (2 * s₁ * s₀ - 2 * J_K.coeff 2 * r₁ * r₀ -
            (s₁ ^ 2 - J_K.coeff 2 * r₁ ^ 2) * q₁) * Polynomial.X +
          Polynomial.C (s₀ ^ 2 - J_K.coeff 2 * r₀ ^ 2 -
            (s₁ ^ 2 - J_K.coeff 2 * r₁ ^ 2) * q₀) := by
        simp only [Δ, hSstar_lin, R, Q, map_sub, map_mul, map_pow, map_ofNat]
        ring
      have hΔ_deg : Δ.natDegree ≤ 1 := by
        rw [hΔ_eq]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
          ((Polynomial.natDegree_C _).le.trans (by omega)))
      have hΔ0 : Δ = 0 := by
        by_contra hne
        have := Polynomial.natDegree_le_of_dvd hQ_dvd_Δ hne
        omega
      have heq1_K : 2 * s₁ * s₀ - 2 * J_K.coeff 2 * r₁ * r₀ =
          (s₁ ^ 2 - J_K.coeff 2 * r₁ ^ 2) * q₁ := sub_eq_zero.mp (by
        have h := congrArg (fun p : Polynomial K => p.coeff 1) hΔ0
        rw [hΔ_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
        simpa using h)
      have heq0_K : s₀ ^ 2 - J_K.coeff 2 * r₀ ^ 2 =
          (s₁ ^ 2 - J_K.coeff 2 * r₁ ^ 2) * q₀ := sub_eq_zero.mp (by
        have h := congrArg (fun p : Polynomial K => p.coeff 0) hΔ0
        rw [hΔ_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
        simpa using h)
      let J₂_p := polyInY (J_R2.coeff 2)
      have hJ2_p_deg : J₂_p.natDegree ≤ 2 := (polyInY_deg (J_R2.coeff 2)).trans_le hJ2_y
      have hJ2_p_ev : ev_y J₂_p = J_K.coeff 2 := hJK_coeff 2
      have hlift_1 : 2 * s₁_p * s₀_p - 2 * D_d ^ 4 * J₂_p * r₁_p * r₀_p =
          (s₁_p ^ 2 - D_d ^ 4 * J₂_p * r₁_p ^ 2) * Polynomial.C q₁c := by
        apply sub_eq_zero.mp
        apply ev_y_inj
        · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
          · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
            · exact (Polynomial.natDegree_mul_le).trans_lt (by
                have h1 : (2 * s₁_p).natDegree ≤ 15 := (Polynomial.natDegree_mul_le).trans (by simp; omega)
                omega)
            · have hd1 : (2 * D_d ^ 4 * J₂_p * r₁_p * r₀_p).natDegree ≤ 30 := by
                refine (Polynomial.natDegree_mul_le).trans ?_
                have ha : (2 * D_d ^ 4 * J₂_p * r₁_p).natDegree ≤ 28 :=
                  (Polynomial.natDegree_mul_le).trans (by
                    have hb : (2 * D_d ^ 4 * J₂_p).natDegree ≤ 26 :=
                      (Polynomial.natDegree_mul_le).trans (by
                        have hc : (2 * D_d ^ 4).natDegree ≤ 24 :=
                          (Polynomial.natDegree_mul_le).trans (by
                            have := Polynomial.natDegree_pow_le (p := D_d) (n := 4); simp; omega)
                        omega)
                    omega)
                omega
              omega
          · refine (Polynomial.natDegree_mul_le).trans_lt ?_
            have h1 : (s₁_p ^ 2 - D_d ^ 4 * J₂_p * r₁_p ^ 2).natDegree ≤ 30 := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le
                ((Polynomial.natDegree_pow_le).trans (by omega))
                ((Polynomial.natDegree_mul_le).trans (by
                  have ha : (D_d ^ 4 * J₂_p).natDegree ≤ 26 :=
                    (Polynomial.natDegree_mul_le).trans (by
                      have := Polynomial.natDegree_pow_le (p := D_d) (n := 4); omega)
                  have hb := Polynomial.natDegree_pow_le (p := r₁_p) (n := 2)
                  omega)))
            simp; omega
        · simp only [map_sub, map_mul, map_pow, map_ofNat, hs1_ev, hs0_ev, hr1_ev, hr0_ev,
            hJ2_p_ev, ev_y_C]
          change 2 * (ev_y D_d ^ 2 * s₁) * (ev_y D_d ^ 2 * s₀) -
            2 * ev_y D_d ^ 4 * J_K.coeff 2 * r₁ * r₀ -
            ((ev_y D_d ^ 2 * s₁) ^ 2 - ev_y D_d ^ 4 * J_K.coeff 2 * r₁ ^ 2) * q₁ = 0
          linear_combination ev_y D_d ^ 4 * heq1_K
      have hlift_0 : s₀_p ^ 2 - D_d ^ 4 * J₂_p * r₀_p ^ 2 =
          (s₁_p ^ 2 - D_d ^ 4 * J₂_p * r₁_p ^ 2) * Polynomial.C q₀c := by
        apply sub_eq_zero.mp
        apply ev_y_inj
        · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
          · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt
              ((Polynomial.natDegree_pow_le).trans_lt (by omega))
              ((Polynomial.natDegree_mul_le).trans_lt (by
                have ha : (D_d ^ 4 * J₂_p).natDegree ≤ 26 :=
                  (Polynomial.natDegree_mul_le).trans (by
                    have := Polynomial.natDegree_pow_le (p := D_d) (n := 4); omega)
                have hb := Polynomial.natDegree_pow_le (p := r₀_p) (n := 2)
                omega)))
          · refine (Polynomial.natDegree_mul_le).trans_lt ?_
            have h1 : (s₁_p ^ 2 - D_d ^ 4 * J₂_p * r₁_p ^ 2).natDegree ≤ 30 := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le
                ((Polynomial.natDegree_pow_le).trans (by omega))
                ((Polynomial.natDegree_mul_le).trans (by
                  have ha : (D_d ^ 4 * J₂_p).natDegree ≤ 26 :=
                    (Polynomial.natDegree_mul_le).trans (by
                      have := Polynomial.natDegree_pow_le (p := D_d) (n := 4); omega)
                  have hb := Polynomial.natDegree_pow_le (p := r₁_p) (n := 2)
                  omega)))
            simp; omega
        · simp only [map_sub, map_mul, map_pow, hs1_ev, hs0_ev, hr1_ev, hr0_ev,
            hJ2_p_ev, ev_y_C]
          change (ev_y D_d ^ 2 * s₀) ^ 2 - ev_y D_d ^ 4 * J_K.coeff 2 * r₀ ^ 2 -
            ((ev_y D_d ^ 2 * s₁) ^ 2 - ev_y D_d ^ 4 * J_K.coeff 2 * r₁ ^ 2) * q₀ = 0
          linear_combination ev_y D_d ^ 4 * heq0_K
      have hres_p : r₀_p ^ 2 - r₁_p * r₀_p * Polynomial.C q₁c + r₁_p ^ 2 * Polynomial.C q₀c ≠ 0 := by
        intro h0
        have hev := congrArg ev_y h0
        simp only [map_add, map_sub, map_mul, map_pow, map_zero, hr0_ev, hr1_ev, ev_y_C] at hev
        exact resultant_ne_zero hr₁ hcop_RQ hev
      exact square_in_algClosed_deg2 hDd_ne hres_p hlift_1 hlift_0
  -- Deduce emb₁ (polyInY U_R2) = V^2, hence U_R2.degreeOf 1 = 0
  obtain ⟨W, hW⟩ := hJm_sq
  let p_m : R2 E := P_R2.coeff m
  have hpm_ne : p_m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hJm_eq : J_R2.coeff m = g₀ ^ 2 * U_R2 * p_m := by
    have h1 : J_R2 = Polynomial.C (g₀ ^ 2 * U_R2) * P_R2 := by
      rw [show J_R2 = G_R2 ^ 2 * Polynomial.C U_R2 * P_R2 from hJ_fac, hG_C, ← map_pow, ← map_mul]
    rw [h1, Polynomial.coeff_C_mul]
  have hpm_deg0 : (polyInY p_m).natDegree = 0 := (polyInY_deg p_m).trans hpm_y0
  let c_pm : C_sub := (polyInY p_m).coeff 0
  have hpm_C : polyInY p_m = Polynomial.C c_pm := Polynomial.eq_C_of_natDegree_eq_zero hpm_deg0
  have hcpm_ne : c_pm ≠ 0 := fun h0 => hpm_ne (by
    have h1 := polyInY_ev p_m; rw [hpm_C, h0, map_zero, map_zero] at h1
    exact hinj (h1.symm.trans (map_zero _).symm))
  have hcpm_C1 : algebraMap C_sub C₁ c_pm ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap C_sub C₁).injective).mpr hcpm_ne
  have hg₀_C1 : emb₁ (polyInY g₀) ≠ 0 := by
    intro h0
    have h1 : polyInY g₀ = 0 := Polynomial.map_injective (algebraMap C_sub C₁)
      (algebraMap C_sub C₁).injective (h0.trans (Polynomial.map_zero _).symm)
    have h2 := polyInY_ev g₀; rw [h1, map_zero] at h2
    exact hg₀_ne (hinj (h2.symm.trans (map_zero _).symm))
  have hsq_eq : (emb₁ (polyInY g₀)) ^ 2 * emb₁ (polyInY U_R2) * Polynomial.C (algebraMap C_sub C₁ c_pm) =
      W ^ 2 := by
    simp only [← hW, hJm_eq, map_mul, map_pow, hpm_C, emb₁, Polynomial.coe_mapRingHom, Polynomial.map_C]
  obtain ⟨V, hV⟩ := isSquare_extract_coeff hcpm_C1 hg₀_C1 hsq_eq
  let j_x : Polynomial E →+* C₁ := (algebraMap C_sub C₁).comp j_x0
  have hj_x_inj : Function.Injective j_x := (algebraMap C_sub C₁).injective.comp hj_x0_inj
  have hV_map : (toPoly1 E U_R2).map j_x = V ^ 2 := by
    change ((toPoly1 E U_R2).map j_x0).map (algebraMap C_sub C₁) = V ^ 2 at hV
    rwa [Polynomial.map_map] at hV
  have hU_lt : U_R2.degreeOf 1 < 2130706433 := by
    have hJm_ne : J_R2.coeff m ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hJ_ne
      rwa [Polynomial.leadingCoeff, hJ_deg_m] at this
    have hJm_y := toPolyR2_coeff_y_deg_le haJ hidx_J hJm_ne
    change (J_R2.coeff m).degreeOf 1 + 2 * m ≤ 6 at hJm_y
    have hU_le : U_R2.degreeOf 1 ≤ (J_R2.coeff m).degreeOf 1 := by
      rw [hJm_eq, degreeOf_mul_eq (mul_ne_zero (pow_ne_zero 2 hg₀_ne) hU_ne) hpm_ne,
        degreeOf_mul_eq (pow_ne_zero 2 hg₀_ne) hU_ne]
      omega
    omega
  exact R2_y_deg_zero_of_map_isSquare j_x hj_x_inj hU_sq hU_lt hV_map

end PartF_Main
end PartF_VerticalIndexZero

section PartG_Assemble
variable {E : Type} [Field E]

/-- Multiplicativity of `weightedTotalDegree w` over an integral domain `MvPolynomial Coord E`. -/
theorem weightedTotalDegree_mul_eq (w : Coord → ℕ) {P Q : MvPolynomial Coord E}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  let ψ : MvPolynomial Coord E →ₐ[E] Polynomial (MvPolynomial Coord E) :=
    MvPolynomial.aeval (fun i : Coord => Polynomial.C (MX i) * Polynomial.X ^ (w i))
  have hψ_mon (ν : Coord →₀ ℕ) (a : E) :
      ψ (monomial ν a) = Polynomial.C (monomial ν a) * Polynomial.X ^ (Finsupp.weight w ν) := by
    rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    unfold Finsupp.prod; rw [map_prod]; simp_rw [map_pow]
    have hprod : ∏ i ∈ ν.support, (Polynomial.C (MX i : MvPolynomial Coord E) * Polynomial.X ^ (w i)) ^ (ν i) =
        Polynomial.C (∏ i ∈ ν.support, (MX i : MvPolynomial Coord E) ^ (ν i)) * Polynomial.X ^ (Finsupp.weight w ν) := by
      simp_rw [mul_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib]
      simp_rw [← map_pow]
      rw [← map_prod (Polynomial.C (R := MvPolynomial Coord E))]
      rw [Finset.prod_pow_eq_pow_sum ν.support (fun i => w i * ν i)
        (Polynomial.X : Polynomial (MvPolynomial Coord E))]
      congr 2
      rw [Finsupp.weight_eq_sum]
      refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ ν.support) (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]))
      refine Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    have hψ_eval : ∏ i ∈ ν.support, ψ (MX i) ^ (ν i) =
        ∏ i ∈ ν.support, (Polynomial.C (MX i) * Polynomial.X ^ (w i)) ^ (ν i) :=
      Finset.prod_congr rfl fun i _ => by simp [ψ]
    rw [hψ_eval, hprod, ← mul_assoc,
      IsScalarTower.algebraMap_apply E (MvPolynomial Coord E) (Polynomial (MvPolynomial Coord E)),
      Polynomial.algebraMap_eq, ← Polynomial.C_mul, MvPolynomial.algebraMap_eq]
  have hψ_coeff (R : MvPolynomial Coord E) (d : ℕ) :
      (ψ R).coeff d = ∑ ν ∈ R.support.filter (fun ν => Finsupp.weight w ν = d),
        monomial ν (R.coeff ν) := by
    conv_lhs => rw [as_sum R, map_sum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hψ_mon, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  have hψ_deg (R : MvPolynomial Coord E) (hR : R ≠ 0) :
      (ψ R).natDegree = weightedTotalDegree w R ∧ ψ R ≠ 0 := by
    have hsupp_ne : R.support.Nonempty := support_nonempty.mpr hR
    obtain ⟨ν₀, hν₀, hmax⟩ := Finset.exists_mem_eq_sup R.support hsupp_ne (Finsupp.weight w)
    have hwt : weightedTotalDegree w R = Finsupp.weight w ν₀ := by
      apply le_antisymm
      · exact cap_equiv.mpr fun ν hν => hmax ▸ Finset.le_sup (f := Finsupp.weight w) hν
      · exact (cap_equiv.mp le_rfl) ν₀ hν₀
    have hc_ne : (ψ R).coeff (Finsupp.weight w ν₀) ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun f : MvPolynomial Coord E => f.coeff ν₀) h0
      rw [hψ_coeff, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc0
      rw [Finset.sum_eq_single ν₀] at hc0
      · rw [coeff_monomial, ite_eq_left rfl] at hc0
        exact MvPolynomial.mem_support_iff.mp hν₀ hc0
      · intro μ _ hne; rw [coeff_monomial, ite_eq_right hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hν₀, rfl⟩)).elim
    have hψ_ne : ψ R ≠ 0 := fun h0 => hc_ne (by rw [h0, Polynomial.coeff_zero])
    have hle : (ψ R).natDegree ≤ Finsupp.weight w ν₀ := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
      rw [hψ_coeff]
      refine Finset.sum_eq_zero fun ν hν => ?_
      obtain ⟨hνs, hνd⟩ := Finset.mem_filter.mp hν
      have h1 : Finsupp.weight w ν ≤ weightedTotalDegree w R := (cap_equiv.mp le_rfl) ν hνs
      omega
    have hge : Finsupp.weight w ν₀ ≤ (ψ R).natDegree := Polynomial.le_natDegree_of_ne_zero hc_ne
    exact ⟨by omega, hψ_ne⟩
  obtain ⟨hdegP, hψP⟩ := hψ_deg P hP
  obtain ⟨hdegQ, hψQ⟩ := hψ_deg Q hQ
  obtain ⟨hdegPQ, _⟩ := hψ_deg (P * Q) (mul_ne_zero hP hQ)
  rw [← hdegPQ, ← hdegP, ← hdegQ, map_mul, Polynomial.natDegree_mul hψP hψQ]

theorem totalDegree_mul_eq {P Q : MvPolynomial Coord E} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).totalDegree = P.totalDegree + Q.totalDegree := by
  have h1 := weightedTotalDegree_mul_eq (fun _ : Coord => 1) hP hQ
  have htot (R : MvPolynomial Coord E) : weightedTotalDegree (fun _ : Coord => 1) R = R.totalDegree := by
    apply le_antisymm
    · rw [cap_equiv]; exact WeightCap.of_total le_rfl
    · exact total_of_cap (cap_equiv.mp le_rfl)
  rwa [htot, htot, htot] at h1

/-- Master Branch-2B quadratic normalization theorem (locked interface for Team 1 / `Arc186..Arc191`). -/
theorem quadratic_normalize
    {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
    [CharP E 2130706433] [CharP Φ 2130706433]
    {φ : MvPolynomial (Fin 4) E →ₐ[E] Φ}
    {H : MvPolynomial (Fin 4) E} {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ} {b : ℕ}
    (hp : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0) (hd : Follows φ H d₀ δ)
    (hb : H.totalDegree = b) (hb₁ : 8 ≤ b) (_hb₂ : b ≤ 14)
    (hu : weightedTotalDegree Fin.val H = 6) (hc : H.degreeOf 3 = 2)
    (hbad : ¬ Plane.Multiplicity φ δ 2) :
    Nonempty (NormData d₀ H b) := by
  have h3 : (3 : Coord) ∈ H.vars := mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
  rcases u6_deg3_split hu h3 with ⟨h1, _⟩ |
    ⟨_, c, M, B, hc_ne, hH, hac, haM, haB, hidx_c, hdeg_c, hdeg_M, hdeg_B, hidx_M, hidx_B⟩
  · omega
  rw [hb] at hdeg_c hdeg_M hdeg_B
  obtain ⟨D₀, hFlow, z', d, q₁, q₀, r₁, r₀, hz'_D, hz'_tr, hz'_top, hr₁, hcop_RQ, hQz'_ne, hv_eq⟩ :=
    exists_good_generator hp hf hn hd hu hc hbad
  obtain ⟨bd⟩ := mk_baseDerivs hp hn hFlow
  obtain ⟨G_R2, P_R2, Q_R2, U_R2, h_K, _lam_P, hG_ne, hP_ne, hU_ne, _hlam_ne,
      hJ_fac, _hP_prim, hU_sq, _hP_map, hJK_fac, hP_deg1, hP_deg2, hQ_R2, hpm_y0⟩ :=
    step2_branch_and_tangency hp hf hn hu hc hc_ne hH hac haM haB hidx_c hidx_M hidx_B
      hFlow bd hz'_D hz'_tr hz'_top hr₁ hcop_RQ hQz'_ne hv_eq
  have hU_y0 : U_R2.degreeOf 1 = 0 :=
    step3_vertical_index_zero hp hn hc_ne hH hac haM haB hidx_c hidx_M hidx_B
      hFlow bd hz'_D hz'_tr hr₁ hcop_RQ hQz'_ne hv_eq
      hG_ne hP_ne hU_ne hJ_fac hU_sq hJK_fac hP_deg1 hP_deg2 hpm_y0
  -- Lift G, P, U, F, Q_P, L back to MvPolynomial Coord E
  let J : MvPolynomial Coord E := M ^ 2 - c * B
  let G : MvPolynomial Coord E := fromPolyR2 E G_R2
  let P : MvPolynomial Coord E := fromPolyR2 E P_R2
  let U : MvPolynomial Coord E := emb2 E U_R2
  let F : MvPolynomial Coord E := U * P
  let Q_P : MvPolynomial Coord E := fromPolyR2 E Q_R2
  let Z_mv := dr d₀ c ![c * MX 1, c * MX 2, M, 0]
  let L : MvPolynomial Coord E := Z_mv U + U * Q_P
  have haJ : active J 2 := kept_iff.mp
    (((kept_iff.mpr haM).pow 2).sub ((kept_iff.mpr (hac.weaken (by decide))).mul (kept_iff.mpr haB)))
  have haG : active G 2 := fromPolyR2_active G_R2
  have haP : active P 2 := fromPolyR2_active P_R2
  have haU0 : active U 0 := active_zero_iff_y_deg_zero.mpr hU_y0
  have haU2 : active U 2 := haU0.weaken (by decide)
  have haF : active F 2 := kept_iff.mp ((kept_iff.mpr haU2).mul (kept_iff.mpr haP))
  have haQP : active Q_P 2 := fromPolyR2_active Q_R2
  have hG_mv_ne : G ≠ 0 := fun h0 => hG_ne (by
    have := congrArg (toPolyR2 E) h0; rwa [toPolyR2_fromPolyR2, map_zero] at this)
  have hP_mv_ne : P ≠ 0 := fun h0 => hP_ne (by
    have := congrArg (toPolyR2 E) h0; rwa [toPolyR2_fromPolyR2, map_zero] at this)
  have hU_mv_ne : U ≠ 0 := fun h0 => hU_ne (emb2_injective (h0.trans (map_zero _).symm))
  have hF_mv_ne : F ≠ 0 := mul_ne_zero hU_mv_ne hP_mv_ne
  have hJ_mv : J = G ^ 2 * F := by
    have h := congrArg (fromPolyR2 E) hJ_fac
    rw [fromPolyR2_toPolyR2 haJ, map_mul, map_mul, map_pow, fromPolyR2_C] at h
    simpa only [G, P, U, F, mul_assoc] using h
  -- Tangency: Z_mv P = Q_P * P, hence U * Z_mv F = L * F
  have hZ_act (A : MvPolynomial Coord E) (haA : active A 2) : active (Z_mv A) 2 := by
    rw [dr_apply, Fin.sum_univ_four]
    have hv : (![c * MX 1, c * MX 2, M, 0] : Coord → MvPolynomial Coord E) 0 = c * MX 1 ∧
        (![c * MX 1, c * MX 2, M, 0] : Coord → MvPolynomial Coord E) 1 = c * MX 2 ∧
        (![c * MX 1, c * MX 2, M, 0] : Coord → MvPolynomial Coord E) 2 = M ∧
        (![c * MX 1, c * MX 2, M, 0] : Coord → MvPolynomial Coord E) 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, zero_mul, add_zero]
    have hc2 : WeightCap (mask 2) 0 c := kept_iff.mpr (hac.weaken (by decide))
    have hX1 : WeightCap (mask 2) 0 (MX (1 : Coord) : MvPolynomial Coord E) := fun ν hν => by
      rw [support_X] at hν; rw [Finset.mem_singleton.mp hν, Finsupp.weight_single]; simp [mask]
    have hX2 : WeightCap (mask 2) 0 (MX (2 : Coord) : MvPolynomial Coord E) := fun ν hν => by
      rw [support_X] at hν; rw [Finset.mem_singleton.mp hν, Finsupp.weight_single]; simp [mask]
    have h0 : WeightCap (mask 2) 0 (c * Aster71.shift d₀ A) := by
      simpa only [add_zero] using hc2.mul (shift_cap d₀ (kept_iff.mpr haA))
    have hcX1 : WeightCap (mask 2) 0 (c * MX 1) := by simpa only [add_zero] using hc2.mul hX1
    have hcX2 : WeightCap (mask 2) 0 (c * MX 2) := by simpa only [add_zero] using hc2.mul hX2
    have h1 : WeightCap (mask 2) 0 (c * MX 1 * pderiv 0 A) := by
      simpa only [add_zero] using hcX1.mul (kept_iff.mpr (active_pd haA))
    have h2 : WeightCap (mask 2) 0 (c * MX 2 * pderiv 1 A) := by
      simpa only [add_zero] using hcX2.mul (kept_iff.mpr (active_pd haA))
    have h3 : WeightCap (mask 2) 0 (M * pderiv 2 A) := by
      simpa only [add_zero] using (kept_iff.mpr haM).mul (kept_iff.mpr (active_pd haA))
    exact kept_iff.mp (h0.add ((h1.add h2).add h3))
  have hZP : Z_mv P = Q_P * P := by
    have h := congrArg (fromPolyR2 E) hQ_R2
    rw [fromPolyR2_toPolyR2 (hZ_act P haP), map_mul] at h
    exact h
  have hUQP : WeightCap (mask 2) 0 (U * Q_P) := by
    simpa only [add_zero] using (kept_iff.mpr haU2).mul (kept_iff.mpr haQP)
  have haL : active L 2 := kept_iff.mp ((kept_iff.mpr (hZ_act U haU2)).add hUQP)
  have hdiv : U * Z_mv F = L * F := by
    change U * Z_mv (U * P) = (Z_mv U + U * Q_P) * (U * P)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hZP]
    ring
  -- Lower bounds P.totalDegree ≥ 1 and weightedTotalDegree Fin.val P ≥ 2
  have hP_deg_ge1 : 1 ≤ P.totalDegree := by
    by_contra h0
    have hP0 : P.totalDegree = 0 := by omega
    have hP_C : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hP0
    have hPR2 : P_R2 = Polynomial.C (MvPolynomial.C (P.coeff 0)) := by
      rw [← toPolyR2_fromPolyR2 P_R2]
      change toPolyR2 E P = _
      rw [hP_C]; simp [toPolyR2]
    rw [hPR2, Polynomial.natDegree_C] at hP_deg1
    omega
  have hP_idx_ge2 : 2 ≤ weightedTotalDegree Fin.val P := by
    have hlc_ne : P_R2.coeff P_R2.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hdeg_le : P_R2.natDegree ≤ weightedTotalDegree Fin.val P / 2 := by
      have h := toPolyR2_natDegree_le haP (le_refl (weightedTotalDegree Fin.val P))
      rwa [show toPolyR2 E P = P_R2 from toPolyR2_fromPolyR2 P_R2] at h
    omega
  -- Total degree bounds
  have hJ_deg : J.totalDegree ≤ 2 * b - 2 := by
    have hM2 : WeightCap (fun _ => 1) (2 * b - 2) (M ^ 2) :=
      ((WeightCap.of_total hdeg_M).pow 2).mono (by omega)
    have hcB : WeightCap (fun _ => 1) (2 * b - 2) (c * B) :=
      ((WeightCap.of_total hdeg_c).mul (WeightCap.of_total hdeg_B)).mono (by omega)
    exact total_of_cap (hM2.sub hcB)
  have hJ_deg_eq : J.totalDegree = 2 * G.totalDegree + U.totalDegree + P.totalDegree := by
    rw [hJ_mv, totalDegree_mul_eq (pow_ne_zero 2 hG_mv_ne) hF_mv_ne,
      totalDegree_mul_eq hU_mv_ne hP_mv_ne, sq, totalDegree_mul_eq hG_mv_ne hG_mv_ne]
    omega
  have hdeg_G : G.totalDegree ≤ b - 2 := by omega
  have hdeg_U : U.totalDegree ≤ 2 * b - 3 := by omega
  have hdeg_F : F.totalDegree + 2 * G.totalDegree ≤ 2 * b - 2 := by
    rw [totalDegree_mul_eq hU_mv_ne hP_mv_ne]; omega
  -- Weighted degree bounds
  have hJ_idx : weightedTotalDegree Fin.val J ≤ 6 := by
    have hM2 : WeightCap Fin.val 6 (M ^ 2) := by
      simpa only [show 2 * 3 = 6 by decide] using (cap_equiv.mp hidx_M).pow 2
    have hcB : WeightCap Fin.val 6 (c * B) := by
      simpa only [zero_add] using (cap_equiv.mp hidx_c.le).mul (cap_equiv.mp hidx_B)
    exact cap_equiv.mpr (hM2.sub hcB)
  have hidx_U : weightedTotalDegree Fin.val U = 0 := emb2_index_zero hU_y0
  have hJ_idx_eq : weightedTotalDegree Fin.val J =
      2 * weightedTotalDegree Fin.val G + weightedTotalDegree Fin.val P := by
    rw [hJ_mv, weightedTotalDegree_mul_eq Fin.val (pow_ne_zero 2 hG_mv_ne) hF_mv_ne,
      weightedTotalDegree_mul_eq Fin.val hU_mv_ne hP_mv_ne, hidx_U, zero_add,
      sq, weightedTotalDegree_mul_eq Fin.val hG_mv_ne hG_mv_ne]
    omega
  have hidx_G : weightedTotalDegree Fin.val G ≤ 2 := by omega
  have hidx_F : weightedTotalDegree Fin.val F + 2 * weightedTotalDegree Fin.val G ≤ 6 := by
    rw [weightedTotalDegree_mul_eq Fin.val hU_mv_ne hP_mv_ne, hidx_U, zero_add]; omega
  -- Degree & index bounds on Z_mv A → Q_P → L
  have hZ_deg (A : MvPolynomial Coord E) : (Z_mv A).totalDegree ≤ A.totalDegree + (b - 2) := by
    have h := dr_cap (w := fun _ => 1) d₀ c ![c * MX 1, c * MX 2, M, 0]
      (WeightCap.of_total hdeg_c) (fun i => ?_) (WeightCap.of_total (le_refl A.totalDegree))
    · exact total_of_cap h
    · fin_cases i
      · exact ((WeightCap.of_total hdeg_c).mul (WeightCap.var (w := fun _ => 1) 1)).mono (by simp)
      · exact ((WeightCap.of_total hdeg_c).mul (WeightCap.var (w := fun _ => 1) 2)).mono (by simp)
      · exact (WeightCap.of_total hdeg_M).mono (by simp; omega)
      · exact WeightCap.zero
  have hZ_idx (A : MvPolynomial Coord E) :
      weightedTotalDegree Fin.val (Z_mv A) ≤ weightedTotalDegree Fin.val A + 1 := by
    have h := dr_cap (w := Fin.val) d₀ c ![c * MX 1, c * MX 2, M, 0]
      ((cap_equiv.mp hidx_c.le).mono (by decide : 0 ≤ 1)) (fun i => ?_)
      (cap_equiv.mp (le_refl (weightedTotalDegree Fin.val A)))
    · exact cap_equiv.mpr h
    · fin_cases i
      · exact ((cap_equiv.mp hidx_c.le).mul (WeightCap.var (w := Fin.val) 1)).mono (by simp)
      · exact ((cap_equiv.mp hidx_c.le).mul (WeightCap.var (w := Fin.val) 2)).mono (by simp)
      · exact (cap_equiv.mp hidx_M).mono (by simp)
      · exact WeightCap.zero
  have hdeg_QP : Q_P.totalDegree ≤ b - 2 := by
    by_cases hQ0 : Q_P = 0
    · rw [hQ0, totalDegree_zero]; omega
    · have h1 := hZ_deg P
      rw [hZP, totalDegree_mul_eq hQ0 hP_mv_ne] at h1
      omega
  have hidx_QP : weightedTotalDegree Fin.val Q_P ≤ 1 := by
    by_cases hQ0 : Q_P = 0
    · rw [hQ0]; exact cap_equiv.mpr (WeightCap.zero : WeightCap Fin.val 1 (0 : MvPolynomial Coord E))
    · have h1 := hZ_idx P
      rw [hZP, weightedTotalDegree_mul_eq Fin.val hQ0 hP_mv_ne] at h1
      omega
  have hdeg_L : L.totalDegree ≤ U.totalDegree + (b - 2) := by
    refine (totalDegree_add _ _).trans (max_le (hZ_deg U) ?_)
    exact (totalDegree_mul _ _).trans (by omega)
  have hidx_L : weightedTotalDegree Fin.val L ≤ 1 := by
    have hZU : WeightCap Fin.val 1 (Z_mv U) := cap_equiv.mp ((hZ_idx U).trans (by omega))
    have hU0 : WeightCap Fin.val 0 U := cap_equiv.mp hidx_U.le
    have hQP1 : WeightCap Fin.val 1 Q_P := cap_equiv.mp hidx_QP
    have hUQP : WeightCap Fin.val 1 (U * Q_P) := by simpa only [zero_add] using hU0.mul hQP1
    exact cap_equiv.mpr (hZU.add hUQP)
  exact ⟨⟨c, M, B, G, F, U, L, hc_ne, hG_mv_ne, hF_mv_ne, hU_mv_ne, hH, hJ_mv,
    ⟨P, rfl⟩, hac, haM, haB, haG, haF, haU0, haL,
    hdeg_c, hdeg_M, hdeg_B, hdeg_G, hdeg_F, hdeg_U, hdeg_L,
    hidx_c, hidx_M, hidx_B, hidx_G, hidx_F, hidx_U, hidx_L, hdiv⟩⟩

end PartG_Assemble

end QuadraticNormalize


section RationalTransfer

variable {E : Type} [Field E] {d₀ : Derivation ℤ E E} {H : MvPolynomial Coord E} {b : ℕ}

/-- Reduction modulo `MX 3 ^ 2 - F` preserving both `ωS` and `ωT` weight caps. -/
theorem reduce_mod_sq {F : MvPolynomial Coord E} {wS wT : Coord → ℕ} {mS mT : ℕ}
    (haF : active F 2)
    (hFS : WeightCap wS (2 * wS 3) F) (hFT : WeightCap wT (2 * wT 3) F)
    {p : MvPolynomial Coord E}
    (hpS : WeightCap wS mS p) (hpT : WeightCap wT mT p) :
    ∃ A₀ A₁ : MvPolynomial Coord E,
      active A₀ 2 ∧ active A₁ 2 ∧
      p - (A₀ + MX 3 * A₁) ∈ Ideal.span {MX 3 ^ 2 - F} ∧
      WeightCap wS mS A₀ ∧ WeightCap wS mS (MX 3 * A₁) ∧
      WeightCap wT mT A₀ ∧ WeightCap wT mT (MX 3 * A₁) := by
  have hpow_sub (q : ℕ) : (MX 3 ^ 2 : MvPolynomial Coord E) ^ q - F ^ q ∈
      Ideal.span {MX 3 ^ 2 - F} := by
    rw [Ideal.mem_span_singleton]
    exact sub_dvd_pow_sub_pow (MX 3 ^ 2) F q
  have hmono (ν : Coord →₀ ℕ) (hν : ν ∈ p.support) :
      ∃ a₀ a₁ : MvPolynomial Coord E,
        active a₀ 2 ∧ active a₁ 2 ∧
        monomial ν (p.coeff ν) - (a₀ + MX 3 * a₁) ∈ Ideal.span {MX 3 ^ 2 - F} ∧
        WeightCap wS mS a₀ ∧ WeightCap wS mS (MX 3 * a₁) ∧
        WeightCap wT mT a₀ ∧ WeightCap wT mT (MX 3 * a₁) := by
    let q := ν 3 / 2
    let r := ν 3 % 2
    have hqr : 2 * q + r = ν 3 := Nat.div_add_mod (ν 3) 2
    let base := monomial (ν.erase 3) (p.coeff ν)
    have hbase_act : active base 2 := by
      intro i hi
      obtain ⟨μ, hμ, hiμ⟩ := (mem_vars_iff_mem_support i).mp hi
      have hμeq : μ = ν.erase 3 := by
        by_contra hne
        rw [MvPolynomial.mem_support_iff, coeff_monomial, ite_eq_right (Ne.symm hne)] at hμ
        exact hμ rfl
      subst hμeq
      have hne3 : i ≠ 3 := by
        intro he; subst he; exact Finsupp.mem_support_iff.mp hiμ (Finsupp.erase_same ..)
      omega
    have hbase_w (w : Coord → ℕ) : WeightCap w (Finsupp.weight w (ν.erase 3)) base := by
      intro μ hμ
      by_cases hμeq : μ = ν.erase 3
      · rw [hμeq]
      · rw [MvPolynomial.mem_support_iff, coeff_monomial, ite_eq_right (Ne.symm hμeq)] at hμ
        exact (hμ rfl).elim
    have hw_split (w : Coord → ℕ) :
        Finsupp.weight w (ν.erase 3) + (2 * q + r) * w 3 = Finsupp.weight w ν := by
      rw [hqr, ← smul_eq_mul, ← Finsupp.weight_single (w := w), ← map_add, Finsupp.erase_add_single]
    have hmon_eq : monomial ν (p.coeff ν) = base * (MX 3 ^ 2) ^ q * MX 3 ^ r := by
      rw [← pow_mul, mul_assoc, ← pow_add, hqr, X_pow_eq_monomial,
        monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
    have hbaseF_act : active (base * F ^ q) 2 :=
      kept_iff.mp ((kept_iff.mpr hbase_act).mul ((kept_iff.mpr haF).pow q))
    have hbaseF_wS : WeightCap wS (Finsupp.weight wS (ν.erase 3) + q * (2 * wS 3)) (base * F ^ q) :=
      (hbase_w wS).mul (hFS.pow q)
    have hbaseF_wT : WeightCap wT (Finsupp.weight wT (ν.erase 3) + q * (2 * wT 3)) (base * F ^ q) :=
      (hbase_w wT).mul (hFT.pow q)
    have hleS := hpS ν hν
    have hleT := hpT ν hν
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with hr0 | hr1
    · refine ⟨base * F ^ q, 0, hbaseF_act, kept_iff.mp WeightCap.zero, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmon_eq, hr0, pow_zero, mul_one, mul_zero, add_zero, ← mul_sub]
        exact Ideal.mul_mem_left _ base (hpow_sub q)
      · exact hbaseF_wS.mono (by
          have h1 := hw_split wS; rw [hr0, add_zero] at h1
          have h2 : q * (2 * wS 3) = 2 * q * wS 3 := by ring
          omega)
      · rw [mul_zero]; exact WeightCap.zero
      · exact hbaseF_wT.mono (by
          have h1 := hw_split wT; rw [hr0, add_zero] at h1
          have h2 : q * (2 * wT 3) = 2 * q * wT 3 := by ring
          omega)
      · rw [mul_zero]; exact WeightCap.zero
    · refine ⟨0, base * F ^ q, kept_iff.mp WeightCap.zero, hbaseF_act, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmon_eq, hr1, pow_one, zero_add]
        have heq : base * (MX 3 ^ 2) ^ q * MX 3 - MX 3 * (base * F ^ q) =
            (base * MX 3) * ((MX 3 ^ 2) ^ q - F ^ q) := by ring
        rw [heq]
        exact Ideal.mul_mem_left _ _ (hpow_sub q)
      · exact WeightCap.zero
      · exact ((WeightCap.var (w := wS) 3).mul hbaseF_wS).mono (by
          have h1 := hw_split wS; rw [hr1] at h1
          have h2 : wS 3 + q * (2 * wS 3) = (2 * q + 1) * wS 3 := by ring
          omega)
      · exact WeightCap.zero
      · exact ((WeightCap.var (w := wT) 3).mul hbaseF_wT).mono (by
          have h1 := hw_split wT; rw [hr1] at h1
          have h2 : wT 3 + q * (2 * wT 3) = (2 * q + 1) * wT 3 := by ring
          omega)
  choose a₀ a₁ ha₀ ha₁ hmod hS₀ hS₁ hT₀ hT₁ using fun ν : p.support => hmono ν.val ν.property
  refine ⟨∑ ν : p.support, a₀ ν, ∑ ν : p.support, a₁ ν,
    kept_iff.mp (WeightCap.sum fun ν _ => kept_iff.mpr (ha₀ ν)),
    kept_iff.mp (WeightCap.sum fun ν _ => kept_iff.mpr (ha₁ ν)),
    ?_,
    WeightCap.sum fun ν _ => hS₀ ν,
    by rw [Finset.mul_sum]; exact WeightCap.sum fun ν _ => hS₁ ν,
    WeightCap.sum fun ν _ => hT₀ ν,
    by rw [Finset.mul_sum]; exact WeightCap.sum fun ν _ => hT₁ ν⟩
  have hsum : p - (∑ ν : p.support, a₀ ν + MX 3 * ∑ ν : p.support, a₁ ν) =
      ∑ ν : p.support, (monomial ν.val (p.coeff ν.val) - (a₀ ν + MX 3 * a₁ ν)) := by
    have hp : p = ∑ ν : p.support, monomial ν.val (p.coeff ν.val) := by
      conv_lhs => rw [as_sum p]
      exact (Finset.sum_attach p.support (fun ν => monomial ν (p.coeff ν))).symm
    conv_lhs => arg 1; rw [hp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hsum]
  exact Ideal.sum_mem _ fun ν _ => hmod ν

/-- Denominator-cleared substitution `MX 3 ↦ yPoly / G` of degree `k`:
`liftVar G Yp k p = ∑ ν ∈ p.support, monomial (ν.erase 3) (p.coeff ν) * G^(k - ν 3) * Yp^(ν 3)`. -/
def liftVar (G Yp : MvPolynomial Coord E) (k : ℕ) (p : MvPolynomial Coord E) :
    MvPolynomial Coord E :=
  ∑ ν ∈ p.support, monomial (ν.erase 3) (p.coeff ν) * G ^ (k - ν 3) * Yp ^ (ν 3)

theorem liftVar_eq_sum (G Yp : MvPolynomial Coord E) (k : ℕ) {p : MvPolynomial Coord E}
    {S : Finset (Coord →₀ ℕ)} (hS : p.support ⊆ S) :
    liftVar G Yp k p = ∑ ν ∈ S, monomial (ν.erase 3) (p.coeff ν) * G ^ (k - ν 3) * Yp ^ (ν 3) := by
  rw [liftVar]
  refine Finset.sum_subset hS fun ν _ hnot => ?_
  rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul, zero_mul]

theorem liftVar_add (G Yp : MvPolynomial Coord E) (k : ℕ) (p q : MvPolynomial Coord E) :
    liftVar G Yp k (p + q) = liftVar G Yp k p + liftVar G Yp k q := by
  rw [liftVar_eq_sum G Yp k (support_add (p := p) (q := q)),
    liftVar_eq_sum G Yp k subset_union_left,
    liftVar_eq_sum G Yp k subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hc : (p + q).coeff ν = p.coeff ν + q.coeff ν :=
    congrArg (fun f => f ν) (AddMonoidAlgebra.coeff_add p q)
  rw [hc, map_add, add_mul, add_mul]

theorem liftVar_monomial (G Yp : MvPolynomial Coord E) (k : ℕ) (ν : Coord →₀ ℕ) (a : E) :
    liftVar G Yp k (monomial ν a) = monomial (ν.erase 3) a * G ^ (k - ν 3) * Yp ^ (ν 3) := by
  by_cases ha : a = 0
  · subst ha; simp [liftVar]
  · rw [liftVar, support_monomial, ite_eq_right ha, sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem liftVar_shift (G Yp : MvPolynomial Coord E) {k m : ℕ} {p : MvPolynomial Coord E}
    (hp : p.degreeOf 3 ≤ k) :
    liftVar G Yp (k + m) p = G ^ m * liftVar G Yp k p := by
  rw [liftVar, liftVar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hle : ν 3 ≤ k := (mem_support_le_degreeOf 3 hν).trans hp
  have hsub : k + m - ν 3 = (k - ν 3) + m := by omega
  rw [hsub, pow_add]; ring

theorem liftVar_mul (G Yp : MvPolynomial Coord E) {k₁ k₂ : ℕ} {p q : MvPolynomial Coord E}
    (hp : p.degreeOf 3 ≤ k₁) (hq : q.degreeOf 3 ≤ k₂) :
    liftVar G Yp (k₁ + k₂) (p * q) = liftVar G Yp k₁ p * liftVar G Yp k₂ q := by
  have haux : ∀ (S : Finset (Coord →₀ ℕ)) (f : (Coord →₀ ℕ) → E),
      (∀ ν ∈ S, ν 3 ≤ k₁) →
      liftVar G Yp (k₁ + k₂) ((∑ ν ∈ S, monomial ν (f ν)) * q) =
        liftVar G Yp k₁ (∑ ν ∈ S, monomial ν (f ν)) * liftVar G Yp k₂ q := by
    intro S f hS
    induction S using Finset.induction_on with
    | empty => simp [liftVar]
    | @insert ν S hνS ih =>
      rw [sum_insert hνS, add_mul, liftVar_add, liftVar_add, add_mul,
        ih (fun μ hμ => hS μ (mem_insert_of_mem hμ))]
      congr 1
      have hν1 : ν 3 ≤ k₁ := hS ν (mem_insert_self ..)
      have hqaux : ∀ (T : Finset (Coord →₀ ℕ)) (g : (Coord →₀ ℕ) → E),
          (∀ μ ∈ T, μ 3 ≤ k₂) →
          liftVar G Yp (k₁ + k₂) (monomial ν (f ν) * ∑ μ ∈ T, monomial μ (g μ)) =
            liftVar G Yp k₁ (monomial ν (f ν)) * liftVar G Yp k₂ (∑ μ ∈ T, monomial μ (g μ)) := by
        intro T g hT
        induction T using Finset.induction_on with
        | empty => simp [liftVar]
        | @insert μ T hμT ihT =>
          rw [sum_insert hμT, mul_add, liftVar_add, liftVar_add, mul_add,
            ihT (fun τ hτ => hT τ (mem_insert_of_mem hτ))]
          congr 1
          have hμ2 : μ 3 ≤ k₂ := hT μ (mem_insert_self ..)
          rw [monomial_mul_monomial, liftVar_monomial, liftVar_monomial, liftVar_monomial]
          have herase : (ν + μ).erase 3 = ν.erase 3 + μ.erase 3 := by
            ext i
            by_cases hi : i = 3
            · subst hi; simp
            · simp [Finsupp.erase_ne hi]
          have hsub : k₁ + k₂ - (ν + μ) 3 = (k₁ - ν 3) + (k₂ - μ 3) := by
            simp only [Finsupp.add_apply]; omega
          rw [herase, hsub, Finsupp.add_apply, ← monomial_mul_monomial, pow_add, pow_add]
          ring
      conv_lhs => rw [as_sum q]
      conv_rhs => rw [as_sum q]
      exact hqaux q.support q.coeff (fun μ hμ => (mem_support_le_degreeOf 3 hμ).trans hq)
  conv_lhs => rw [as_sum p]
  conv_rhs => rw [as_sum p]
  exact haux p.support p.coeff (fun ν hν => (mem_support_le_degreeOf 3 hν).trans hp)

theorem liftVar_linear (G Yp A₀ A₁ : MvPolynomial Coord E)
    (h0 : active A₀ 2) (h1 : active A₁ 2) :
    liftVar G Yp 1 (A₀ + MX 3 * A₁) = G * A₀ + Yp * A₁ := by
  have hd0 : A₀.degreeOf 3 = 0 := by
    by_contra h
    exact absurd (h0 3 (mem_vars_iff_degreeOf_ne_zero.mpr h)) (by decide)
  have hd1 : A₁.degreeOf 3 = 0 := by
    by_contra h
    exact absurd (h1 3 (mem_vars_iff_degreeOf_ne_zero.mpr h)) (by decide)
  have hL0 (P : MvPolynomial Coord E) (hd : P.degreeOf 3 = 0) : liftVar G Yp 0 P = P := by
    rw [liftVar]
    conv_rhs => rw [as_sum P]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hν3 : ν 3 = 0 := Nat.eq_zero_of_le_zero ((mem_support_le_degreeOf 3 hν).trans_eq hd)
    have her : ν.erase 3 = ν := by
      ext i; by_cases hi : i = 3
      · subst hi; simp [hν3]
      · simp [Finsupp.erase_ne hi]
    rw [her]; simp [hν3]
  rw [liftVar_add, show (1 : ℕ) = 0 + 1 from rfl, liftVar_shift G Yp (le_of_eq hd0),
    hL0 A₀ hd0, pow_one,
    show (0 + 1 : ℕ) = 1 + 0 from rfl,
    liftVar_mul G Yp (by simp : (MX (3 : Coord) : MvPolynomial Coord E).degreeOf 3 ≤ 1) (le_of_eq hd1),
    hL0 A₁ hd1]
  have hX3 : liftVar G Yp 1 (MX 3) = Yp := by
    rw [MvPolynomial.X, liftVar_monomial]
    have her : (Finsupp.single (3 : Coord) 1).erase 3 = 0 := by
      ext i; by_cases hi : i = 3 <;> simp [hi]
    simp [her]
  rw [hX3]

theorem liftVar_map {F : Type} [Field F]
    (φ : MvPolynomial Coord E →+* F) (G Yp : MvPolynomial Coord E)
    (hG : φ G ≠ 0) (k : ℕ) {p : MvPolynomial Coord E} (hp : p.degreeOf 3 ≤ k) :
    let ψ : MvPolynomial Coord E →+* F :=
      eval₂Hom (φ.comp C) ![φ (MX 0), φ (MX 1), φ (MX 2), φ Yp / φ G]
    φ (liftVar G Yp k p) = (φ G) ^ k * ψ p := by
  intro ψ
  rw [liftVar, map_sum]
  conv_rhs => rw [as_sum p, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hle : ν 3 ≤ k := (mem_support_le_degreeOf 3 hν).trans hp
  have heq : ψ (monomial ν (p.coeff ν)) =
      φ (monomial (ν.erase 3) (p.coeff ν)) * (φ Yp / φ G) ^ (ν 3) := by
    have hsplit : monomial ν (p.coeff ν) = monomial (ν.erase 3) (p.coeff ν) * MX 3 ^ (ν 3) := by
      rw [MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
    rw [hsplit, map_mul, map_pow]
    congr 1
    · rw [monomial_eq, map_mul, map_mul]
      unfold Finsupp.prod
      rw [map_prod, map_prod]
      congr 1
      · simp [ψ]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi3 : i ≠ 3 := fun he => Finsupp.mem_support_iff.mp hi (he ▸ Finsupp.erase_same ..)
        rw [map_pow, map_pow]
        congr 1
        fin_cases i <;> simp_all [ψ]
    · simp [ψ]
  rw [heq, map_mul, map_mul, map_pow, map_pow, div_pow]
  have hGk : (φ G) ^ k = (φ G) ^ (k - ν 3) * (φ G) ^ (ν 3) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hGk]
  field_simp [hG]

theorem liftVar_thick (G Yp : MvPolynomial Coord E) {x₀ y₀ : Coord → E}
    (hG : eval x₀ G ≠ 0)
    (hy : ∀ i : Coord, i ≠ 3 → y₀ i = x₀ i)
    (hy3 : y₀ 3 = eval x₀ Yp / eval x₀ G)
    (N : ℕ) {r : MvPolynomial Coord E} (hr : r ∈ thick y₀ N) :
    ∃ k, r.degreeOf 3 ≤ k ∧ liftVar G Yp k r ∈ thick x₀ N := by
  have h1 : ∀ {q : MvPolynomial Coord E}, q ∈ thick y₀ 1 →
      ∀ k, q.degreeOf 3 ≤ k → liftVar G Yp k q ∈ thick x₀ 1 := by
    intro q hq k hk
    rw [thick_one, aeval_eq_eval] at hq ⊢
    have hmap := liftVar_map (eval x₀) G Yp hG k hk
    have hψ : eval₂Hom ((eval x₀).comp C) ![eval x₀ (MX 0), eval x₀ (MX 1), eval x₀ (MX 2),
        eval x₀ Yp / eval x₀ G] = eval y₀ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; fin_cases i
        · simp [hy 0 (by decide)]
        · simp [hy 1 (by decide)]
        · simp [hy 2 (by decide)]
        · simp [hy3]
    change eval x₀ (liftVar G Yp k q) = _ at hmap
    rw [hψ, hq, mul_zero] at hmap
    exact hmap
  induction N generalizing r with
  | zero =>
    refine ⟨r.degreeOf 3, le_rfl, ?_⟩
    exact in_thick.mpr fun _ h => (Nat.not_lt_zero _ h).elim
  | succ N ih =>
    rw [thick_eq_pow, pow_succ, ← thick_eq_pow] at hr ⊢
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      obtain ⟨k₁, hk₁, ha'⟩ := ih ha
      let k₂ := b.degreeOf 3
      have hb' := h1 hb k₂ le_rfl
      refine ⟨k₁ + k₂, (degreeOf_mul_le 3 a b).trans (Nat.add_le_add hk₁ le_rfl), ?_⟩
      rw [liftVar_mul G Yp hk₁ le_rfl]
      exact Ideal.mul_mem_mul ha' hb'
    · intro a b ha hb
      obtain ⟨k₁, hk₁, ha'⟩ := ha
      obtain ⟨k₂, hk₂, hb'⟩ := hb
      let k := max k₁ k₂
      have hk1 : k₁ ≤ k := le_max_left ..
      have hk2 : k₂ ≤ k := le_max_right ..
      refine ⟨k, (degreeOf_add_le 3 a b).trans (max_le (hk₁.trans hk1) (hk₂.trans hk2)), ?_⟩
      rw [liftVar_add, show k = k₁ + (k - k₁) by omega, liftVar_shift G Yp hk₁,
        show k₁ + (k - k₁) = k₂ + (k - k₂) by omega, liftVar_shift G Yp hk₂]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha') (Ideal.mul_mem_left _ _ hb')

attribute [-instance] Fintype.decidablePiFintype in
/-- Scale-1197 rational curve bound for the normalized motion. -/
theorem normalized_curve [CharP E 2130706433]
    (nd : NormData d₀ H b) (hb : 2 ≤ b)
    {f : Family} {basis : f.Basis} {ι : K →+* E} {u : E} {r : Rate} {n : ℕ}
    {J : K → Coord → E} {I_norm : Finset K}
    (hj : JetData f ι u d₀ J I_norm 3 n)
    (hH : ∀ z ∈ I_norm, eval (J z) H = 0)
    (hsep : ∀ z ∈ I_norm, eval (J z) (pderiv 3 H) ≠ 0)
    (hc : ∀ z ∈ I_norm, eval (J z) nd.c ≠ 0)
    (hr : r.Valid basis.d) (hn : 2 * r.beta ≤ n) :
    let s := 3 * b - 5
    let B := scalarBox (1200 * s) 200 (by decide) (by omega)
    RateCap (B.chart E) (Ideal.span {H}) I_norm J (fun _ => 1) 1 ((r.c : ℚ) / 1197) := by
  intro s B P hHP hp hd
  rw [← load_incident]
  let U := incident P I_norm J
  have hUsub : U ⊆ I_norm := incident_sub
  have hrc := hr.bounds.2.2.2.1
  by_cases hcard : U.card ≤ 1
  · refine load_unit hd ?_
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right 1197 hcard).trans (by omega)
  obtain ⟨z₀, hz₀, z₁, hz₁, hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hcard)
  obtain ⟨F_P, instF, φ_P, rfl⟩ := prime_map hp
  let ρ_P : E →+* F_P := φ_P.comp C
  have heval {q : MvPolynomial Coord E} {z : K} (hz : z ∈ U) (hq : φ_P q = 0) :
      eval (J z) q = 0 := by
    rw [← aeval_eq_eval]; exact (mem_incident.mp hz).2 q hq
  have hG_ne : φ_P nd.G ≠ 0 := fun h0 =>
    (nd.eval_G_F_U_ne (hH z₀ (hUsub hz₀)) (hsep z₀ (hUsub hz₀))).1 (heval hz₀ h0)
  have hc_ne : φ_P nd.c ≠ 0 := fun h0 => hc z₀ (hUsub hz₀) (heval hz₀ h0)
  have hU_ne : φ_P nd.U ≠ 0 := fun h0 =>
    (nd.eval_G_F_U_ne (hH z₀ (hUsub hz₀)) (hsep z₀ (hUsub hz₀))).2.2.1 (heval hz₀ h0)
  have hD_ne : φ_P nd.motion.D ≠ 0 := by
    change φ_P (nd.c * nd.U) ≠ 0
    rw [map_mul]; exact mul_ne_zero hc_ne hU_ne
  let ψ : MvPolynomial Coord E →+* F_P :=
    eval₂Hom ρ_P ![φ_P (MX 0), φ_P (MX 1), φ_P (MX 2), φ_P nd.yPoly / φ_P nd.G]
  have hψ_act {q : MvPolynomial Coord E} (ha : active q 2) : ψ q = φ_P q := by
    conv_lhs => rw [as_sum q, map_sum]
    conv_rhs => rw [as_sum q, map_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [monomial_eq, map_mul, map_mul]
    unfold Finsupp.prod
    rw [map_prod, map_prod]
    congr 1
    · simp [ψ, ρ_P]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi3 : i ≠ 3 := by
        have hv : i ∈ q.vars := (mem_vars_iff_mem_support i).mpr ⟨ν, hν, hi⟩
        have := ha i hv; omega
      rw [map_pow, map_pow]; congr 1
      fin_cases i <;> simp_all [ψ]
  have hψ_F : ψ (MX 3 ^ 2 - nd.F) = 0 := by
    rw [map_sub, map_pow, hψ_act nd.h_aF]
    have hX3 : ψ (MX 3) = φ_P nd.yPoly / φ_P nd.G := by simp [ψ]
    rw [hX3, div_pow, sub_eq_zero, div_eq_iff (pow_ne_zero 2 hG_ne)]
    have hH0 : φ_P H = 0 := hHP (Ideal.mem_span_singleton_self H)
    have hid := congrArg φ_P (quad_square_identity nd.c nd.M nd.B)
    rw [← nd.hH, nd.hJ, map_sub, map_mul, map_pow, map_mul, map_pow, hH0, mul_zero,
      sub_eq_zero] at hid
    simpa only [NormData.yPoly, mul_comm] using hid
  have hψ_C : ∀ a : E, ψ (C a) = ρ_P a := fun a => by simp [ψ]
  have hψ_D : ψ nd.motion.D ≠ 0 := by
    change ψ (nd.c * nd.U) ≠ 0
    rwa [hψ_act nd.active_cU2]
  have hψ_X0 : ∀ a : E, ψ (nd.motion.flow d₀ 0) ≠ ρ_P a := by
    intro a ha
    have hactX0 : active (MX (0 : Coord) : MvPolynomial Coord E) 2 := by
      intro i hi; rw [vars_X] at hi; rw [Finset.mem_singleton.mp hi]; decide
    change ψ (MX 0) = φ_P (C a) at ha
    rw [hψ_act hactX0] at ha
    have hsub : φ_P (MX 0 - C a) = 0 := by rw [map_sub, ha, sub_self]
    have hv0 : J z₀ 0 = a := by
      have := heval hz₀ hsub; rwa [eval_sub, eval_X, eval_C, sub_eq_zero] at this
    have hv1 : J z₁ 0 = a := by
      have := heval hz₁ hsub; rwa [eval_sub, eval_X, eval_C, sub_eq_zero] at this
    exact hne (hj.values (hUsub hz₀) (hUsub hz₁) (hv0.trans hv1.symm))
  have hpos_n : 0 < n := by
    have := hr.bounds.2.2.2.2.2.2.2.1; have := hr.bounds.2.2.2.2.2.2.2.2.1; omega
  let D_m := nd.motion.D
  let G_m := nd.motion.flow d₀
  let P_m := basis.sourceL ι u D_m G_m n
  let Q_m := basis.sourceR ι u D_m G_m n
  have hGen := basis.source_generic ι u hj.fresh hψ_C hψ_D hψ_X0 hpos_n
  have hSamp : ∀ z ∈ U, basis.Sample ι u D_m P_m Q_m n z (nd.point (J z)) := by
    intro z hz
    have hreg := nd.regular (hj.aligned z (hUsub hz)) (hH z (hUsub hz))
      (hsep z (hUsub hz)) (hc z (hUsub hz))
    have hinit : ∀ y ∈ U, nd.point (J y) nd.motion.value = (translate ι u (f.g y)).coeff 0 :=
      fun y hy => by simpa [NormData.point, NormData.motion] using hj.init y (hUsub hy)
    exact basis.source_sample ι u z hreg.unit
      (nd.motion.sample_stream (fun y hy => nd.regular (hj.aligned y (hUsub hy))
        (hH y (hUsub hy)) (hsep y (hUsub hy)) (hc y (hUsub hy)))
        hinit hj.constant hj.unit hj.char z hz)
  have hPB : ((B.chart E).pull (RingHom.ker φ_P)).IsPrime :=
    (RingHom.ker_isPrime φ_P).comap (B.chart E).tile
  have hdimB : dim ((B.chart E).pull (RingHom.ker φ_P)) = 1 :=
    ((B.chart E).dimension _).trans hd
  have hUinj : Set.InjOn ((B.chart E).image ∘ J) (U : Set K) :=
    fun _ hx _ hy he => hj.inj (hUsub hx) (hUsub hy) ((B.chart E).image_inj he)
  suffices hcap : Cap (volume ((B.chart E).pull (RingHom.ker φ_P))
      (U.image ((B.chart E).image ∘ J))) 1
      (curveRate ((B.chart E).pull (RingHom.ker φ_P)) 1197 r.c) by
    rw [← Finset.image_image, (B.chart E).volume_eq] at hcap
    have hq : leading B (RingHom.ker φ_P) = coeff (B.chart E) (RingHom.ker φ_P) 1 := by
      rw [leading, Polynomial.leadingCoeff, coeff]
      exact congrArg _ hdimB
    rw [load_one (hj.inj.mono hUsub), div_mul_eq_mul_div, ← hq]
    simpa only [curveRate, leading, mul_div_assoc, mul_comm (r.c : ℚ), Nat.cast_ofNat] using hcap
  by_contra heavy
  obtain ⟨m, hm⟩ := not_linear_bound heavy (262144 * 1197)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hm
  have hCL : CurveLevel ((B.chart E).pull (RingHom.ker φ_P)) U ((B.chart E).image ∘ J)
      1197 r.c 262144 m := ⟨hPB, hdimB, hUinj, by decide, hm⟩
  have hcounted : ∀ (R_p : MvPolynomial Coord E) (hgt : ℕ) (ord : K → ℕ),
      ψ R_p ≠ 0 → Cost D_m P_m Q_m n hgt R_p →
      (∀ z ∈ U, ord z ≤ 262144) →
      (∀ z ∈ U, Near ψ (nd.point (J z)) (ord z) R_p) →
      (r.c : ℝ) * (∑ z ∈ U, CurveLevel.weight ((B.chart E).pull (RingHom.ker φ_P))
        U ((B.chart E).image ∘ J) m z * (ord z : ℝ)) ≤ (hgt : ℝ) := by
    intro R_p hgt ord hne hcost hord hnear
    have hS_sm := nd.small_S hb
    have hT_sm := nd.small_T
    have hRS : WeightCap nd.ωS (hgt * s) R_p :=
      hcost nd.ωS s hS_sm.denom (basis.source_budget ι u hS_sm.denom (fun _ _ => hS_sm.flow d₀ _))
    have hRT : WeightCap nd.ωT (hgt * 1) R_p :=
      hcost nd.ωT 1 hT_sm.denom (basis.source_budget ι u hT_sm.denom (fun _ _ => hT_sm.flow d₀ _))
    by_cases hh0 : hgt = 0
    · subst hh0
      rw [zero_mul] at hRS
      have hconst : R_p = C (R_p.coeff 0) := by
        ext ν
        by_cases hν0 : ν = 0
        · subst hν0; simp
        · rw [coeff_C, ite_eq_right (Ne.symm hν0)]
          by_contra hne0
          have hw := hRS ν (MvPolynomial.mem_support_iff.mpr hne0)
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hν0
          have hpos : 0 < ν i • nd.ωS i := by
            have h1 : 0 < ν i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have h2 : 0 < nd.ωS i := by
              fin_cases i
              · simp
              · simp
              · simp
              · change 0 < nd.ωS 3; rw [nd.ωS_3]; have := nd.hdeg_G; omega
            exact Nat.mul_pos h1 h2
          rw [Finsupp.weight_eq_sum] at hw
          have hle := Finset.single_le_sum (f := fun j : Coord => ν j • nd.ωS j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
      have ha0 : R_p.coeff 0 ≠ 0 := fun h0 => hne (by rw [hconst, h0, map_zero, map_zero])
      have hord0 : ∀ z ∈ U, ord z = 0 := by
        intro z hz
        by_contra hpos
        have h1 : Near ψ (nd.point (J z)) 1 R_p :=
          (sup_le_sup_left (thick_anti _ (Nat.pos_of_ne_zero hpos)) _) (hnear z hz)
        obtain ⟨q, hq, t, ht, hqt⟩ := Submodule.mem_sup.mp h1
        have hlift_q : φ_P (liftVar nd.G nd.yPoly (q.degreeOf 3) q) = 0 := by
          rw [liftVar_map φ_P nd.G nd.yPoly hG_ne _ le_rfl]
          change (φ_P nd.G) ^ (q.degreeOf 3) * ψ q = 0
          rw [RingHom.mem_ker.mp hq, mul_zero]
        have hGz : eval (J z) nd.G ≠ 0 :=
          (nd.eval_G_F_U_ne (hH z (hUsub hz)) (hsep z (hUsub hz))).1
        have hq0 : eval (nd.point (J z)) q = 0 := by
          have := heval hz hlift_q
          have hmap := liftVar_map (eval (J z)) nd.G nd.yPoly hGz (q.degreeOf 3) le_rfl
          change eval (J z) (liftVar nd.G nd.yPoly (q.degreeOf 3) q) = _ at hmap
          have hψz : eval₂Hom ((eval (J z)).comp C) ![eval (J z) (MX 0), eval (J z) (MX 1),
              eval (J z) (MX 2), eval (J z) nd.yPoly / eval (J z) nd.G] = eval (nd.point (J z)) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro i; fin_cases i <;> simp [NormData.point]
          rw [hψz, this] at hmap
          exact (mul_eq_zero.mp hmap.symm).resolve_left (pow_ne_zero _ hGz)
        rw [thick_one, aeval_eq_eval] at ht
        have hev := congrArg (eval (nd.point (J z))) hqt
        rw [map_add, hq0, ht, add_zero, hconst, eval_C] at hev
        exact ha0 hev.symm
      rw [Finset.sum_eq_zero fun z hz => by simp [hord0 z hz], mul_zero]; simp
    · have hhpos : 1 ≤ hgt := Nat.pos_of_ne_zero hh0
      have hFS : WeightCap nd.ωS (2 * nd.ωS 3) nd.F := by
        refine (nd.active_weightCap_ωS nd.h_aF le_rfl).mono ?_
        rw [nd.ωS_3]; have := nd.hdeg_G; have := nd.hdeg_F; omega
      have hFT : WeightCap nd.ωT (2 * nd.ωT 3) nd.F := by
        refine (nd.active_weightCap_ωT nd.h_aF le_rfl).mono ?_
        rw [nd.ωT_3]; have := nd.hidx_G; have := nd.hidx_F; omega
      obtain ⟨A₀, A₁, ha₀, ha₁, hmod, hA₀S, hA₁S, hA₀T, hA₁T⟩ :=
        reduce_mod_sq nd.h_aF hFS hFT (hRS.pow 1197) (hRT.pow 1197)
      let g : MvPolynomial Coord E := nd.G * A₀ + nd.yPoly * A₁
      have hg_notP : g ∉ RingHom.ker φ_P := by
        rw [RingHom.mem_ker]
        have hψpow : ψ (R_p ^ 1197) = ψ (A₀ + MX 3 * A₁) := by
          obtain ⟨Q_m, hQm⟩ := Ideal.mem_span_singleton.mp hmod
          have := congrArg ψ hQm
          rw [map_sub, map_mul, hψ_F, zero_mul, sub_eq_zero] at this
          exact this
        have hφg : φ_P g = φ_P nd.G * ψ (R_p ^ 1197) := by
          have hX3 : ψ (MX 3) = φ_P nd.yPoly / φ_P nd.G := by simp [ψ]
          simp only [g, hψpow, map_add, map_mul, hψ_act ha₀, hψ_act ha₁, hX3]
          field_simp [hG_ne]
        rw [hφg, map_pow]
        exact mul_ne_zero hG_ne (pow_ne_zero 1197 hne)
      have hstd : B.Standard := standard (by decide) (by omega)
      have hA_to_S {P_a : MvPolynomial Coord E} {N : ℕ} (haP : active P_a 2)
          (hwP : WeightCap nd.ωS N P_a) : WeightCap (fun _ => 1) N P_a := by
        intro ν hν
        have h3 : ν 3 = 0 := by
          by_contra hne3
          exact absurd (haP 3 ((mem_vars_iff_mem_support 3).mpr ⟨ν, hν, Finsupp.mem_support_iff.mpr hne3⟩)) (by decide)
        have hw := hwP ν hν
        rw [Finsupp.weight_eq_sum] at hw ⊢
        calc ∑ i : Coord, ν i • (1 : ℕ)
            = ∑ i : Coord, ν i • nd.ωS i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              fin_cases i <;> simp [h3]
          _ ≤ N := hw
      have hA_to_T {P_a : MvPolynomial Coord E} {N : ℕ} (haP : active P_a 2)
          (hwP : WeightCap nd.ωT N P_a) : WeightCap Fin.val N P_a := by
        intro ν hν
        have h3 : ν 3 = 0 := by
          by_contra hne3
          exact absurd (haP 3 ((mem_vars_iff_mem_support 3).mpr ⟨ν, hν, Finsupp.mem_support_iff.mpr hne3⟩)) (by decide)
        have hw := hwP ν hν
        rw [Finsupp.weight_eq_sum] at hw ⊢
        calc ∑ i : Coord, ν i • i.val
            = ∑ i : Coord, ν i • nd.ωT i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              fin_cases i <;> simp [h3]
          _ ≤ N := hw
      have hXA₁_S : WeightCap (fun _ => 1) (1200 * s * hgt) (nd.yPoly * A₁) := by
        intro ν hν
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ hν)
        have h1 := (WeightCap.of_total (nd.deg_yPoly hb)) u₁ hu₁
        have hu2_in : u₂ + Finsupp.single 3 1 ∈ (MX 3 * A₁).support := by
          rw [MvPolynomial.mem_support_iff, mul_comm, coeff_mul_X']
          simp [MvPolynomial.mem_support_iff.mp hu₂]
        have h2 := hA₁S _ hu2_in
        rw [map_add, Finsupp.weight_single, one_smul, nd.ωS_3] at h2
        have h3u2 : u₂ 3 = 0 := by
          by_contra hne3
          exact absurd (ha₁ 3 ((mem_vars_iff_mem_support 3).mpr ⟨u₂, hu₂, Finsupp.mem_support_iff.mpr hne3⟩)) (by decide)
        have hu2_deg : Finsupp.weight (fun _ => 1) u₂ = Finsupp.weight nd.ωS u₂ := by
          rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          fin_cases i <;> simp [h3u2]
        rw [map_add, hu2_deg]
        have := nd.hdeg_G
        have h3s : b - 2 ≤ 3 * s := by omega
        have h3sh : 3 * s ≤ 3 * s * hgt := Nat.le_mul_of_pos_right _ hhpos
        have hsum1200 : 1197 * (hgt * s) + 3 * s * hgt = 1200 * s * hgt := by ring
        omega
      have hXA₁_T : WeightCap Fin.val (1200 * hgt) (nd.yPoly * A₁) := by
        intro ν hν
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ hν)
        have h1 := (cap_equiv.mp nd.idx_yPoly) u₁ hu₁
        have hu2_in : u₂ + Finsupp.single 3 1 ∈ (MX 3 * A₁).support := by
          rw [MvPolynomial.mem_support_iff, mul_comm, coeff_mul_X']
          simp [MvPolynomial.mem_support_iff.mp hu₂]
        have h2 := hA₁T _ hu2_in
        rw [map_add, Finsupp.weight_single, one_smul, nd.ωT_3] at h2
        have h3u2 : u₂ 3 = 0 := by
          by_contra hne3
          exact absurd (ha₁ 3 ((mem_vars_iff_mem_support 3).mpr ⟨u₂, hu₂, Finsupp.mem_support_iff.mpr hne3⟩)) (by decide)
        have hu2_idx : Finsupp.weight Fin.val u₂ = Finsupp.weight nd.ωT u₂ := by
          rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          fin_cases i <;> simp [h3u2]
        rw [map_add, hu2_idx]
        have := nd.hidx_G
        omega
      have hgS : WeightCap B.S (B.a * hgt) g := by
        rw [hstd.first]
        change WeightCap (fun _ => 1) (1200 * s * hgt) (nd.G * A₀ + nd.yPoly * A₁)
        refine WeightCap.add ?_ hXA₁_S
        refine ((WeightCap.of_total nd.hdeg_G).mul (hA_to_S ha₀ hA₀S)).mono ?_
        have h3s : b - 2 ≤ 3 * s := by omega
        have h3sh : 3 * s ≤ 3 * s * hgt := Nat.le_mul_of_pos_right _ hhpos
        have hsum1200 : 1197 * (hgt * s) + 3 * s * hgt = 1200 * s * hgt := by ring
        omega
      have hgT : WeightCap B.T (B.b * hgt) g := by
        rw [hstd.second]
        change WeightCap Fin.val (6 * 200 * hgt) (nd.G * A₀ + nd.yPoly * A₁)
        refine WeightCap.add ?_ hXA₁_T
        refine ((cap_equiv.mp nd.hidx_G).mul (hA_to_T ha₀ hA₀T)).mono ?_
        omega
      obtain ⟨gLift, hgLift_deg, hgLift_eq⟩ := B.lift hgS hgT
      have hgLift_notP : gLift ∉ (B.chart E).pull (RingHom.ker φ_P) := by
        intro hmem; apply hg_notP; rwa [Embedding.pull, Ideal.mem_comap, hgLift_eq] at hmem
      have hgLift_ord : ∀ z ∈ U,
          gLift ∈ (B.chart E).pull (RingHom.ker φ_P) ⊔ thick ((B.chart E).image (J z)) (ord z * 1197) := by
        intro z hz
        rw [(B.chart E).pull_local, Embedding.pull, Ideal.mem_comap, hgLift_eq]
        have hpow : R_p ^ 1197 ∈ RingHom.ker ψ ⊔ thick (nd.point (J z)) (ord z * 1197) :=
          orderPower_pow (hnear z hz) 1197
        have hmod_ker : R_p ^ 1197 - (A₀ + MX 3 * A₁) ∈ RingHom.ker ψ := by
          obtain ⟨Q_m, hQm⟩ := Ideal.mem_span_singleton.mp hmod
          rw [RingHom.mem_ker, hQm, map_mul, hψ_F, zero_mul]
        have hlin_mem : A₀ + MX 3 * A₁ ∈ RingHom.ker ψ ⊔ thick (nd.point (J z)) (ord z * 1197) := by
          have := Ideal.sub_mem _ hpow (Ideal.mem_sup_left hmod_ker)
          rwa [sub_sub_cancel] at this
        obtain ⟨q, hq, t, ht, hqt⟩ := Submodule.mem_sup.mp hlin_mem
        have hGz : eval (J z) nd.G ≠ 0 :=
          (nd.eval_G_F_U_ne (hH z (hUsub hz)) (hsep z (hUsub hz))).1
        obtain ⟨kt, hkt_deg, ht_lift⟩ := liftVar_thick nd.G nd.yPoly hGz
          (fun i hi => by fin_cases i <;> simp_all [NormData.point])
          (by simp [NormData.point]) (ord z * 1197) ht
        let Kbig := max (max (q.degreeOf 3) kt) 1
        have hKq : q.degreeOf 3 ≤ Kbig := (le_max_left ..).trans (le_max_left ..)
        have hKt : kt ≤ Kbig := (le_max_right ..).trans (le_max_left ..)
        have hK1 : 1 ≤ Kbig := le_max_right ..
        have hq_lift : liftVar nd.G nd.yPoly Kbig q ∈ RingHom.ker φ_P := by
          rw [RingHom.mem_ker, liftVar_map φ_P nd.G nd.yPoly hG_ne Kbig hKq]
          change (φ_P nd.G) ^ Kbig * ψ q = 0
          rw [RingHom.mem_ker.mp hq, mul_zero]
        have ht_lift' : liftVar nd.G nd.yPoly Kbig t ∈ thick (J z) (ord z * 1197) := by
          rw [show Kbig = kt + (Kbig - kt) by omega, liftVar_shift nd.G nd.yPoly hkt_deg]
          exact Ideal.mul_mem_left _ _ ht_lift
        have hG_g : Near φ_P (J z) (ord z * 1197) (nd.G ^ (Kbig - 1) * g) := by
          have hl1 : (A₀ + MX 3 * A₁).degreeOf 3 ≤ 1 := by
            have hd0 : A₀.degreeOf 3 = 0 := by
              by_contra h; exact absurd (ha₀ 3 (mem_vars_iff_degreeOf_ne_zero.mpr h)) (by decide)
            have hd1 : A₁.degreeOf 3 = 0 := by
              by_contra h; exact absurd (ha₁ 3 (mem_vars_iff_degreeOf_ne_zero.mpr h)) (by decide)
            exact (degreeOf_add_le 3 _ _).trans (max_le (by omega)
              ((degreeOf_mul_le 3 _ _).trans (by simp [hd1])))
          have heq : nd.G ^ (Kbig - 1) * g = liftVar nd.G nd.yPoly Kbig (A₀ + MX 3 * A₁) := by
            conv_rhs => rw [show Kbig = 1 + (Kbig - 1) by omega, liftVar_shift nd.G nd.yPoly hl1,
              liftVar_linear nd.G nd.yPoly A₀ A₁ ha₀ ha₁]
          rw [heq, ← hqt, liftVar_add]
          exact Submodule.mem_sup.mpr ⟨_, hq_lift, _, ht_lift', rfl⟩
        exact Near.cancel hG_g (by rw [map_pow]; exact pow_ne_zero _ hGz)
      exact hCL.normalized hgLift_notP hgLift_ord hord hgLift_deg
  have hatom : ∀ z ∈ U, 262144 * CurveLevel.weight ((B.chart E).pull (RingHom.ker φ_P))
      U ((B.chart E).image ∘ J) m z ≤ 5 := by
    intro z hz
    let ord := fun y : K => if z = y then 1 else (0 : ℕ)
    obtain ⟨G_sep, hG_sep, hc_sep, he_sep⟩ := hGen.separator hpos_n (nd.point (J z))
    have hh := hcounted G_sep 1 ord hG_sep hc_sep
      (fun _ _ => by unfold ord; split_ifs <;> decide) (by
        intro y _
        unfold ord
        split_ifs with hzy
        · subst y; exact he_sep
        · apply Ideal.mem_sup_right
          exact in_thick.mpr fun _ h' => (Nat.not_lt_zero _ h').elim)
    have hh' : (r.c : ℝ) * CurveLevel.weight ((B.chart E).pull (RingHom.ker φ_P))
        U ((B.chart E).image ∘ J) m z ≤ 1 := by
      simpa [ord, mul_ite, hz] using hh
    have hc' : (100000 : ℝ) ≤ r.c := by exact_mod_cast hrc
    have hpos : 0 ≤ CurveLevel.weight ((B.chart E).pull (RingHom.ker φ_P))
        U ((B.chart E).image ∘ J) m z := by unfold CurveLevel.weight; positivity
    linarith only [hh', mul_le_mul_of_nonneg_right hc' hpos, hpos]
  let p_dist : Distribution f :=
    ⟨U, hUsub.trans hj.inside,
      CurveLevel.weight ((B.chart E).pull (RingHom.ker φ_P)) U ((B.chart E).image ∘ J) m,
      fun _ _ => by unfold CurveLevel.weight; positivity,
      hCL.total, hatom⟩
  let curv : Curve basis ι u ψ D_m P_m Q_m n r :=
    ⟨hr, hn, p_dist, fun z => nd.point (J z), hSamp,
      fun R_p hgt ord hne hc ho hv => hcounted R_p hgt ord hne hc ho hv⟩
  exact curv.impossible hGen

/-- Full `Box.Scene` for Branch 2B (`s = 3b - 5, t = 1, l₀ = 1200, rate = 117100`)
on `I_norm = I_clean.filter (fun z => eval (J z) nd.c ≠ 0)`, plus `I_clean.card ≤ I_norm.card + (b - 2)`. -/
theorem normalized_scene [CharP E 2130706433]
    (nd : NormData d₀ H b) (hb : 3 ≤ b)
    {family : Family} {J : K → Coord → E} {I_clean : Finset K}
    (hh : Full family J H b 6 I_clean)
    (g : Setup family J) (hd_eq : g.d = d₀)
    (hsep : ∀ z ∈ I_clean, eval (J z) (pderiv 3 H) ≠ 0)
    (hcard : b ≤ I_clean.card) :
    let I_norm := I_clean.filter (fun z => eval (J z) nd.c ≠ 0)
    let s := 3 * b - 5
    let B := scalarBox (1200 * s) 200 (by decide) (by omega)
    I_clean.card ≤ I_norm.card + (b - 2) ∧
    B.Scene H I_norm J (fun _ => 1) (117100 ^ 2 / (1200 : ℚ) ^ 2) (117100 / (1200 : ℚ)) ∧
    Model B H b 6 := by
  intro I_norm s B
  have hj_all := g.jets.sub hh.inside (le_refl 3)
  have hdisc : (I_clean.filter (fun z => eval (J z) nd.c = 0)).card ≤ b - 2 := by
    refine (Aster71.value_bound (i := 0) (Q := nd.c)
      (fun j hj => by have := nd.h_ac j hj; omega) nd.hc
      (hj_all.values.mono (filter_subset _ _))
      (fun z hz => (mem_filter.mp hz).2)).trans nd.hdeg_c
  have hsplit : (I_clean.filter (fun z => eval (J z) nd.c = 0)).card + I_norm.card = I_clean.card :=
    card_filter_add_card_filter_not (s := I_clean) (fun z => eval (J z) nd.c = 0)
  have hcard_le : I_clean.card ≤ I_norm.card + (b - 2) := by omega
  have hne : I_norm.Nonempty := Finset.card_pos.mp (by omega)
  have hstd : B.Standard := standard (by decide) (by omega)
  have hroom : Room B := ⟨hstd, by change 6 * 200 < 1200 * (3 * b - 5); omega,
    by change 6 ∣ 6 * 200; exact dvd_mul_right 6 200⟩
  have hmod : Model B H b 6 := hh.model hroom
  have hsub : I_norm ⊆ I_clean := filter_subset _ _
  have hj_norm : JetData family g.ι g.base d₀ J I_norm 3 2130706433 := by
    rw [← hd_eq]; exact g.jets.sub (hsub.trans hh.inside) (le_refl 3)
  have hbeta := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hrc1 := g.rates.bounds.2.2.2.1
  have hrc2 := g.rates.bounds.2.2.2.2.1
  have hcurve1197 := normalized_curve nd (by omega) hj_norm
    (fun z hz => hh.vanishes z (hsub hz))
    (fun z hz => hsep z (hsub hz))
    (fun z hz => (mem_filter.mp hz).2)
    g.rates (by omega)
  have hsurf1197 := hcurve1197.surface (by omega) (by decide)
  have hratio : ((g.rate.c + 1 : ℚ) / 1197) ≤ 117100 / 1200 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (g.rate.c + 1 : ℚ) ≤ 116800 := by exact_mod_cast hrc2
    linarith
  have hratio0 : ((g.rate.c : ℚ) / 1197) ≤ 117100 / 1200 := by
    refine le_trans ?_ hratio
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hsurf1200 : RateCap (B.chart E) (Ideal.span {H}) I_norm J (fun _ => 1) 2
      (117100 ^ 2 / (1200 : ℚ) ^ 2) := by
    refine hsurf1197.mono ?_
    rw [← div_pow, sq]
    exact mul_le_mul hratio0 hratio (by positivity) (by positivity)
  have hcurve1200 : RateCap (B.chart E) (Ideal.span {H}) I_norm J (fun _ => 1) 1
      (117100 / (1200 : ℚ)) := hcurve1197.mono hratio0
  have hord : ∀ z ∈ I_norm, H ∈ thick (J z) 1 := fun z hz => by
    rw [thick_one, aeval_eq_eval]; exact hh.vanishes z (hsub hz)
  have hwt : 0 < ∑ _z ∈ I_norm, (1 : ℕ) := by simpa using card_pos.mpr hne
  exact ⟨hcard_le, ⟨hh.prime, hstd, hord, hwt, hsurf1200, hcurve1200,
    by positivity, by positivity⟩, hmod⟩

/-- Parameterized `Box.Scene` for Branch 2B accepting any `R_norm : ℕ` satisfying
`(g.rate.c + 1) * 1200 ≤ R_norm * 1197` (supports both `117100` for `H = 879`
and `117100` for `H = 938`). -/
theorem normalized_scene_of_rate [CharP E 2130706433]
    (nd : NormData d₀ H b) (hb : 3 ≤ b)
    {family : Family} {J : K → Coord → E} {I_clean : Finset K}
    (hh : Full family J H b 6 I_clean)
    (g : Setup family J) (hd_eq : g.d = d₀)
    (hsep : ∀ z ∈ I_clean, eval (J z) (pderiv 3 H) ≠ 0)
    (hcard : b ≤ I_clean.card)
    (R_norm : ℕ) (hR_norm : (g.rate.c + 1) * 1200 ≤ R_norm * 1197) :
    let I_norm := I_clean.filter (fun z => eval (J z) nd.c ≠ 0)
    let s := 3 * b - 5
    let B := scalarBox (1200 * s) 200 (by decide)
      (Nat.mul_le_mul_left 1200 (Nat.le_sub_of_add_le
        (Nat.le_trans (by decide : 1 + 5 ≤ 3 * 3) (Nat.mul_le_mul_left 3 hb))))
    I_clean.card ≤ I_norm.card + (b - 2) ∧
    B.Scene H I_norm J (fun _ => 1) ((R_norm : ℚ) ^ 2 / (1200 : ℚ) ^ 2) ((R_norm : ℚ) / 1200) ∧
    Model B H b 6 := by
  intro I_norm s B
  have hj_all := g.jets.sub hh.inside (le_refl 3)
  have hdisc : (I_clean.filter (fun z => eval (J z) nd.c = 0)).card ≤ b - 2 := by
    refine (Aster71.value_bound (i := 0) (Q := nd.c)
      (fun j hj => by have := nd.h_ac j hj; omega) nd.hc
      (hj_all.values.mono (filter_subset _ _))
      (fun z hz => (mem_filter.mp hz).2)).trans nd.hdeg_c
  have hsplit : (I_clean.filter (fun z => eval (J z) nd.c = 0)).card + I_norm.card = I_clean.card :=
    card_filter_add_card_filter_not (s := I_clean) (fun z => eval (J z) nd.c = 0)
  have hcard_le : I_clean.card ≤ I_norm.card + (b - 2) := by clear hR_norm; omega
  have hne : I_norm.Nonempty := Finset.card_pos.mp (by clear hR_norm; omega)
  have hB_le : 6 * 200 ≤ 1200 * s := Nat.mul_le_mul_left 1200 (Nat.le_sub_of_add_le
    (Nat.le_trans (by decide : 1 + 5 ≤ 3 * 3) (Nat.mul_le_mul_left 3 hb)))
  have hstd : B.Standard := standard (by decide) hB_le
  have hroom : Room B := ⟨hstd, by clear hR_norm; change 6 * 200 < 1200 * (3 * b - 5); omega,
    by change 6 ∣ 6 * 200; exact dvd_mul_right 6 200⟩
  have hmod : Model B H b 6 := hh.model hroom
  have hsub : I_norm ⊆ I_clean := filter_subset _ _
  have hj_norm : JetData family g.ι g.base d₀ J I_norm 3 2130706433 := by
    rw [← hd_eq]; exact g.jets.sub (hsub.trans hh.inside) (le_refl 3)
  have hbeta := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hrc1 := g.rates.bounds.2.2.2.1
  have hcurve1197 := normalized_curve nd (by clear hR_norm; omega) hj_norm
    (fun z hz => hh.vanishes z (hsub hz))
    (fun z hz => hsep z (hsub hz))
    (fun z hz => (mem_filter.mp hz).2)
    g.rates (by clear hR_norm; omega)
  have hsurf1197 := hcurve1197.surface (by clear hR_norm; omega) (by decide)
  have hratio : ((g.rate.c + 1 : ℚ) / 1197) ≤ (R_norm : ℚ) / 1200 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hR_norm
  have hratio0 : ((g.rate.c : ℚ) / 1197) ≤ (R_norm : ℚ) / 1200 := by
    refine le_trans ?_ hratio
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hsurf1200 : RateCap (B.chart E) (Ideal.span {H}) I_norm J (fun _ => 1) 2
      ((R_norm : ℚ) ^ 2 / (1200 : ℚ) ^ 2) := by
    refine hsurf1197.mono ?_
    rw [← div_pow, sq]
    exact mul_le_mul hratio0 hratio (by positivity) (by positivity)
  have hcurve1200 : RateCap (B.chart E) (Ideal.span {H}) I_norm J (fun _ => 1) 1
      ((R_norm : ℚ) / 1200) := hcurve1197.mono hratio0
  have hord : ∀ z ∈ I_norm, H ∈ thick (J z) 1 := fun z hz => by
    rw [thick_one, aeval_eq_eval]; exact hh.vanishes z (hsub hz)
  have hwt : 0 < ∑ _z ∈ I_norm, (1 : ℕ) := by simpa using card_pos.mpr hne
  exact ⟨hcard_le, ⟨hh.prime, hstd, hord, hwt, hsurf1200, hcurve1200,
    by positivity, by positivity⟩, hmod⟩

end RationalTransfer

/-! ## Section 7: Three-Way Master Bridge for `(b, 6)` (`8 ≤ b ≤ 14`) -/
section U6MasterBridge

/-- Exact rational price for a `u = 6` branch with speeds `(s, t)` and rate `rate`. -/
def u6Price (s t rate b a w : ℕ) : ℚ :=
  (rate : ℚ) ^ 2 * Census.mixed s t b 6 a w

theorem u6_ticket_eq_6 {s t : ℕ} (ht : 0 < t) (hs : 6 * t ≤ 6 * s) (rate b a w : ℕ) :
    ticket (scalarBox (6 * s) t ht hs) 6 b 6 ((rate : ℚ) ^ 2) a w =
      u6Price s t rate b a w := by
  unfold ticket Aster71.Layers.charge u6Price scalarBox jetBox Census.mixed
  push_cast
  ring

theorem u6_ticket_eq_1200 {s : ℕ} (hs : 6 * 200 ≤ 1200 * s) (rate b a w : ℕ) :
    ticket (scalarBox (1200 * s) 200 (by decide) hs) 1200 b 6 ((rate : ℚ) ^ 2) a w =
      u6Price s 1 rate b a w := by
  unfold ticket Aster71.Layers.charge u6Price scalarBox jetBox Census.mixed
  push_cast
  ring

variable {E Φ k₀ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Field k₀] [Algebra (Polynomial k₀) E] [IsFractionRing (Polynomial k₀) E]
  [Infinite E] [CharP E 2130706433]

/-- Branch 1 (`deg_3 = 1`, `s = b - 1, t = 4, rad = 1, rate = 88500`) selection bound. -/
theorem select_deg3_one
    {family : Family} {J : K → Coord → E} {H : MvPolynomial Coord E} {b : ℕ} {I₀ : Finset K}
    {φ : MvPolynomial Coord E →ₐ[E] Φ} {ρ : K →+* k₀}
    {h : Polynomial Φ} {l a w n k : ℕ} {μ τ : ℚ}
    (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hb1 : 6 ≤ b) (hb2 : b ≤ 21) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hlin : pderiv 3 (pderiv 3 H) = 0)
    (hcard : 90000000000000000 ≤ (I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card)
    (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (hsmall : b * a < 2130706433) (hl : l < 1000000)
    (hμ : 0 < μ) (hk : (k : ℚ) < τ) (hτ : τ ≤ l)
    (hu : Banner.width H * n < 6 * 1 * (k + 1))
    (hslant : ∀ z ∈ I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0),
      slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    ((I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card : ℚ) ≤
      toll l k μ τ (u6Price (b - 1) 4 88500 b a w)
        (u6Price (b - 1) 4 88500 b (b - 1) 4) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  let I_clean := I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)
  have hsub : I_clean ⊆ I₀ := filter_subset _ _
  have hne : I_clean.Nonempty := Finset.card_pos.mp (by change 0 < (I₀.filter _).card; omega)
  have hhe : ∀ z ∈ I_clean, eval (J z) (pderiv 3 H) ≠ 0 := fun z hz => (mem_filter.mp hz).2
  have hsep : φ (pderiv 3 H) ≠ 0 := by
    intro he
    obtain ⟨Q, hQ⟩ := (hφ _).mp he
    obtain ⟨z, hz⟩ := hne
    have h1 := congrArg (eval (J z)) hQ
    rw [eval_mul, hh.vanishes z (hsub hz), zero_mul] at h1
    exact hhe z hz h1
  obtain ⟨δ, hd⟩ := has_shift hφ hf g.d
  have hh' : Full family J H b 6 I_clean := hh.restrict hsub hne
  obtain ⟨hscene, hmod⟩ := deg3_one_scene hh' g hcard hr hhe hlin hb1 hb2
  obtain ⟨v₀, hSet⟩ := has_setting (A₀ := (88500 : ℚ) ^ 2) (l₀ := 6) hφ hf hmod (by decide)
    (by simpa only [Nat.cast_ofNat] using hscene) hhe
  have hb_lt : H.totalDegree < 2130706433 := hh.degree.le.trans_lt (by omega)
  rw [← hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb_lt hsmall (Plane.single φ δ) hu h₀ hroof
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z, g.d (ζ z) = 0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.bound (s := b - 1) (t := 4) hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (hsub he)))
    le_rfl (by decide) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard hslant
  rw [← Nat.cast_ofNat (n := 88500), u6_ticket_eq_6, u6_ticket_eq_6] at hsum
  exact hsum

/-- Branch 2A (`Multiplicity φ δ 2`, `s = 2*(b-1), t = 7, rad = 2, rate = 88500`) selection bound. -/
theorem select_mult2
    {family : Family} {J : K → Coord → E} {H : MvPolynomial Coord E} {b : ℕ} {I₀ : Finset K}
    {φ : MvPolynomial Coord E →ₐ[E] Φ} {δ : Derivation ℤ Φ Φ} {ρ : K →+* k₀}
    {h : Polynomial Φ} {l a w n k : ℕ} {μ τ : ℚ}
    (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hb1 : 5 ≤ b) (hb2 : b ≤ 21) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hd : Follows φ H g.d δ) (hmult : Plane.Multiplicity φ δ 2)
    (hcard : 90000000000000000 ≤ (I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card)
    (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (hsmall : b * a < 2130706433) (hl : l < 1000000)
    (hμ : 0 < μ) (hk : (k : ℚ) < τ) (hτ : τ ≤ l)
    (hu : Banner.width H * n < 6 * 2 * (k + 1))
    (hslant : ∀ z ∈ I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0),
      slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    ((I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card : ℚ) ≤
      toll l k μ τ (u6Price (2 * (b - 1)) 7 88500 b a w)
        (u6Price (2 * (b - 1)) 7 88500 b (b - 1) 4) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  let I_clean := I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)
  have hsub : I_clean ⊆ I₀ := filter_subset _ _
  have hne : I_clean.Nonempty := Finset.card_pos.mp (by change 0 < (I₀.filter _).card; omega)
  have hhe : ∀ z ∈ I_clean, eval (J z) (pderiv 3 H) ≠ 0 := fun z hz => (mem_filter.mp hz).2
  have hsep : φ (pderiv 3 H) ≠ 0 := by
    intro he
    obtain ⟨Q, hQ⟩ := (hφ _).mp he
    obtain ⟨z, hz⟩ := hne
    have h1 := congrArg (eval (J z)) hQ
    rw [eval_mul, hh.vanishes z (hsub hz), zero_mul] at h1
    exact hhe z hz h1
  have hh' : Full family J H b 6 I_clean := hh.restrict hsub hne
  obtain ⟨hscene, hmod⟩ := scalar_pole_scene hh' g hcard hr hhe hb1 hb2
  obtain ⟨v₀, hSet⟩ := has_setting (A₀ := (88500 : ℚ) ^ 2) (l₀ := 6) hφ hf hmod (by decide)
    (by simpa only [Nat.cast_ofNat] using hscene) hhe
  have hb_lt : H.totalDegree < 2130706433 := hh.degree.le.trans_lt (by omega)
  rw [← hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb_lt hsmall hmult hu h₀ hroof
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z, g.d (ζ z) = 0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.bound (s := b - 1) (t := 4) hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (hsub he)))
    le_rfl (by decide) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard hslant
  rw [← Nat.cast_ofNat (n := 88500), u6_ticket_eq_6, u6_ticket_eq_6] at hsum
  exact hsum

/-- Branch 2B (`deg_3 = 2`, `¬ Multiplicity φ δ 2`, `s = 3b - 5, t = 1, rad = 1, l₀ = 1200,
rate = R_norm`, absorbing `≤ b - 2` `c(x) = 0` samples) selection bound. -/
theorem select_norm
    {family : Family} {J : K → Coord → E} {H : MvPolynomial Coord E} {b : ℕ} {I₀ : Finset K}
    {φ : MvPolynomial Coord E →ₐ[E] Φ} {δ : Derivation ℤ Φ Φ} {ρ : K →+* k₀}
    {h : Polynomial Φ} {l a w n k R_norm : ℕ} {μ τ : ℚ}
    (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hb1 : 8 ≤ b) (hb2 : b ≤ 14)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hd : Follows φ H g.d δ) (hdeg3 : H.degreeOf 3 = 2) (hbad : ¬ Plane.Multiplicity φ δ 2)
    (hcard : b ≤ (I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card)
    (hR_norm : (g.rate.c + 1) * 1200 ≤ R_norm * 1197)
    (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (hsmall : b * a < 2130706433) (hl : l < 1000000)
    (hμ : 0 < μ) (hk : (k : ℚ) < τ) (hτ : τ ≤ l)
    (hu : Banner.width H * n < 6 * 1 * (k + 1))
    (hslant : ∀ z ∈ I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0),
      slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    ((I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card : ℚ) ≤
      ((b - 2 : ℕ) : ℚ) +
        toll l k μ τ (u6Price (3 * b - 5) 1 R_norm b a w)
          (u6Price (3 * b - 5) 1 R_norm b (b - 1) 4) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  let I_clean := I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)
  have hsub : I_clean ⊆ I₀ := filter_subset _ _
  have hne : I_clean.Nonempty := Finset.card_pos.mp (by change 0 < (I₀.filter _).card; omega)
  have hhe : ∀ z ∈ I_clean, eval (J z) (pderiv 3 H) ≠ 0 := fun z hz => (mem_filter.mp hz).2
  have hsep : φ (pderiv 3 H) ≠ 0 := by
    intro he
    obtain ⟨Q, hQ⟩ := (hφ _).mp he
    obtain ⟨z, hz⟩ := hne
    have h1 := congrArg (eval (J z)) hQ
    rw [eval_mul, hh.vanishes z (hsub hz), zero_mul] at h1
    exact hhe z hz h1
  obtain ⟨nd⟩ := quadratic_normalize hφ hf hsep hd hh.degree hb1 hb2 hh.index hdeg3 hbad
  have hh' : Full family J H b 6 I_clean := hh.restrict hsub hne
  obtain ⟨hcard_le, hscene, hmod⟩ :=
    normalized_scene_of_rate nd (by omega) hh' g.toSetup rfl hhe hcard R_norm hR_norm
  let I_norm := I_clean.filter (fun z => eval (J z) nd.c ≠ 0)
  have hnorm_sub : I_norm ⊆ I_clean := filter_subset _ _
  obtain ⟨v₀, hSet⟩ := has_setting (A₀ := (R_norm : ℚ) ^ 2) (l₀ := 1200) hφ hf hmod (by decide)
    (by simpa only [Nat.cast_ofNat] using hscene) (fun z hz => hhe z (hnorm_sub hz))
  have hb_lt : H.totalDegree < 2130706433 := hh.degree.le.trans_lt (by omega)
  rw [← hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb_lt hsmall (Plane.single φ δ) hu h₀ hroof
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z, g.d (ζ z) = 0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.bound (s := b - 1) (t := 4) hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (hsub (hnorm_sub he))))
    le_rfl (by decide) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    (fun z hz => hslant z (hnorm_sub hz))
  rw [u6_ticket_eq_1200, u6_ticket_eq_1200] at hsum
  have hcard_q : (I_clean.card : ℚ) ≤ (I_norm.card : ℚ) + ((b - 2 : ℕ) : ℚ) := by
    exact_mod_cast hcard_le
  linarith only [hcard_q, hsum]

/-- Master three-way bridge for all `b ∈ [8, 14]` and `u = 6`: splits any irreducible `H` with
`H.totalDegree = b`, `weightedTotalDegree Fin.val H = 6`, `3 ∈ H.vars` into:
1. `deg_3 = 1` (`select_deg3_one`, `s = b - 1, t = 4, rad = 1, rate = 88500`)
2. `deg_3 = 2 ∧ Mult2` (`select_mult2`, `s = 2b - 2, t = 7, rad = 2, rate = 88500`)
3. `deg_3 = 2 ∧ ¬ Mult2` (`select_norm`, `s = 3b - 5, t = 1, rad = 1, rate = R_norm`, loss `≤ b - 2`)
and concludes `False` once the three certificate witnesses close their respective branches. -/
theorem u6_master_contradiction
    {family : Family} {J : K → Coord → E} {H : MvPolynomial Coord E} {b R_norm : ℕ} {I₀ : Finset K}
    {φ : MvPolynomial Coord E →ₐ[E] Φ}
    (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hb1 : 8 ≤ b) (hb2 : b ≤ 14) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hcard : 90000000000000000 ≤ (I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card)
    (hR_norm : (g.rate.c + 1) * 1200 ≤ R_norm * 1197)
    (h_case1 :
      H.degreeOf 3 = 1 →
      (∀ {ρ : K →+* k₀} {h : Polynomial Φ} {l a w n k : ℕ} {μ τ : ℚ},
        h ≠ 0 → h ∈ Banner.roof φ l a w (n + 1) →
        b * a < 2130706433 → l < 1000000 →
        0 < μ → (k : ℚ) < τ → τ ≤ l →
        Banner.width H * n < 6 * 1 * (k + 1) →
        (∀ z ∈ I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0),
          slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) →
        ((I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card : ℚ) ≤
          toll l k μ τ (u6Price (b - 1) 4 88500 b a w)
            (u6Price (b - 1) 4 88500 b (b - 1) 4)) → False)
    (h_case2A :
      H.degreeOf 3 = 2 →
      (∀ {ρ : K →+* k₀} {h : Polynomial Φ} {l a w n k : ℕ} {μ τ : ℚ},
        h ≠ 0 → h ∈ Banner.roof φ l a w (n + 1) →
        b * a < 2130706433 → l < 1000000 →
        0 < μ → (k : ℚ) < τ → τ ≤ l →
        Banner.width H * n < 6 * 2 * (k + 1) →
        (∀ z ∈ I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0),
          slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) →
        ((I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card : ℚ) ≤
          toll l k μ τ (u6Price (2 * (b - 1)) 7 88500 b a w)
            (u6Price (2 * (b - 1)) 7 88500 b (b - 1) 4)) → False)
    (h_case2B :
      H.degreeOf 3 = 2 →
      (∀ {ρ : K →+* k₀} {h : Polynomial Φ} {l a w n k : ℕ} {μ τ : ℚ},
        h ≠ 0 → h ∈ Banner.roof φ l a w (n + 1) →
        b * a < 2130706433 → l < 1000000 →
        0 < μ → (k : ℚ) < τ → τ ≤ l →
        Banner.width H * n < 6 * 1 * (k + 1) →
        (∀ z ∈ I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0),
          slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) →
        ((I₀.filter (fun z => eval (J z) (pderiv 3 H) ≠ 0)).card : ℚ) ≤
          ((b - 2 : ℕ) : ℚ) +
            toll l k μ τ (u6Price (3 * b - 5) 1 R_norm b a w)
              (u6Price (3 * b - 5) 1 R_norm b (b - 1) 4)) → False) :
    False := by
  rcases u6_deg3_split hh.index hh.active with ⟨hdeg1, hlin⟩ | ⟨hdeg2, _⟩
  · exact h_case1 hdeg1 (fun h₀ hroof hsmall hl hμ hk hτ hu hslant =>
      select_deg3_one hh g (by omega) (by omega) hr hφ hf hlin hcard
        h₀ hroof hsmall hl hμ hk hτ hu hslant)
  · obtain ⟨δ, hd⟩ := has_shift hφ hf g.d
    by_cases hmult : Plane.Multiplicity φ δ 2
    · exact h_case2A hdeg2 (fun h₀ hroof hsmall hl hμ hk hτ hu hslant =>
        select_mult2 hh g (by omega) (by omega) hr hφ hf hd hmult hcard
          h₀ hroof hsmall hl hμ hk hτ hu hslant)
    · exact h_case2B hdeg2 (fun h₀ hroof hsmall hl hμ hk hτ hu hslant =>
        select_norm hh g hb1 hb2 hφ hf hd hdeg2 hmult (by omega) hR_norm
          h₀ hroof hsmall hl hμ hk hτ hu hslant)

end U6MasterBridge

end Aster71.U6Norm
end
end
