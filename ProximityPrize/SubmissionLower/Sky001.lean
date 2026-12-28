-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Gate7101
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- IrisResidual -/
section
namespace Iris71
structure Residual3 (R : ℚ) where
  r₁ : ℚ
  r₂ : ℚ
  r₃ : ℚ
  bound : r₁ ≤ 1
  step₂ : r₂ ≤ r₁
  step₃ : r₃ ≤ r₂
  rank : R ≤ r₃
  hodge₁ : r₂ ≤ r₁ ^ 2
  hodge₂ : r₁ * r₃ ≤ r₂ ^ 2
structure Residual4 (R : ℚ) extends Residual3 R where
  r₄ : ℚ
  step₄ : r₄ ≤ r₃
  rank₄ : R ≤ r₄
  hodge₃ : r₂ * r₄ ≤ r₃ ^ 2
variable {R : ℚ}
theorem Residual3.pos₃ (P : Residual3 R) (hR : 0 < R) : 0 < P.r₃ := hR.trans_le P.rank
theorem Residual3.pos₂ (P : Residual3 R) (hR : 0 < R) : 0 < P.r₂ :=
  (P.pos₃ hR).trans_le P.step₃
theorem Residual3.pos₁ (P : Residual3 R) (hR : 0 < R) : 0 < P.r₁ :=
  (P.pos₂ hR).trans_le P.step₂
theorem Residual3.rank₂ (P : Residual3 R) (hR : 0 < R) : P.r₁ * R ≤ P.r₂ ^ 2 :=
  (mul_le_mul_of_nonneg_left P.rank (P.pos₁ hR).le).trans P.hodge₂
theorem Residual3.rank₁ (P : Residual3 R) (hR : 0 < R) : R ≤ P.r₁ ^ 3 := by
  apply le_of_mul_le_mul_left _ (P.pos₁ hR)
  calc
    P.r₁ * R ≤ P.r₂ ^ 2 := P.rank₂ hR
    _ ≤ (P.r₁ ^ 2) ^ 2 := pow_le_pow_left₀ (P.pos₂ hR).le P.hodge₁ _
    _ = P.r₁ * P.r₁ ^ 3 := by ring
namespace Residual4
variable (P : Residual4 R)
theorem rank₂ (hR : 0 < R) : P.r₁ ^ 2 * R ≤ P.r₂ ^ 3 := by
  have h₁ := P.toResidual3.pos₁ hR
  have h₂ := P.toResidual3.pos₂ hR
  have h₃ := P.toResidual3.pos₃ hR
  apply le_of_mul_le_mul_left _ h₂
  calc
    P.r₂ * (P.r₁ ^ 2 * R) = P.r₁ ^ 2 * (P.r₂ * R) := by ring
    _ ≤ P.r₁ ^ 2 * (P.r₂ * P.r₄) := by gcongr; exact P.rank₄
    _ ≤ P.r₁ ^ 2 * P.r₃ ^ 2 := by gcongr; exact P.hodge₃
    _ = (P.r₁ * P.r₃) ^ 2 := by ring
    _ ≤ (P.r₂ ^ 2) ^ 2 := by gcongr; exact P.hodge₂
    _ = P.r₂ * P.r₂ ^ 3 := by ring
theorem rank₃ (hR : 0 < R) : P.r₁ * R ^ 2 ≤ P.r₃ ^ 3 := by
  have h₁ := P.toResidual3.pos₁ hR
  have h₂ := P.toResidual3.pos₂ hR
  have h₃ := P.toResidual3.pos₃ hR
  apply le_of_mul_le_mul_left _ h₃
  calc
    P.r₃ * (P.r₁ * R ^ 2) = P.r₁ * P.r₃ * R ^ 2 := by ring
    _ ≤ P.r₂ ^ 2 * R ^ 2 := by gcongr; exact P.hodge₂
    _ ≤ P.r₂ ^ 2 * P.r₄ ^ 2 := by gcongr; exact P.rank₄
    _ = (P.r₂ * P.r₄) ^ 2 := by ring
    _ ≤ (P.r₃ ^ 2) ^ 2 := pow_le_pow_left₀
      (mul_nonneg h₂.le (hR.le.trans P.rank₄)) P.hodge₃ _
    _ = P.r₃ * P.r₃ ^ 3 := by ring
theorem rank₁ (hR : 0 < R) : R ≤ P.r₁ ^ 4 := by
  apply le_of_mul_le_mul_left _ (pow_pos (P.toResidual3.pos₁ hR) 2)
  calc
    P.r₁ ^ 2 * R ≤ P.r₂ ^ 3 := P.rank₂ hR
    _ ≤ (P.r₁ ^ 2) ^ 3 := pow_le_pow_left₀ (P.toResidual3.pos₂ hR).le P.hodge₁ _
    _ = P.r₁ ^ 2 * P.r₁ ^ 4 := by ring
theorem root_bounds {w : ℚ} (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ^ 4 ≤ R) :
    w ≤ P.r₁ ∧ w ^ 2 ≤ P.r₂ ∧ w ^ 3 ≤ P.r₃ ∧ w ^ 4 ≤ P.r₄ := by
  have h₁ := le_of_pow_le_pow_left₀ (by decide : 4 ≠ (0 : ℕ))
    (P.toResidual3.pos₁ hR).le (hwR.trans (P.rank₁ hR))
  refine ⟨h₁, ?_, ?_, hwR.trans P.rank₄⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) (P.toResidual3.pos₂ hR).le
    calc
      (w ^ 2) ^ 3 = w ^ 2 * w ^ 4 := by ring
      _ ≤ P.r₁ ^ 2 * R := by gcongr
      _ ≤ P.r₂ ^ 3 := P.rank₂ hR
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) (P.toResidual3.pos₃ hR).le
    calc
      (w ^ 3) ^ 3 = w * (w ^ 4) ^ 2 := by ring
      _ ≤ P.r₁ * R ^ 2 := by gcongr; exact hw.trans h₁
      _ ≤ P.r₃ ^ 3 := P.rank₃ hR
theorem pre₃ {z ρ : ℚ} (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z ^ 3 ≤ ρ ^ 2) :
    P.r₁ * z ≤ P.r₃ := by
  have hR' := hρ.trans_lt hR
  have h₁ := P.toResidual3.pos₁ hR'
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) (P.toResidual3.pos₃ hR').le
  calc
    (P.r₁ * z) ^ 3 = P.r₁ ^ 3 * z ^ 3 := by ring
    _ ≤ P.r₁ ^ 3 * ρ ^ 2 := by gcongr
    _ ≤ P.r₁ * R ^ 2 := by
      gcongr
      · exact pow_le_of_le_one h₁.le P.bound (by decide : 3 ≠ (0 : ℕ))
    _ ≤ P.r₃ ^ 3 := P.rank₃ hR'
theorem pre₂ {z ρ : ℚ} (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z ^ 3 ≤ ρ) :
    P.r₁ * z ≤ P.r₂ := by
  have hR' := hρ.trans_lt hR
  have h₁ := P.toResidual3.pos₁ hR'
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) (P.toResidual3.pos₂ hR').le
  calc
    (P.r₁ * z) ^ 3 = P.r₁ ^ 3 * z ^ 3 := by ring
    _ ≤ P.r₁ ^ 3 * ρ := by gcongr
    _ ≤ P.r₁ ^ 2 * R := by
      exact mul_le_mul (pow_le_pow_of_le_one h₁.le P.bound (by decide : 2 ≤ (3 : ℕ))) hR.le hρ (sq_nonneg _)
    _ ≤ P.r₂ ^ 3 := P.rank₂ hR'
def post (a d y : ℚ) : ℚ :=
  (1 - P.r₁) + a * (P.r₁ - P.r₂) + a * d * (P.r₂ - P.r₃) +
    a * d * y * (P.r₃ - P.r₄)
def pre (y : ℚ) : ℚ :=
  (P.r₁ - P.r₂) + (P.r₂ - P.r₃) + y * (P.r₃ - P.r₄)
def postUpper (a d y w : ℚ) : ℚ :=
  (1 - w) * (1 + a * w + (a * w) * (d * w) * (1 + y * w))
def preUpper (y z ρ : ℚ) : ℚ :=
  1 - z + y * (z - ρ)
theorem post_le {a d y w : ℚ} (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ^ 4 ≤ R)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    P.post a d y ≤ postUpper a d y w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.root_bounds hR hw hwR
  have hA := sub_nonneg.mpr ha'
  have hY := sub_nonneg.mpr hy'
  have h := add_nonneg
    (add_nonneg
      (mul_nonneg hA (sub_nonneg.mpr h₁))
      (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hd')) (sub_nonneg.mpr h₂)))
    (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg ha hd) hY) (sub_nonneg.mpr h₃))
      (mul_nonneg (mul_nonneg (mul_nonneg ha hd) hy) (sub_nonneg.mpr h₄)))
  unfold post postUpper
  linarith only [h]
theorem pre_le {y z ρ : ℚ} (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z ^ 3 ≤ ρ ^ 2)
    (hz' : z ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    P.pre y ≤ preUpper y z ρ := by
  have h₃ := mul_le_mul_of_nonneg_left (P.pre₃ hρ hR hz) (sub_nonneg.mpr hy')
  have h₄ := mul_le_mul_of_nonneg_left (hR.le.trans P.rank₄) hy
  have h₁ := mul_le_mul_of_nonneg_right P.bound (show 0 ≤ 1 - (1-y)*z by
    have h := mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hy')
    linarith only [h,hy])
  unfold pre preUpper
  linarith only [h₁,h₃,h₄]
theorem coarse_post_le {a w : ℚ} (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ^ 4 ≤ R)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (1 - P.r₁) + a * (P.r₁ - P.r₂) ≤ (1 - w) * (1 + a * w) := by
  obtain ⟨h₁,h₂,-⟩ := P.root_bounds hR hw hwR
  have h := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha')
  have k := mul_le_mul_of_nonneg_left h₂ ha
  linarith only [h,k]
theorem coarse_pre_le {z ρ : ℚ} (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z ^ 3 ≤ ρ)
    (hz' : z ≤ 1) :
    P.r₁ - P.r₂ ≤ 1 - z := by
  have h := mul_le_mul_of_nonneg_right P.bound (sub_nonneg.mpr hz')
  linarith only [h, P.pre₂ hρ hR hz]
end Residual4
end Iris71
end

/- IrisLayers -/
section
open Finset
namespace Iris71
structure Layers (m : ℚ) where
  n : ℕ
  scale : ℚ
  R : ℕ → ℚ
  pos : 0 < scale
  lower : ∀ i < n, 0 ≤ R i
  upper : ∀ i < n, R i ≤ 1
  total : m * scale ≤ ∑ i ∈ range n, R i
def strip (N j : ℕ) : ℚ := (j : ℚ) / N
lemma strip_nonneg (N j : ℕ) : 0 ≤ strip N j := by unfold strip; positivity
lemma strip_lt_one {N j : ℕ} (hj : j < N) : strip N j < 1 := by
  have h : 0 < (N : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  simpa [strip,div_lt_iff₀ h] using (show (j : ℚ) < N by exact_mod_cast hj)
lemma strips_lower {N : ℕ} (hN : 0 < N) {R : ℚ} (hR : R ≤ 1) :
    (N : ℚ) * R ≤ ∑ j ∈ range N, (if strip N j < R then (1 : ℚ) else 0) := by
  let S := (range N).filter (fun j => strip N j < R)
  have hN' : 0 < (N : ℚ) := by exact_mod_cast hN
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (N : ℚ) * R ≤ (S.card : ℚ)
  by_contra! h
  have hcard : S.card < N := by
    have h' := h.trans_le (mul_le_of_le_one_right hN'.le hR)
    exact_mod_cast h'
  have hsub : range (S.card + 1) ⊆ S := by
    intro j hj
    have hj' : j ≤ S.card := Nat.le_of_lt_succ (mem_range.mp hj)
    refine mem_filter.mpr ⟨mem_range.mpr (hj'.trans_lt hcard), ?_⟩
    apply (div_lt_iff₀ hN').mpr
    rw [mul_comm R]
    exact lt_of_le_of_lt (by exact_mod_cast hj') h
  simpa using card_le_card hsub
lemma strip_upper {n : ℕ} {R : ℕ → ℚ} {ρ x scale : ℚ}
    (hscale : 0 < scale) (hx : 0 ≤ x)
    (h : ∀ i < n, ρ < R i → ((i : ℚ) + 1) / scale ≤ x) :
    ∑ i ∈ range n, (if ρ < R i then (1 : ℚ) else 0) ≤ x * scale := by
  let S := (range n).filter (fun i => ρ < R i)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (S.card : ℚ) ≤ x * scale
  rcases S.eq_empty_or_nonempty with hS|hS
  · rw [hS, card_empty, Nat.cast_zero]
    exact mul_nonneg hx hscale.le
  have hsub : S ⊆ range (S.max' hS + 1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' S i hi))
  have hc := card_le_card hsub
  rw [card_range] at hc
  obtain ⟨hi,hr⟩ := mem_filter.mp (S.max'_mem hS)
  apply le_trans _ ((div_le_iff₀ hscale).mp (h _ (mem_range.mp hi) hr))
  exact_mod_cast hc
namespace Layers
variable {m : ℚ} (L : Layers m)
def level (i : ℕ) : ℚ := ((i : ℚ) + 1) / L.scale
theorem level_pos (i : ℕ) : 0 < L.level i :=
  div_pos (by positivity) L.pos
def Width (ρ x : ℚ) : Prop :=
  0 ≤ x ∧ ∀ i < L.n, ρ < L.R i → L.level i ≤ x
theorem Width.mono {ρ x y : ℚ} (h : L.Width ρ x) (hxy : x ≤ y) :
    L.Width ρ y :=
  ⟨h.1.trans hxy, fun i hi hr => (h.2 i hi hr).trans hxy⟩
theorem Width.min {ρ x y : ℚ} (hx : L.Width ρ x) (hy : L.Width ρ y) :
    L.Width ρ (min x y) :=
  ⟨le_min hx.1 hy.1, fun i hi hr => le_min (hx.2 i hi hr) (hy.2 i hi hr)⟩
theorem integrate {N : ℕ} (hN : 0 < N) {x : ℕ → ℚ}
    (h : ∀ j < N, L.Width (strip N j) (x j)) :
    (N : ℚ) * m ≤ ∑ j ∈ range N, x j := by
  apply le_of_mul_le_mul_right _ L.pos
  calc
    (N : ℚ) * m * L.scale = N * (m * L.scale) := by ring
    _ ≤ N * ∑ i ∈ range L.n, L.R i :=
      mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg N)
    _ = ∑ i ∈ range L.n, (N : ℚ) * L.R i := by rw [mul_sum]
    _ ≤ ∑ i ∈ range L.n, ∑ j ∈ range N,
        (if strip N j < L.R i then (1 : ℚ) else 0) :=
      sum_le_sum fun i hi => strips_lower hN (L.upper i (mem_range.mp hi))
    _ = ∑ j ∈ range N, ∑ i ∈ range L.n,
        (if strip N j < L.R i then (1 : ℚ) else 0) := sum_comm
    _ ≤ ∑ j ∈ range N, x j * L.scale := by
      refine sum_le_sum fun j hj => ?_
      exact strip_upper L.pos (h j (mem_range.mp hj)).1 (h j (mem_range.mp hj)).2
    _ = (∑ j ∈ range N, x j) * L.scale := by rw [sum_mul]
def RelaxedWidth (N : ℕ) (ρ x : ℚ) : Prop :=
  0 ≤ x ∧ ((N : ℚ) * m ≤ x ∨ L.Width ρ x)
theorem Width.relax {N : ℕ} {ρ x : ℚ} (h : L.Width ρ x) : L.RelaxedWidth N ρ x :=
  ⟨h.1, Or.inr h⟩
theorem RelaxedWidth.min {N : ℕ} {ρ x y : ℚ} (hx : L.RelaxedWidth N ρ x)
    (hy : L.Width ρ y) : L.RelaxedWidth N ρ (min x y) := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    exact Width.relax L hy
theorem integrate_relaxed {N : ℕ} (hN : 0 < N) {x : ℕ → ℚ}
    (h : ∀ j < N, L.RelaxedWidth N (strip N j) (x j)) :
    (N : ℚ) * m ≤ ∑ j ∈ range N, x j := by
  by_cases hfull : ∀ j < N, L.Width (strip N j) (x j)
  · exact L.integrate hN hfull
  push Not at hfull
  obtain ⟨j,hj,hj'⟩ := hfull
  have hx := (h j hj).2.resolve_right hj'
  exact hx.trans (single_le_sum (f := x)
    (fun i hi => (h i (mem_range.mp hi)).1) (mem_range.mpr hj))
theorem integrate_min {N : ℕ} (hN : 0 < N) {x y : ℕ → ℚ}
    (hx : ∀ j < N, L.RelaxedWidth N (strip N j) (x j))
    (hy : ∀ j < N, L.Width (strip N j) (y j)) :
    (N : ℚ) * m ≤ ∑ j ∈ range N, min (x j) (y j) :=
  L.integrate_relaxed (x := fun j => min (x j) (y j)) hN
    fun j hj => RelaxedWidth.min L (hx j hj) (hy j hj)
theorem mean_lt {N : ℕ} (hN : 0 < N) {x h : ℕ → ℚ} {z₀ z : ℚ}
    (hx : ∀ j < N, L.RelaxedWidth N (strip N j) (x j))
    (hy : ∀ j < N, L.Width (strip N j) (z + h j))
    (htest : ∑ j ∈ range N, min (x j) (z₀ + h j) < (N : ℚ) * m) :
    z₀ < z := by
  by_contra! hz
  apply htest.not_ge
  exact (L.integrate_min (y := fun j => z + h j) hN hx hy).trans
    (sum_le_sum fun j _ => min_le_min le_rfl (add_le_add_left hz _))
theorem mean_lower {N : ℕ} (hN : 0 < N) {x h : ℕ → ℚ} {z₀ z : ℚ} {B : ℕ → Bool}
    (hx : ∀ j < N, L.RelaxedWidth N (strip N j) (x j))
    (hy : ∀ j < N, L.Width (strip N j) (z + h j))
    (hB : ∃ j < N, B j = true)
    (htest : ∑ j ∈ range N, (if B j then z₀ + h j else x j) ≤ (N : ℚ) * m) :
    z₀ ≤ z := by
  by_contra! hz
  apply (L.integrate_min (y := fun j => z + h j) hN hx hy).not_gt
  apply lt_of_lt_of_le _ htest
  apply sum_lt_sum
  · intro j _
    split
    · exact (min_le_right _ _).trans (add_le_add_left hz.le _)
    · exact min_le_left _ _
  · obtain ⟨j,hj,hBj⟩ := hB
    refine ⟨j,mem_range.mpr hj,?_⟩
    simp only [hBj, ↓reduceIte]
    exact lt_of_le_of_lt (min_le_right _ _) (add_lt_add_left hz _)
end Layers
end Iris71
end

/- IrisPressure -/
section
open Finset
namespace Iris71
/-- The short clock stops at 0.0564 and starts at 0.0025.
    Only the second threshold in the child flag needs this smaller bound. -/
def childCap (s : ℚ) : ℚ := min s (5322/100000)
theorem childCap_pos {s : ℚ} (hs : 0 < s) : 0 < childCap s :=
  lt_min hs (by norm_num)
theorem childCap_le (s : ℚ) : childCap s ≤ s := min_le_left _ _
def PressureAt (R u s b Q : ℚ) : Prop :=
  ∃ P : Residual4 R,
    Q * u * min u s * min u (childCap s) / childCap s ≤
      if u ≤ s then P.pre (b / (u+b)) else P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b))
variable {m : ℚ} {L : Layers m}
def Pressure (L : Layers m) (T₀ s b Q : ℚ) : Prop :=
  ∀ i < L.n, 0 < L.R i → T₀ < L.level i →
    PressureAt (L.R i) (L.level i - T₀) s b Q
open Residual4
theorem preUpper_mono {z ρ y y' : ℚ} (hz : ρ ≤ z) (hyy : y ≤ y') :
    preUpper y z ρ ≤ preUpper y' z ρ :=
  add_le_add_right (mul_le_mul_of_nonneg_right hyy (sub_nonneg.mpr hz)) _
theorem postUpper_mono {a a' d d' y y' w : ℚ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdd : d ≤ d') (hy : 0 ≤ y) (haa : a ≤ a') (hyy : y ≤ y') :
    postUpper a d y w ≤ postUpper a' d' y' w := by
  have h := sub_nonneg.mpr hw'
  have ha2 := ha.trans haa
  have hd2 := hd.trans hdd
  unfold postUpper
  gcongr
structure PressureCheck (q s b ρ x w z : ℚ) : Prop where
  pos : 0 ≤ x
  root₄ : w ^ 4 ≤ ρ
  root₃ : z ^ 3 ≤ ρ ^ 2
  lo₄ : 0 ≤ w
  hi₄ : w ≤ 1
  lo₃ : ρ ≤ z
  hi₃ : z ≤ 1
  pre : x < s → preUpper (b / (x + b)) z ρ ≤ q * x ^ 2 * min x (childCap s) / childCap s
  post : postUpper ((s + b) / (max x s + b)) ((childCap s + b) / (max x s + b)) (b / (max x s + b)) w ≤
    q * max x s * s
variable {R u s b Q q x T₀ w z ρ : ℚ}
theorem PressureAt.le (h : PressureAt R u s b Q) (hu : 0 < u) (hs : 0 < s)
    (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hcheck : PressureCheck q s b ρ x w z) : u ≤ x := by
  by_contra! hxu
  obtain ⟨P,hP⟩ := h
  have hR' := hρ.trans_lt hR
  have hub : 0 < u + b := by positivity
  have hy : 0 ≤ b / (u+b) := by positivity
  have hy' : b / (u+b) ≤ 1 := (div_le_one hub).mpr (by linarith)
  have hc := childCap_pos hs
  have hcs := childCap_le s
  by_cases h : u ≤ s
  · rw [min_eq_left h, ite_eq_left h] at hP
    have hxb := add_pos_of_nonneg_of_pos hcheck.pos hb
    have hyy : b/(u+b) ≤ b/(x+b) := by gcongr
    have hP' := (hP.trans (P.pre_le hρ hR hcheck.root₃ hcheck.hi₃ hy hy')).trans
      ((preUpper_mono hcheck.lo₃ hyy).trans (hcheck.pre (hxu.trans_le h)))
    apply hP'.not_gt
    apply (div_lt_div_iff_of_pos_right hc).mpr
    have hx := hcheck.pos
    have hx' := le_min hx hc.le
    have hu' := lt_min hu hc
    calc
      _ ≤ q * x ^ 2 * min u (childCap s) := by gcongr
      _ < q * u ^ 2 * min u (childCap s) := by gcongr
      _ ≤ Q * u ^ 2 * min u (childCap s) := by gcongr
      _ = _ := by ring
  · have hsu := lt_of_not_ge h
    rw [min_eq_right hsu.le, min_eq_right (hcs.trans hsu.le), ite_eq_right h] at hP
    have ha : 0 ≤ (s+b)/(u+b) := by positivity
    have ha' : (s+b)/(u+b) ≤ 1 := (div_le_one hub).mpr (by gcongr)
    have hxs := max_lt hxu hsu
    have hx := hs.trans_le (le_max_right x s)
    have hd : 0 ≤ (childCap s+b)/(u+b) := by positivity
    have hd' : (childCap s+b)/(u+b) ≤ 1 := (div_le_one hub).mpr (by linarith)
    have hdd : (childCap s+b)/(u+b) ≤ (childCap s+b)/(max x s+b) := by gcongr
    have haa : (s+b)/(u+b) ≤ (s+b)/(max x s+b) := by gcongr
    have hyy : b/(u+b) ≤ b/(max x s+b) := by gcongr
    have hP' := (hP.trans
      (P.post_le hR' hcheck.lo₄ (hcheck.root₄.trans hR.le) ha ha' hd hd' hy hy')).trans
      ((postUpper_mono hcheck.lo₄ hcheck.hi₄ ha hd hdd hy haa hyy).trans hcheck.post)
    apply hP'.not_gt
    calc
      q * max x s * s < q * u * s := by gcongr
      _ ≤ Q * u * s := by gcongr
      _ = Q * u * s * childCap s / childCap s := by field_simp
theorem Pressure.width (h : Pressure L T₀ s b Q) (hT₀ : 0 ≤ T₀)
    (hs : 0 < s) (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ)
    (hcheck : PressureCheck q s b ρ x w z) : L.Width ρ (T₀ + x) := by
  refine ⟨add_nonneg hT₀ hcheck.pos, fun i hi hR => ?_⟩
  rcases le_or_gt (L.level i) T₀ with hle|hlt
  · exact hle.trans (le_add_of_nonneg_right hcheck.pos)
  have H := h i hi (hρ.trans_lt hR) hlt
  have hu := H.le (sub_pos.mpr hlt) hs hb hq hQ hρ hR hcheck
  linarith only [hu]
theorem Pressure.cap {N : ℕ} {x w z : ℕ → ℚ} (h : Pressure L T₀ s b Q)
    (hT₀ : 0 ≤ T₀) (hs : 0 < s) (hb : 0 < b) (hq : 0 < q) (hN : 0 < N)
    (hcheck : ∀ j < N, PressureCheck q s b (strip N j) (x j) (w j) (z j))
    (htest : ∑ j ∈ range N, (T₀ + x j) < (N : ℚ) * m) : Q < q := by
  by_contra! hQ
  exact htest.not_ge (L.integrate (x := fun j => T₀ + x j) hN
    fun j hj => h.width hT₀ hs hb hq hQ (strip_nonneg N j) (hcheck j hj))
end Iris71
end

/- IrisUncut -/
section
open Finset
namespace Iris71
variable {u s r b q : ℚ}
lemma threshold_min (hu : 0 ≤ u) (_hs : 0 < s) (hr : 0 ≤ r) (hrs : r ≤ s) :
    min u s * r ≤ s * min u r := by
  rcases le_total u r with hur|hru
  · rw [min_eq_left hur, min_eq_left (hur.trans hrs)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hrs hu
  · rw [min_eq_right hru]
    exact mul_le_mul_of_nonneg_right (min_le_right u s) hr
lemma charge_surface (hu : 0 ≤ u) (hs : 0 < s) (hr : 0 ≤ r) (hrs : r ≤ childCap s)
    (hq : 0 ≤ q) :
    (r*q) * u * min u s * min u (childCap s) / childCap s ≤ q*u*min u s*min u r := by
  apply (div_le_iff₀ (childCap_pos hs)).mpr
  have hd := le_min hu hs.le
  have h := mul_le_mul_of_nonneg_left (threshold_min hu (childCap_pos hs) hr hrs)
    (show 0 ≤ q*u*min u s by positivity)
  linarith only [h]
lemma shift_charge (hu : 0 ≤ u) (hs : 0 < s) (hb : 0 ≤ b) :
    u * min u s * min u (childCap s) / childCap s ≤
      (u+b) * min (u+b) (s+b) * min (u+b) (childCap s+b) / (childCap s+b) := by
  have hc := childCap_pos hs
  have hd := le_min hu hs.le
  have hds := min_le_right u (childCap s)
  have hm : min u (childCap s)*(childCap s+b) ≤ (min u (childCap s)+b)*childCap s := by
    linarith only [mul_le_mul_of_nonneg_right hds hb]
  apply (div_le_div_iff₀ hc (by positivity : 0 < childCap s+b)).mpr
  rw [min_add_add_right,min_add_add_right]
  have he := le_min hu hc.le
  rw [mul_assoc, mul_assoc (a:=(u+b)*(min u s+b))]
  gcongr <;> linarith
lemma charge_curve (hu : 0 ≤ u) (hs : 0 < s) (hr : 0 ≤ r) (hrs : r ≤ childCap s)
    (hb : 0 ≤ b) (hq : 0 ≤ q) :
    ((r+b)*b*q) * u * min u s * min u (childCap s) / childCap s ≤
      q*(u+b)*min (u+b) (s+b)*b*min (u+b) (r+b) := by
  have hc := childCap_pos hs
  have h := mul_le_mul_of_nonneg_left (shift_charge hu hs hb)
    (show 0 ≤ (r+b)*b*q by positivity)
  have hh := mul_le_mul_of_nonneg_left
    (threshold_min (add_nonneg hu hb) (add_pos_of_pos_of_nonneg hc hb)
      (add_nonneg hr hb) (add_le_add_left hrs b))
    (show 0 ≤ q*(u+b)*min (u+b) (s+b)*b by positivity)
  rw [← mul_div_assoc, ← mul_div_assoc] at h
  apply le_trans (le_of_eq (by ring : _ = (r+b)*b*q * (u * min u s * min u (childCap s)) / childCap s))
  apply h.trans
  apply (div_le_iff₀ (by positivity : 0 < childCap s+b)).mpr
  linarith only [hh]
variable {ι κ : Type*}
def charge (C : Finset ι) (L : Finset κ) (rC qC : ι → ℚ) (rL qL : κ → ℚ) (b : ℚ) : ℚ :=
  (∑ i ∈ C, rC i * qC i) + ∑ i ∈ L, (rL i + b) * b * qL i
def debit (C : Finset ι) (L : Finset κ) (rC qC : ι → ℚ) (rL qL : κ → ℚ)
    (u s b : ℚ) : ℚ :=
  (∑ i ∈ C, qC i * u * min u s * min u (rC i)) +
    ∑ i ∈ L, qL i * (u+b) * min (u+b) (s+b) * b * min (u+b) (rL i+b)
theorem charge_le_debit {C : Finset ι} {L : Finset κ} {rC qC : ι → ℚ} {rL qL : κ → ℚ}
    (hu : 0 ≤ u) (hs : 0 < s) (hb : 0 ≤ b)
    (hC : ∀ i ∈ C, 0 ≤ rC i ∧ rC i ≤ childCap s ∧ 0 ≤ qC i)
    (hL : ∀ i ∈ L, 0 ≤ rL i ∧ rL i ≤ childCap s ∧ 0 ≤ qL i) :
    charge C L rC qC rL qL b * u * min u s * min u (childCap s) / childCap s ≤ debit C L rC qC rL qL u s b := by
  unfold charge debit
  rw [div_eq_mul_inv, add_mul, add_mul, add_mul, add_mul, sum_mul, sum_mul, sum_mul, sum_mul, sum_mul, sum_mul, sum_mul, sum_mul]
  apply add_le_add
  · refine sum_le_sum fun i hi => ?_
    rw [← div_eq_mul_inv]
    exact
      charge_surface hu hs (hC i hi).1 (hC i hi).2.1 (hC i hi).2.2
  · refine sum_le_sum fun i hi => ?_
    rw [← div_eq_mul_inv]
    exact
      charge_curve hu hs (hL i hi).1 (hL i hi).2.1 hb (hL i hi).2.2
theorem pressure_of_debit {C : Finset ι} {L : Finset κ} {rC qC : ι → ℚ} {rL qL : κ → ℚ}
    {m T₀ : ℚ} {A : Layers m}
    (hs : 0 < s) (hb : 0 ≤ b)
    (hC : ∀ i ∈ C, 0 ≤ rC i ∧ rC i ≤ childCap s ∧ 0 ≤ qC i)
    (hL : ∀ i ∈ L, 0 ≤ rL i ∧ rL i ≤ childCap s ∧ 0 ≤ qL i)
    (H : ∀ i < A.n, 0 < A.R i → T₀ < A.level i →
      ∃ P : Residual4 (A.R i), let u := A.level i - T₀
        debit C L rC qC rL qL u s b ≤
          if u ≤ s then P.pre (b/(u+b)) else P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b))) :
    Pressure A T₀ s b (charge C L rC qC rL qL b) := by
  intro i hi hr ht
  obtain ⟨P,hP⟩ := H i hi hr ht
  exact ⟨P, (charge_le_debit (sub_nonneg.mpr ht.le) hs hb hC hL).trans hP⟩
end Iris71
end

/- IrisMass -/
section
open Finset
namespace Iris71
variable {ι : Type*}
def mean (I : Finset ι) (w t : ι → ℚ) : ℚ :=
  (∑ i ∈ I, w i * t i) / (∑ i ∈ I, w i)
structure Mass (I : Finset ι) (w t : ι → ℚ) (T₀ TE : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ w i
  lo : ∀ i ∈ I, T₀ ≤ t i
  hi : ∀ i ∈ I, t i ≤ TE
def AtMass (I : Finset ι) (w t : ι → ℚ) (W z : ℚ) : Prop :=
  ∀ J ⊆ I, 0 < (∑ i ∈ J, w i) → W ≤ (∑ i ∈ J, w i) → z ≤ mean J w t
variable {I J : Finset ι} {w t : ι → ℚ} {T₀ TE W z U : ℚ}
theorem mean_mul (h : 0 < (∑ i ∈ I, w i)) :
    (∑ i ∈ I, w i) * mean I w t = ∑ i ∈ I, w i * t i := by
  unfold mean
  field_simp
theorem Mass.subset (H : Mass I w t T₀ TE) (hJI : J ⊆ I) : Mass J w t T₀ TE :=
  ⟨fun i hi => H.nonneg i (hJI hi), fun i hi => H.lo i (hJI hi),
    fun i hi => H.hi i (hJI hi)⟩
theorem mean_le (hw : ∀ i ∈ I, 0 ≤ w i) (ht : ∀ i ∈ I, t i ≤ U)
    (h : 0 < (∑ i ∈ I, w i)) : mean I w t ≤ U := by
  apply le_of_mul_le_mul_left _ h
  rw [mean_mul h, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ht i hi) (hw i hi)
theorem le_mean (hw : ∀ i ∈ I, 0 ≤ w i) (ht : ∀ i ∈ I, U ≤ t i)
    (h : 0 < (∑ i ∈ I, w i)) : U ≤ mean I w t := by
  apply le_of_mul_le_mul_left _ h
  rw [mean_mul h, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ht i hi) (hw i hi)
theorem AtMass.mono {W' z' : ℚ} (h : AtMass I w t W z) (hW : W ≤ W') (hz : z' ≤ z) :
    AtMass I w t W' z' :=
  fun J hJI hp hm => hz.trans (h J hJI hp (hW.trans hm))
theorem AtMass.prefix (h : AtMass I w t W z) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hW : 0 ≤ W) (hU : U < z) :
    (∑ i ∈ I with t i ≤ U, w i) ≤ W := by
  by_contra! hhigh
  let J := I.filter (fun i => t i ≤ U)
  have hJI : J ⊆ I := filter_subset _ _
  have ht : ∀ i ∈ J, t i ≤ U := fun i hi => (mem_filter.mp hi).2
  have hp := hW.trans_lt hhigh
  exact hU.not_ge ((h J hJI hp hhigh.le).trans (mean_le (fun i hi => hw i (hJI hi)) ht hp))
theorem AtMass.single (h : AtMass I w t W z) (hW : 0 ≤ W)
    {i : ι} (hi : i ∈ I) (ht : t i < z) : w i ≤ W := by
  by_contra! hhigh
  have hp := hW.trans_lt hhigh
  have hZ := h {i} (singleton_subset_iff.mpr hi) (by simpa using hp) (by simpa using hhigh.le)
  simp only [mean, sum_singleton] at hZ
  have hEq : w i * t i / w i = t i := by field_simp
  rw [hEq] at hZ
  exact ht.not_ge hZ
structure Grid (I : Finset ι) (w t : ι → ℚ) (T₀ TE : ℚ)
    (n : ℕ) (weight lower : ℕ → ℚ) : Prop where
  first : lower 0 ≤ T₀
  last : TE < lower (n+1)
  row : ∀ j ≤ n, AtMass I w t (weight j) (lower (j+1))
theorem Grid.select {n : ℕ} {weight lower : ℕ → ℚ}
    (G : Grid I w t T₀ TE n weight lower) (H : Mass I w t T₀ TE)
    (hJ : J ⊆ I) (hp : 0 < (∑ i ∈ J, w i)) :
    ∃ j ≤ n, (∑ i ∈ J, w i) ≤ weight j ∧ lower j ≤ mean J w t := by
  have HJ := H.subset hJ
  have hm := mean_le HJ.nonneg HJ.hi hp
  by_contra! hfail
  have hall : ∀ j ≤ n+1, lower j ≤ mean J w t := by
    intro j
    induction j with
    | zero => exact fun _ => G.first.trans (le_mean HJ.nonneg HJ.lo hp)
    | succ j ih =>
      intro hj
      have hj' := Nat.le_of_succ_le_succ hj
      have hlow := ih (Nat.le_succ_of_le hj')
      have hwt : weight j ≤ ∑ i ∈ J, w i := by
        by_contra! hsmall
        exact (hfail j hj' hsmall.le).not_ge hlow
      exact G.row j hj' J hJ hp hwt
  exact G.last.not_ge ((hall _ le_rfl).trans hm)
theorem Grid.moment {n : ℕ} {weight lower : ℕ → ℚ} {C : ℚ}
    (G : Grid I w t T₀ TE n weight lower) (H : Mass I w t T₀ TE)
    (hC : 0 ≤ C)
    (hc : ∀ j ≤ n, weight j * max 0 (U - lower j) ≤ C) :
    ∑ i ∈ I, w i * max 0 (U - t i) ≤ C := by
  let J := I.filter (fun i => t i < U)
  have hJI : J ⊆ I := filter_subset _ _
  have heq : ∑ i ∈ I, w i * max 0 (U - t i) = ∑ i ∈ J, w i * (U - t i) := by
    unfold J
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · rename_i hi
      rw [max_eq_right (sub_nonneg.mpr hi.le)]
    · rename_i hi
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hi)), mul_zero]
  rw [heq]
  rcases lt_or_ge 0 (∑ i ∈ J, w i) with hp|hzero
  · obtain ⟨j,hj,hw,hl⟩ := G.select H hJI hp
    calc
      _ = (∑ i ∈ J, w i) * (U - mean J w t) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, mean_mul hp]
      _ ≤ weight j * max 0 (U - lower j) := by
        exact (mul_le_mul_of_nonneg_left
          ((sub_le_sub_left hl _).trans (le_max_right _ _)) hp.le).trans
          (mul_le_mul_of_nonneg_right hw (le_max_left _ _))
      _ ≤ C := hc j hj
  · have hw := (H.subset hJI).nonneg
    have hzero' : ∑ i ∈ J, w i = 0 := hzero.antisymm (sum_nonneg hw)
    have hwi := (sum_eq_zero_iff_of_nonneg hw).mp hzero'
    apply le_trans _ hC
    exact le_of_eq (sum_eq_zero fun i hi => by rw [hwi i hi, zero_mul])
lemma two_cut_tangent {v d r z : ℚ} (hd : d ≤ v) (hz : z ≤ d) :
    (v-z)*(d-z) + (2*z-v-d)*(r-z) ≤ max 0 (v-r)*max 0 (d-r) := by
  by_cases hr : r ≤ d
  · rw [max_eq_right (sub_nonneg.mpr (hr.trans hd)), max_eq_right (sub_nonneg.mpr hr)]
    linarith only [sq_nonneg (r-z)]
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hr)), mul_zero]
    have h₁ : 2*z - v - d ≤ 0 := by linarith
    have h₂ := mul_nonpos_of_nonpos_of_nonneg h₁ (sub_nonneg.mpr (le_of_not_ge hr))
    linarith only [h₂, sq_nonneg (d-z)]
theorem two_cut_jensen {v d z : ℚ} (hd : d ≤ v) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hz : (∑ i ∈ I, w i*t i) ≤ (∑ i ∈ I, w i)*z) :
    (∑ i ∈ I, w i) * (max 0 (v-z) * max 0 (d-z)) ≤
      ∑ i ∈ I, w i * (max 0 (v-t i) * max 0 (d-t i)) := by
  rcases le_total d z with hdz|hzd
  · rw [max_eq_left (sub_nonpos.mpr hdz), mul_zero, mul_zero]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi)
      (mul_nonneg (le_max_left _ _) (le_max_left _ _))
  rw [max_eq_right (sub_nonneg.mpr (hzd.trans hd)), max_eq_right (sub_nonneg.mpr hzd)]
  have h₁ : 2*z-v-d ≤ 0 := by linarith
  have h₂ := mul_nonneg_of_nonpos_of_nonpos h₁ (sub_nonpos.mpr hz)
  apply le_trans _ (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (two_cut_tangent (r := t i) hd hzd) (hw i hi))
  have heq : ∀ i, w i * ((v-z)*(d-z) + (2*z-v-d)*(t i-z)) =
      w i * ((v-z)*(d-z)) + (2*z-v-d) * (w i*t i-w i*z) := by
    intro i
    ring
  simp only [heq, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul]
  exact le_add_of_nonneg_right h₂
end Iris71
end

/- IrisFactor -/
section
open Finset
namespace Iris71
structure FactorRate (E t A : ℚ) : Prop where
  one : 1 ≤ A
  quad : E ^ 2 ≤ t*A^2*(E-1)
  line : 1 ≤ t*(A-1) ∨ E ≤ A*(E-1)
variable {E t A z : ℚ}
theorem FactorRate.mono {t' : ℚ} (H : FactorRate E t A) (he : 1 ≤ E)
    (ht : t ≤ t') : FactorRate E t' A := by
  refine ⟨H.one, H.quad.trans ?_, H.line.imp_left (fun h => h.trans ?_)⟩
  · have h := sub_nonneg.mpr he
    gcongr
  · exact mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr H.one)
theorem FactorRate.linear {E t A : ℚ} (he : 2 ≤ E) (ht : E-1 ≤ t)
    (ha : 1 ≤ t*(A-1)) : FactorRate E t A := by
  have ht' : 0 < t := by linarith
  have hA : 1 ≤ A := by
    by_contra! h
    linarith only [ha, mul_nonpos_of_nonneg_of_nonpos ht'.le (sub_nonpos.mpr h.le)]
  refine ⟨hA, ?_, Or.inl ha⟩
  have h₁ : 1 ≤ (E-1)*t := by
    have h : 1 ≤ E-1 := by linarith
    exact one_le_mul_of_one_le_of_one_le h (h.trans ht)
  have h₂ : (t+1)^2 ≤ (t*A)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [ha]) _
  apply le_of_mul_le_mul_left _ ht'
  have h₃ := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₁)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ E-1 by linarith)
  linarith only [h₃,h₄]
theorem FactorRate.quadratic (he : 1 < E) (_ht : 0 < t) (ht' : t ≤ E-1)
    (ha : 0 ≤ A) (hq : E^2 ≤ t*A^2*(E-1)) : FactorRate E t A := by
  have h : E ≤ A*(E-1) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ))
      (mul_nonneg ha (sub_nonneg.mpr he.le))
    have hh := mul_le_mul_of_nonneg_right ht' (mul_nonneg (sq_nonneg A) (sub_nonneg.mpr he.le))
    linarith only [hh,hq]
  refine ⟨?_, hq, Or.inr h⟩
  by_contra! ha'
  have hh := mul_le_mul_of_nonneg_right ha'.le (sub_nonneg.mpr he.le)
  linarith only [hh,h]
theorem FactorRate.affine (H : FactorRate E t A) (he : 1 < E) (_ht : 0 < t)
    (hz : 1 ≤ z) (hl : A*z ≤ E) : E*z^2 ≤ t*((E+z-1)*(A*z)-E*z) := by
  have he' : 0 < E := by linarith
  have hz' : 0 < z := by linarith
  have ha : 0 < A := by linarith only [H.one]
  have hcore : E*z ≤ t*((E+z-1)*A-E) := by
    rcases le_total E (t*A) with h|h
    · have hbase : 1 ≤ t*(A-1) := by
        rcases H.line with hh|hh
        · exact hh
        · have h₁ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr H.one)
          apply le_of_mul_le_mul_left _ ha
          linarith only [hh,h₁]
      have h₁ := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
      have h₂ := mul_le_mul_of_nonneg_left hbase he'.le
      linarith only [h₁,h₂]
    · apply le_of_mul_le_mul_left _ ha
      have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)
      linarith only [H.quad,h₁]
  linarith only [mul_le_mul_of_nonneg_right hcore hz'.le]
theorem FactorRate.large (H : FactorRate E t A) (he : 1 < E) (ht : 0 < t)
    (hz : 1 ≤ z) (hl : E ≤ A*z) : E*z^2 ≤ t*(A*z*(A*z-1)) := by
  have he' : 0 < E := by linarith
  have hz' : 0 < z := by linarith
  have ha : 0 < A := by linarith only [H.one]
  apply le_of_mul_le_mul_left _ he'
  have h₁ := mul_le_mul_of_nonneg_right H.quad (sq_nonneg z)
  have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ t*A*z by positivity)
  linarith only [h₁,h₂]
theorem FactorRate.support (H : FactorRate E t A) (he : 1 < E) (ht : 0 < t)
    (hz : 1 ≤ z) :
    ∃ c : ℚ, 0 < c ∧ ∀ m f : ℚ, m*(m-1) ≤ f → (m ≤ z ∨ E*(m-1) ≤ f) →
      c*(m-A*z) ≤ t*f-E*z^2 := by
  rcases le_total (A*z) E with hl|hl
  · refine ⟨t*(E+z-1), mul_pos ht (by linarith), ?_⟩
    intro m f hq hm
    have hze : z ≤ E := by
      have h := mul_le_mul_of_nonneg_right H.one (show 0 ≤ z by linarith)
      linarith only [h,hl]
    have hbound : (E+z-1)*m - E*z ≤ f := by
      rcases hm with hm|hm
      · have h := mul_nonneg (sub_nonneg.mpr (hm.trans hze)) (sub_nonneg.mpr hm)
        linarith only [h,hq]
      · rcases le_total E m with h|h
        · have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hze.trans h))
          linarith only [hh,hq]
        · have hh := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
          linarith only [hh,hm]
    linarith only [H.affine he ht hz hl, mul_le_mul_of_nonneg_left hbound ht.le]
  · refine ⟨t*(2*A*z-1), mul_pos ht (by linarith only [he,hl]), ?_⟩
    intro m f hq _
    have h := mul_nonneg ht.le (sq_nonneg (m - A*z))
    linarith only [H.large he ht hz hl, mul_le_mul_of_nonneg_left hq ht.le,h]
variable {ι : Type*} {I : Finset ι} {weight m f : ι → ℚ}
variable {W a V y «Y» : ℚ}
structure FactorBill (I : Finset ι) (weight m f : ι → ℚ) (E V y «Y» : ℚ) : Prop where
  degree : «Y» ≤ y
  quad : ∀ i ∈ I, m i*(m i-1) ≤ f i
  alt : ∀ i ∈ I, m i ≤ y/«Y» ∨ E*(m i-1) ≤ f i
  bezout : (∑ i ∈ I, weight i * f i) ≤ E*V*y^2
theorem FactorBill.bound (B : FactorBill I weight m f E V y «Y»)
    (he : 1 < E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (H : FactorRate E (W/(V*«Y»^2)) (a*«Y»)) :
    (∑ i ∈ I, weight i*m i) ≤ (∑ i ∈ I, weight i) * (a*y) := by
  let t := W/(V*«Y»^2)
  let z := y/«Y»
  have ht : 0 < t := by unfold t; positivity
  have hz : 1 ≤ z := (one_le_div hY).mpr B.degree
  obtain ⟨c,hc,hs⟩ := H.support he ht hz
  have hlocal : ∀ i ∈ I, c*(weight i*m i - weight i*(a*y)) ≤
      t*(weight i*f i) - weight i*(E*z^2) := by
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hs _ _ (B.quad i hi) (B.alt i hi)) (hw i hi)
    have heq : a*«Y»*z = a*y := by unfold z; field_simp
    rw [← heq]
    change weight i * (c*(m i-a*«Y»*z)) ≤ weight i * (t*f i-E*z^2) at h
    linarith only [h]
  have hsum := sum_le_sum hlocal
  simp only [← mul_sum, sum_sub_distrib, ← sum_mul] at hsum
  have he' : 0 < E := by linarith
  have hbez : t * (∑ i ∈ I, weight i*f i) ≤ (∑ i ∈ I, weight i) * (E*z^2) := by
    calc
      _ ≤ t * (E*V*y^2) := mul_le_mul_of_nonneg_left B.bezout ht.le
      _ = W * (E*z^2) := by unfold t z; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hsum.trans (sub_nonpos.mpr hbez)) hc)
end Iris71
end

/- IrisStatic -/
section
open Finset
namespace Iris71
structure StaticRate (C L A f W a : ℚ) : Prop where
  limit : C ≤ a*L
  cube : A*C^3 ≤ f*a^3*W
theorem StaticRate.bound {C L A f W a M w I : ℚ}
    (H : StaticRate C L A f W a) (hC : 0 < C) (hf : 0 < f) (ha : 0 < a)
    (hI : 0 ≤ I) (hW : 0 < W) (hM : W ≤ M) (hw : w ≤ M)
    (hcost : I < L → f*w ≤ A*I^3) :
    C*w ≤ M*(a*I) := by
  have hM' := hW.trans_le hM
  rcases le_or_gt C (a*I) with h|h
  · exact (mul_le_mul_of_nonneg_left hw hC.le).trans
      ((mul_comm C M).le.trans (mul_le_mul_of_nonneg_left h hM'.le))
  have hIL : I < L := (mul_lt_mul_iff_right₀ ha).mp (h.trans_le H.limit)
  apply le_of_mul_le_mul_left _ (show 0 < f*C^2 by positivity)
  calc
    f*C^2*(C*w) = (f*w)*C^3 := by ring
    _ ≤ A*I^3*C^3 := mul_le_mul_of_nonneg_right (hcost hIL) (by positivity)
    _ = (A*C^3)*I^3 := by ring
    _ ≤ f*a^3*W*I^3 := mul_le_mul_of_nonneg_right H.cube (by positivity)
    _ = f*W*(a*I)*(a*I)^2 := by ring
    _ ≤ f*M*(a*I)*C^2 := by gcongr
    _ = f*C^2*(M*(a*I)) := by ring
theorem StaticRate.group {ι : Type*} {C L A f D W a E y : ℚ} {I J : Finset ι}
    {N weight m : ι → ℚ}
    (H : StaticRate C L A f W a) (hC : 0 < C) (hf : 0 < f) (ha : 0 < a)
    (he : 0 ≤ E) (hD : 0 ≤ D) (hW : 0 < W) (hM : W ≤ ∑ i ∈ I, weight i)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hJ : J ⊆ I)
    (hprice : ∀ i ∈ J, f*weight i ≤ N i) (hc : D < L → (∑ i ∈ J, N i) ≤ A*D^3)
    (hdeg : E*D ≤ C*y)
    (horder : (∑ i ∈ I, weight i*m i) ≤ E * ∑ i ∈ J, weight i) :
    (∑ i ∈ I, weight i*m i) ≤ (∑ i ∈ I, weight i)*(a*y) := by
  have hJw := sum_le_sum_of_subset_of_nonneg hJ (fun i hi _ => hw i hi)
  have hcost : D < L → f*(∑ i ∈ J, weight i) ≤ A*D^3 := by
    intro h
    rw [mul_sum]
    exact (sum_le_sum hprice).trans (hc h)
  have hbound := H.bound hC hf ha hD hW hM hJw hcost
  apply le_trans horder
  apply le_of_mul_le_mul_left _ hC
  have ht := hW.trans_le hM
  have h₁ := mul_le_mul_of_nonneg_left hbound he
  have h₂ := mul_le_mul_of_nonneg_left hdeg
    (show 0 ≤ a * (∑ i ∈ I, weight i) by positivity)
  linarith only [h₁,h₂]
end Iris71
end

/- IrisMoving -/
section
open Finset
namespace Iris71
def MovingAt (d : ℕ) (R v z a T : ℚ) : Prop :=
  ∃ t y : ℚ, 0 < t ∧ t ≤ 1 ∧ 0 ≤ y ∧
    R ≤ t * y ^ (d-1) ∧
    (max 0 (v-z-a*(1-t))) ^ 2 ≤ T ^ 2 * t * (t-y)
def Moving {m : ℚ} (L : Layers m) (d : ℕ) (z a T : ℚ) : Prop :=
  ∀ i < L.n, 0 < L.R i → MovingAt d (L.R i) (L.level i) z a T
def GoodDim (d : ℕ) : Prop := d = 3 ∨ d = 4
variable {R v z a T t y k u ρ h : ℚ} {d : ℕ}
theorem Residual3.moving (P : Residual3 R) (hR : 0 < R)
    (hcost : (max 0 (v-z-a*(1-P.r₁))) ^ 2 ≤ T ^ 2 * (P.r₁ ^ 2 - P.r₂)) :
    MovingAt 3 R v z a T := by
  have ht := P.pos₁ hR
  have hy := P.pos₂ hR
  refine ⟨P.r₁, P.r₂/P.r₁, ht, P.bound, by positivity, ?_, ?_⟩
  · norm_num
    field_simp
    linarith only [P.rank₂ hR]
  · apply hcost.trans_eq
    field_simp
theorem Residual4.moving (P : Residual4 R) (hR : 0 < R)
    (hcost : (max 0 (v-z-a*(1-P.r₁))) ^ 2 ≤ T ^ 2 * (P.r₁ ^ 2 - P.r₂)) :
    MovingAt 4 R v z a T := by
  have ht := P.toResidual3.pos₁ hR
  have hy := P.toResidual3.pos₂ hR
  refine ⟨P.r₁, P.r₂/P.r₁, ht, P.bound, by positivity, ?_, ?_⟩
  · norm_num
    field_simp
    linarith only [P.rank₂ hR]
  · apply hcost.trans_eq
    field_simp
theorem MovingAt.mono {a' T' : ℚ} (H : MovingAt d R v z a T)
    (ha : a ≤ a') (hT : 0 < T) (hT' : T ≤ T') : MovingAt d R v z a' T' := by
  obtain ⟨t,y,ht,ht',hy,hr,h⟩ := H
  refine ⟨t,y,ht,ht',hy,hr,?_⟩
  have hty := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h)
    (show 0 < T ^ 2 * t by positivity)
  have hsub := sub_nonneg.mpr ht'
  calc
    _ ≤ (max 0 (v-z-a*(1-t))) ^ 2 := by gcongr
    _ ≤ T ^ 2 * t * (t-y) := h
    _ ≤ _ := by gcongr
theorem GoodDim.agm (hd : GoodDim d) {x : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : k ^ d ≤ x * y ^ (d-1)) :
    (d : ℚ) * k ≤ x + ((d : ℚ)-1) * y := by
  rcases hd with rfl|rfl
  · norm_num at hk ⊢
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) (by positivity)
    have A := mul_nonneg (sq_nonneg (x - y)) (show 0 ≤ x + 8 * y by positivity)
    linarith only [A,hk]
  · norm_num at hk ⊢
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ (0 : ℕ)) (by positivity)
    have A := mul_nonneg (sq_nonneg (x - y))
      (show 0 ≤ x ^ 2 + 14 * x * y + 81 * y ^ 2 by positivity)
    linarith only [A,hk]
structure Tangent (d : ℕ) (a T ρ h u k : ℚ) : Prop where
  pos : 0 < u
  unit : u ≤ 1
  power : k ^ d ≤ ρ * (1-u^2)
  line : 2 * ((d : ℚ)-1) * u * a +
    max 0 (T * (d + ((d : ℚ)-2)*u^2) - 2*((d : ℚ)-1)*u*a)
      ≤ 2 * ((d : ℚ)-1) * u * h + d * T * k
theorem tangent_quad (ht : 0 < t) (hT : 0 < T) (hu : 0 < u)
    (hcost : (max 0 (v-z-a*(1-t))) ^ 2 ≤ T ^ 2 * t * (t-y)) :
    2*u*(v-z-a*(1-t)) ≤ T*(t+t*u^2-y) := by
  let D := max 0 (v-z-a*(1-t))
  have hD : v-z-a*(1-t) ≤ D := le_max_right _ _
  apply le_trans (mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*u by positivity))
  apply le_of_mul_le_mul_left _ (mul_pos hT ht)
  change D ^ 2 ≤ _ at hcost
  linarith only [sq_nonneg (D - T*t*u), hcost]
theorem MovingAt.height (H : MovingAt d R v z a T) (hd : GoodDim d)
    (hT : 0 < T) (hR : ρ < R) (hc : Tangent d a T ρ h u k) :
    v ≤ z + h := by
  obtain ⟨t,y,ht,ht',hy,hr,hcost⟩ := H
  have hd' : 0 < (d : ℚ) - 1 := by rcases hd with rfl|rfl <;> norm_num
  have hu := hc.pos
  have hunit : 0 ≤ 1 - u^2 := by nlinarith only [hu, hc.unit]
  have hk : k^d ≤ (t * (1-u^2)) * y^(d-1) := by
    calc
      k^d ≤ ρ * (1-u^2) := hc.power
      _ ≤ (t * y^(d-1)) * (1-u^2) :=
        mul_le_mul_of_nonneg_right (hR.le.trans hr) hunit
      _ = _ := by ring
  have ham := mul_le_mul_of_nonneg_left (hd.agm (mul_nonneg ht.le hunit) hy hk) hT.le
  have hq := mul_le_mul_of_nonneg_left (tangent_quad ht hT hu hcost) hd'.le
  let B := T * (d + ((d : ℚ)-2)*u^2) - 2*((d : ℚ)-1)*u*a
  have hB : B * t ≤ max 0 B :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 B) ht.le).trans
      (mul_le_of_le_one_right (le_max_left _ _) ht')
  unfold B at hB
  apply le_of_mul_le_mul_left _ (show 0 < 2 * ((d : ℚ)-1) * u by positivity)
  linarith only [ham,hq,hB,hc.line]
theorem Moving.width {m : ℚ} {L : Layers m} (H : Moving L d z a T)
    (hd : GoodDim d) (hT : 0 < T) (hρ : 0 ≤ ρ) (hzh : 0 ≤ z + h)
    (hc : Tangent d a T ρ h u k) : L.Width ρ (z + h) :=
  ⟨hzh, fun i hi hR => (H i hi (hρ.trans_lt hR)).height hd hT hR hc⟩
end Iris71
end

/- IrisMotion -/
section
open Finset
namespace Iris71
structure Motion where
  dim : ℕ
  E : ℚ
  V : ℚ
  «Y» : ℚ
  C : ℚ
  L : ℚ
  A : ℚ
  f : ℚ
  good : GoodDim dim
  heavy : 1 < E
  volume : 0 < V
  degree : 0 < «Y»
  constant : 0 < C
  rate : 0 < f
structure MotionRate (P : Motion) (W a T : ℚ) : Prop where
  weight : 0 < W
  coefficient : 0 < a
  scale : 0 < T
  second : P.E*P.V ≤ T^2*W
  moving : FactorRate P.E (W/(P.V*P.Y^2)) (a*P.Y)
  fixed : StaticRate P.C P.L P.A P.f W a
structure Profile (d : ℕ) (R r₁ r₂ : ℚ) : Prop where
  pos : 0 < r₁
  unit : r₁ ≤ 1
  nonneg : 0 ≤ r₂
  hodge : r₂ ≤ r₁^2
  rank : R ≤ r₁ * (r₂/r₁)^(d-1)
theorem Residual3.profile {R : ℚ} (P : Residual3 R) (hR : 0 < R) :
    Profile 3 R P.r₁ P.r₂ := by
  have h := P.pos₁ hR
  refine ⟨h,P.bound,(P.pos₂ hR).le,P.hodge₁,?_⟩
  norm_num
  field_simp
  linarith only [P.rank₂ hR]
theorem Residual4.profile {R : ℚ} (P : Residual4 R) (hR : 0 < R) :
    Profile 4 R P.r₁ P.r₂ := by
  have h := P.toResidual3.pos₁ hR
  refine ⟨h,P.bound,(P.toResidual3.pos₂ hR).le,P.hodge₁,?_⟩
  norm_num
  field_simp
  linarith only [P.rank₂ hR]
namespace Motion
variable {ι κ : Type*}
def Factor (P : Motion) (I : Finset ι) (weight N order : ι → ℚ) (y : ℚ) : Prop :=
  (0 ≤ y ∧ ∀ i ∈ I, order i ≤ 0) ∨
  (∃ cost, FactorBill I weight order cost P.E P.V y P.Y) ∨
  (∃ J ⊆ I, ∃ D : ℚ, 0 ≤ D ∧
    (D < P.L → (∑ i ∈ J, N i) ≤ P.A*D^3) ∧
    P.E*D ≤ P.C*y ∧ (∑ i ∈ I, weight i*order i) ≤ P.E * ∑ i ∈ J, weight i)
def Layer (κ : Type*) (P : Motion) (I : Finset ι) (weight t N : ι → ℚ) (R v : ℚ) : Prop :=
  ∃ r₁ r₂, Profile P.dim R r₁ r₂ ∧
  ∃ (K : Finset κ) (mult y : κ → ℚ) (order : κ → ι → ℚ),
    (∀ j ∈ K, 0 ≤ mult j ∧ P.Factor I weight N (order j) (y j)) ∧
    (∑ j ∈ K, mult j * y j) ≤ 1-r₁ ∧
    (∑ i ∈ I, weight i * (max 0 (v - t i - ∑ j ∈ K, mult j * order j i))^2)
      ≤ P.E*P.V*(r₁^2-r₂)
variable {P : Motion} {I : Finset ι} {weight t N order : ι → ℚ} {y W a T : ℚ}
theorem Factor.bound (F : P.Factor I weight N order y) (H : MotionRate P W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (∑ i ∈ I, weight i * order i) ≤ (∑ i ∈ I, weight i) * (a*y) := by
  rcases F with ⟨hy,ho⟩|⟨cost,hc⟩|⟨J,hJ,D,hD,hc,hd,ho⟩
  · exact (sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (ho i hi)).trans
      (mul_nonneg (H.weight.le.trans hm) (mul_nonneg H.coefficient.le hy))
  · exact hc.bound P.heavy P.volume P.degree H.weight hw hm H.moving
  · exact H.fixed.group P.constant P.rate H.coefficient (by linarith only [P.heavy])
      hD H.weight hm hw hJ (fun i hi => hprice i (hJ hi)) hc hd ho
theorem sum_order {K : Finset κ} {mult deg : κ → ℚ} {ord : κ → ι → ℚ}
    {x : ℚ} (H : MotionRate P W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i)
    (hfactor : ∀ j ∈ K, 0 ≤ mult j ∧ P.Factor I weight N (ord j) (deg j))
    (hdegree : (∑ j ∈ K, mult j * deg j) ≤ x) :
    (∑ i ∈ I, weight i * ∑ j ∈ K, mult j * ord j i) ≤
      (∑ i ∈ I, weight i) * (a*x) := by
  calc
    _ = ∑ j ∈ K, mult j * ∑ i ∈ I, weight i * ord j i := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by ring))
    _ ≤ ∑ j ∈ K, mult j * ((∑ i ∈ I, weight i) * (a*deg j)) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        ((hfactor j hj).2.bound H hw hm hprice) (hfactor j hj).1
    _ = (∑ i ∈ I, weight i) * (a * ∑ j ∈ K, mult j * deg j) := by
      rw [mul_sum K, mul_sum K]
      exact sum_congr rfl (fun j _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdegree H.coefficient.le) (H.weight.le.trans hm)
theorem Layer.moving {R v : ℚ} (F : Layer κ P I weight t N R v)
    (H : MotionRate P W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    MovingAt P.dim R v (mean I weight t) a T := by
  obtain ⟨r₁,r₂,hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩ := F
  let loss := fun i => ∑ j ∈ K, mult j * ord j i
  let z := mean I weight t + a*(1-r₁)
  have hM := H.weight.trans_le hm
  have hStatic := sum_order H hw hm hprice hfactor hdegree
  have hz : (∑ i ∈ I, weight i*(t i + loss i)) ≤ (∑ i ∈ I, weight i)*z := by
    unfold z
    simp only [mul_add, sum_add_distrib, mean_mul hM]
    exact add_le_add_right hStatic _
  have hJ := two_cut_jensen (v := v) (d := v) le_rfl hw hz
  simp only [← sq, ← sub_sub, loss] at hJ
  have ht := hp.pos
  refine ⟨r₁,r₂/r₁,ht,hp.unit,div_nonneg hp.nonneg ht.le,hp.rank,?_⟩
  have hcost := hJ.trans hbill
  have hT := H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hT' := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
  apply le_of_mul_le_mul_left _ hM
  unfold z at hcost
  rw [← sub_sub] at hcost
  apply (hcost.trans hT').trans_eq
  field_simp
end Motion
end Iris71
end

/- IrisCoarse -/
section
open Finset
namespace Iris71
def CoarseAt (R u s r T : ℚ) : Prop :=
  ∃ P : Residual4 R,
    max 0 (u-r) * max 0 (min u s-r) ≤ T ^ 2 *
      (if u ≤ s then P.r₁ - P.r₂ else (1-P.r₁)+(s/u)*(P.r₁-P.r₂))
def Coarse {m : ℚ} (L : Layers m) (T₀ s z T : ℚ) : Prop :=
  ∀ i < L.n, 0 < L.R i → T₀ < L.level i →
    CoarseAt (L.R i) (L.level i - T₀) s (z - T₀) T
structure CoarseCheck (T s r ρ x w c : ℚ) : Prop where
  range : r ≤ x
  root₄ : w ^ 4 ≤ ρ
  root₃ : c ^ 3 ≤ ρ
  lo₄ : 0 ≤ w
  hi₄ : w ≤ 1
  hi₃ : c ≤ 1
  pre : x < s → T ^ 2 * (1-c) ≤ (x-r)^2
  post : T ^ 2 * ((1-w) * (1+s/max x s*w)) ≤ (max x s-r) * (s-r)
variable {m : ℚ} {L : Layers m} {R u s r r₀ T w c x ρ z z₀ T₀ : ℚ}
theorem CoarseAt.le (H : CoarseAt R u s r T) (hs : 0 < s) (hr : r ≤ r₀)
    (hr₀ : r₀ < s) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hc : CoarseCheck T s r₀ ρ x w c) : u ≤ x := by
  by_contra! hxu
  obtain ⟨P,hP⟩ := H
  have hxr := hc.range
  have hru := hxr.trans_lt hxu
  have hr' := hr.trans_lt hru
  have hrs := hr.trans_lt hr₀
  have h := sub_nonneg.mpr hxr
  rw [max_eq_right (sub_nonneg.mpr hr'.le),
    max_eq_right (sub_nonneg.mpr (le_min hr'.le hrs.le))] at hP
  by_cases hu : u ≤ s
  · rw [min_eq_left hu, ite_eq_left hu, ← sq] at hP
    have hP' := hP.trans (mul_le_mul_of_nonneg_left
      (P.coarse_pre_le hρ hR hc.root₃ hc.hi₃) (sq_nonneg _))
    apply (hP'.trans (hc.pre (hxu.trans_le hu))).not_gt
    exact pow_lt_pow_left₀ (by linarith only [hr,hxu]) h (by decide : 2 ≠ (0 : ℕ))
  · have hsu := lt_of_not_ge hu
    have hu' := hs.trans hsu
    rw [min_eq_right hsu.le, ite_eq_right hu] at hP
    have ha : 0 ≤ s/u := by positivity
    have ha' : s/u ≤ 1 := (div_le_one hu').mpr hsu.le
    have hP' := hP.trans (mul_le_mul_of_nonneg_left
      (P.coarse_post_le (hρ.trans_lt hR) hc.lo₄ (hc.root₄.trans hR.le) ha ha')
      (sq_nonneg _))
    have hmax := max_lt hxu hsu
    have hsmax := hs.trans_le (le_max_right x s)
    have H : T ^ 2 * ((1-w)*(1+s/u*w)) ≤ T ^ 2 * ((1-w)*(1+s/max x s*w)) := by
      have hw := hc.lo₄
      have hw' := sub_nonneg.mpr hc.hi₄
      gcongr
    apply (hP'.trans (H.trans hc.post)).not_gt
    have h₁ : max x s - r₀ < u - r := by linarith only [hmax, hr]
    have h₂ : s-r₀ ≤ s-r := by linarith only [hr]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₁ h₂
      (sub_nonneg.mpr (hr₀.le.trans (le_max_right _ _))) (sub_pos.mpr hrs)
theorem Coarse.width (H : Coarse L T₀ s z T) (hs : 0 < s)
    (hT₀ : 0 ≤ T₀) (hz₀ : T₀ ≤ z₀) (hz : z ≤ z₀) (hzs : z₀-T₀ < s) (hρ : 0 ≤ ρ)
    (hc : CoarseCheck T s (z₀-T₀) ρ x w c) : L.Width ρ (T₀+x) := by
  have h := hc.range
  refine ⟨by linarith, fun i hi hR => ?_⟩
  by_cases hT : T₀ < L.level i
  · have hu := (H i hi (hρ.trans_lt hR) hT).le hs
      (sub_le_sub_right hz T₀) hzs hρ hR hc
    linarith only [hu]
  · linarith
theorem Coarse.mean_lt {N : ℕ} {«X» x w c : ℕ → ℚ}
    (H : Coarse L T₀ s z T) (hs : 0 < s)
    (hT₀ : 0 ≤ T₀) (hz₀ : T₀ ≤ z₀) (hzs : z₀-T₀ < s)
    (hN : 0 < N) (hX : ∀ j < N, L.RelaxedWidth N (strip N j) («X» j))
    (hc : ∀ j < N, CoarseCheck T s (z₀-T₀) (strip N j) (x j) (w j) (c j))
    (htest : ∑ j ∈ range N, min («X» j) (T₀+x j) < (N : ℚ)*m) :
    z₀ < z := by
  by_contra! hz
  exact htest.not_ge (L.integrate_min (y := fun j => T₀ + x j) hN hX
    fun j hj => H.width hs hT₀ hz₀ hz hzs (strip_nonneg N j) (hc j hj))
def parentDebit {ι : Type*} (I : Finset ι) (weight t : ι → ℚ) (v T₁ : ℚ) : ℚ :=
  ∑ i ∈ I, weight i * (max 0 (v-t i) * max 0 (min v T₁ - t i))
theorem coarse_of_debit {ι : Type*} {I : Finset ι} {weight t : ι → ℚ} {S : ℚ}
    (hs : 0 < s) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (hp : 0 < ∑ i ∈ I, weight i)
    (hT : S ≤ T ^ 2 * ∑ i ∈ I, weight i)
    (H : ∀ i < L.n, 0 < L.R i → T₀ < L.level i →
      ∃ P : Residual4 (L.R i), let u := L.level i - T₀
        parentDebit I weight t (L.level i) (T₀+s) ≤ S *
          (if u ≤ s then P.r₁ - P.r₂ else (1-P.r₁)+(s/u)*(P.r₁-P.r₂))) :
    Coarse L T₀ s (mean I weight t) T := by
  intro i hi hr ht
  obtain ⟨P,hP⟩ := H i hi hr ht
  let u := L.level i - T₀
  let r := mean I weight t - T₀
  let A := if u ≤ s then P.r₁ - P.r₂ else (1-P.r₁)+(s/u)*(P.r₁-P.r₂)
  have hu : 0 < u := sub_pos.mpr ht
  have hA : 0 ≤ A := by
    have h₂ := sub_nonneg.mpr P.step₂
    have h₁ := sub_nonneg.mpr P.bound
    unfold A
    split <;> positivity
  have hJ := two_cut_jensen (v := L.level i) (d := min (L.level i) (T₀+s))
    (t := t) (min_le_left _ _) hw (mean_mul hp (t := t)).symm.le
  have hEq : u-r = L.level i - mean I weight t := by unfold u r; ring
  have hMin : min u s-r = min (L.level i) (T₀+s) - mean I weight t := by
    unfold u r
    rw [sub_sub_eq_add_sub, ← min_add_add_right]
    ring_nf
  refine ⟨P,?_⟩
  change max 0 (u-r)*max 0 (min u s-r) ≤ T^2 * A
  rw [hEq,hMin]
  apply le_of_mul_le_mul_left _ hp
  exact ((hJ.trans hP).trans (mul_le_mul_of_nonneg_right hT hA)).trans_eq (by ring)
end Iris71
end

/- IrisEnvelope -/
section
open Finset
namespace Iris71
variable {ι κ : Type*} {I : Finset ι} {weight t N : ι → ℚ}
variable {n : ℕ} {x : ℕ → ℚ} {m T₀ TE s S W z₀ : ℚ} {L : Layers m} {P : Motion}
structure WidthGrid (L : Layers m) (n : ℕ) (x : ℕ → ℚ) : Prop where
  pos : 0 < n
  bound : ∀ j < n, L.RelaxedWidth n (strip n j) (x j)
theorem WidthGrid.free (L : Layers m) (hn : 0 < n)
    (hx : ∀ j < n, 0 ≤ x j ∧ (n : ℚ)*m ≤ x j) :
    WidthGrid L n x :=
  ⟨hn, fun j hj => ⟨(hx j hj).1, Or.inl (hx j hj).2⟩⟩
theorem WidthGrid.pressure {q b Q : ℚ} {w z : ℕ → ℚ} (h : Pressure L T₀ s b Q)
    (hT₀ : 0 ≤ T₀) (hs : 0 < s) (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hn : 0 < n)
    (hcheck : ∀ j < n, PressureCheck q s b (strip n j) (x j-T₀) (w j) (z j)) :
    WidthGrid L n x := by
  refine ⟨hn, fun j hj => ?_⟩
  have H := h.width hT₀ hs hb hq hQ (strip_nonneg n j) (hcheck j hj)
  rw [add_sub_cancel] at H
  exact Layers.Width.relax L H
structure Motion.Source (κ : Type*) (P : Motion) (L : Layers m) (I : Finset ι)
    (weight t N : ι → ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ weight i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, P.f * weight i ≤ N i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, weight i) → ∀ i < L.n, 0 < L.R i →
    Motion.Layer κ P J weight t N (L.R i) (L.level i)
def Motion.Test (P : Motion) (m : ℚ) (n : ℕ) (x : ℕ → ℚ) (W z₀ : ℚ) : Prop :=
  ∃ (a T : ℚ) (h u k : ℕ → ℚ) (B : ℕ → Bool),
    MotionRate P W a T ∧
    (∀ j < n, 0 ≤ h j ∧ Tangent P.dim a T (strip n j) (h j) (u j) (k j)) ∧
    (∃ j < n, B j = true) ∧
    (∑ j ∈ range n, (if B j then z₀+h j else x j)) ≤ (n : ℚ)*m
theorem Motion.Source.atMass (H : Motion.Source κ P L I weight t N)
    (G : WidthGrid L n x) (hc : P.Test m n x W z₀) :
    AtMass I weight t W z₀ := by
  obtain ⟨a,T,h,u,k,B,hr,hk,hB,hS⟩ := hc
  intro J hJ hp hm
  have hw := fun i hi => H.nonneg i (hJ hi)
  have ht := fun i hi => H.time i (hJ hi)
  have hz := le_mean hw ht hp
  have Hm : Moving L P.dim (mean J weight t) a T :=
    fun i hi hiR => (H.layer J hJ hp i hi hiR).moving hr hw hm
      (fun j hj => H.price j (hJ hj))
  exact L.mean_lower G.pos G.bound (fun j hj =>
    Hm.width P.good hr.scale (strip_nonneg n j) (add_nonneg hz (hk j hj).1)
      (hk j hj).2) hB hS
structure CoarseSource (L : Layers m) (T₀ s S : ℚ) (I : Finset ι) (weight t : ι → ℚ) :
    Prop where
  nonneg : ∀ i ∈ I, 0 ≤ weight i
  start : 0 ≤ T₀
  gap : 0 < s
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, weight i) → ∀ i < L.n, 0 < L.R i →
    T₀ < L.level i →
    ∃ P : Residual4 (L.R i), let u := L.level i - T₀
      parentDebit J weight t (L.level i) (T₀+s) ≤ S *
        (if u ≤ s then P.r₁ - P.r₂ else (1-P.r₁)+(s/u)*(P.r₁-P.r₂))
def CoarseTest (m T₀ s S : ℚ) (n : ℕ) (x : ℕ → ℚ) (W z₀ : ℚ) : Prop :=
  ∃ (T : ℚ) (y w c : ℕ → ℚ), T₀ ≤ z₀ ∧ z₀-T₀ < s ∧ S ≤ T^2*W ∧
    (∀ j < n, CoarseCheck T s (z₀-T₀) (strip n j) (y j) (w j) (c j)) ∧
    (∑ j ∈ range n, min (x j) (T₀+y j)) < (n : ℚ)*m
theorem CoarseSource.atMass (H : CoarseSource L T₀ s S I weight t)
    (G : WidthGrid L n x) (hc : CoarseTest m T₀ s S n x W z₀) :
    AtMass I weight t W z₀ := by
  obtain ⟨T,y,w,c,hz,hzs,hT,hy,hS⟩ := hc
  intro J hJ hp hm
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have Hc := coarse_of_debit H.gap (fun i hi => H.nonneg i (hJ hi)) hp hT'
    (H.layer J hJ hp)
  exact (Hc.mean_lt H.gap H.start hz hzs G.pos G.bound hy hS).le
theorem grid_of_tests {n : ℕ} {mass lower : ℕ → ℚ} {Test : ℚ → ℚ → Prop}
    (H : Mass I weight t T₀ TE) (h0 : lower 0 ≤ T₀) (hEnd : TE < lower (n+1))
    (htest : ∀ {u z}, Test u z → AtMass I weight t u z)
    (hrow : ∀ j ≤ n, lower (j+1) ≤ T₀ ∨
      (∃ k < j, mass k ≤ mass j ∧ lower (j+1) ≤ lower (k+1)) ∨
      Test (mass j) (lower (j+1))) :
    Grid I weight t T₀ TE n mass lower := by
  refine ⟨h0,hEnd,?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases hrow j hj with h|⟨k,hk,hw,hl⟩|h
    · intro J hJ hp _
      have HJ := H.subset hJ
      exact h.trans (le_mean HJ.nonneg HJ.lo hp)
    · exact (ih k hk (hk.le.trans hj)).mono hw hl
    · exact htest h
end Iris71
end

/- IrisKernel -/
section
open Finset
namespace Iris71.Certificate
def sumN (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i a => a + f i) n
def allN (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i a => a && f i) n
-- [ag1 esp_quinticrows_nat: entry]
def entry (bits packet i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight packet (Nat.mul i bits)) (Nat.sub (Nat.shiftLeft 1 bits) 1)
theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl
theorem allN_eq {n : ℕ} {f : ℕ → Bool} :
    allN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    change (allN n f && f n) = true ↔ _
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,h'⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
      · exact h _ hlt
      · exact h'
    · intro h
      exact ⟨fun i hi => h _ (Nat.lt_succ_of_lt hi), h _ (Nat.lt_succ_self _)⟩
def rat (s y : ℕ) : ℚ := (y : ℚ) / s
theorem rat_nonneg (s y : ℕ) : 0 ≤ rat s y := by unfold rat; positivity
theorem rat_le {s y z : ℕ} (hs : 0 < s) : rat s y ≤ rat s z ↔ y ≤ z := by
  have h : 0 < (s : ℚ) := by exact_mod_cast hs
  simp [rat, div_le_div_iff_of_pos_right h]
theorem rat_add (s y z : ℕ) : rat s (y+z) = rat s y + rat s z := by
  simp [rat, add_div]
theorem rat_mul (s t y z : ℕ) : rat (s*t) (y*z) = rat s y * rat t z := by
  simp [rat, mul_div_mul_comm]
theorem rat_sum (s n : ℕ) (f : ℕ → ℕ) :
    rat s (sumN n f) = ∑ j ∈ range n, rat s (f j) := by
  simp only [rat, sumN_eq, Nat.cast_sum, div_eq_mul_inv, sum_mul]
end Iris71.Certificate
end
