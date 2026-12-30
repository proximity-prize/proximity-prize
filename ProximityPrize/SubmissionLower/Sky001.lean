import ProximityPrize.SubmissionLower.Tiny7101

set_option linter.all false
set_option Elab.async false

section UnitSky001
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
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
  gain : ℚ := 1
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
end UnitSky001

section UnitSky002
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- IrisDualScale -/
section
namespace Iris71.Dual
def unit : ℕ := 100000000
def val (x : ℕ) : ℚ := Certificate.rat unit x
def times (x y : ℕ) := x*y/unit
def «over» (x y : ℕ) := x*unit/y
def timesUp (x y : ℕ) := times x y+1
def overUp (x y : ℕ) := «over» x y+1
theorem unit_pos : 0 < unit := by decide
theorem unit_q : 0 < (unit : ℚ) := by exact_mod_cast unit_pos
theorem val_nn (x : ℕ) : 0 ≤ val x := Certificate.rat_nonneg _ _
theorem val_pos {x : ℕ} (h : 0 < x) : 0 < val x := by
  exact div_pos (by exact_mod_cast h) unit_q
@[simp] theorem val_zero : val 0 = 0 := by simp [val,Certificate.rat]
@[simp] theorem val_unit : val unit = 1 := div_self unit_q.ne'
theorem val_le {x y : ℕ} : val x ≤ val y ↔ x ≤ y := Certificate.rat_le unit_pos
theorem val_add (x y : ℕ) : val (x+y) = val x + val y := Certificate.rat_add _ _ _
theorem val_sub {x y : ℕ} (h : y ≤ x) : val (x-y) = val x - val y := by
  unfold val Certificate.rat
  rw [Nat.cast_sub h,sub_div]
theorem val_max (x y : ℕ) : val (max x y) = max (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (val_le.mpr h)]
  · rw [max_eq_left h,max_eq_left (val_le.mpr h)]
theorem val_min (x y : ℕ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (val_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (val_le.mpr h)]
theorem val_ramp (x y : ℕ) : val (x-y) = max 0 (val x-val y) := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,val_zero,max_eq_left (sub_nonpos.mpr (val_le.mpr h))]
  · rw [val_sub h,max_eq_right (sub_nonneg.mpr (val_le.mpr h))]
theorem val_scale (n x : ℕ) : val (n*x) = n*val x := by
  unfold val Certificate.rat
  rw [Nat.cast_mul,mul_div_assoc]
theorem val_whole (n : ℕ) : val (n*unit) = n := by rw [val_scale,val_unit,mul_one]
theorem times_le (x y : ℕ) : val (times x y) ≤ val x*val y := by
  have h : ((x*y/unit : ℕ) : ℚ)*unit ≤ x*(y : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (x*y) unit
  have hu := unit_q
  unfold val Certificate.rat times
  field_simp
  linarith only [h]
theorem le_timesUp (x y : ℕ) : val x*val y ≤ val (timesUp x y) := by
  have h : x*(y : ℚ) ≤ ((x*y/unit+1 : ℕ) : ℚ)*unit := by
    exact_mod_cast (Nat.lt_mul_div_succ (x*y) unit_pos).le.trans_eq (mul_comm _ _)
  have hu := unit_q
  unfold val Certificate.rat timesUp times
  field_simp
  linarith only [h]
theorem over_le (x y : ℕ) : val («over» x y)*val y ≤ val x := by
  have h : ((x*unit/y : ℕ) : ℚ)*y ≤ x*(unit : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (x*unit) y
  have hu := unit_q
  unfold val Certificate.rat «over»
  field_simp
  linarith only [h]
theorem le_overUp (x : ℕ) {y : ℕ} (hy : 0 < y) : val x ≤ val (overUp x y)*val y := by
  have h : x*(unit : ℚ) ≤ ((x*unit/y+1 : ℕ) : ℚ)*y := by
    exact_mod_cast (Nat.lt_mul_div_succ (x*unit) hy).le.trans_eq (mul_comm _ _)
  have hu := unit_q
  unfold val Certificate.rat overUp «over»
  field_simp
  linarith only [h]
theorem over_div (x : ℕ) {y : ℕ} (hy : 0 < y) : val («over» x y) ≤ val x / val y :=
  (le_div_iff₀ (val_pos hy)).mpr (over_le _ _)
theorem div_over (x : ℕ) {y : ℕ} (hy : 0 < y) : val x / val y ≤ val (overUp x y) :=
  (div_le_iff₀ (val_pos hy)).mpr (le_overUp _ hy)
theorem val_half (x : ℕ) : val (x/2) ≤ val x/2 := by
  have hh := val_le.mpr (Nat.div_mul_le_self x 2)
  rw [mul_comm,val_scale] at hh
  norm_num at hh
  linarith only [hh]
end Iris71.Dual
end

/- IrisSlices -/
section
open Finset
namespace Iris71
namespace Layers
variable {m : ℚ}
def count (L : Layers m) (n j : ℕ) : ℚ :=
  (∑ i ∈ range L.n, (if strip n j < L.R i then (1 : ℚ) else 0)) / L.scale
def density (L : Layers m) (n j : ℕ) : ℚ :=
  min ((n : ℚ) * m) (L.count n j)
theorem count_bound (L : Layers m) {n j : ℕ} {x : ℚ} (hx : L.Width (strip n j) x) :
    L.count n j ≤ x :=
  (div_le_iff₀ L.pos).mpr (strip_upper L.pos hx.1 hx.2)
theorem density_le (L : Layers m) {n j : ℕ} {x : ℚ} (hx : L.Width (strip n j) x) :
    L.density n j ≤ x :=
  (min_le_right _ _).trans (L.count_bound hx)
theorem density_relaxed (L : Layers m) {n j : ℕ} {x : ℚ}
    (hx : L.RelaxedWidth n (strip n j) x) : L.density n j ≤ x := by
  rcases hx.2 with h|h
  · exact (min_le_left _ _).trans h
  · exact L.density_le h
theorem integrate_density (L : Layers m) (hm : 0 ≤ m) {n : ℕ} (hn : 0 < n) :
    (n : ℚ) * m ≤ ∑ j ∈ range n, L.density n j := by
  have hc : ∀ j, 0 ≤ L.count n j := by
    intro j
    exact div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) L.pos.le
  by_cases h : ∀ j < n, L.count n j ≤ (n : ℚ) * m
  · have heq : ∑ j ∈ range n, L.density n j = ∑ j ∈ range n, L.count n j :=
      sum_congr rfl fun j hj => min_eq_right (h j (mem_range.mp hj))
    rw [heq]
    apply le_of_mul_le_mul_right _ L.pos
    calc
      (n : ℚ) * m * L.scale = n * (m * L.scale) := by ring
      _ ≤ n * ∑ i ∈ range L.n, L.R i :=
        mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg n)
      _ = ∑ i ∈ range L.n, (n : ℚ)*L.R i := by rw [mul_sum]
      _ ≤ ∑ i ∈ range L.n, ∑ j ∈ range n,
          (if strip n j < L.R i then (1 : ℚ) else 0) :=
        sum_le_sum fun i hi => strips_lower hn (L.upper i (mem_range.mp hi))
      _ = ∑ j ∈ range n, ∑ i ∈ range L.n,
          (if strip n j < L.R i then (1 : ℚ) else 0) := sum_comm
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => (div_mul_cancel₀ _ L.pos.ne').symm
  · push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    have hnon : ∀ i ∈ range n, 0 ≤ L.density n i :=
      fun i _ => le_min (by positivity) (hc i)
    apply le_trans _ (single_le_sum hnon (mem_range.mpr hj))
    exact le_min le_rfl hj'.le
end Layers
namespace Certificate
def segment (l r : ℕ) (f : ℕ → ℚ) : ℚ :=
  (∑ j ∈ range r, f j) - ∑ j ∈ range l, f j
variable {l r n : ℕ} {f g : ℕ → ℚ}
lemma segment_le (hlr : l ≤ r) (h : ∀ j, l ≤ j → j < r → f j ≤ g j) :
    segment l r f ≤ segment l r g := by
  induction r, hlr using Nat.le_induction with
  | base => simp [segment]
  | succ r hlr ih =>
    have hprev := ih (fun j hj hk => h j hj (Nat.lt_succ_of_lt hk))
    have hlast := h r hlr (Nat.lt_succ_self _)
    unfold segment at *
    rw [sum_range_succ, sum_range_succ]
    linarith only [hprev,hlast]
lemma segment_eq (hlr : l ≤ r) (h : ∀ j, l ≤ j → j < r → f j = g j) :
    segment l r f = segment l r g :=
  le_antisymm (segment_le hlr fun j hj hk => (h j hj hk).le)
    (segment_le hlr fun j hj hk => (h j hj hk).ge)
lemma segment_const (l r : ℕ) (a : ℚ) :
    segment l r (fun _ => a) = ((r : ℚ)-l)*a := by
  simp [segment, sub_mul]
lemma segment_add (l r : ℕ) (f g : ℕ → ℚ) :
    segment l r (fun j => f j + g j) = segment l r f + segment l r g := by
  simp only [segment,sum_add_distrib]
  ring
lemma segment_sub (l r : ℕ) (f g : ℕ → ℚ) :
    segment l r (fun j => f j - g j) = segment l r f - segment l r g := by
  simp only [segment,sum_sub_distrib]
  ring
lemma segment_mul (l r : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    segment l r (fun j => a * f j) = a * segment l r f := by
  simp only [segment, ← mul_sum, mul_sub]
lemma segment_div (l r : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    segment l r (fun j => f j / a) = segment l r f / a := by
  simp only [segment, div_eq_mul_inv, ← sum_mul, sub_mul]
def diff (p : ℕ → ℕ) (l r : ℕ) : ℕ := p r - p l
def cell (p : ℕ → ℕ) (i : ℕ) : ℕ := diff p i (i+1)
def monoN (n : ℕ) (p : ℕ → ℕ) : Bool := allN n fun i => decide (p i ≤ p (i+1))
theorem monoN.le {p : ℕ → ℕ} (h : monoN n p = true) (hlr : l ≤ r) (hr : r ≤ n) :
    p l ≤ p r := by
  induction r,hlr using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    exact (ih (Nat.le_of_succ_le hr)).trans
      (of_decide_eq_true (allN_eq.mp h r hr))
theorem segment_cells {p : ℕ → ℕ} (s : ℕ) (h : monoN n p = true) (hlr : l ≤ r)
    (hr : r ≤ n) : segment l r (fun i => rat s (cell p i)) = rat s (diff p l r) := by
  induction r,hlr using Nat.le_induction with
  | base => simp [segment,rat,diff]
  | succ r hlr ih =>
    have hprev := ih (Nat.le_of_succ_le hr)
    have h₁ := monoN.le h hlr (Nat.le_of_succ_le hr)
    have h₂ := monoN.le h (Nat.le_succ _) hr
    have hz : diff p l (r+1) = diff p l r + cell p r := by
      change p (r+1) - p l = p r - p l + (p (r+1) - p r)
      have h₂x27 : p r ≤ p (r+1) := h₂
      omega
    rw [hz,rat_add,←hprev]
    unfold segment
    rw [sum_range_succ]
    ring
end Certificate
end Iris71
end

/- IrisRuns -/
section
open Finset
namespace Iris71.Certificate
/- Store the 11-bit endpoint and 2-bit tag together for all runs, then the 35-bit arguments. A plan using no arguments needs only its header and endpoint table. -/
def blocks (p : ℕ) : ℕ := p % 16
def stop (p i : ℕ) : ℕ := if i = 0 then 0 else (p >>> (4 + (i-1)*13)) % 2048
def tag (p i : ℕ) : ℕ := (p >>> (15 + i*13)) % 4
def arg (p i : ℕ) : ℕ := (p >>> (4 + blocks p * 13 + i*35)) % (1 <<< 35)
-- [ag1 esp_quinticrows_nat: runCheck]
private def runCheckLoop (n lim : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (cost : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, l, _, _, acc => Nat.beq l n && Nat.ble (Nat.add acc 1) lim
  | rem + 1, l, hdr, args, acc =>
    let r := Nat.land hdr 2047
    let t := Nat.land (Nat.shiftRight hdr 11) 3
    let q := Nat.land args 34359738367
    Nat.ble (Nat.add l 1) r && Nat.ble r n && test l r t q &&
    runCheckLoop n lim test cost rem r (Nat.shiftRight hdr 13) (Nat.shiftRight args 35)
      (Nat.add acc (cost l r t q))

def runCheck (n m p : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (cost : ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  let bl := Nat.land p 15
  runCheckLoop n (Nat.mul n m) test cost bl 0
    (Nat.shiftRight p 4) (Nat.shiftRight p (Nat.add 4 (Nat.mul bl 13))) 0

theorem segments_telescope (p n : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range n, segment (stop p i) (stop p (i+1)) f) =
      ∑ j ∈ range (stop p n), f j := by
  induction n with
  | zero => simp [stop]
  | succ n ih => rw [sum_range_succ,ih,segment]; ring

private theorem runCheckLoop_sound {n lim s : ℕ} {test : ℕ → ℕ → ℕ → ℕ → Bool}
    {cost : ℕ → ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℚ} (hs : 0 < s)
    (hblock : ∀ l r t q, l < r → r ≤ n → test l r t q = true →
      segment l r f ≤ rat s (cost l r t q))
    (rem l hdr args acc : ℕ)
    (h : runCheckLoop n lim test cost rem l hdr args acc = true) :
    (∑ j ∈ range n, f j) - (∑ j ∈ range l, f j) + rat s acc < rat s lim := by
  induction rem generalizing l hdr args acc with
  | zero =>
    unfold runCheckLoop at h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    rcases h with ⟨rfl, hacc⟩
    rw [sub_self, zero_add]
    have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
    rw [rat, rat, div_lt_div_iff_of_pos_right hs']
    have hlt : acc < lim := by change acc + 1 ≤ lim at hacc; omega
    exact_mod_cast hlt
  | succ rem ih =>
    unfold runCheckLoop at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hlr, hrn⟩, htest⟩, hrec⟩
    have hlt : l < Nat.land hdr 2047 := by change l + 1 ≤ _ at hlr; omega
    have hih := ih _ _ _ _ hrec
    have hseg := hblock _ _ _ _ hlt hrn htest
    unfold segment at hseg
    have hadd : rat s (Nat.add acc (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367))) =
        rat s acc + rat s (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367)) :=
      rat_add s acc _
    rw [hadd] at hih
    linarith only [hih, hseg]

theorem runCheck.sound {n m p s : ℕ} {test : ℕ → ℕ → ℕ → ℕ → Bool}
    {cost : ℕ → ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℚ} (hs : 0 < s)
    (hblock : ∀ l r t q, l < r → r ≤ n → test l r t q = true →
      segment l r f ≤ rat s (cost l r t q))
    (h : runCheck n m p test cost = true) :
    ∑ j ∈ range n, f j < (n : ℚ) * rat s m := by
  unfold runCheck at h
  dsimp only at h
  have hres := runCheckLoop_sound hs hblock _ 0 _ _ 0 h
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, rat, Nat.cast_zero, zero_div, add_zero] at hres ⊢
  have hm : ((Nat.mul n m : ℕ) : ℚ) / (s : ℚ) = (n : ℚ) * ((m : ℚ) / (s : ℚ)) := by
    change ((n * m : ℕ) : ℚ) / (s : ℚ) = _
    rw [Nat.cast_mul, mul_div_assoc]
  rwa [hm] at hres
def ceiling (a b : ℕ) : ℕ := (a+b-1)/b
theorem ceiling_le {a b : ℕ} (hb : 0 < b) : (a : ℚ) ≤ (ceiling a b : ℚ)*b := by
  have h : a+b-1 < (ceiling a b+1)*b :=
    (Nat.div_lt_iff_lt_mul hb).mp (by unfold ceiling; omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  have hh : a ≤ ceiling a b*b := by omega
  exact_mod_cast hh
theorem rat_ceil {a b s : ℕ} (hb : 0 < b) :
    (a : ℚ) / b / s ≤ rat s (ceiling a b) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg s)
  exact (div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℚ))).mpr (ceiling_le hb)
end Iris71.Certificate
end

/- IrisRoots -/
section
open Finset
namespace Iris71.Certificate
variable {n s d i j : ℕ} {R P : ℕ → ℕ}
def rootsCheck (n s d : ℕ) (R P : ℕ → ℕ) : Bool :=
  monoN n R && monoN n P && allN n fun i =>
    let w := cell R i
    let u := cell P i
    decide (w ≤ s ∧ 0 < u ∧ u ≤ s ∧
      w^d * n ≤ i*s^d ∧ (s^2-u^2)^(d-1)*n ≤ i*(s^2)^(d-1) ∧
      (i+1 < n → w ≤ cell R (i+1) ∧ cell P (i+1) ≤ u))
structure Roots (n s d : ℕ) (R P : ℕ → ℕ) : Prop where
  count : 0 < n
  scale : 0 < s
  rp : monoN n R = true
  pp : monoN n P = true
  root : ∀ i < n, cell R i ≤ s ∧ rat s (cell R i)^d ≤ strip n i
  endpoint : ∀ i < n, 0 < cell P i ∧ cell P i ≤ s ∧
    (1 - rat s (cell P i)^2)^(d-1) ≤ strip n i
  order : ∀ i j, i ≤ j → j < n → cell R i ≤ cell R j ∧ cell P j ≤ cell P i
lemma pow_fraction {a b c : ℕ} (hn : 0 < n) (hs : 0 < b)
    (h : a^c*n ≤ i*b^c) : ((a : ℚ)/b)^c ≤ strip n i := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hs' : 0 < (b : ℚ) := by exact_mod_cast hs
  unfold strip
  rw [div_pow,div_le_div_iff₀ (pow_pos hs' _) hn']
  exact_mod_cast h
lemma rat_complement {a : ℕ} (hs : 0 < s) (ha : a ≤ s) :
    1 - rat s a ^ 2 = rat (s^2) (s^2-a^2) := by
  have h : a^2 ≤ s^2 := Nat.pow_le_pow_left ha _
  have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
  unfold rat
  rw [Nat.cast_sub h, Nat.cast_pow, Nat.cast_pow]
  field_simp
theorem rootsCheck.sound (hn : 0 < n) (hs : 0 < s) (h : rootsCheck n s d R P = true) :
    Roots n s d R P := by
  simp only [rootsCheck, Bool.and_eq_true, allN_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hr,hp⟩,h⟩ := h
  refine ⟨hn,hs,hr,hp,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,-,-,h₂,-⟩ := h i hi
    exact ⟨h₁,pow_fraction hn hs h₂⟩
  · intro i hi
    obtain ⟨-,h₁,h₂,-,h₃,-⟩ := h i hi
    refine ⟨h₁,h₂,?_⟩
    rw [rat_complement hs h₂]
    exact pow_fraction hn (pow_pos hs _) h₃
  · intro i j hij hj
    induction j,hij using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j _ ih =>
      have hj' := Nat.lt_of_succ_lt hj
      obtain ⟨hr,hp⟩ := ih hj'
      obtain ⟨-,-,-,-,-,ht⟩ := h j hj'
      exact ⟨hr.trans (ht hj).1,(ht hj).2.trans hp⟩
theorem Roots.rle (H : Roots n s d R P) (hi : i < n) : rat s (cell R i) ≤ 1 := by
  unfold rat
  exact (div_le_one (by exact_mod_cast H.scale : 0 < (s : ℚ))).mpr
    (by exact_mod_cast (H.root i hi).1)
theorem Roots.ple (H : Roots n s d R P) (hi : i < n) : rat s (cell P i) ≤ 1 := by
  unfold rat
  exact (div_le_one (by exact_mod_cast H.scale : 0 < (s : ℚ))).mpr
    (by exact_mod_cast (H.endpoint i hi).2.1)
theorem Roots.ppos (H : Roots n s d R P) (hi : i < n) : 0 < rat s (cell P i) :=
  div_pos (by exact_mod_cast (H.endpoint i hi).1) (by exact_mod_cast H.scale)
theorem Roots.monoR (H : Roots n s d R P) (hij : i ≤ j) (hj : j < n) :
    rat s (cell R i) ≤ rat s (cell R j) :=
  (rat_le H.scale).mpr (H.order i j hij hj).1
theorem Roots.antiP (H : Roots n s d R P) (hij : i ≤ j) (hj : j < n) :
    rat s (cell P j) ≤ rat s (cell P i) :=
  (rat_le H.scale).mpr (H.order i j hij hj).2
end Iris71.Certificate
end

/- IrisCheckPressure -/
section
set_option maxHeartbeats 800000
namespace Iris71.Certificate
open Residual4
variable {n S s b v r u w z i : ℕ}
def childCapN (s : ℕ) := min s 5322000
theorem capN_pos (hs : 0 < s) : 0 < childCapN s := lt_min hs (by decide)
def preTest (n S s b v r u z i : ℕ) : Prop :=
  r*childCapN s*S*(u*n*(S-z)+b*S*(n-i)) ≤ v*u^2*min u (childCapN s)*(u+b)*n
def postTest (S s b v r u w : ℕ) : Prop :=
  let D := u+b
  let f := w*(s+b)
  let g := w*(childCapN s+b)
  r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b)) ≤ v*s*u*S^2*D^3
instance : Decidable (preTest n S s b v r u z i) := by unfold preTest; infer_instance
instance : Decidable (postTest S s b v r u w) := by unfold postTest; infer_instance
theorem preTest.sound (hS : 0 < S) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hb : 0 < b) (hi : i < n) (hz : z ≤ S) (h : preTest n S s b v r u z i) :
    preUpper (rat S b / (rat S u + rat S b)) (rat S z) (strip n i) ≤
      rat r v * rat S u ^ 2 * rat S (min u (childCapN s)) / rat S (childCapN s) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hr' : 0 < (r : ℚ) := by exact_mod_cast hr
  have hs' : 0 < (childCapN s : ℚ) := by exact_mod_cast capN_pos hs
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  unfold preTest at h
  have ht : (r : ℚ)*childCapN s*S*((u : ℚ)*n*(S-(z : ℚ))+b*S*((n : ℚ)-i)) ≤
      v*(u : ℚ)^2*↑(min u (childCapN s))*(u+b)*n := by
    rw [← Nat.cast_sub hi.le, ← Nat.cast_sub hz]
    exact_mod_cast h
  unfold preUpper rat strip
  rw [← add_div]
  field_simp
  linarith only [ht]
theorem postTest.sound (hS : 0 < S) (hr : 0 < r) (hb : 0 < b) (hw : w ≤ S)
    (h : postTest S s b v r u w) :
    postUpper ((rat S s + rat S b)/(rat S u + rat S b))
      ((rat S (childCapN s) + rat S b)/(rat S u + rat S b))
      (rat S b/(rat S u + rat S b)) (rat S w) ≤
    rat r v * rat S u * rat S s := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hr' : 0 < (r : ℚ) := by exact_mod_cast hr
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  let D := u+b
  let f := w*(s+b)
  let g := w*(childCapN s+b)
  change r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b)) ≤ v*s*u*S^2*D^3 at h
  have ht : (r : ℚ)*(S-(w : ℚ))*(((S : ℚ)*D)^3+f*((S : ℚ)*D)^2+
      f*(g : ℚ)*((S : ℚ)*D+w*b)) ≤ v*s*u*(S : ℚ)^2*D^3 := by
    exact_mod_cast h
  unfold postUpper rat
  rw [← add_div, ← add_div, ← add_div]
  field_simp
  unfold f g D at ht
  push_cast at ht
  linarith only [ht]
def rankTest (n S : ℕ) («Z» : ℕ → ℕ) : Bool :=
  allN n fun i =>
    let z := «Z» i
    decide (z ≤ S ∧ i*S ≤ z*n ∧ z^3*n^2 ≤ i^2*S^3)
theorem rankTest.sound {«Z» : ℕ → ℕ} (hn : 0 < n) (hS : 0 < S)
    (h : rankTest n S «Z» = true) (hi : i < n) :
    «Z» i ≤ S ∧ strip n i ≤ rat S («Z» i) ∧ rat S («Z» i)^3 ≤ (strip n i)^2 := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hi' := allN_eq.mp h i hi
  simp only [decide_eq_true_eq] at hi'
  obtain ⟨h₁,h₂,h₃⟩ := hi'
  refine ⟨h₁,?_,?_⟩
  · apply (div_le_div_iff₀ hn' hS').mpr
    exact_mod_cast h₂
  · unfold rat strip
    rw [div_pow,div_pow,div_le_div_iff₀ (pow_pos hS' _) (pow_pos hn' _)]
    exact_mod_cast h₃
def pressureTable (n S T s b v r : ℕ) (R «Z» «X» : ℕ → ℕ) : Bool :=
  monoN n «X» && (decide (S = 100000000) && allN n fun i =>
    let x := cell «X» i
    let u := x-T
    decide (T ≤ x ∧ (u < s → preTest n S s b v r u («Z» i) i) ∧
      postTest S s b v r (max u s) (cell R i)))
theorem rat_sub {a b s : ℕ} (h : b ≤ a) : rat s (a-b) = rat s a - rat s b := by
  unfold rat
  rw [Nat.cast_sub h,sub_div]
theorem rat_one {a : ℕ} (hS : 0 < S) (ha : a ≤ S) : rat S a ≤ 1 := by
  apply (div_le_one (by exact_mod_cast hS : 0 < (S : ℚ))).mpr
  exact_mod_cast ha
theorem rat_pos {a : ℕ} (hS : 0 < S) (ha : 0 < a) : 0 < rat S a :=
  div_pos (by exact_mod_cast ha) (by exact_mod_cast hS)
theorem rat_max {a b : ℕ} (hS : 0 < S) : rat S (max a b) = max (rat S a) (rat S b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right ((rat_le hS).mpr h)]
  · rw [max_eq_left h,max_eq_left ((rat_le hS).mpr h)]
theorem rat_min_cap {a b : ℕ} (hS : 0 < S) : rat S (min a b) = min (rat S a) (rat S b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left ((rat_le hS).mpr h)]
  · rw [min_eq_right h,min_eq_right ((rat_le hS).mpr h)]
theorem capN_rat (hS : S = 100000000) : rat S (childCapN s) = childCap (rat S s) := by
  subst S
  unfold childCapN childCap
  rw [rat_min_cap (by decide)]
  norm_num [rat]
theorem pressureTable.sound {T : ℕ} {R P «Z» «X» : ℕ → ℕ}
    (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
    (hs : 0 < s) (hb : 0 < b) (hr : 0 < r)
    (h : pressureTable n S T s b v r R «Z» «X» = true) (hi : i < n) :
    PressureCheck (rat r v) (rat S s) (rat S b) (strip n i) (rat S (cell «X» i)-rat S T)
      (rat S (cell R i)) (rat S («Z» i)) := by
  obtain ⟨h₁,h₂,h₃⟩ := rankTest.sound H.count H.scale hZ hi
  simp only [pressureTable, Bool.and_eq_true] at h
  have hscl := of_decide_eq_true h.2.1
  have hcell := allN_eq.mp h.2.2 i hi
  simp only [decide_eq_true_eq] at hcell
  obtain ⟨hT,hpre,hpost⟩ := hcell
  rw [← rat_sub hT]
  refine ⟨rat_nonneg _ _,(H.root i hi).2,h₃,rat_nonneg _ _,H.rle hi,h₂,
    rat_one H.scale h₁,?_,?_⟩
  · intro hlt
    have hu : cell «X» i - T < s :=
      lt_of_not_ge fun hge => hlt.not_ge ((rat_le H.scale).mpr hge)
    simpa only [rat_min_cap H.scale, capN_rat hscl] using
      preTest.sound H.scale H.count hr hs hb hi h₁ (hpre hu)
  · rw [← rat_max H.scale]
    simpa only [capN_rat hscl] using postTest.sound H.scale hr hb (H.root i hi).1 hpost
structure PayTable {m : ℚ} (L : Layers m) (n S : ℕ) («X» : ℕ → ℕ) : Prop where
  valid : monoN n «X» = true
  width : WidthGrid L n (fun i => rat S (cell «X» i))
theorem pressureTable.pay {T : ℕ} {R P «Z» «X» : ℕ → ℕ} {m Q : ℚ} {L : Layers m}
    (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
    (hs : 0 < s) (hb : 0 < b) (hr : 0 < r) (hv : 0 < v)
    (h : pressureTable n S T s b v r R «Z» «X» = true)
    (hQ : Pressure L (rat S T) (rat S s) (rat S b) Q) (hq : rat r v ≤ Q) :
    PayTable L n S «X» :=
  ⟨by simp only [pressureTable, Bool.and_eq_true] at h; exact h.1,
    WidthGrid.pressure hQ (rat_nonneg _ _) (rat_pos H.scale hs) (rat_pos H.scale hb)
      (rat_pos hr hv) hq H.count (fun _ hi => pressureTable.sound H hZ hs hb hr h hi)⟩
end Iris71.Certificate
end

/- IrisPay -/
section
open Finset
namespace Iris71.Certificate
variable {n S l r : ℕ} {«X» : ℕ → ℕ} {m : ℚ} {L : Layers m}
theorem PayTable.segment (H : PayTable L n S «X») (hlr : l ≤ r) (hr : r ≤ n) :
    segment l r (L.density n) ≤ rat S (diff «X» l r) := by
  rw [← segment_cells S H.valid hlr hr]
  exact segment_le hlr fun j _ hj =>
    L.density_relaxed (H.width.bound j (hj.trans_le hr))
theorem PayTable.cap {M : ℕ} {L : Layers (rat S M)} (H : PayTable L n S «X»)
    (hS : 0 < S) (ht : diff «X» 0 n < n*M) : False := by
  have h := H.segment (Nat.zero_le n) le_rfl
  simp only [Certificate.segment,range_zero,sum_empty,sub_zero] at h
  have h' := (L.integrate_density (rat_nonneg _ _) H.width.pos).trans h
  unfold rat at h'
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right
    (by exact_mod_cast hS : 0 < (S : ℚ))] at h'
  exact ht.not_ge (by exact_mod_cast h')
def unbounded (n S i : ℕ) : ℕ := i * (n*S)
theorem PayTable.free (hn : 0 < n) (hS : 0 < S) (hm : m ≤ 1) (L : Layers m) :
    PayTable L n S (unbounded n S) := by
  refine ⟨allN_eq.mpr ?_,WidthGrid.free L hn ?_⟩
  · intro i _
    exact decide_eq_true (Nat.mul_le_mul_right _ (Nat.le_succ i))
  · intro j _
    have h : cell (unbounded n S) j = n*S := by
      simp [cell,diff,unbounded,Nat.add_mul]
    rw [h]
    refine ⟨rat_nonneg _ _,?_⟩
    have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
    unfold rat
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ hS'.ne']
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hm
theorem pressureTable.cap {T s b M v D : ℕ} {R P «Z» : ℕ → ℕ}
    {Q : ℚ} {L : Layers (rat S M)}
    (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
    (hs : 0 < s) (hb : 0 < b) (hr : 0 < D) (hv : 0 < v)
    (h : pressureTable n S T s b v D R «Z» «X» = true) (ht : diff «X» 0 n < n*M)
    (hQ : Pressure L (rat S T) (rat S s) (rat S b) Q) : Q < rat D v := by
  by_contra! hq
  exact (pressureTable.pay H hZ hs hb hr hv h hQ hq).cap H.scale ht
end Iris71.Certificate
end

/- IrisSupports -/
section
namespace Iris71.Certificate
variable {d n S l r : ℕ} {R P : ℕ → ℕ} {a T u v c w D ρ z m : ℚ} {L : Layers m}
def EndFit (d : ℕ) (a T u : ℚ) : Prop :=
  2 * ((d : ℚ)-1) * u * a ≤ T * (d + ((d : ℚ)-2)*u^2)
theorem EndFit.mono (h : EndFit d a T u) (hd : GoodDim d) (hT : 0 < T)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hle : v ≤ u) : EndFit d a T v := by
  have hd' : 0 ≤ (d : ℚ) - 2 := by rcases hd with rfl|rfl <;> norm_num
  have h₁ : 0 ≤ d - ((d : ℚ)-2)*u*v := by
    have h := mul_le_of_le_one_right hd' hu'
    have h' := mul_le_of_le_one_right (mul_nonneg hd' hu.le) (hle.trans hu')
    linarith only [h,h']
  have h₂ := mul_nonneg (mul_nonneg hT.le (sub_nonneg.mpr hle)) h₁
  apply le_of_mul_le_mul_left _ hu
  unfold EndFit at *
  linarith only [h₂,mul_le_mul_of_nonneg_left h hv.le]
theorem EndFit.tangent (h : EndFit d a T u) (hd : GoodDim d)
    (hu : 0 < u) (hu' : u ≤ 1) (hc : (1-u^2)^(d-1) ≤ ρ) :
    Tangent d a T ρ (T*u) u (1-u^2) := by
  have hpow : (1-u^2)^d ≤ ρ*(1-u^2) := by
    have h' : (1-u^2)^d = (1-u^2)^(d-1)*(1-u^2) := by
      rcases hd with rfl|rfl <;> ring
    rw [h']
    exact mul_le_mul_of_nonneg_right hc (by nlinarith only [hu,hu'])
  refine ⟨hu,hu',hpow,?_⟩
  unfold EndFit at h
  rw [max_eq_right (sub_nonneg.mpr h)]
  exact le_of_eq (by ring)
structure AffineFit (d : ℕ) (a T u c D : ℚ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  coefficient : 0 ≤ c
  power : c^d ≤ 1-u^2
  nonneg : 0 ≤ D
  bound : D ≤ a
  line : T * (d + ((d : ℚ)-2)*u^2) ≤ 2 * ((d : ℚ)-1) * u * a
  slope : 2 * ((d : ℚ)-1) * u * D ≤ d*T*c
theorem AffineFit.tangent (h : AffineFit d a T u c D) (hw : 0 ≤ w) (hρ : w^d ≤ ρ) :
    Tangent d a T ρ (a-D*w) u (c*w) := by
  refine ⟨h.pos,h.small,?_,?_⟩
  · rw [mul_pow,mul_comm]
    exact mul_le_mul hρ h.power (pow_nonneg h.coefficient _) ((pow_nonneg hw _).trans hρ)
  · rw [max_eq_left (sub_nonpos.mpr h.line)]
    linarith only [mul_le_mul_of_nonneg_right h.slope hw]
theorem end_segment (H : Roots n S d R P) (M : Moving L d z a T)
    (hd : GoodDim d) (hT : 0 < T) (hz : 0 ≤ z)
    (hlr : l < r) (hr : r ≤ n) (he : EndFit d a T (rat S (cell P l))) :
    segment l r (L.density n) ≤ ((r : ℚ)-l)*z + T*rat S (diff P l r) := by
  have hl := hlr.trans_le hr
  calc
    _ ≤ segment l r (fun i => z + T*rat S (cell P i)) := by
      refine segment_le hlr.le fun i hli hir => ?_
      have hi := hir.trans_le hr
      have he' := he.mono hd hT (H.ppos hl) (H.ple hl) (H.ppos hi) (H.antiP hli hi)
      have ht := he'.tangent hd (H.ppos hi) (H.ple hi) (H.endpoint i hi).2.2
      exact L.density_le (M.width hd hT (strip_nonneg _ _)
        (add_nonneg hz (mul_nonneg hT.le (rat_nonneg _ _))) ht)
    _ = _ := by
      rw [segment_add,segment_const,segment_mul,segment_cells S H.pp hlr.le hr]
theorem affine_segment (H : Roots n S d R P) (M : Moving L d z a T)
    (hd : GoodDim d) (hT : 0 < T) (hz : 0 ≤ z)
    (hlr : l < r) (hr : r ≤ n) (ha : AffineFit d a T u c D) :
    segment l r (L.density n) ≤ ((r : ℚ)-l)*(z+a) - D*rat S (diff R l r) := by
  calc
    _ ≤ segment l r (fun i => (z+a) - D*rat S (cell R i)) := by
      refine segment_le hlr.le fun i _ hir => ?_
      have hi := hir.trans_le hr
      have ht := ha.tangent (rat_nonneg _ _) (H.root i hi).2
      have hD := (mul_le_of_le_one_right ha.nonneg (H.rle hi)).trans ha.bound
      rw [add_sub_assoc]
      exact L.density_le (M.width hd hT (strip_nonneg _ _) (add_nonneg hz (sub_nonneg.mpr hD)) ht)
    _ = _ := by
      rw [segment_sub,segment_const,segment_mul,segment_cells S H.rp hlr.le hr]
theorem moving_increase {z' : ℚ} (M : Moving L d z a T) (hz : z ≤ z') :
    Moving L d z' a T := by
  intro i hi hR
  obtain ⟨t,y,ht,ht',hy,hr,h⟩ := M i hi hR
  refine ⟨t,y,ht,ht',hy,hr,le_trans ?_ h⟩
  gcongr
end Iris71.Certificate
end

/- IrisCheckMove -/
section
set_option maxHeartbeats 500000
namespace Iris71.Certificate
variable {d n S l r a T u c D z y : ℕ} {R P «X» : ℕ → ℕ}
-- [ag1 esp_quinticrows_nat: moveCheck]
private theorem qr_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem qr_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem qr_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem qr_div (a b : ℕ) : Nat.div a b = a / b := rfl

def endOK (d S a T u : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.sub d 1)) u) a) S)
    (Nat.mul T (Nat.add (Nat.mul d (Nat.mul S S)) (Nat.mul (Nat.sub d 2) (Nat.mul u u))))

def affineOK (d S a T u c D : ℕ) : Bool :=
  let s2 := Nat.mul S S
  let u2 := Nat.mul u u
  let cd := match d with
    | 3 => Nat.mul (Nat.mul c c) c
    | 4 => let c2 := Nat.mul c c; Nat.mul c2 c2
    | _ => Nat.pow c d
  let sd2 := match d with
    | 3 => S
    | 4 => s2
    | _ => Nat.pow S (Nat.sub d 2)
  let d1u2 := Nat.mul (Nat.mul 2 (Nat.sub d 1)) u
  Nat.ble 1 u && Nat.ble u S && Nat.ble cd (Nat.mul (Nat.sub s2 u2) sd2) && Nat.ble D a &&
  Nat.ble (Nat.mul T (Nat.add (Nat.mul d s2) (Nat.mul (Nat.sub d 2) u2))) (Nat.mul (Nat.mul d1u2 a) S) &&
  Nat.ble (Nat.mul d1u2 D) (Nat.mul (Nat.mul d T) c)

theorem endOK.sound (hd : GoodDim d) (hS : 0 < S)
    (h : endOK d S a T u = true) :
    EndFit d (rat S a) (rat S T) (rat S u) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have h₁ : 1 ≤ d := by rcases hd with rfl|rfl <;> decide
  have h₂ : 2 ≤ d := by rcases hd with rfl|rfl <;> decide
  unfold endOK at h
  rw [Nat.ble_eq] at h
  simp only [qr_add, qr_mul, qr_sub] at h
  have h' : 2 * (d - 1) * u * a * S ≤ T * (d * S ^ 2 + (d - 2) * u ^ 2) := by
    simpa only [sq] using h
  have hh := Nat.cast_le (α := ℚ) |>.mpr h'
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub h₁,
    Nat.cast_sub h₂, Nat.cast_one, Nat.cast_ofNat] at hh
  unfold EndFit rat
  field_simp
  linarith only [hh]

theorem affineOK.sound (hd : GoodDim d) (hS : 0 < S)
    (h : affineOK d S a T u c D = true) :
    AffineFit d (rat S a) (rat S T) (rat S u) (rat S c) (rat S D) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have h₁ : 1 ≤ d := by rcases hd with rfl|rfl <;> decide
  have h₂ : 2 ≤ d := by rcases hd with rfl|rfl <;> decide
  unfold affineOK at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hu1, hu'⟩, hc0⟩, hD⟩, hl0⟩, hs0⟩ := h
  have hu : 0 < u := by omega
  have hc : c ^ d ≤ (S ^ 2 - u ^ 2) * S ^ (d - 2) := by
    rcases hd with rfl | rfl
    · change c * c * c ≤ (S * S - u * u) * S at hc0
      have h1 : c * c * c = c ^ 3 := by ring
      have h2 : S * S = S ^ 2 := by ring
      have h3 : u * u = u ^ 2 := by ring
      rw [h1, h2, h3] at hc0; simpa using hc0
    · change c * c * (c * c) ≤ (S * S - u * u) * (S * S) at hc0
      have h1 : c * c * (c * c) = c ^ 4 := by ring
      have h2 : S * S = S ^ 2 := by ring
      have h3 : u * u = u ^ 2 := by ring
      rw [h1, h2, h3] at hc0; simpa using hc0
  simp only [qr_add, qr_mul, qr_sub] at hl0 hs0
  have hl : T * (d * S ^ 2 + (d - 2) * u ^ 2) ≤ 2 * (d - 1) * u * a * S := by simpa only [sq] using hl0
  have hs : 2 * (d - 1) * u * D ≤ d * T * c := hs0
  refine ⟨rat_pos hS hu, rat_one hS hu', rat_nonneg _ _, ?_, rat_nonneg _ _,
    (rat_le hS).mpr hD, ?_, ?_⟩
  · rw [rat_complement hS hu']
    unfold rat
    rw [div_pow,div_le_div_iff₀ (pow_pos hS' _) (by positivity)]
    suffices c^d*S^2 ≤ (S^2-u^2)*S^d from by exact_mod_cast this
    have heq : S^d = S^(d-2)*S^2 := by rw [← pow_add, Nat.sub_add_cancel h₂]
    rw [heq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hc
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hl
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub h₁,
      Nat.cast_sub h₂, Nat.cast_one, Nat.cast_ofNat] at hh
    unfold rat
    field_simp
    linarith only [hh]
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hs
    simp only [Nat.cast_mul, Nat.cast_sub h₁, Nat.cast_one, Nat.cast_ofNat] at hh
    unfold rat
    field_simp
    linarith only [hh]

def endCost (S z T y l r : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.sub r l) z) S) (Nat.mul T y)) (Nat.sub S 1)) S

def affineCost (S z a D y l r : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.sub (Nat.mul (Nat.mul (Nat.sub r l) (Nat.add z a)) S) (Nat.mul D y)) (Nat.sub S 1)) S

theorem endCost.sound (hS : 0 < S) (hlr : l ≤ r) :
    ((r : ℚ)-l)*rat S z + rat S T * rat S y ≤ rat S (endCost S z T y l r) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have heq : endCost S z T y l r = ceiling ((r - l) * z * S + T * y) S := by
    unfold endCost ceiling; simp only [qr_add, qr_mul, qr_sub, qr_div]; congr 1; omega
  rw [heq]
  apply le_trans _ (rat_ceil hS)
  unfold rat
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hlr,Nat.cast_mul]
  field_simp
  exact le_rfl

theorem affineCost.sound (hS : 0 < S) (hlr : l ≤ r) :
    ((r : ℚ)-l)*(rat S z + rat S a) - rat S D * rat S y ≤
      rat S (affineCost S z a D y l r) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have heq : affineCost S z a D y l r = ceiling ((r - l) * (z + a) * S - D * y) S := by
    unfold affineCost ceiling; simp only [qr_add, qr_mul, qr_sub, qr_div]; congr 1; omega
  rw [heq]
  apply le_trans _ (rat_ceil hS)
  have h : ((r-l)*(z+a)*S : ℕ) ≤ ((r-l)*(z+a)*S-D*y)+D*y := by omega
  have hh := Nat.cast_le (α := ℚ) |>.mpr h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hlr] at hh
  unfold rat
  field_simp
  linarith only [hh]

def moveTest (d S a T u c D : ℕ) (P : ℕ → ℕ) (l _r t _q : ℕ) : Bool :=
  match t with
  | 0 => true
  | 1 => endOK d S a T (Nat.sub (P (Nat.add l 1)) (P l))
  | _ => affineOK d S a T u c D

def moveCost (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t _q : ℕ) : ℕ :=
  match t with
  | 0 => Nat.sub («X» r) («X» l)
  | 1 => endCost S z T (Nat.sub (P r) (P l)) l r
  | _ => affineCost S z a D (Nat.sub (R r) (R l)) l r

def moveCheck (n S M d z a T u c D p : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
  runCheck n M p (moveTest d S a T u c D P) (moveCost S z a T D R P «X»)

theorem moveCheck.sound {M p : ℕ} {L : Layers (rat S M)} {b : ℚ}
    (H : Roots n S d R P) (hX : PayTable L n S «X») (hd : GoodDim d)
    (hT : 0 < rat S T) (hM : Moving L d b (rat S a) (rat S T))
    (h : moveCheck n S M d z a T u c D p R P «X» = true) :
    rat S z < b := by
  by_contra! hb
  have hm := moving_increase hM hb
  apply (L.integrate_density (rat_nonneg _ _) H.count).not_gt
  apply runCheck.sound H.scale _ h
  intro l r t q hlr hr ht
  unfold moveTest at ht
  unfold moveCost
  rcases t with _ | _ | t
  · exact hX.segment hlr.le hr
  · exact (end_segment H hm hd hT (rat_nonneg _ _) hlr hr
      (endOK.sound hd H.scale ht)).trans (endCost.sound H.scale hlr.le)
  · exact (affine_segment H hm hd hT (rat_nonneg _ _) hlr hr
      (affineOK.sound hd H.scale ht)).trans (affineCost.sound H.scale hlr.le)
end Iris71.Certificate
end

/- IrisRates -/
section
set_option maxHeartbeats 500000
namespace Iris71.Certificate
structure Rates where
  d : ℕ
  y : ℕ
  second : ℕ
  quad : ℕ
  line : ℕ
  cross : ℕ
  base : ℕ
  static : ℕ
structure Rates.Valid (C : Rates) (P : Motion) : Prop where
  den : 0 < C.d
  volume : P.E*P.V ≤ rat C.d C.second
  degree : rat C.d C.y ≤ P.Y
  quadratic : P.E^2*P.V ≤ rat C.d C.quad * (P.E-1)
  linear : P.V*P.Y^2 ≤ rat C.d C.line
  transition : P.E ≤ rat C.d C.cross * (P.E-1)
  limit : P.C ≤ rat C.d C.base * P.L
  length : 0 ≤ P.L
  cubic : P.A*P.C^3 ≤ P.f * rat C.d C.static
def Rates.check (C : Rates) (S W a T : ℕ) : Bool :=
  decide (0 < W ∧ 0 < a ∧ 0 < T ∧
    C.second*S^3 ≤ T^2*W*C.d ∧ S*C.d ≤ a*C.y ∧ C.quad*S^3 ≤ W*a^2*C.d ∧
    (C.line*S^2 + W*S*C.d ≤ W*a*C.y ∨ C.cross*S ≤ a*C.y) ∧
    C.base*S ≤ a*C.d ∧ C.static*S^4 ≤ a^3*W*C.d)
variable {C : Rates} {S W a T : ℕ} {P : Motion}
theorem Rates.check.sound (hS : 0 < S) (HC : C.Valid P)
    (h : C.check S W a T = true) : MotionRate P (rat S W) (rat S a) (rat S T) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  have he := sub_pos.mpr P.heavy
  have hy := P.degree
  have hv := P.volume
  unfold Rates.check at h
  obtain ⟨hW,ha,hT,hq,hy',hq',hl,hb,hc⟩ := of_decide_eq_true h
  have hA := rat_pos hS ha
  have hW' := rat_pos hS hW
  have hy₀ := mul_le_mul_of_nonneg_left HC.degree hA.le
  refine ⟨hW',hA,rat_pos hS hT, HC.volume.trans ?_, ⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hq
    push_cast at hh
    linarith only [hh]
  · apply le_trans _ hy₀
    unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hy'
    push_cast at hh
    linarith only [hh]
  · have h₁ : rat C.d C.quad ≤ rat S W * rat S a^2 := by
      unfold rat
      field_simp
      have hh := Nat.cast_le (α := ℚ) |>.mpr hq'
      push_cast at hh
      linarith only [hh]
    have hh := HC.quadratic.trans (mul_le_mul_of_nonneg_right h₁ he.le)
    calc
      P.E^2 ≤ rat S W * rat S a^2 * (P.E-1) / P.V := (le_div_iff₀ hv).mpr hh
      _ = _ := by field_simp
  · rcases hl with hl|hl
    · left
      have h₁ : rat C.d C.line ≤ rat S W * (rat S a*rat C.d C.y-1) := by
        unfold rat
        field_simp
        have hh := Nat.cast_le (α := ℚ) |>.mpr hl
        push_cast at hh
        linarith only [hh]
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact HC.linear.trans (h₁.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hy₀ _) hW'.le))
    · right
      have h₁ : rat C.d C.cross ≤ rat S a * rat C.d C.y := by
        unfold rat
        field_simp
        have hh := Nat.cast_le (α := ℚ) |>.mpr hl
        push_cast at hh
        linarith only [hh]
      exact HC.transition.trans (mul_le_mul_of_nonneg_right (h₁.trans hy₀) he.le)
  · have h₁ : rat C.d C.base ≤ rat S a := by
      exact (div_le_div_iff₀ hd hS').mpr (by exact_mod_cast hb)
    exact HC.limit.trans (mul_le_mul_of_nonneg_right h₁ HC.length)
  · apply HC.cubic.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ P.rate.le
    unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hc
    push_cast at hh
    linarith only [hh]
end Iris71.Certificate
end

/- IrisGrid -/
section
open Finset
namespace Iris71.Certificate
structure Rows where
  last : ℕ
  w : ℕ → ℕ
  z : ℕ → ℕ
-- [ag1 esp_quinticrows_nat: rowsCheck]
def Rows.check (J : Rows) (T₀ TE : ℕ) (test : ℕ → Bool) : Bool :=
  Nat.ble (J.z 0) T₀ && Nat.ble (Nat.add TE 1) (J.z (Nat.add J.last 1)) && allN (Nat.add J.last 1) test
def Rows.momentCheck (J : Rows) (S U C : ℕ) : Bool :=
  allN (J.last+1) fun i => decide (J.w i * (U-J.z i) ≤ C*S)
def Rows.prefixCheck (J : Rows) (n : ℕ) (right cap pick : ℕ → ℕ) : Bool :=
  allN n fun i => decide
    (pick i ≤ J.last ∧ J.w (pick i) ≤ cap i ∧ right i < J.z (pick i + 1))
def Rows.Ready (J : Rows) {ι : Type*} (S T₀ TE : ℕ)
    (I : Finset ι) (weight t : ι → ℚ) : Prop :=
  Grid I weight t (rat S T₀) (rat S TE) J.last (fun j => rat S (J.w j))
    (fun j => rat S (J.z j))
variable {ι κ : Type*} {I : Finset ι} {weight t N : ι → ℚ}
variable {J : Rows} {S T₀ TE U C n : ℕ}
theorem rat_lt {x y : ℕ} (hS : 0 < S) (h : x < y) : rat S x < rat S y := by
  unfold rat
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast hS : 0 < (S : ℚ))]
  exact_mod_cast h
theorem Rows.ready {test : ℕ → Bool} (hS : 0 < S) (h : J.check T₀ TE test = true)
    (H : ∀ j ≤ J.last, test j = true →
      AtMass I weight t (rat S (J.w j)) (rat S (J.z (j+1)))) :
    J.Ready S T₀ TE I weight t := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,allN_eq] at h
  have hte : TE + 1 ≤ J.z (J.last + 1) := h.1.2
  exact ⟨(rat_le hS).mpr h.1.1,rat_lt hS (by omega),
    fun j hj => H j hj (h.2 j (Nat.lt_succ_of_le hj))⟩
theorem Rows.Ready.moment (H : J.Ready S T₀ TE I weight t) (hS : 0 < S)
    (hM : Mass I weight t (rat S T₀) (rat S TE)) (h : J.momentCheck S U C = true) :
    (∑ i ∈ I, weight i * max 0 (rat S U - t i)) ≤ rat S C := by
  apply Grid.moment H hM (rat_nonneg _ _)
  intro j hj
  have hj' := allN_eq.mp h j (Nat.lt_succ_of_le hj)
  have hx : J.w j * (U-J.z j) ≤ C*S := of_decide_eq_true hj'
  rcases le_total U (J.z j) with hle|hle
  · rw [max_eq_left (sub_nonpos.mpr ((rat_le hS).mpr hle)), mul_zero]
    exact rat_nonneg _ _
  · rw [max_eq_right (sub_nonneg.mpr ((rat_le hS).mpr hle)), ← rat_sub hle]
    have hs' : 0 < (S : ℚ) := by exact_mod_cast hS
    unfold rat
    field_simp
    rw [Nat.mul_comm C] at hx
    exact_mod_cast hx
theorem Rows.Ready.atCap {right cap pick : ℕ → ℕ}
    (H : J.Ready S T₀ TE I weight t) (hS : 0 < S)
    (h : J.prefixCheck n right cap pick = true) {i : ℕ} (hi : i < n) :
    ∃ z : ℚ, rat S (right i) < z ∧ AtMass I weight t (rat S (cap i)) z := by
  have hslot := allN_eq.mp h i hi
  simp only [decide_eq_true_eq] at hslot
  obtain ⟨hj,hw,hz⟩ := hslot
  exact ⟨_,rat_lt hS hz,(Grid.row H _ hj).mono ((rat_le hS).mpr hw) le_rfl⟩
theorem Rows.Ready.prefix {right cap pick : ℕ → ℕ}
    (H : J.Ready S T₀ TE I weight t) (hS : 0 < S)
    (hw : ∀ i ∈ I, 0 ≤ weight i)
    (h : J.prefixCheck n right cap pick = true) {i : ℕ} (hi : i < n) :
    (∑ j ∈ I with t j ≤ rat S (right i), weight j) ≤ rat S (cap i) := by
  obtain ⟨_,hz,ha⟩ := H.atCap hS h hi
  exact ha.prefix hw (rat_nonneg _ _) hz
structure MoveRows extends Rows where
  a : ℕ → ℕ
  T : ℕ → ℕ
  u : ℕ → ℕ
  c : ℕ → ℕ
  D : ℕ → ℕ
  plan : ℕ → ℕ
def MoveRows.check (J : MoveRows) (n S M T₀ TE d : ℕ) (C : Rates)
    (R P «X» : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    C.check S (J.w i) (J.a i) (J.T i) &&
    moveCheck n S M d (J.z (i+1)) (J.a i) (J.T i) (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»
theorem MoveRows.ready {J : MoveRows} {M : ℕ} {L : Layers (rat S M)}
    {F : Motion} {C : Rates} {R P «X» : ℕ → ℕ}
    (H : Motion.Source κ F L I weight t N) (hX : PayTable L n S «X»)
    (hR : Roots n S F.dim R P) (hC : C.Valid F)
    (h : J.check n S M T₀ TE F.dim C R P «X» = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  have hr := Rates.check.sound hR.scale hC hj.1
  intro K hK hp hm
  have hv : Moving L F.dim (mean K weight t) (rat S (J.a j)) (rat S (J.T j)) :=
    fun i hi hiR => (H.layer K hK hp i hi hiR).moving hr
      (fun k hk => H.nonneg k (hK hk)) hm (fun k hk => H.price k (hK hk))
  exact (moveCheck.sound hR hX F.good hr.scale hv hj.2).le
end Iris71.Certificate
end

/- IrisOutput -/
section
open Finset
namespace Iris71.Certificate
structure Table where
  size : ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  G : ℕ → ℕ
  H : ℕ → ℕ
  g : ℕ → ℕ
  h : ℕ → ℕ
  B : ℕ → ℕ
  moments : ℕ → ℕ
def Prefix {ι : Type*} (I : Finset ι) (w t : ι → ℚ) (S n : ℕ)
    (right cap : ℕ → ℕ) : Prop :=
  ∀ i < n, (∑ j ∈ I with t j ≤ rat S (right i), w j) ≤ rat S (cap i)
structure Guard {ι : Type*} (I : Finset ι) (w t : ι → ℚ) (S n : ℕ)
    (right cap : ℕ → ℕ) (U₀ U₁ C₀ C₁ : ℕ) : Prop where
  pref : Prefix I w t S n right cap
  moment₀ : (∑ j ∈ I, w j * max 0 (rat S U₀ - t j)) ≤ rat S C₀
  moment₁ : (∑ j ∈ I, w j * max 0 (rat S U₁ - t j)) ≤ rat S C₁
theorem Prefix.single {ι : Type*} {I : Finset ι} {w t : ι → ℚ} {S n : ℕ}
    {right cap : ℕ → ℕ} (h : Prefix I w t S n right cap)
    (hw : ∀ j ∈ I, 0 ≤ w j) {i : ℕ} (hi : i < n) {j : ι}
    (hj : j ∈ I) (ht : t j ≤ rat S (right i)) : w j ≤ rat S (cap i) :=
  le_trans (single_le_sum (f := w) (fun k hk => hw k (mem_filter.mp hk).1)
    (mem_filter.mpr ⟨hj,ht⟩)) (h i hi)
def Rows.guardCheck (J : Rows) (S n : ℕ) (right cap pick : ℕ → ℕ)
    (U₀ U₁ C₀ C₁ : ℕ) : Bool :=
  J.prefixCheck n right cap pick && J.momentCheck S U₀ C₀ && J.momentCheck S U₁ C₁
theorem Rows.Ready.guard {ι : Type*} {I : Finset ι} {w t : ι → ℚ}
    {J : Rows} {S n T₀ TE U₀ U₁ C₀ C₁ : ℕ} {right cap pick : ℕ → ℕ}
    (H : J.Ready S T₀ TE I w t) (hS : 0 < S)
    (hM : Mass I w t (rat S T₀) (rat S TE))
    (h : J.guardCheck S n right cap pick U₀ U₁ C₀ C₁ = true) :
    Guard I w t S n right cap U₀ U₁ C₀ C₁ := by
  simp only [guardCheck,Bool.and_eq_true] at h
  exact ⟨fun _ hi => H.prefix hS hM.nonneg h.1.1 hi,
    H.moment hS hM h.1.2,H.moment hS hM h.2⟩
end Iris71.Certificate
end

/- IrisBin -/
section
open Finset
namespace Iris71.Certificate
def Table.ok (A : Table) : Bool :=
  decide (0 < A.size ∧ 5310000 ≤ A.right (A.size-1)) &&
  allN A.size fun i =>
    decide (250000 ≤ A.left i ∧ A.left i ≤ A.right i ∧ A.right i ≤ 6200000 ∧
      A.left i ≤ (if i = 0 then 250000 else A.right (i-1)) ∧
      A.G i ≤ 413*100000000 ∧ A.H i ≤ 694*100000000 ∧ A.g i ≤ 831*100000000 ∧
      A.h i ≤ 1600*100000000 ∧ A.B i ≤ 1500*100000000)
structure Table.Valid (A : Table) : Prop where
  pos : 0 < A.size
  last : 5310000 ≤ A.right (A.size-1)
  row : ∀ i < A.size, 250000 ≤ A.left i ∧ A.left i ≤ A.right i ∧ A.right i ≤ 6200000 ∧
    A.left i ≤ (if i = 0 then 250000 else A.right (i-1)) ∧
    A.G i ≤ 413*100000000 ∧ A.H i ≤ 694*100000000 ∧ A.g i ≤ 831*100000000 ∧
    A.h i ≤ 1600*100000000 ∧ A.B i ≤ 1500*100000000
theorem Table.ok.sound {A : Table} (h : A.ok = true) : A.Valid := by
  simp only [ok,Bool.and_eq_true,allN_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
theorem Table.Valid.cover {A : Table} (h : A.Valid) {t : ℚ}
    (hlo : rat 100000000 250000 ≤ t) (hhi : t ≤ rat 100000000 5310000) :
    ∃ i < A.size, rat 100000000 (A.left i) ≤ t ∧ t ≤ rat 100000000 (A.right i) := by
  have hs : 0 < (100000000 : ℕ) := by decide
  by_contra! hfail
  have hm : ∀ i < A.size, rat 100000000 (A.right i) < t := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h₀ := (h.row _ hi).2.2.2.1
      simp only [↓reduceIte] at h₀
      exact hfail 0 hi (((rat_le hs).mpr h₀).trans hlo)
    | succ i ih =>
      intro hi
      have h₀ := (h.row _ hi).2.2.2.1
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one] at h₀
      exact hfail _ hi (((rat_le hs).mpr h₀).trans (ih (Nat.lt_of_succ_lt hi)).le)
  exact (hm (A.size-1) (Nat.sub_lt h.pos (by decide))).not_ge
    (hhi.trans ((rat_le hs).mpr h.last))
structure Parameters where
  mass : ℕ
  gap : ℕ
  U₀ : ℕ
  U₁ : ℕ
  h₀ : ℕ
  h₁ : ℕ
  B₀ : ℕ
  B₁ : ℕ
  G : Motion
  H : Motion
  g : Motion
  h : Motion
def Parameters.forHeight (p : Parameters) : Parameters :=
  { p with U₀ := p.h₀, U₁ := p.h₁ }
def Parameters.forBoth (p : Parameters) : Parameters :=
  { p with U₀ := p.B₀, U₁ := p.B₁ }
structure Bin where
  upper : ℕ
  «X» : ℕ → ℕ
  table : Table
def Bin.Selected (b : Bin) {m : ℚ} (L : Layers m) (Q : ℚ) : Prop :=
  Q ≤ rat 200 b.upper ∧ PayTable L 1024 100000000 b.X
structure Bin.Valid (b : Bin) (p : Parameters) : Prop where
  grid : b.table.Valid
  strongG : ∀ {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Source κ p.G L I w t N →
    Prefix I w t 100000000 b.table.size b.table.right b.table.G
  strongH : ∀ {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Source κ p.H L I w t N →
    Prefix I w t 100000000 b.table.size b.table.right b.table.H
  weakG : ∀ {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Source κ p.g L I w t N →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.g p.U₀ p.U₁
      (b.table.moments 0) (b.table.moments 1)
  weakH : ∀ {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Source κ p.h L I w t N →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.h p.forHeight.U₀ p.forHeight.U₁
      (b.table.moments 2) (b.table.moments 3)
  coarse : ∀ {ι : Type*} {I : Finset ι} {w t : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    CoarseSource L (rat 100000000 250000) (rat 100000000 p.gap) (p.G.E*p.G.V) I w t →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.B p.forBoth.U₀ p.forBoth.U₁
      (b.table.moments 4) (b.table.moments 5)
end Iris71.Certificate
end

/- IrisDualMoments -/
section
open Finset
namespace Iris71.Dual
open Certificate
inductive Family
  | full
  | weak
  | front
  | back
  | base
  deriving DecidableEq, Repr
def Family.useG : Family → Bool
  | .full | .weak => true
  | _ => false
def Family.useH : Family → Bool
  | .full | .weak | .front => true
  | _ => false
def Family.strongG : Family → Bool
  | .full => true
  | _ => false
def Family.strongH : Family → Bool
  | .full | .front => true
  | _ => false
def Family.strongJ : Family → Bool
  | .full | .back => true
  | _ => false
structure Entry where
  family : Family
  t : ℚ
  N : ℚ
  Q : ℚ
  G : ℚ
  H : ℚ
  J : ℚ
def Entry.g (z : Entry) := if z.family.useG then z.G else 0
def Entry.h (z : Entry) := if z.family.useH then z.H else 0
def Entry.sG (z : Entry) := if z.family.strongG then z.G else 0
def Entry.sH (z : Entry) := if z.family.strongH then z.H else 0
def Entry.sJ (z : Entry) := if z.family.strongJ then z.J else 0
structure Entry.Basic (z : Entry) : Prop where
  time : val 250000 ≤ z.t
  endTime : z.t ≤ val 5310000
  samples : 0 ≤ z.N
  charge : 0 ≤ z.Q
  degree : 0 ≤ z.G
  height : 0 ≤ z.H
  reverse : 0 ≤ z.J
structure Pair where
  u : ℕ
  v : ℕ
structure Weights where
  «X» : ℕ
  g : Pair
  h : Pair
  H : Pair
  J : Pair
def Pair.coeff (c : Pair) (p : Parameters) (t : ℚ) :=
  val c.u * max 0 (val p.U₀-t) + val c.v * max 0 (val p.U₁-t)
def Pair.objective (c : Pair) (A : Table) (i : ℕ) :=
  val c.u * val (A.moments i) + val c.v * val (A.moments (i+1))
def Weights.objective (w : Weights) (b : Bin) :=
  val w.X * rat 200 b.upper +
    w.g.objective b.table 0 + w.h.objective b.table 2 +
    w.H.objective b.table 4 + w.J.objective b.table 4
def Weights.charge (w : Weights) (p : Parameters) (z : Entry) :=
  val w.X * z.Q +
    w.g.coeff p z.t * z.g + w.h.coeff p.forHeight z.t * z.h +
    w.H.coeff p.forBoth z.t * z.H + w.J.coeff p.forBoth z.t * z.J
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {p : Parameters} {b : Bin}
def Moment (p : Parameters) (A : Table) (r : ι → Entry) (I : Finset ι)
    (f : Entry → ℚ) (i : ℕ) : Prop :=
  (∑ z ∈ I, f (r z) * max 0 (val p.U₀-(r z).t)) ≤ val (A.moments i) ∧
  (∑ z ∈ I, f (r z) * max 0 (val p.U₁-(r z).t)) ≤ val (A.moments (i+1))
structure Totals (p : Parameters) (b : Bin) (r : ι → Entry) (I : Finset ι) : Prop where
  Q : (∑ z ∈ I, (r z).Q) ≤ rat 200 b.upper
  g : Moment p b.table r I Entry.g 0
  h : Moment p.forHeight b.table r I Entry.h 2
  H : Moment p.forBoth b.table r I Entry.H 4
  J : Moment p.forBoth b.table r I Entry.J 4
theorem Moment.charge {A : Table} {f : Entry → ℚ} {i : ℕ}
    (h : Moment p A r I f i) (c : Pair) :
    (∑ z ∈ I, c.coeff p (r z).t * f (r z)) ≤ c.objective A i := by
  unfold Pair.objective
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h.1 (val_nn c.u))
    (mul_le_mul_of_nonneg_left h.2 (val_nn c.v)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun z _ => by unfold Pair.coeff; exact le_of_eq (by ring)
theorem Totals.bound {w : Weights} {n : ℚ}
    (h : Totals p b r I) (cost : w.objective b ≤ n)
    (localBound : ∀ z ∈ I, (r z).N ≤ w.charge p (r z)) :
    (∑ z ∈ I, (r z).N) ≤ n := by
  apply (sum_le_sum localBound).trans
  simp only [Weights.charge,sum_add_distrib,← mul_sum]
  apply le_trans _ cost
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h.Q (val_nn _)) (h.g.charge _)) (h.h.charge _))
    (h.H.charge _)) (h.J.charge _)
def Weights.check (w : Weights) (b : Bin) (n : ℕ) : Bool :=
  let term (c : Pair) (i : ℕ) := c.u*b.table.moments i + c.v*b.table.moments (i+1)
  decide (w.X*b.upper*unit +
    200*(term w.g 0 + term w.h 2 + term w.H 4 + term w.J 4) ≤ n*200*unit)
theorem Weights.check.sound {w : Weights} {n : ℕ} (h : w.check b n = true) :
    w.objective b ≤ val n := by
  unfold Weights.check at h
  dsimp only at h
  have hh := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true h)
  push_cast at hh
  unfold Weights.objective Pair.objective val rat
  have := unit_q
  field_simp
  norm_num
  linarith only [hh]
end Iris71.Dual
end

/- IrisDualWindow -/
section
open Finset
namespace Iris71.Dual
open Certificate
structure Window where
  l : ℕ
  t : ℕ
  G : ℕ
  H : ℕ
  g : ℕ
  h : ℕ
  C : ℕ
structure Window.Inside (W : Window) (z : Entry) : Prop where
  left : val W.l ≤ z.t
  right : z.t ≤ val W.t
  G : z.sG ≤ val W.G
  H : z.sH ≤ val W.H
  J : z.sJ ≤ val W.H
  g : z.g ≤ val W.g
  h : z.h ≤ val W.h
  front : z.H ≤ val W.C
  back : z.J ≤ val W.C
def Window.covers (W : Window) (A : Table) (i : ℕ) : Bool :=
  decide (W.l ≤ A.left i ∧ A.right i ≤ W.t ∧ A.G i ≤ W.G ∧ A.H i ≤ W.H ∧
    A.g i ≤ W.g ∧ A.h i ≤ W.h ∧ A.B i ≤ W.C)
def caps {ι : Type*} (I : Finset ι) (r : ι → Entry) (A : Table)
    (f : Entry → ℚ) (bound : ℕ → ℕ) : Prop :=
  Prefix I (fun z => f (r z)) (fun z => (r z).t) unit A.size A.right bound
structure Upper {ι : Type*} (I : Finset ι) (r : ι → Entry) (A : Table) : Prop where
  sG : caps I r A Entry.sG A.G
  sH : caps I r A Entry.sH A.H
  sJ : caps I r A Entry.sJ A.H
  g : caps I r A Entry.g A.g
  h : caps I r A Entry.h A.h
  H : caps I r A Entry.H A.B
  J : caps I r A Entry.J A.B
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {A : Table} {W : Window}
theorem caps.bound {z : ι} {i y : ℕ} {f : Entry → ℚ} {b : ℕ → ℕ}
    (h : caps I r A f b) (hn : ∀ z ∈ I, 0 ≤ f (r z))
    (hi : i < A.size) (hz : z ∈ I) (ht : (r z).t ≤ val (A.right i)) (hb : b i ≤ y) :
    f (r z) ≤ val y :=
  (Prefix.single h hn hi hz ht).trans (val_le.mpr hb)
theorem Upper.in_window (h : Upper I r A) (hn : ∀ z ∈ I, (r z).Basic)
    {z : ι} {i : ℕ} (hi : i < A.size) (hz : z ∈ I)
    (hl : val (A.left i) ≤ (r z).t) (ht : (r z).t ≤ val (A.right i))
    (hc : W.covers A i = true) : W.Inside (r z) := by
  obtain ⟨l,t,G,H,g,w,C⟩ := of_decide_eq_true hc
  refine ⟨(val_le.mpr l).trans hl,ht.trans (val_le.mpr t),h.sG.bound ?_ hi hz ht G,
    h.sH.bound ?_ hi hz ht H,h.sJ.bound ?_ hi hz ht H,h.g.bound ?_ hi hz ht g,
    h.h.bound ?_ hi hz ht w,h.H.bound (fun i h => (hn i h).height) hi hz ht C,
    h.J.bound (fun i h => (hn i h).reverse) hi hz ht C⟩
  · intro i h
    unfold Entry.sG
    split
    · exact (hn i h).degree
    · exact le_rfl
  · intro i h
    unfold Entry.sH
    split
    · exact (hn i h).height
    · exact le_rfl
  · intro i h
    unfold Entry.sJ
    split
    · exact (hn i h).reverse
    · exact le_rfl
  · intro i h
    unfold Entry.g
    split
    · exact (hn i h).degree
    · exact le_rfl
  · intro i h
    unfold Entry.h
    split
    · exact (hn i h).height
    · exact le_rfl
structure Atlas where
  size : ℕ
  window : ℕ → Window
def Atlas.covers (D : Atlas) (A : Table) (atRow : ℕ → ℕ) : Bool :=
  allN A.size fun i =>
    decide (atRow i < D.size) && (D.window (atRow i)).covers A i
theorem Atlas.exists_window {D : Atlas} {atRow : ℕ → ℕ} (hc : D.covers A atRow = true)
    (hv : A.Valid) (h : Upper I r A) (hn : ∀ z ∈ I, (r z).Basic)
    {z : ι} (hz : z ∈ I) : ∃ j < D.size, (D.window j).Inside (r z) := by
  obtain ⟨i,hi,hl,ht⟩ := hv.cover (hn z hz).time (hn z hz).endTime
  obtain ⟨hs,hw⟩ := Bool.and_eq_true_iff.mp (allN_eq.mp hc i hi)
  exact ⟨atRow i,of_decide_eq_true hs,h.in_window hn hi hz hl ht hw⟩
end Iris71.Dual
end

/- IrisDualScore -/
section
namespace Iris71.Dual
open Certificate
structure Score where
  «X» : ℕ
  g : ℕ
  h : ℕ
  H : ℕ
  J : ℕ
def Pair.atTime (c : Pair) (p : Parameters) (t : ℕ) :=
  times c.u (p.U₀-t) + times c.v (p.U₁-t)
def Weights.atTime (w : Weights) (p : Parameters) (t : ℕ) : Score :=
  ⟨w.X,w.g.atTime p t,w.h.atTime p.forHeight t,w.H.atTime p.forBoth t,w.J.atTime p.forBoth t⟩
def Score.pass (s : Score) (f : Family) (g h j q : ℕ) : Bool :=
  decide (unit*unit ≤ s.X*q +
    s.g*(if f.useG then g else 0) + s.h*(if f.useH then h else 0) + s.H*h + s.J*j)
structure Lower (z : Entry) (f : Family) (g h j q : ℕ) : Prop where
  mode : z.family = f
  degree : val g * z.N ≤ z.G
  height : val h * z.N ≤ z.H
  reverse : val j * z.N ≤ z.J
  charge : val q * z.N ≤ z.Q
variable {f : Family} {t g h j q : ℕ} {p : Parameters} {z : Entry} {w : Weights}
theorem Pair.atTime_le (c : Pair) (ht : z.t ≤ val t) :
    val (c.atTime p t) ≤ c.coeff p z.t := by
  unfold atTime coeff
  rw [val_add]
  apply add_le_add
  · apply (times_le _ _).trans
    rw [val_ramp]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left ht _)) (val_nn _)
  · apply (times_le _ _).trans
    rw [val_ramp]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left ht _)) (val_nn _)
theorem Pair.payment {x : ℕ} {«Y» : ℚ} (c : Pair) (ht : z.t ≤ val t) (hn : 0 ≤ z.N)
    (hy : val x * z.N ≤ «Y») :
    val (c.atTime p t)*val x*z.N ≤ c.coeff p z.t * «Y» := by
  have h₀ := mul_nonneg (val_nn x) hn
  rw [mul_assoc]
  exact mul_le_mul (c.atTime_le ht) hy h₀ ((val_nn _).trans (c.atTime_le ht))
theorem Score.pass_one {s : Score} (hs : s.pass f g h j q = true) :
    1 ≤ val s.X * val q + val s.g * val (if f.useG then g else 0) +
      val s.h * val (if f.useH then h else 0) + val s.H * val h + val s.J * val j := by
  have hh := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true hs)
  simp only [Nat.cast_mul,Nat.cast_add] at hh
  unfold val rat
  have := unit_q
  field_simp
  linarith only [hh]
theorem Score.sound (ht : z.t ≤ val t) (hn : 0 ≤ z.N) (hl : Lower z f g h j q)
    (hs : (w.atTime p t).pass f g h j q = true) :
    z.N ≤ w.charge p z := by
  have hg : val (if f.useG then g else 0) * z.N ≤ z.g := by
    unfold Entry.g
    rw [hl.mode]
    split
    · exact hl.degree
    · simp
  have hh : val (if f.useH then h else 0) * z.N ≤ z.h := by
    unfold Entry.h
    rw [hl.mode]
    split
    · exact hl.height
    · simp
  have he := mul_le_mul_of_nonneg_right (pass_one hs) hn
  rw [one_mul] at he
  simp only [add_mul] at he
  apply he.trans
  apply add_le_add _ (w.J.payment (p:=p.forBoth) ht hn hl.reverse)
  apply add_le_add _ (w.H.payment (p:=p.forBoth) ht hn hl.height)
  apply add_le_add _ (w.h.payment (p:=p.forHeight) ht hn hh)
  apply add_le_add _ (w.g.payment ht hn hg)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl.charge (val_nn _)
end Iris71.Dual
end

/- IrisDualRate -/
section
namespace Iris71.Dual
def reciprocal (z : ℚ) : ℚ :=
  let e := max 0 (1-z/274860000)
  min (10/89) (e^2/(4001/1000*(1+e)))
def reciprocalN (z : ℕ) : ℕ :=
  let e := unit - (z/274860000+1)
  min 11235955 (1000*e*e / (4001*(unit+e)))
theorem reciprocal_nn (z : ℚ) : 0 ≤ reciprocal z := by
  unfold reciprocal
  dsimp only
  apply le_min <;> positivity
theorem reciprocal_anti {u v : ℚ} (huv : u ≤ v) : reciprocal v ≤ reciprocal u := by
  let f := max 0 (1-u/274860000)
  let e := max 0 (1-v/274860000)
  have he : 0 ≤ e := le_max_left _ _
  have hef : e ≤ f := max_le_max le_rfl (by linarith only [huv])
  have hf := he.trans hef
  apply min_le_min le_rfl
  change e^2/(4001/1000*(1+e)) ≤ f^2/(4001/1000*(1+f))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_le_sq' (show -f ≤ e by linarith only [he,hf]) hef,
    mul_le_mul_of_nonneg_right hef (mul_nonneg he hf)]
theorem reciprocalN_bound (z : ℕ) : val (reciprocalN z) ≤ reciprocal (val z) := by
  let e := unit - (z/274860000+1)
  have he : val e ≤ max 0 (1-val z/274860000) := by
    have h : z ≤ (z/274860000+1)*274860000 :=
      (Nat.lt_mul_div_succ z (show 0 < 274860000 by decide)).le.trans_eq (mul_comm _ _)
    have h' := val_le.mpr h
    rw [mul_comm,val_scale] at h'
    norm_num at h'
    unfold e
    rw [val_ramp,val_unit]
    exact max_le_max le_rfl (by linarith only [h'])
  have h₁ : 0 < 4001*(unit+e) := by have := unit_pos; positivity
  let y := 1000*e*e/(4001*(unit+e))
  have hy : y*(4001*(unit+e)) ≤ 1000*e*e := Nat.div_mul_le_self _ _
  have hy' : val y ≤ (val e)^2/(4001/1000*(1+val e)) := by
    have hz := Nat.cast_le (α := ℚ) |>.mpr hy
    push_cast at hz
    have hu := unit_q
    unfold val Certificate.rat
    field_simp
    linarith only [hz]
  have hsmall : val 11235955 ≤ 10/89 := by norm_num [val,Certificate.rat,unit]
  have hcut := reciprocal_anti (u := val z) (v := 274860000*(1-val e))
  by_cases hneg : 1-val z/274860000 ≤ 0
  · rw [max_eq_left hneg] at he
    have h₀ : val e = 0 := le_antisymm he (val_nn _)
    rw [h₀] at hy'
    have hh : val y ≤ 0 := by simpa using hy'
    exact le_trans (val_le.mpr (min_le_right _ y)) (hh.trans (reciprocal_nn _))
  · rw [max_eq_right (le_of_not_ge hneg)] at he
    apply le_trans _ (hcut (by linarith only [he]))
    unfold reciprocalN reciprocal
    dsimp only
    rw [val_min,show 1-274860000*(1-val e)/274860000 = val e by ring,
      max_eq_right (val_nn _)]
    exact min_le_min hsmall hy'
theorem reciprocalN_le {z : ℕ} {v : ℚ} (h : v ≤ val z) :
    val (reciprocalN z) ≤ reciprocal v :=
  (reciprocalN_bound _).trans (reciprocal_anti h)
theorem reciprocalN_pos {z : ℕ} (h : 0 < val (reciprocalN z)) : 0 < reciprocal (val z) :=
  h.trans_le (reciprocalN_bound _)
end Iris71.Dual
end
end UnitSky002

section UnitPressureCap
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

namespace Iris71.Residual4
variable {R u s b Q q ρ x p p₂ p₃ : ℚ} (P : Residual4 R)

/-- Keep the residual explicit so that pressure and motion can be applied
to the same row of the filtration. -/
def pressureAt (u s b Q : ℚ) : Prop :=
  Q * u * min u s * min u (childCap s) / childCap s ≤
    if u ≤ s then P.pre (b / (u+b))
    else P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b))

def postBound (a d y p p₂ p₃ ρ : ℚ) : ℚ :=
  1 - (1-a)*p - a*(1-d)*p₂ - a*d*(1-y)*p₃ - a*d*y*ρ

theorem post_bound {a d y : ℚ} (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hp : 0 ≤ p) (ht : p ≤ P.r₁) (h₂ : p₂^3 ≤ p^2*ρ) (h₃ : p₃^3 ≤ p*ρ^2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    P.post a d y ≤ postBound a d y p p₂ p₃ ρ := by
  have hr := hρ.trans_lt hR
  have hr₂ : p₂ ≤ P.r₂ := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (P.toResidual3.pos₂ hr).le
    exact h₂.trans ((mul_le_mul (pow_le_pow_left₀ hp ht 2) hR.le hρ
      (sq_nonneg _)).trans (P.rank₂ hr))
  have hr₃ : p₃ ≤ P.r₃ := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (P.toResidual3.pos₃ hr).le
    exact h₃.trans ((mul_le_mul ht (pow_le_pow_left₀ hρ hR.le 2) (sq_nonneg _)
      (hp.trans ht)).trans (P.rank₃ hr))
  have u₁ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha')
  have u₂ := mul_le_mul_of_nonneg_left hr₂ (mul_nonneg ha (sub_nonneg.mpr hd'))
  have u₃ := mul_le_mul_of_nonneg_left hr₃ (mul_nonneg (mul_nonneg ha hd) (sub_nonneg.mpr hy'))
  have u₄ := mul_le_mul_of_nonneg_left (hR.le.trans P.rank₄) (mul_nonneg (mul_nonneg ha hd) hy)
  unfold post postBound
  linarith only [u₁,u₂,u₃,u₄]

theorem pressure_cap (hP : P.pressureAt u s b Q) (hs : 0 < s)
    (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hx : s ≤ x) (hu : x < u) (hp : 0 ≤ p)
    (h₂ : p₂^3 ≤ p^2*ρ) (h₃ : p₃^3 ≤ p*ρ^2)
    (ht : postBound ((s+b)/(x+b)) ((childCap s+b)/(x+b)) (b/(x+b)) p p₂ p₃ ρ ≤
      q*x*s) : P.r₁ < p := by
  by_contra! hle
  have hsu := hx.trans_lt hu
  have hx' := hs.trans_le hx
  have hu' := hx'.trans hu
  have hc := childCap_pos hs
  have hd := (childCap_le s).trans hx
  unfold pressureAt at hP
  rw [min_eq_right hsu.le,min_eq_right (hd.trans hu.le),ite_eq_right hsu.not_ge] at hP
  have hxb : 0 < x+b := by positivity
  have ha : (s+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hd' : (childCap s+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hy : b/(x+b) ≤ 1 := (div_le_one hxb).mpr (by linarith)
  have hra := P.post_bound (a:=(s+b)/(x+b)) (d:=(childCap s+b)/(x+b)) (y:=b/(x+b))
    hρ hR hp hle h₂ h₃ (by positivity) ha (by positivity) hd'
    (by positivity) hy
  have hm : P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b)) ≤
      P.post ((s+b)/(x+b)) ((childCap s+b)/(x+b)) (b/(x+b)) := by
    have h₁ := sub_nonneg.mpr P.step₂
    have h₂' := sub_nonneg.mpr P.step₃
    have h₃' := sub_nonneg.mpr P.step₄
    unfold post
    gcongr
  apply (hP.trans (hm.trans (hra.trans ht))).not_gt
  calc
    q * x * s < q * u * s := by gcongr
    _ ≤ Q * u * s := by gcongr
    _ = Q * u * s * childCap s / childCap s := by field_simp
end Iris71.Residual4

namespace Iris71.Certificate
open Residual4

variable {n S s b v r x p p₂ p₃ i : ℕ} {R u Q : ℚ}

/-- All quantities use denominator S except for the pressure lower bound v/r
and the rank floor i/n. The target time is the starting time plus x/S. -/
def capTest (n S s b v r x p p₂ p₃ i : ℕ) : Prop :=
  let D := x+b
  let A := s+b
  let E := childCapN s+b
  s ≤ x ∧ p₂^3*n ≤ p^2*i*S ∧ p₃^3*n^2 ≤ p*i^2*S^2 ∧
    r*S^2*n*D^3 ≤ v*x*s*n*D^3 + r*S*n*((x-s)*p*D^2 + A*(x-childCapN s)*p₂*D +
      A*E*x*p₃) + r*S^2*A*E*b*i

instance : Decidable (capTest n S s b v r x p p₂ p₃ i) := by
  unfold capTest
  infer_instance

private theorem cap_algebra {n S s b v r x p p₂ p₃ i d : ℚ}
    (hn : 0 < n) (hS : 0 < S) (hr : 0 < r) (hD : 0 < x+b)
    (h : r*S^2*n*(x+b)^3 ≤ v*x*s*n*(x+b)^3 +
      r*S*n*((x-s)*p*(x+b)^2 + (s+b)*(x-d)*p₂*(x+b) + (s+b)*(d+b)*x*p₃) +
      r*S^2*(s+b)*(d+b)*b*i) :
    postBound ((s+b)/(x+b)) ((d+b)/(x+b)) (b/(x+b)) (p/S) (p₂/S) (p₃/S) (i/n) ≤
      v/r*(x/S)*(s/S) := by
  unfold postBound
  field_simp
  linarith only [h]

theorem capTest.bound (hn : 0 < n) (hS : S = 100000000) (hr : 0 < r) (hb : 0 < b)
    (h : capTest n S s b v r x p p₂ p₃ i) :
    rat S s ≤ rat S x ∧
    rat S p₂ ^ 3 ≤ rat S p ^ 2 * strip n i ∧
    rat S p₃ ^ 3 ≤ rat S p * strip n i ^ 2 ∧
    postBound ((rat S s+rat S b)/(rat S x+rat S b))
      ((childCap (rat S s)+rat S b)/(rat S x+rat S b)) (rat S b/(rat S x+rat S b))
      (rat S p) (rat S p₂) (rat S p₃) (strip n i) ≤ rat r v*rat S x*rat S s := by
  obtain ⟨hx,h₂,h₃,ht⟩ := h
  have hS₀ : 0 < S := by omega
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS₀
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have hr' : 0 < (r:ℚ) := by exact_mod_cast hr
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  refine ⟨(rat_le hS₀).mpr hx,?_,?_,?_⟩
  · have ht' : (p₂:ℚ)^3*n ≤ (p:ℚ)^2*i*S := by exact_mod_cast h₂
    unfold rat strip
    field_simp
    linarith only [ht']
  · have ht' : (p₃:ℚ)^3*n^2 ≤ (p:ℚ)*i^2*S^2 := by exact_mod_cast h₃
    unfold rat strip
    field_simp
    linarith only [ht']
  · have hd : childCapN s ≤ x := (min_le_left _ _).trans hx
    rw [←capN_rat hS]
    unfold rat strip
    rw [←add_div,←add_div,←add_div,div_div_div_cancel_right₀ hS'.ne',
      div_div_div_cancel_right₀ hS'.ne',div_div_div_cancel_right₀ hS'.ne']
    apply cap_algebra hn' hS' hr' (by positivity)
    rw [←Nat.cast_sub hx,←Nat.cast_sub hd]
    exact_mod_cast ht

theorem capTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r) (hv : 0 < v)
    (h : capTest n S s b v r x p p₂ p₃ i)
    {P : Residual4 R} (hP : P.pressureAt u (rat S s) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R) (hu : rat S x < u) :
    P.r₁ < rat S p := by
  have hS₀ : 0 < S := by omega
  obtain ⟨hx,h₂,h₃,ht⟩ := capTest.bound hn hS hr hb h
  exact P.pressure_cap hP (rat_pos hS₀ hs) (rat_pos hS₀ hb) (rat_pos hr hv)
    hQ (strip_nonneg n i) hR hx hu (rat_nonneg _ _) h₂ h₃ ht

end Iris71.Certificate
end UnitPressureCap

section UnitSky003
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisDualTime -/
section
namespace Iris71.Dual
structure Phase where
  C : ℕ
  L : ℕ
  L₀ : ℕ
  L₂ : ℕ
  base : ℕ
  s : ℕ
  early : ℕ
  late : ℕ
  axis : ℕ
  loss : ℕ
  proper : ℕ
  curve : ℕ
def first : Phase :=
  ⟨1798103000,51786,11434,268708,17449,213520279,4,6,3717994,1251000000,8400,157⟩
def second : Phase :=
  ⟨1713300000,55705,15353,276546,18429,202000000,5,7,3926726,1350000000,12700,270⟩
def Window.r (W : Window) : ℕ := if W.l ≤ 820000 then 0 else W.l-250000
def Active (z : Entry) (r : ℚ) : Prop :=
  val 820000 < z.t ∧ 0 < r ∧ r ≤ z.t-val 250000
def Phase.eta (P : Phase) (r : ℚ) :=
  if r ≤ val 1100000 then P.early*r
  else if val 1175000 ≤ r then P.late*(r+val 205000) else P.late*r
def Phase.etaN (P : Phase) (r : ℕ) :=
  if r ≤ 1100000 then P.early*r
  else if 1175000 ≤ r then P.late*(r+205000) else P.late*r
def Phase.line (P : Phase) (r d : ℚ) :=
  P.base*r*reciprocal (P.L*d)/d
def Phase.lineN (P : Phase) (r d : ℕ) :=
  «over» (times (P.base*r) (reciprocalN (P.L*d))) d
/-- On the shorter frames the integer defect vanishes. Round the reduced
    upper bound upward before dividing by the available time. -/
def Phase.narrow (P : Phase) := (100*P.C+100)/101
def Phase.cartSize (P : Phase) (r : ℚ) :=
  if val 4000000 ≤ r ∧ P.C ≤ 2000000000 then P.narrow else P.C
def Phase.cart (P : Phase) (r : ℚ) := P.line r (val (P.cartSize r)/r)
def Phase.cartN (P : Phase) (r : ℕ) :=
  P.lineN r (overUp (if 4000000 ≤ r ∧ P.C ≤ 2000000000 then P.narrow else P.C) r)
def Phase.direct (P : Phase) (r d cap : ℚ) :=
  min (P.line r d) (P.base*r/(8*cap))
def Phase.directN (P : Phase) (r d cap : ℕ) :=
  min (P.lineN r d) («over» (P.base*r) (8*cap))
def Phase.payout (P : Phase) (r q : ℚ) := min (P.eta r) (max (P.cart r) q)
def Phase.payoutN (P : Phase) (r q : ℕ) := min (P.etaN r) (max (P.cartN r) q)
def Phase.Paid (P : Phase) (z : Entry) (f : ℚ → ℚ) : Prop :=
  ∀ r, Active z r → P.payout r (f r)*z.N ≤ z.Q
def Phase.Plain (P : Phase) (z : Entry) := P.Paid z (fun _ => 0)
variable {P : Phase} {r d c q : ℕ} {x y : ℚ} {z : Entry} {W : Window}
theorem Window.active (hw : W.Inside z) (hr : 0 < W.r) : Active z (val W.r) := by
  unfold r at hr
  split at hr
  · omega
  rename_i hn
  have h := lt_of_not_ge hn
  refine ⟨lt_of_lt_of_le ?_ hw.left,?_,?_⟩
  · exact lt_of_not_ge fun hh => hn (val_le.mp hh)
  · rw [r,ite_eq_right hn]
    exact val_pos hr
  · rw [r,ite_eq_right hn,val_sub (by omega)]
    linarith only [hw.left]
theorem Phase.etaN_eq (P : Phase) (r : ℕ) : val (P.etaN r) = P.eta (val r) := by
  unfold etaN eta
  simp only [val_le]
  split
  · rw [val_scale]
  split
  · rw [val_scale,val_add]
  rw [val_scale]
theorem Phase.lineN_le (P : Phase) (r : ℕ) (hx : 0 < x) (hd : x ≤ val d) :
    val (P.lineN r d) ≤ P.line (val r) x := by
  unfold lineN line
  have hr : P.L*x ≤ val (P.L*d) := by
    rw [val_scale]
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  have hleft := (over_le (times (P.base*r) (reciprocalN (P.L*d))) d).trans (times_le _ _)
  rw [val_scale] at hleft
  apply (le_div_iff₀ hx).mpr
  exact (mul_le_mul_of_nonneg_left hd (val_nn _)).trans (hleft.trans
    (mul_le_mul_of_nonneg_left (reciprocalN_le hr) (mul_nonneg (Nat.cast_nonneg _) (val_nn _))))
theorem Phase.cartN_le (hP : 0 < P.C) (hr : 0 < r) :
    val (P.cartN r) ≤ P.cart (val r) := by
  unfold cartN cart cartSize
  simp only [val_le]
  refine P.lineN_le r (div_pos (val_pos ?_) (val_pos hr)) (div_over _ hr)
  split
  · unfold narrow
    omega
  · exact hP
theorem Phase.directN_le (P : Phase) (r : ℕ) (hx : 0 < x) (hd : x ≤ val d)
    (hc : 0 < c) : val (P.directN r d c) ≤ P.direct (val r) x (val c) := by
  unfold directN direct
  rw [val_min]
  refine min_le_min (P.lineN_le _ hx hd) ?_
  have hh := over_div (P.base*r) (show 0 < 8*c by omega)
  rw [val_scale,val_scale] at hh
  norm_num at hh
  exact hh
theorem Phase.Paid.localBound_at {f : ℚ → ℚ} (hP : 0 < P.C)
    (h : Active z (val W.r) → P.payout (val W.r) (f (val W.r))*z.N ≤ z.Q)
    (hb : z.Basic) (hw : W.Inside z)
    (hq : Active z (val W.r) → val q ≤ f (val W.r)) :
    val (P.payoutN W.r q) * z.N ≤ z.Q := by
  rcases Nat.eq_zero_or_pos W.r with he|hr
  · simp [payoutN,he,etaN, hb.charge]
  have ha := Window.active hw hr
  apply le_trans _ (h ha)
  apply mul_le_mul_of_nonneg_right _ hb.samples
  unfold payoutN payout
  rw [val_min,val_max,etaN_eq]
  exact min_le_min le_rfl (max_le_max (cartN_le hP hr) (hq ha))
theorem Phase.Paid.localBound {f : ℚ → ℚ} (hP : 0 < P.C) (h : P.Paid z f)
    (hb : z.Basic) (hw : W.Inside z)
    (hq : Active z (val W.r) → val q ≤ f (val W.r)) :
    val (P.payoutN W.r q) * z.N ≤ z.Q :=
  Phase.Paid.localBound_at (f := f) hP (h _) hb hw hq
theorem Phase.Plain.localBound (hP : 0 < P.C) (h : P.Plain z)
    (hb : z.Basic) (hw : W.Inside z) :
    val (P.payoutN W.r 0) * z.N ≤ z.Q :=
  Phase.Paid.localBound hP h hb hw (fun _ => val_zero.le)
end Iris71.Dual
end

/- AtlasRees71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71
open AddMonoidAlgebra
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
abbrev Grade := ℕ × ℕ
abbrev BigRing (L : Type*) [Field L] := AddMonoidAlgebra L Grade
def cell (A B : Submodule K L) (d : Grade) : Submodule K L :=
  A ^ d.1 * B ^ d.2
variable {A B : Submodule K L}
theorem cell_add (A B : Submodule K L) (d e : Grade) :
    cell A B (d+e) = cell A B d * cell A B e := by
  simp only [cell,Prod.fst_add, Prod.snd_add,pow_add]
  ac_rfl
theorem cell_mul {d e : Grade} {x y : L} (hx : x ∈ cell A B d)
    (hy : y ∈ cell A B e) : x*y ∈ cell A B (d+e) := by
  rw [cell_add]
  exact Submodule.mul_mem_mul hx hy
theorem convolution {W U V : Grade → Submodule K L} {f g : BigRing L}
    (hf : ∀ d, f.coeff d ∈ U d) (hg : ∀ d, g.coeff d ∈ V d)
    (hm : ∀ d e x y, x ∈ U d → y ∈ V e → x*y ∈ W (d+e)) (n : Grade) :
    (f*g).coeff n ∈ W n := by
  classical
  rw [coeff_mul]
  simp only [Finsupp.sum]
  apply Submodule.sum_mem
  intro d hd
  apply Submodule.sum_mem
  intro e he
  split
  · next h => rw [← h]; exact hm _ _ _ _ (hf d) (hg e)
  · exact Submodule.zero_mem _
theorem single_system {U : Grade → Submodule K L} {d : Grade} {x : L}
    (hx : x ∈ U d) : ∀ n, (single d x : BigRing L).coeff n ∈ U n := by
  classical
  intro n
  rw [coeff_single, Finsupp.single_apply]
  split
  · next h => rwa [← h]
  · exact Submodule.zero_mem _
def rees (A B : Submodule K L) : Subalgebra K (BigRing L) where
  carrier := {f | ∀ d, f.coeff d ∈ cell A B d}
  add_mem' := fun hf hg d => (cell A B d).add_mem (hf d) (hg d)
  zero_mem' := fun d => (cell A B d).zero_mem
  one_mem' := single_system (d:=0) (x:=1) (by
    simp [cell])
  mul_mem' := fun hf hg => convolution hf hg (fun _ _ _ _ => cell_mul)
  algebraMap_mem' := fun r => single_system (d:=0) (x:=algebraMap K L r) (by
    simp [cell])
theorem monomial_mem {d : Grade} {x : L} (hx : x ∈ cell A B d) :
    single d x ∈ rees A B := single_system hx
theorem coeff_mem (f : rees A B) (d : Grade) : f.val.coeff d ∈ cell A B d :=
  f.property d
theorem single_linear (d : Grade) :
    ∃ f : L →ₗ[K] BigRing L, ∀ x, f x = single d x := by
  refine ⟨{ toFun := single d
            map_add' := single_add d
            map_smul' := ?_ }, fun _ => rfl⟩
  intro r x
  ext t
  simp [Finsupp.single_apply]
theorem generated_power {d : Grade} {R : Subalgebra K (BigRing L)}
    (h : ∀ x ∈ A, single d x ∈ R) (n : ℕ) {y : L} (hy : y ∈ A^n) :
    single (n • d) y ∈ R := by
  refine Submodule.pow_induction_on_left' A
    (C:=fun i x _ => single (i • d) x ∈ R) ?_ ?_ ?_ hy
  · intro r
    rw [zero_smul]
    exact R.algebraMap_mem r
  · intro x y i _ _ hx hy
    rw [single_add]
    exact R.add_mem hx hy
  · intro x hx i y _ hiy
    rw [succ_nsmul, add_comm, ← single_mul_single]
    exact R.mul_mem (h x hx) hiy
theorem generated {R : Subalgebra K (BigRing L)}
    (ha : ∀ x ∈ A, single ((1,0) : Grade) x ∈ R)
    (hb : ∀ x ∈ B, single ((0,1) : Grade) x ∈ R) : rees A B ≤ R := by
  intro f hf
  have h : ∀ d, f.coeff d ∈ cell A B d := hf
  rw [← sum_coeff_single f]
  apply Subalgebra.sum_mem
  intro d _
  rcases d with ⟨i,j⟩
  apply Submodule.mul_induction_on (M:=A^i) (N:=B^j)
      (C:=fun u => single ((i,j) : Grade) u ∈ R) (h (i,j))
  · intro x hx y hy
    have h' := R.mul_mem (generated_power ha i hx) (generated_power hb j hy)
    rw [single_mul_single] at h'
    simpa [Prod.smul_mk] using h'
  · intro x y hx hy
    rw [single_add]
    exact R.add_mem hx hy
theorem generated_span {T : Set L} {d : Grade} {R : Subalgebra K (BigRing L)}
    (ht : ∀ x ∈ T, single d x ∈ R) : ∀ x ∈ Submodule.span K T, single d x ∈ R := by
  obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) d
  have h : Submodule.span K T ≤ R.toSubmodule.comap f := by
    apply Submodule.span_le.mpr
    intro x hx
    change f x ∈ R
    rw [hf]
    exact ht _ hx
  intro x hx
  rw [← hf]
  exact h hx
theorem rees_finite (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B] :
    Algebra.FiniteType K (rees A B) := by
  obtain ⟨a,fa,ea⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K A))
  obtain ⟨b,fb,eb⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K B))
  let T := (single ((1,0) : Grade)) '' a ∪ (single ((0,1) : Grade)) '' b
  have finite : T.Finite := (fa.image _).union (fb.image _)
  have eq : Algebra.adjoin K T = rees A B := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro z (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
      · apply monomial_mem
        have hm : x ∈ A := ea ▸ Submodule.subset_span hx
        simpa [cell] using hm
      · apply monomial_mem
        have hm : x ∈ B := eb ▸ Submodule.subset_span hx
        simpa [cell] using hm
    · apply generated
      · rw [← ea]
        exact generated_span (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ ⟨x,hx,rfl⟩))
      · rw [← eb]
        exact generated_span (fun x hx => Algebra.subset_adjoin (Set.mem_union_right _ ⟨x,hx,rfl⟩))
  rw [← eq]
  exact Algebra.FiniteType.adjoin_of_finite finite
theorem noetherian_rees (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B] :
    IsNoetherianRing (rees A B) := by
  have := rees_finite A B
  exact Algebra.FiniteType.isNoetherianRing K _
end Atlas71
end
end

/- AtlasColon71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71
open AddMonoidAlgebra
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
def slot (A B : Submodule K L) (n : ℕ) (d : Grade) : Submodule K L where
  carrier := {x | (∀ b ∈ B, x*b ∈ cell A B d) ∧
    (n < d.2 → x ∈ cell A B (d.1,d.2-1))}
  add_mem' := by
    intro x y hx hy
    constructor
    · intro b hb
      rw [add_mul]
      exact Submodule.add_mem _ (hx.1 b hb) (hy.1 b hb)
    · exact fun h => Submodule.add_mem _ (hx.2 h) (hy.2 h)
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    constructor
    · intro b hb
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r (hx.1 b hb)
    · exact fun h => Submodule.smul_mem _ r (hx.2 h)
theorem cell_succ (A B : Submodule K L) (i j : ℕ) :
    cell A B (i,j+1) = cell A B (i,j) * B := by
  simp only [cell,pow_succ,mul_assoc]
variable {A B : Submodule K L}
theorem slot_mul (n : ℕ) (d e : Grade) (x y : L)
    (hx : x ∈ cell A B d) (hy : y ∈ slot A B n e) :
    x*y ∈ slot A B n (d+e) := by
  constructor
  · intro b hb
    rw [mul_assoc]
    exact cell_mul hx (hy.1 b hb)
  · rcases d with ⟨i,_|j⟩
    · intro h
      have h' : n < e.2 := by simpa using h
      simpa using cell_mul hx (hy.2 h')
    · intro _
      have eq : (((i,j+1) + e : Grade).1, ((i,j+1) + e : Grade).2 - 1) =
          ((i,j):Grade) + e := by ext <;> simp
      rw [eq]
      rw [cell_succ] at hx
      apply Submodule.mul_induction_on (C:=fun u => u*y ∈ cell A B ((i,j)+e)) hx
      · intro a ha b hb
        rw [mul_assoc, mul_comm b]
        exact cell_mul ha (hy.1 b hb)
      · intro a b ha hb
        rw [add_mul]
        exact Submodule.add_mem _ ha hb
def slotIdeal (A B : Submodule K L) (n : ℕ) : Ideal (rees A B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ slot A B n d}
  add_mem' := fun hf hg d => Submodule.add_mem _ (hf d) (hg d)
  zero_mem' := fun _ => Submodule.zero_mem _
  smul_mem' := fun f _ hg => convolution (coeff_mem f) hg (slot_mul n)
def slotChain (A B : Submodule K L) : ℕ →o Ideal (rees A B) where
  toFun := slotIdeal A B
  monotone' := by
    intro n m h f hf d
    exact ⟨(hf d).1,fun k => (hf d).2 (lt_of_le_of_lt h k)⟩
theorem eventual_colon (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B] :
    ∃ n, ∀ i j : ℕ, n < j → ∀ x ∈ cell A B (i,j),
      (∀ b ∈ B, x*b ∈ cell A B (i,j)) → x ∈ cell A B (i,j-1) := by
  have : IsNoetherianRing (rees A B) := noetherian_rees _ _
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (rees A B) (rees A B)) (slotChain A B)
  refine ⟨n,?_⟩
  intro i j hj x hx hb
  let f : rees A B := ⟨single ((i,j):Grade) x, monomial_mem hx⟩
  have hs : x ∈ slot A B j (i,j) := ⟨hb,fun h => False.elim (lt_irrefl _ h)⟩
  have hf : f ∈ slotChain A B n := by
    rw [hn j hj.le]
    exact single_system hs
  have h : (single ((i,j):Grade) x : BigRing L).coeff (i,j) ∈ slot A B n (i,j) :=
    hf (i,j)
  rw [coeff_single, Finsupp.single_eq_same] at h
  exact h.2 hj
end Atlas71
end
end

/- AtlasAvoid71 -/
section
set_option maxHeartbeats 380000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71
theorem avoid {K R W M : Type*} [Field K] [Infinite K]
    [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ρ : W →ₗ[K] R) (h : ∀ m : M, (∀ b, ρ b • m = 0) → m = 0)
    {ι : Type*} [Finite ι] (U : ι → Submodule K W) (hu : ∀ i, U i ≠ ⊤) :
    ∃ b : W, (∀ i, b ∉ U i) ∧ ∀ m : M, ρ b • m = 0 → m = 0 := by
  classical
  let T := associatedPrimes R M
  have : Finite T := (associatedPrimes.finite R M).to_subtype
  let bad : T → Submodule K W := fun P => (P.val.restrictScalars K).comap ρ
  have hb : ∀ P, bad P ≠ ⊤ := by
    intro P hp
    obtain ⟨prime,x,hx⟩ := isAssociatedPrime_iff.mp P.property
    have hx0 : x = 0 := by
      apply h
      intro b
      have h1 : ρ b ∈ P.val := show b ∈ bad P by simp [hp]
      simpa [hx,Submodule.mem_colon_singleton] using h1
    exact prime.ne_top (by simp [hx,hx0])
  obtain ⟨b,hb'⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (Sum.elim U bad) (by rintro (i|P); exact hu i; exact hb P)
  refine ⟨b,fun i => hb' (.inl i),?_⟩
  intro m hm
  by_contra hne
  have h1 : ρ b ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨m,hne,hm⟩
  obtain ⟨P,hP,h'⟩ := Set.mem_iUnion₂.mp h1
  exact hb' (.inr ⟨P,hP⟩) h'
theorem avoid_sub {K R W M : Type*} [Field K] [Infinite K]
    [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ρ : W →ₗ[K] R) (S : Submodule R M)
    (h : ∀ m : M, (∀ b, ρ b • m ∈ S) → m ∈ S)
    {ι : Type*} [Finite ι] (U : ι → Submodule K W) (hu : ∀ i, U i ≠ ⊤) :
    ∃ b : W, (∀ i, b ∉ U i) ∧ ∀ m : M, ρ b • m ∈ S → m ∈ S := by
  have ht : ∀ m : M ⧸ S, (∀ b, ρ b • m = 0) → m = 0 := by
    intro m
    obtain ⟨f,rfl⟩ := S.mkQ_surjective m
    simp only [Submodule.mkQ_apply,← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact h f
  obtain ⟨b,hb,reg⟩ := avoid ρ ht U hu
  refine ⟨b,hb,?_⟩
  intro m hm
  have h0 := reg (Submodule.Quotient.mk m)
  simpa only [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] using
    h0 (by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hm)
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
open AddMonoidAlgebra
def sectionMap (A B : Submodule K L) : B →ₗ[K] rees A B where
  toFun := fun b => ⟨single ((0,1):Grade) b.val, monomial_mem (by simp [cell])⟩
  map_add' := fun b c => Subtype.ext (single_add _ b.val c.val)
  map_smul' := by
    intro k b
    apply Subtype.ext
    obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) (0,1)
    change single ((0,1):Grade) (k • b.val) = k • single ((0,1):Grade) b.val
    rw [← hf,← hf,map_smul]
def tailCell (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) (d : Grade) :
    Submodule K L := if d.2 ≤ n then ⊥ else ⊤
def tailIdeal (A B : Submodule K L) (n : ℕ) : Ideal (rees A B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ tailCell K L n d}
  add_mem' := fun hf hg d => Submodule.add_mem _ (hf d) (hg d)
  zero_mem' := fun _ => Submodule.zero_mem _
  smul_mem' := by
    intro f g hg
    apply convolution (coeff_mem f) hg
    intro d e x y _ hy
    by_cases h : e.2 ≤ n
    · simp [tailCell,h] at hy
      simp [hy]
    · have h' : ¬ d.2+e.2 ≤ n := by omega
      simp [tailCell,h']
def prevCell (A B : Submodule K L) (d : Grade) : Submodule K L :=
  if d.2 = 0 then ⊥ else cell A B (d.1,d.2-1)
def prevIdeal (A B : Submodule K L) : Ideal (rees A B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ prevCell A B d}
  add_mem' := fun hf hg d => Submodule.add_mem _ (hf d) (hg d)
  zero_mem' := fun _ => Submodule.zero_mem _
  smul_mem' := by
    intro f g hg
    apply convolution (coeff_mem f) hg
    intro d e x y hx hy
    rcases e with ⟨i,_|j⟩
    · simp [prevCell] at hy
      simp [hy]
    · simp [prevCell] at hy ⊢
      have ht := cell_mul hx hy
      rw [show d + ((i,j):Grade) = (d.1+i,d.2+j) by rfl] at ht
      exact ht
variable {A B : Submodule K L}
theorem section_at (b : B) (f : rees A B) (d : Grade) :
    (sectionMap A B b * f).val.coeff (((0,1):Grade) + d) = b.val * f.val.coeff d :=
  coeff_single_mul_eq_mul_coeff _ (by simp)
theorem tail_prev (n : ℕ) (hc : ∀ i j : ℕ, n < j → ∀ x ∈ cell A B (i,j),
      (∀ b ∈ B, x*b ∈ cell A B (i,j)) → x ∈ cell A B (i,j-1))
    {f : rees A B} (hf : f ∈ tailIdeal A B n)
    (h : ∀ b, sectionMap A B b * f ∈ prevIdeal A B) : f ∈ prevIdeal A B := by
  rintro ⟨i,j⟩
  by_cases hj : j ≤ n
  · have hz := hf (i,j)
    simp [tailCell,hj] at hz
    simp [hz]
  · have h' : j ≠ 0 := by omega
    simp only [prevCell,h',ite_false]
    apply hc i j (by omega) _ (coeff_mem f (i,j))
    intro b hb
    have H := h ⟨b,hb⟩ (((0,1):Grade)+(i,j))
    rw [section_at, mul_comm] at H
    simpa [prevCell] using H
theorem choose_section [Infinite K] (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B]
    {ι : Type*} [Finite ι] (U : ι → Submodule K B) (hU : ∀ i, U i ≠ ⊤) :
    ∃ b : B, (∀ i, b ∉ U i) ∧ ∃ n : ℕ, ∀ i j, n ≤ j → ∀ x ∈ cell A B (i,j+1),
      b.val * x ∈ cell A B (i,j+1) → x ∈ cell A B (i,j) := by
  have : IsNoetherianRing (rees A B) := noetherian_rees A B
  obtain ⟨n,hc⟩ := eventual_colon A B
  let T : Submodule (rees A B) (rees A B) := tailIdeal A B n
  let S := (prevIdeal A B).submoduleOf T
  have ht : ∀ m : T, (∀ b, sectionMap A B b • m ∈ S) → m ∈ S :=
    fun f => tail_prev n hc f.property
  obtain ⟨b,hb,reg⟩ := avoid_sub (M:=↥T) (sectionMap A B) S ht U hU
  refine ⟨b,hb,n,?_⟩
  intro i j hj x hx hbx
  let d : Grade := (i,j+1)
  let f : rees A B := ⟨single d x, monomial_mem hx⟩
  have hf : f ∈ T := by
    apply single_system (U:=tailCell K L n)
    simp [tailCell,d,show ¬j+1 ≤ n by omega]
  have h0 : sectionMap A B b * f ∈ prevIdeal A B := by
    change ∀ u, (single ((0,1):Grade) b.val * single d x : BigRing L).coeff u ∈ prevCell A B u
    rw [single_mul_single]
    apply single_system
    simpa [prevCell,d] using hbx
  let z : T := ⟨f,hf⟩
  have h1 := reg z h0
  have h2 : (single d x : BigRing L).coeff d ∈ prevCell A B d := h1 d
  rw [coeff_single,Finsupp.single_eq_same] at h2
  simpa [prevCell,d] using h2
end Atlas71
end
end

/- AtlasMulti71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
abbrev G (ι : Type*) := ι → ℕ
abbrev RingM (ι L : Type*) [CommRing L] := AddMonoidAlgebra L (G ι)
def unitAt (i : ι) : G ι := fun j => if j=i then 1 else 0
def piece (V : ι → Submodule K L) (d : G ι) : Submodule K L := ∏ i, V i ^ d i
@[simp] theorem piece_zero (V : ι → Submodule K L) : piece V 0 = 1 := by simp [piece]
@[simp] theorem piece_unit (V : ι → Submodule K L) (i : ι) :
    piece V (unitAt i) = V i := by
  unfold piece
  rw [prod_eq_single i]
  · simp [unitAt]
  · intro j _ hj
    simp [unitAt,hj]
  · simp
theorem unit_sum (d : G ι) : ∑ i, d i • unitAt i = d := by
  funext j
  rw [Finset.sum_apply,sum_eq_single j]
  · simp [unitAt]
  · intro i _ hi
    simp [unitAt,Ne.symm hi]
  · simp
theorem piece_add (V : ι → Submodule K L) (d e : G ι) :
    piece V (d+e) = piece V d * piece V e := by simp [piece,pow_add,prod_mul_distrib]
theorem cell_mul {d e : G ι} {x y : L} (hx : x ∈ piece V d)
    (hy : y ∈ piece V e) : x*y ∈ piece V (d+e) := by
  rw [piece_add]
  exact Submodule.mul_mem_mul hx hy
theorem convolution {W U V : G ι → Submodule K L} {f g : RingM ι L}
    (hf : ∀ d, f.coeff d ∈ U d) (hg : ∀ d, g.coeff d ∈ V d)
    (hm : ∀ d e x y, x ∈ U d → y ∈ V e → x*y ∈ W (d+e)) (n : G ι) :
    (f*g).coeff n ∈ W n := by
  classical
  rw [coeff_mul]
  simp only [Finsupp.sum]
  apply Submodule.sum_mem
  intro d hd
  apply Submodule.sum_mem
  intro e he
  split
  · next h => rw [← h]; exact hm _ _ _ _ (hf d) (hg e)
  · exact Submodule.zero_mem _
theorem single_system {U : G ι → Submodule K L} {d : G ι} {x : L}
    (hx : x ∈ U d) : ∀ n, (single d x : RingM ι L).coeff n ∈ U n := by
  classical
  intro n
  rw [coeff_single, Finsupp.single_apply]
  split
  · next h => rwa [← h]
  · exact Submodule.zero_mem _
def rees (V : ι → Submodule K L) : Subalgebra K (RingM ι L) where
  carrier := {f | ∀ d, f.coeff d ∈ piece V d}
  add_mem' := fun hf hg d => (piece V d).add_mem (hf d) (hg d)
  zero_mem' := fun d => (piece V d).zero_mem
  one_mem' := single_system (d:=0) (x:=1) (by
    rw [piece_zero]; exact Submodule.one_le.mp le_rfl)
  mul_mem' := fun hf hg => convolution hf hg (fun _ _ _ _ => cell_mul)
  algebraMap_mem' := fun r => single_system (d:=0) (x:=algebraMap K L r) (by
    simp)
theorem monomial_mem {d : G ι} {x : L} (hx : x ∈ piece V d) :
    single d x ∈ rees V := single_system hx
theorem coeff_mem (f : rees V) (d : G ι) : f.val.coeff d ∈ piece V d :=
  f.property d
theorem single_linear (d : G ι) :
    ∃ f : L →ₗ[K] RingM ι L, ∀ x, f x = single d x := by
  refine ⟨{ toFun := single d
            map_add' := single_add d
            map_smul' := ?_ }, fun _ => rfl⟩
  intro r x
  ext t
  simp [Finsupp.single_apply]
omit [Fintype ι] in
theorem generated_power {d : G ι} {R : Subalgebra K (RingM ι L)}
    (h : ∀ x ∈ A, single d x ∈ R) (n : ℕ) {y : L} (hy : y ∈ A^n) :
    single (n • d) y ∈ R := by
  refine Submodule.pow_induction_on_left' A
    (C:=fun i x _ => single (i • d) x ∈ R) ?_ ?_ ?_ hy
  · intro r
    rw [zero_smul]
    exact R.algebraMap_mem r
  · intro x y i _ _ hx hy
    rw [single_add]
    exact R.add_mem hx hy
  · intro x hx i y _ hiy
    rw [succ_nsmul, add_comm, ← single_mul_single]
    exact R.mul_mem (h x hx) hiy
theorem generated_span {T : Set L} {d : G ι} {R : Subalgebra K (RingM ι L)}
    (ht : ∀ x ∈ T, single d x ∈ R) : ∀ x ∈ Submodule.span K T, single d x ∈ R := by
  obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) d
  have h : Submodule.span K T ≤ R.toSubmodule.comap f := by
    apply Submodule.span_le.mpr
    intro x hx
    change f x ∈ R
    rw [hf]
    exact ht _ hx
  intro x hx
  rw [← hf]
  exact h hx
theorem generated {R : Subalgebra K (RingM ι L)}
    (ha : ∀ i, ∀ x ∈ V i, single (unitAt i) x ∈ R) : rees V ≤ R := by
  intro f hf
  have h : ∀ d, f.coeff d ∈ piece V d := hf
  rw [← sum_coeff_single f]
  apply Subalgebra.sum_mem
  intro d _
  have aux (s : Finset ι) : ∀ x ∈ (∏ i ∈ s, V i ^ d i), single (∑ i ∈ s, d i • unitAt i) x ∈ R := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty,sum_empty]
      intro x hx
      obtain ⟨r,hr⟩ := Submodule.mem_one.mp hx
      rw [← hr]
      exact R.algebraMap_mem r
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi]
      intro x hx
      apply Submodule.mul_induction_on (C:=fun u =>
        single (d i • unitAt i + ∑ j ∈ s, d j • unitAt j) u ∈ R) hx
      · intro a ha' b hb
        rw [← single_mul_single]
        exact R.mul_mem (generated_power (ha i) (d i) ha') (ih _ hb)
      · intro a b ha' hb
        rw [single_add]
        exact R.add_mem ha' hb
  simpa only [unit_sum] using aux univ _ (h d)
theorem rees_finite (V : ι → Submodule K L) [∀ i, Module.Finite K (V i)] :
    Algebra.FiniteType K (rees V) := by
  choose S hS eS using fun i => Submodule.fg_def.mp
    (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (V i)))
  let T := ⋃ i, (single (unitAt i)) '' S i
  have finite : T.Finite := Set.finite_iUnion fun i => (hS i).image _
  have eq : Algebra.adjoin K T = rees V := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro z hz
      obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hz
      apply monomial_mem
      rw [piece_unit,← eS i]
      exact Submodule.subset_span hx
    · apply generated
      intro i
      rw [← eS i]
      exact generated_span (fun x hx => Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩))
  rw [← eq]
  exact Algebra.FiniteType.adjoin_of_finite finite
theorem noetherian_rees (V : ι → Submodule K L) [∀ i, Module.Finite K (V i)] :
    IsNoetherianRing (rees V) := by
  have := rees_finite V
  exact Algebra.FiniteType.isNoetherianRing K _
end Atlas71.Multi
end
end

/- AtlasSheaf71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
def sheet (V : ι → Submodule K L) (B : Submodule K L) (d : G ι) := piece V d * B
theorem sheet_mul {d e : G ι} {x y : L} (hx : x ∈ piece V d) (hy : y ∈ sheet V B e) :
    x*y ∈ sheet V B (d+e) := by
  rw [sheet,piece_add,mul_assoc]
  exact Submodule.mul_mem_mul hx hy
def moduleM (V : ι → Submodule K L) (B : Submodule K L) : Submodule (rees V) (RingM ι L) where
  carrier := {f | ∀ d, f.coeff d ∈ sheet V B d}
  add_mem' := fun hf hg d => (sheet V B d).add_mem (hf d) (hg d)
  zero_mem' := fun d => (sheet V B d).zero_mem
  smul_mem' := fun f _ h => convolution (coeff_mem f) h (fun _ _ _ _ => sheet_mul)
theorem sheet_mem {d : G ι} {x : L} (h : x ∈ sheet V B d) : single d x ∈ moduleM V B :=
  single_system h
theorem sheet_coeff (f : moduleM V B) (d : G ι) : f.val.coeff d ∈ sheet V B d := f.property d
theorem sheet_span (V : ι → Submodule K L) (B : Submodule K L) :
    moduleM V B = Submodule.span (rees V) (single (0 : G ι) '' (B : Set L)) := by
  let «Z» := Submodule.span (rees V) (single (0 : G ι) '' (B : Set L))
  apply le_antisymm
  · intro f hf
    have h : ∀ d, f.coeff d ∈ sheet V B d := hf
    rw [← sum_coeff_single f]
    apply Submodule.sum_mem
    intro d _
    apply Submodule.mul_induction_on (M:=piece V d) (N:=B)
      (C:=fun u => single d u ∈ «Z») (h d)
    · intro x hx y hy
      have hm := «Z».smul_mem (⟨single d x,monomial_mem hx⟩ : rees V)
        (Submodule.subset_span (show single (0 : G ι) y ∈ single (0 : G ι) '' (B : Set L) from ⟨y,hy,rfl⟩))
      change (single d x : RingM ι L) * single (0 : G ι) y ∈ «Z» at hm
      rwa [single_mul_single,add_zero] at hm
    · intro a b ha hb
      rw [single_add]
      exact «Z».add_mem ha hb
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    apply sheet_mem
    simpa [sheet] using (show x ∈ B from hx)
instance moduleM_finite (V : ι → Submodule K L) (B : Submodule K L) [Module.Finite K B] :
    Module.Finite (rees V) (moduleM V B) := by
  obtain ⟨s,fs,es⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K B))
  apply Module.Finite.iff_fg.mpr
  rw [sheet_span]
  let «Z» := Submodule.span (rees V) (single (0 : G ι) '' s)
  have eq : Submodule.span (rees V) (single (0 : G ι) '' (B : Set L)) = «Z» := by
    apply le_antisymm
    · obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) (0 : G ι)
      have h : B ≤ («Z».restrictScalars K).comap f := by
        rw [← es]
        apply Submodule.span_le.mpr
        intro x hx
        change f x ∈ «Z»
        rw [hf]
        exact Submodule.subset_span ⟨x,hx,rfl⟩
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      rw [← hf]
      exact h hx
    · exact Submodule.span_mono (Set.image_mono (by rw [← es];exact Submodule.subset_span))
  rw [eq]
  exact Submodule.fg_span (fs.image _)
theorem finite_piece (V : ι → Submodule K L) [∀ i, Module.Finite K (V i)] (d : G ι) :
    Module.Finite K (piece V d) := by
  suffices ∀ s : Finset ι, Module.Finite K (∏ i ∈ s, V i ^ d i : Submodule K L) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Module.Finite.iff_fg.mpr ⟨{1},by simp [Submodule.one_eq_span]⟩
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact Module.Finite.iff_fg.mpr (((Submodule.FG.of_finite (N:=V i)).pow (d i)).mul Submodule.FG.of_finite)
instance sheet_finite (V : ι → Submodule K L) [∀ i, Module.Finite K (V i)] (B : Submodule K L)
    [Module.Finite K B] (d : G ι) : Module.Finite K (sheet V B d) := by
  have := finite_piece V d
  exact Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=piece V d)).mul Submodule.FG.of_finite)
end Atlas71.Multi
end
end

/- AtlasRegular71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
structure Family (V : ι → Submodule K L) (B : Submodule K L) where
  sub : G ι → Submodule K L
  le : ∀ d, sub d ≤ sheet V B d
  mul : ∀ {d e : G ι} {x y : L}, x ∈ piece V d → y ∈ sub e → x*y ∈ sub (d+e)
variable (S : Family V B)
def Family.lift : Submodule (rees V) (moduleM V B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ S.sub d}
  zero_mem' := fun d => (S.sub d).zero_mem
  add_mem' := fun hf hg d => (S.sub d).add_mem (hf d) (hg d)
  smul_mem' := fun f _ h => convolution (coeff_mem f) h (fun _ _ _ _ => S.mul)
def Family.bar (i : ι) (n : ℕ) (d : G ι) : Submodule K L where
  carrier := {x | (∀ b ∈ V i, x*b ∈ S.sub (d+unitAt i)) ∧ (n < d i → x ∈ S.sub d)}
  add_mem' := fun {x y} hx hy => ⟨fun b hb => by rw [add_mul]; exact (S.sub _).add_mem (hx.1 b hb) (hy.1 b hb),fun h => (S.sub _).add_mem (hx.2 h) (hy.2 h)⟩
  zero_mem' := by simp
  smul_mem' := fun r x hx => ⟨fun b hb => by rw [smul_mul_assoc]; exact (S.sub _).smul_mem _ (hx.1 b hb),fun h => (S.sub _).smul_mem r (hx.2 h)⟩
theorem take_one (h : 0 < d i) : ∃ u : G ι, d = u+unitAt i := by
  refine ⟨d-unitAt i,?_⟩
  funext j
  by_cases hj : j=i
  · simp [unitAt,hj]; omega
  · simp [unitAt,hj]
theorem Family.bar_mul {n : ℕ} (hx : x ∈ piece V d) (hy : y ∈ S.bar i n e) :
    x*y ∈ S.bar i n (d+e) := by
  constructor
  · intro b hb
    rw [mul_assoc,add_assoc]
    exact S.mul hx (hy.1 b hb)
  intro h
  by_cases hd : d i = 0
  · exact S.mul hx (hy.2 (by simpa [hd] using h))
  obtain ⟨u,rfl⟩ := take_one (Nat.pos_of_ne_zero hd)
  rw [piece_add,piece_unit] at hx
  rw [add_right_comm,add_assoc]
  apply Submodule.mul_induction_on (C:=fun x => x*y ∈ S.sub (u+(e+unitAt i))) hx
  · intro a ha b hb
    rw [mul_assoc,mul_comm b]
    exact S.mul ha (hy.1 b hb)
  · intro a b ha hb
    rw [add_mul]
    exact (S.sub _).add_mem ha hb
def Family.barModule (i : ι) (n : ℕ) : Submodule (rees V) (moduleM V B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ S.bar i n d}
  zero_mem' := fun d => (S.bar i n d).zero_mem
  add_mem' := fun hf hg d => (S.bar i n d).add_mem (hf d) (hg d)
  smul_mem' := fun f _ h => convolution (coeff_mem f) h (fun _ _ _ _ => S.bar_mul)
def Family.chain (i : ι) : ℕ →o Submodule (rees V) (moduleM V B) where
  toFun := S.barModule i
  monotone' := by
    intro n m h f hf d
    exact ⟨(hf d).1,fun k => (hf d).2 (lt_of_le_of_lt h k)⟩
theorem Family.saturation [∀ i, Module.Finite K (V i)] [Module.Finite K B] (i : ι) :
    ∃ n, ∀ d : G ι, n < d i → ∀ x ∈ sheet V B d,
      (∀ b ∈ V i, x*b ∈ S.sub (d+unitAt i)) → x ∈ S.sub d := by
  letI := noetherian_rees V
  letI := moduleM_finite V B
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherian_of_fg_of_noetherian (moduleM V B) (Submodule.FG.of_finite)) (S.chain i)
  refine ⟨n,?_⟩
  intro d hd x hx hb
  let f : moduleM V B := ⟨single d x,sheet_mem hx⟩
  have hs : x ∈ S.bar i (d i) d := ⟨hb,fun h => False.elim (lt_irrefl _ h)⟩
  have hf : f ∈ S.chain i n := by
    rw [hn _ hd.le]
    exact single_system hs
  have h : (single d x : RingM ι L).coeff d ∈ S.bar i n d := hf d
  rw [coeff_single,Finsupp.single_eq_same] at h
  exact h.2 hd
end Atlas71.Multi
end
end

/- AtlasFilter71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
def lin (V : ι → Submodule K L) (i : ι) : V i →ₗ[K] rees V where
  toFun := fun b => ⟨single (unitAt i) b.val, monomial_mem (by simp)⟩
  map_add' := fun b c => Subtype.ext (single_add _ b.val c.val)
  map_smul' := by
    intro r b
    apply Subtype.ext
    obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) (unitAt i)
    change single (unitAt i) (r • b.val) = r • single (unitAt i) b.val
    rw [← hf,← hf,map_smul]
def tailSpace (K L : Type*) [Field K] [CommRing L] [Algebra K L] (i : ι)
    (n : ℕ) (d : G ι) : Submodule K L := if d i < n then ⊥ else ⊤
def high (V : ι → Submodule K L) (B : Submodule K L) (i : ι) (n : ℕ) :
    Submodule (rees V) (moduleM V B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ tailSpace K L i n d}
  add_mem' := fun hf hg d => (tailSpace K L i n d).add_mem (hf d) (hg d)
  zero_mem' := fun d => (tailSpace K L i n d).zero_mem
  smul_mem' := by
    intro f g hg
    apply convolution (coeff_mem f) hg
    intro d e x y _ hy
    by_cases h : e i < n
    · simp [tailSpace,h] at hy
      simp [hy]
    · have h' : ¬ d i+e i < n := by omega
      simp [tailSpace,h']
theorem lin_at (i : ι) (b : V i) (f : moduleM V B) (d : G ι) :
    (lin V i b • f).val.coeff (unitAt i + d) = b.val * f.val.coeff d :=
  coeff_single_mul_eq_mul_coeff _ (by simp)
variable (S : Family V B)
theorem avoid_inside {K R W M : Type*} [Field K] [Infinite K]
    [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (ρ : W →ₗ[K] R) (T S : Submodule R M)
    (h : ∀ m ∈ T, (∀ b, ρ b • m ∈ S) → m ∈ S) :
    ∃ b : W, ∀ m ∈ T, ρ b • m ∈ S → m ∈ S := by
  let U := S.submoduleOf T
  have ht : ∀ m : T, (∀ b, ρ b • m ∈ U) → m ∈ U := fun m => h m.val m.property
  obtain ⟨b,_,reg⟩ := avoid_sub (M:=↥T) ρ U ht (fun _ : Empty => ⊥) (by simp)
  exact ⟨b,fun m hm => reg ⟨m,hm⟩⟩
set_option backward.isDefEq.respectTransparency false in
theorem Family.regular [Infinite K] [∀ i, Module.Finite K (V i)] [Module.Finite K B] (i : ι) :
    ∃ b ∈ V i, ∃ n : ℕ, ∀ d : G ι, n ≤ d i → ∀ x ∈ sheet V B d,
      b*x ∈ S.sub (d+unitAt i) → x ∈ S.sub d := by
  have := noetherian_rees V
  have := moduleM_finite V B
  have := isNoetherian_of_fg_of_noetherian (moduleM V B) (Submodule.FG.of_finite)
  obtain ⟨n,hc⟩ := S.saturation i
  let T := high V B i (n+1)
  have ht : ∀ m ∈ T, (∀ b, lin V i b • m ∈ S.lift) → m ∈ S.lift := by
    intro f hf h d
    by_cases hd : d i < n+1
    · have hz : f.val.coeff d ∈ tailSpace K L i (n+1) d := hf d
      simp [tailSpace,hd] at hz
      rw [hz]
      exact Submodule.zero_mem _
    apply hc d (by omega) _ (sheet_coeff f d)
    intro b hb
    have H : (lin V i ⟨b,hb⟩ • f).val.coeff (unitAt i+d) ∈ S.sub (unitAt i+d) :=
      h ⟨b,hb⟩ (unitAt i+d)
    rw [lin_at,mul_comm,add_comm] at H
    exact H
  obtain ⟨b,reg⟩ := avoid_inside (M:=↥(moduleM V B)) (lin V i) T S.lift ht
  refine ⟨b.val,b.property,n+1,?_⟩
  intro d hd x hx hbx
  let f : moduleM V B := ⟨single d x,sheet_mem hx⟩
  have hf : f ∈ T := by
    apply single_system (U:=tailSpace K L i (n+1))
    simp [tailSpace,not_lt_of_ge hd]
  have h0 : lin V i b • f ∈ S.lift := by
    change ∀ u, (single (unitAt i) b.val * single d x : RingM ι L).coeff u ∈ S.sub u
    rw [single_mul_single]
    apply single_system
    rwa [add_comm]
  have h1 := reg f hf h0
  have h2 : (single d x : RingM ι L).coeff d ∈ S.sub d := h1 d
  rwa [coeff_single,Finsupp.single_eq_same] at h2
end Atlas71.Multi
end
end

/- AtlasMRanks71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
section
variable {W : Type*} [AddCommGroup W] [Module K W]
theorem image_rank (A : Submodule K L) [Module.Finite K A] (f : L →ₗ[K] W) :
    finrank K (A.map f) + finrank K (A ⊓ LinearMap.ker f : Submodule K L) = finrank K A := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, (A.equivSubtypeMap _).finrank_eq] at h
  have he : (LinearMap.ker (f.domRestrict A)).map A.subtype = A ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨x,h₁⟩,h₂,rfl⟩
  rwa [he] at h
theorem add_rank (A B C : Submodule K L) [Module.Finite K A] [Module.Finite K C]
    (f : L →ₗ[K] L) (he : A ⊓ C.comap f = B) :
    (finrank K (C ⊔ A.map f : Submodule K L) : ℤ) =
      finrank K C + finrank K A - finrank K B := by
  let g := C.mkQ.comp f
  have h := image_rank A g
  have hk : A ⊓ LinearMap.ker g = B := by
    rw [← he]
    ext x
    simp [g]
  rw [hk] at h
  have hm : C.map C.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    change Submodule.Quotient.mk x = (0 : L ⧸ C)
    rwa [Submodule.Quotient.mk_eq_zero]
  have hv := image_rank (C ⊔ A.map f) C.mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr le_sup_left,Submodule.map_sup,
    hm,bot_sup_eq] at hv
  unfold g at h
  rw [Submodule.map_comp] at h
  omega
end
end Atlas71.Multi
end
end

/- AtlasMPositive71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
theorem sheet_unit (V : ι → Submodule K L) (B : Submodule K L) (i : ι) (d : G ι) :
    sheet V B (d+unitAt i) = sheet V (V i*B) d := by
  rw [sheet,piece_add,piece_unit,mul_assoc,sheet]
theorem sheet_scale {b : L} (hb : b ∈ V i) (hx : x ∈ sheet V B d) :
    b*x ∈ sheet V B (d+unitAt i) := by
  rw [add_comm]
  exact sheet_mul (by rwa [piece_unit]) hx
variable (S : Family V B)
def Family.deriv (i : ι) (b : L) (hb : b ∈ V i) : Family V (V i * B) where
  sub := fun d => S.sub (d+unitAt i) ⊔ (sheet V B d).map (LinearMap.mulLeft K b)
  le := by
    intro d
    rw [← sheet_unit]
    apply sup_le (S.le _)
    rintro _ ⟨x,hx,rfl⟩
    exact sheet_scale hb hx
  mul := by
    intro d e x y hx hy
    obtain ⟨p,hp,q,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add,add_assoc]
    apply Submodule.add_mem_sup (S.mul hx hp)
    exact ⟨x*z,sheet_mul hx hz,by simp only [LinearMap.mulLeft_apply];ac_rfl⟩
def Family.h (d : G ι) := (finrank K (sheet V B d) : ℤ) - finrank K (S.sub d)
def step (i : ι) (f : G ι → ℤ) (d : G ι) := f (d+unitAt i) - f d
def steps : List ι → (G ι → ℤ) → G ι → ℤ
  | [],f => f
  | i::l,f => steps l (step i f)
def High (p : G ι → Prop) := ∃ t : G ι, ∀ d ≥ t, p d
omit [Fintype ι] in
theorem steps_eq {f g : G ι → ℤ} (l : List ι) (h : ∀ d ≥ e, f d = g d) :
    ∀ d ≥ e, steps l f d = steps l g d := by
  induction l generalizing f g with
  | nil => exact h
  | cons i l ih =>
    apply ih
    intro d hd
    rw [step,step,h d hd,h _ (hd.trans (le_add_right (le_refl d)))]
variable [∀ i, Module.Finite K (V i)] [Module.Finite K B]
instance Family.finite (d : G ι) : Module.Finite K (S.sub d) :=
  Submodule.finiteDimensional_of_le (S.le d)
theorem Family.slope (i : ι) (b : L) (hb : b ∈ V i) (d : G ι)
    (h : ∀ x ∈ sheet V B d, b*x ∈ S.sub (d+unitAt i) → x ∈ S.sub d) :
    step i S.h d = (S.deriv i b hb).h d := by
  have he : sheet V B d ⊓ (S.sub (d+unitAt i)).comap (LinearMap.mulLeft K b) = S.sub d := by
    refine le_antisymm (fun _ hx => h _ hx.1 hx.2) ?_
    intro x hx
    refine ⟨S.le d hx,?_⟩
    change b*x ∈ S.sub (d+unitAt i)
    rw [add_comm]
    exact S.mul (by rwa [piece_unit]) hx
  have hr := add_rank _ _ _ _ he
  change (finrank K ((S.deriv i b hb).sub d):ℤ) =
    finrank K (S.sub (d+unitAt i)) + finrank K (sheet V B d) - finrank K (S.sub d) at hr
  simp only [step,Family.h]
  rw [← sheet_unit V B i d,hr]
  omega
theorem Family.increasing [Infinite K] (l : List ι) : High (fun d => 0 ≤ steps l S.h d) := by
  induction l generalizing B with
  | nil =>
    refine ⟨0,fun d _ => ?_⟩
    exact sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono (S.le d)))
  | cons i l ih =>
    obtain ⟨b,hb,n,hn⟩ := S.regular i
    have : Module.Finite K (V i * B : Submodule K L) := Module.Finite.iff_fg.mpr
      ((Submodule.FG.of_finite (N:=V i)).mul Submodule.FG.of_finite)
    obtain ⟨t,ht⟩ := ih (S.deriv i b hb)
    refine ⟨fun j => t j + n,?_⟩
    intro d hd
    change 0 ≤ steps l (step i S.h) d
    rw [steps_eq (e:=fun j => t j + n) (g:=(S.deriv i b hb).h) l
      (fun u hu => S.slope i b hb u (hn u ((Nat.le_add_left n _).trans (hu i)))) d hd]
    exact ht d (fun j => (Nat.le_add_right _ _).trans (hd j))
end Atlas71.Multi
end
end

/- AtlasHigh71 -/
section
set_option maxHeartbeats 600000
noncomputable section
namespace Atlas71.Multi
open Finset
open scoped Classical
variable {ι : Type*} {f g : G ι → ℤ} {a b m n : ℕ} {d e : G ι} {l : List ι}
def Above (n : ℕ) (d : G ι) := ∀ i, n ≤ d i
def Up (f : G ι → ℤ) := ∀ l, High (fun d => 0 ≤ steps l f d)
def Slow (f : G ι → ℤ) (n : ℕ) := ∃ a b : ℕ, ∀ m ≥ a, f (fun _ => m) ≤ (b:ℤ)*m^n
theorem Above.mono (h : Above n d) (ha : a ≤ n) (he : d ≤ e) : Above a e :=
  fun i => ha.trans ((h i).trans (he i))
theorem Above.add (h : Above n d) (e : G ι) : Above n (d+e) :=
  h.mono le_rfl (fun _ => Nat.le_add_right _ _)
theorem steps_append (l r : List ι) (f : G ι → ℤ) :
    steps (l++r) f = steps r (steps l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => exact ih (step i f)
theorem Up.partialStep (h : Up f) (i : ι) : Up (step i f) := fun l => h (i::l)
variable [Fintype ι]
theorem High.uniform {P : G ι → Prop} (h : High P) : ∃ n, ∀ d, Above n d → P d := by
  obtain ⟨t,ht⟩ := h
  exact ⟨univ.sup t,fun d hd => ht d fun i => (le_sup (mem_univ i)).trans (hd i)⟩
theorem uniform_all {P : ι → G ι → Prop} (h : ∀ i, High (P i)) :
    ∃ n, ∀ d, Above n d → ∀ i, P i d := by
  choose t ht using fun i => (h i).uniform
  exact ⟨univ.sup t,fun d hd i => ht i d (hd.mono (le_sup (mem_univ i)) le_rfl)⟩
theorem mono_extend (h : ∀ d, Above n d → ∀ i, f d ≤ f (d+unitAt i)) :
    ∀ d, Above n d → ∀ e, d ≤ e → f d ≤ f e := by
  intro d hd e he
  have ha (s : Finset ι) : f d ≤ f (d + ∑ i ∈ s, (e i-d i) • unitAt i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,add_comm _ (∑ j ∈ s, _),← add_assoc]
      refine ih.trans ?_
      generalize e i - d i = r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [succ_nsmul,← add_assoc]
        exact ihr.trans (h _ ((hd.add _).add _) i)
  have eq : d + (e-d) = e := by
    funext i
    exact Nat.add_sub_of_le (he i)
  have hz := ha univ
  rw [show (∑ i, (e i-d i) • unitAt i) = e - d from unit_sum (e-d),eq] at hz
  exact hz
theorem Up.mono (h : Up f) (l : List ι) :
    ∃ n, ∀ d, Above n d → ∀ e, d ≤ e → steps l f d ≤ steps l f e := by
  have h₁ (i : ι) : High (fun d => steps l f d ≤ steps l f (d+unitAt i)) := by
    simpa only [steps_append,show steps [i] (steps l f) = step i (steps l f) from rfl,
      step,sub_nonneg] using h (l++[i])
  obtain ⟨n,hn⟩ := uniform_all h₁
  exact ⟨n,mono_extend hn⟩
theorem push_one {B : ℤ} {i : ι} (hf : ∀ d, Above n d → 0 ≤ f d)
    (hs : ∀ d, Above n d → B ≤ step i f d) (r : ℕ) :
    ∀ e, Above (n+r) e → (r:ℤ)*B ≤ f e := by
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    intro e he
    obtain ⟨u,rfl⟩ := take_one (show 0 < e i by have := he i; omega)
    have hu : Above (n+r) u := by
      intro j
      have hh := he j
      simp only [Pi.add_apply,unitAt] at hh
      split at hh <;> omega
    have h := hs u (hu.mono (by omega) le_rfl)
    rw [step] at h
    push_cast
    linarith only [h,ih u hu]
theorem Up.push (h : Up f) (l : List ι) (hp : High fun d => 1 ≤ steps l f d) :
    ∃ a, ∀ q : ℕ, ∀ e, Above (a + q*l.length) e → (q:ℤ)^l.length ≤ f e := by
  induction l generalizing f with
  | nil =>
    obtain ⟨a,ha⟩ := hp.uniform
    exact ⟨a,by simpa [steps] using ha⟩
  | cons i l ih =>
    obtain ⟨a,ha⟩ := ih (h.partialStep i) hp
    obtain ⟨b,hb⟩ := (h []).uniform
    refine ⟨a+b,?_⟩
    intro q d hd
    rw [List.length_cons,Nat.mul_add,mul_one,← add_assoc] at hd
    rw [List.length_cons,pow_succ']
    exact push_one (n:=a+b+q*l.length) (fun d h => hb d (h.mono (by omega) le_rfl))
      (fun d h => ha q d (h.mono (by omega) le_rfl)) q d hd
theorem Up.zero (h : Up f) (sl : Slow f n) (hl : n < l.length) :
    High (fun d => steps l f d = 0) := by
  obtain ⟨u,hu⟩ := (h l).uniform
  obtain ⟨v,hv⟩ := h.mono l
  refine ⟨fun _ => u+v,?_⟩
  intro d hd
  have hd' : Above (u+v) d := hd
  have hn := hu d (hd'.mono (by omega) le_rfl)
  by_contra hn'
  have hh : High (fun e => 1 ≤ steps l f e) :=
    ⟨d,fun e he => (show 1 ≤ steps l f d by omega).trans
      (hv d (hd'.mono (by omega) le_rfl) e he)⟩
  obtain ⟨a,ha⟩ := h.push l hh
  obtain ⟨r,b,hb⟩ := sl
  let q := a+r+b*(1+l.length)^n+1
  have hq : 0 < q := by unfold q; omega
  have h₁ : a ≤ q := by unfold q; omega
  have h₂ : r ≤ a+q*l.length :=
    (show r ≤ q by unfold q;omega).trans
      ((Nat.le_mul_of_pos_right q (by omega)).trans (Nat.le_add_left _ _))
  have he := (ha q (fun _ => a + q*l.length) (fun _ => le_rfl)).trans (hb _ h₂)
  have he' : q^l.length ≤ b*(a+q*l.length)^n := by exact_mod_cast he
  have h₃ : a+q*l.length ≤ (1+l.length)*q := by rw [add_mul 1 l.length q,one_mul,mul_comm l.length q];omega
  have hu' := he'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ n))
  rw [mul_pow,← mul_assoc] at hu'
  have hs := (Nat.pow_le_pow_right hq hl).trans hu'
  rw [pow_succ'] at hs
  have := Nat.le_of_mul_le_mul_right hs (pow_pos hq n)
  unfold q at this
  omega
theorem Up.constant (h : Up f) (sl : Slow f n) (hl : n ≤ l.length) :
    ∃ c : ℤ, High (fun d => steps l f d = c) := by
  have hz (i : ι) : High (fun d => steps l f (d+unitAt i) = steps l f d) := by
    simpa only [steps_append,show steps [i] (steps l f) = step i (steps l f) from rfl,
      step,sub_eq_zero] using h.zero sl (l:=l++[i]) (by simp;omega)
  obtain ⟨a,ha⟩ := uniform_all hz
  let u : G ι := fun _ => a
  refine ⟨steps l f u,u,?_⟩
  intro d hd
  have h₁ := mono_extend (f:=steps l f) (fun x hx i => (ha x hx i).ge) u (fun _ => le_rfl) d hd
  have h₂ := mono_extend (f:=fun d => -steps l f d)
    (fun x hx i => le_of_eq (by rw [ha x hx i])) u (fun _ => le_rfl) d hd
  omega
end Atlas71.Multi
end
end

/- AtlasGap71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
variable (T S : Family V B)
def Family.shift (i : ι) : Family V (V i*B) where
  sub := fun d => T.sub (d+unitAt i)
  le := fun d => (sheet_unit V B i d) ▸ T.le (d+unitAt i)
  mul := by
    intro d e x y hx hy
    rw [add_assoc]
    exact T.mul hx hy
def Family.grow (i : ι) (b : L) (hb : b ∈ V i) : Family V (V i * B) where
  sub := fun d => S.sub (d+unitAt i) ⊔ (T.sub d).map (LinearMap.mulLeft K b)
  le := by
    intro d
    rw [← sheet_unit]
    apply sup_le (S.le _)
    rintro _ ⟨x,hx,rfl⟩
    exact sheet_scale hb (T.le _ hx)
  mul := by
    intro d e x y hx hy
    obtain ⟨p,hp,q,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add,add_assoc]
    apply Submodule.add_mem_sup (S.mul hx hp)
    exact ⟨x*z,T.mul hx hz,by simp only [LinearMap.mulLeft_apply];ac_rfl⟩
theorem Family.grow_le (h : ∀ d, S.sub d ≤ T.sub d)
    (i : ι) (b : L) (hb : b ∈ V i) (d : G ι) :
    (T.grow S i b hb).sub d ≤ (T.shift i).sub d := by
  apply sup_le (h _)
  rintro _ ⟨x,hx,rfl⟩
  change b*x ∈ T.sub (d+unitAt i)
  rw [add_comm]
  exact T.mul (by rwa [piece_unit]) hx
def Family.gap (d : G ι) := (finrank K (T.sub d) : ℤ) - finrank K (S.sub d)
variable [∀ i, Module.Finite K (V i)] [Module.Finite K B]
theorem Family.gap_step (hs : ∀ d, S.sub d ≤ T.sub d) (i : ι) (b : L) (hb : b ∈ V i) (d : G ι)
    (h : ∀ x ∈ sheet V B d, b*x ∈ S.sub (d+unitAt i) → x ∈ S.sub d) :
    step i (T.gap S) d = (T.shift i).gap (T.grow S i b hb) d := by
  have he : T.sub d ⊓ (S.sub (d+unitAt i)).comap (LinearMap.mulLeft K b) = S.sub d := by
    refine le_antisymm (fun _ hx => h _ (T.le _ hx.1) hx.2) ?_
    intro x hx
    refine ⟨hs d hx,?_⟩
    change b*x ∈ S.sub (d+unitAt i)
    rw [add_comm]
    exact S.mul (by rwa [piece_unit]) hx
  have hr := add_rank _ _ _ _ he
  change (finrank K ((T.grow S i b hb).sub d):ℤ) =
    finrank K (S.sub (d+unitAt i)) + finrank K (T.sub d) - finrank K (S.sub d) at hr
  simp only [step,Family.gap]
  rw [hr]
  change _ = (finrank K (T.sub (d+unitAt i)) : ℤ) - _
  omega
theorem Family.gap_up [Infinite K] (hs : ∀ d, S.sub d ≤ T.sub d) : Up (T.gap S) := by
  intro l
  induction l generalizing B with
  | nil =>
    refine ⟨0,fun d _ => ?_⟩
    exact sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono (hs d)))
  | cons i l ih =>
    obtain ⟨b,hb,n,hn⟩ := S.regular i
    have : Module.Finite K (V i * B : Submodule K L) := Module.Finite.iff_fg.mpr
      ((Submodule.FG.of_finite (N:=V i)).mul Submodule.FG.of_finite)
    obtain ⟨t,ht⟩ := ih _ _ (T.grow_le S hs i b hb)
    refine ⟨fun j => t j + n,?_⟩
    intro d hd
    change 0 ≤ steps l (step i (T.gap S)) d
    rw [steps_eq (e:=fun j => t j + n) (g:=(T.shift i).gap (T.grow S i b hb)) l
      (fun u hu => T.gap_step S hs i b hb u (hn u ((Nat.le_add_left n _).trans (hu i)))) d hd]
    exact ht d (fun j => (Nat.le_add_right _ _).trans (hd j))
end Atlas71.Multi
end
end

/- AtlasMKernel71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
variable (V B)
def kernel (I : Ideal L) : Family V B where
  sub := fun d => sheet V B d ⊓ I.restrictScalars K
  le := fun _ => inf_le_left
  mul := fun hx hy => ⟨sheet_mul hx hy.1,Ideal.mul_mem_left _ _ hy.2⟩
def col (I : Ideal L) (B : Submodule K L) : ℤ :=
  finrank K (B.map (Ideal.Quotient.mkₐ K I).toLinearMap)
theorem col_eq (I : Ideal L) (B : Submodule K L) [Module.Finite K B] :
    col I B = (finrank K B : ℤ) - finrank K (B ⊓ I.restrictScalars K : Submodule K L) := by
  have h := image_rank B (Ideal.Quotient.mkₐ K I).toLinearMap
  rw [show LinearMap.ker (Ideal.Quotient.mkₐ K I).toLinearMap = I.restrictScalars K by
    ext; simp [Ideal.Quotient.eq_zero_iff_mem]] at h
  unfold col
  omega
variable {V B}
theorem lift_mul {g : L} (h : ∀ x ∈ A, g*x ∈ B) (hx : x ∈ sheet V A d) :
    g*x ∈ sheet V B d := by
  apply Submodule.mul_induction_on (M:=piece V d) (N:=A)
    (C:=fun x => g*x ∈ sheet V B d) hx
  · intro p hp q hq
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hp (h _ hq)
  · intro p q hp hq
    rw [mul_add]
    exact Submodule.add_mem _ hp hq
def imageFamily (V : ι → Submodule K L) (I : Ideal L) {g : L} (h : ∀ x ∈ A, g*x ∈ B) :
    Family V B where
  sub := fun d => (kernel V B I).sub d ⊔ (sheet V A d).map (LinearMap.mulLeft K g)
  le := fun d => sup_le ((kernel V B I).le _) (by rintro _ ⟨_,hx,rfl⟩; exact lift_mul h hx)
  mul := by
    intro d e x y hx hy
    obtain ⟨p,hp,q,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add]
    apply Submodule.add_mem_sup ((kernel V B I).mul hx hp)
    exact ⟨x*z,sheet_mul hx hz,by simp only [LinearMap.mulLeft_apply];ac_rfl⟩
variable (V) [∀ i, Module.Finite K (V i)] [Module.Finite K A] [Module.Finite K B]
theorem family_col (I : Ideal L) (B : Submodule K L) [Module.Finite K B] (d : G ι) :
    col I (sheet V B d) = (finrank K (sheet V B d) : ℤ) - finrank K ((kernel V B I).sub d) :=
  col_eq I _
theorem image_rank_eq (I : Ideal L) {g : L} (h : ∀ x ∈ A, g*x ∈ B) (d : G ι) :
    (finrank K ((imageFamily V I h).sub d) : ℤ) =
      finrank K ((kernel V B I).sub d) + col (I.colon {g}) (sheet V A d) := by
  have he : sheet V A d ⊓ ((kernel V B I).sub d).comap (LinearMap.mulLeft K g) =
      (kernel V A (I.colon {g})).sub d := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      refine ⟨hx,Submodule.mem_colon_singleton.mpr ?_⟩
      change x*g ∈ I
      rw [mul_comm]
      exact hy.2
    · rintro ⟨hx,hy⟩
      refine ⟨hx,lift_mul h hx,?_⟩
      change g*x ∈ I
      rw [mul_comm]
      exact Submodule.mem_colon_singleton.mp hy
  rw [family_col,← add_sub_assoc]
  exact add_rank _ _ _ _ he
variable [Infinite K]
theorem col_up (I : Ideal L) (B : Submodule K L) [Module.Finite K B] :
    Up (fun d => col I (sheet V B d)) := by
  have h : (fun d => col I (sheet V B d)) = (kernel V B I).h := funext fun _ => family_col _ _ _ _
  rw [h]
  exact (kernel V B I).increasing
theorem gap_up {I J : Ideal L} (hi : I ≤ J) {g : L} (hg : g ∈ J)
    (h : ∀ x ∈ A, g*x ∈ B) :
    Up (fun d => col I (sheet V B d) - col J (sheet V B d) - col (I.colon {g}) (sheet V A d)) := by
  have hs : ∀ d, (imageFamily V I h).sub d ≤ (kernel V B J).sub d := by
    intro d
    apply le_inf ((imageFamily V I h).le _)
    apply sup_le (fun x hx => hi hx.2)
    rintro _ ⟨x,hx,rfl⟩
    exact J.mul_mem_right x hg
  convert (kernel V B J).gap_up (imageFamily V I h) hs using 1
  funext d
  rw [family_col V I,family_col V J,Family.gap,image_rank_eq]
  omega
theorem compare_up (I : Ideal L) (h : A ≤ B) :
    Up (fun d => col I (sheet V B d) - col I (sheet V A d)) := by
  have hp : I.colon ({1} : Set L) = I := by
    ext x
    simp [Submodule.mem_colon_singleton]
  have ht (C : Submodule K L) [Module.Finite K C] : col (⊤ : Ideal L) C = 0 := by
    rw [col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
  have hq := gap_up V (le_top : I ≤ ⊤) (g:=1) (by trivial)
    (A:=A) (B:=B) (fun x hx => by rw [one_mul];exact h hx)
  simpa only [ht,hp,sub_zero] using hq
theorem steps_sub (f g : G ι → ℤ) (l : List ι) (d : G ι) :
    steps l (fun d => f d - g d) d = steps l f d - steps l g d := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [steps,steps,steps,← ih,show step i (fun d => f d - g d) =
      fun d => step i f d - step i g d from funext fun d => by simp only [step];omega]
theorem steps_mono (I : Ideal L) (h : A ≤ B) (l : List ι) :
    High (fun d => steps l (fun x => col I (sheet V A x)) d ≤
      steps l (fun x => col I (sheet V B x)) d) := by
  simpa only [steps_sub,sub_nonneg] using compare_up V I h l
end Atlas71.Multi
end
end
end UnitSky003

section UnitShadowSeed
set_option autoImplicit false

namespace Iris71.Certificate
def shadowBase : ℕ := 5698460
def shadowHigh : ℕ := 6760000
def shadowSlope : ℕ := 256
def shadowGate : ℚ := rat 100000000 (shadowHigh+250100)
def shadowTop : ℕ := 8200000
def shadowEdge (s : ℚ) : ℚ :=
  if s = rat 100000000 shadowHigh then rat 100000000 (shadowTop+250100) else shadowGate
def shadowRate (s : ℚ) : ℚ :=
  if s = rat 100000000 shadowBase ∨ s = rat 100000000 shadowHigh then rat 100 shadowSlope else 0
theorem shadowLimit {S s p «X» : ℕ} {w x : ℚ}
    (hS : S = 100000000)
    (hc : (s = shadowBase ∧ 100*S + shadowSlope*(shadowHigh+250100) ≤
      100*p + shadowSlope*«X») ∨
      (s = shadowHigh ∧ 100*S + shadowSlope*(shadowTop+250100) ≤ 100*p + shadowSlope*«X»))
    (hh : x ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s))) (hx : rat S «X» < w) :
    x ≤ rat S p := by
  subst S
  rcases hc with ⟨rfl,r⟩|⟨rfl,r⟩
  · have h : (100:ℚ)*100000000 + shadowSlope*(shadowHigh+250100:ℕ) ≤
        (100:ℚ)*p + shadowSlope*«X» := by exact_mod_cast r
    norm_num [rat,shadowRate,shadowGate,shadowEdge,shadowHigh,shadowBase,shadowSlope] at hh hx h ⊢
    linarith only [hh,hx,h]
  · have h : (100:ℚ)*100000000 + shadowSlope*(shadowTop+250100:ℕ) ≤
        (100:ℚ)*p + shadowSlope*«X» := by exact_mod_cast r
    norm_num [rat,shadowRate,shadowEdge,shadowHigh,shadowBase,shadowSlope] at hh hx h ⊢
    linarith only [hh,hx,h]
end Iris71.Certificate
end UnitShadowSeed

section UnitMotionAGM
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

namespace Iris71.Certificate

/- A moving level gives a linear bound on the quotient of the first two
residuals, for any nonnegative choice of tangent parameter. -/
section
variable {x y r R p a T L u v b : ℚ}

private theorem agm_pair (x y : ℚ) : 4 * x * y ≤ (x+y)^2 := by
  linarith only [sq_nonneg (x-y)]

private theorem agm_four {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    256*x*y*z^2 ≤ (x+y+2*z)^4 := by
  have h₁ := mul_le_mul_of_nonneg_right (agm_pair x y) (sq_nonneg (8*z))
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 4*(x+y)*(2*z) by positivity) (agm_pair (x+y) (2*z)) 2
  linarith only [h₁,h₂]

def motionSlope (a T u : ℚ) : ℚ := T*(1+u^2)-2*u*a
def motionGK (a T u v b : ℚ) : ℚ := 3*b*T-2*v*motionSlope a T u
def motionGW (a T L p u v b : ℚ) : ℚ := T*(1+b*(4*p-1))+4*v*u*(a-L)
def motionGC (a T u v b : ℚ) : ℚ := 256*motionGK a T u v b*v^2*T^3
def motionHK (a T u v : ℚ) : ℚ := T-3*v*motionSlope a T u
def motionHW (a T L p u v : ℚ) : ℚ := T*p+6*v*u*(a-L)
def motionHC (a T u v : ℚ) : ℚ := 256*motionHK a T u v*v^3*T^3

theorem motion_tangent (hT : 0 < T) (hu : 0 ≤ u) (hx : 0 < x)
    (hcost : (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r)) :
    T*(r/x) ≤ motionSlope a T u*x+2*u*(a-L) := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (L-a*(1-x)))
    (show 0 ≤ 2*u*T*x by positivity)
  have h₂ := sq_nonneg (max 0 (L-a*(1-x)) - u*T*x)
  rw [← mul_div_assoc, div_le_iff₀ hx]
  apply le_of_mul_le_mul_left _ hT
  unfold motionSlope
  linarith only [hcost,h₁,h₂]

/-- The pressure bound and the unit bound on y may be blended with any b in [0,1]. -/
theorem motionG_le (hT : 0 < T) (hu : 0 ≤ u) (hv : 0 < v)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 0 < motionGK a T u v b)
    (hx : 0 < x) (hy : 0 < y) (hr₂ : 0 ≤ r) (hy1 : y ≤ 1)
    (hcap : 3*x+y ≤ 4*p) (hvol : x*R ≤ y*r^2)
    (hcost : (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r)) :
    0 ≤ motionGW a T L p u v b ∧ motionGC a T u v b*R ≤ motionGW a T L p u v b ^ 4 := by
  have htan := motion_tangent hT hu hx hcost
  have hsum : motionGK a T u v b*x + T*y + 2*(v*T*(r/x)) ≤ motionGW a T L p u v b := by
    unfold motionGK motionGW
    linarith only [mul_le_mul_of_nonneg_left htan hv.le,
      mul_le_mul_of_nonneg_left hcap (show 0 ≤ b*T by positivity),
      mul_le_mul_of_nonneg_left hy1 (show 0 ≤ (1-b)*T from mul_nonneg (by linarith) hT.le)]
  have hpos : 0 ≤ motionGK a T u v b*x + T*y + 2*(v*T*(r/x)) := by positivity
  have hpr : R ≤ x*y*(r/x)^2 := by field_simp; linarith only [hvol]
  refine ⟨hpos.trans hsum,?_⟩
  calc
    _ ≤ motionGC a T u v b*(x*y*(r/x)^2) :=
      mul_le_mul_of_nonneg_left hpr (by unfold motionGC; positivity)
    _ = 256*(motionGK a T u v b*x)*(T*y)*(v*T*(r/x))^2 := by unfold motionGC; ring
    _ ≤ _ := (agm_four (by positivity) (by positivity) (by positivity)).trans
      (pow_le_pow_left₀ hpos hsum _)

theorem motionH_le (hT : 0 < T) (hu : 0 ≤ u) (hv : 0 < v)
    (hk : 0 < motionHK a T u v) (hx : 0 < x) (hr₂ : 0 ≤ r)
    (hcap : x ≤ p) (hvol : x^2*R ≤ r^3)
    (hcost : (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r)) :
    0 ≤ motionHW a T L p u v ∧ motionHC a T u v*R ≤ motionHW a T L p u v ^ 4 := by
  have htan := motion_tangent hT hu hx hcost
  have hsum : motionHK a T u v*x + v*T*(r/x) + 2*(v*T*(r/x)) ≤ motionHW a T L p u v := by
    unfold motionHK motionHW
    linarith only [mul_le_mul_of_nonneg_left htan hv.le, mul_le_mul_of_nonneg_left hcap hT.le]
  have hpos : 0 ≤ motionHK a T u v*x + v*T*(r/x) + 2*(v*T*(r/x)) := by positivity
  have hpr : R ≤ x*(r/x)^3 := by field_simp; linarith only [hvol]
  refine ⟨hpos.trans hsum,?_⟩
  calc
    _ ≤ motionHC a T u v*(x*(r/x)^3) :=
      mul_le_mul_of_nonneg_left hpr (by unfold motionHC; positivity)
    _ = 256*(motionHK a T u v*x)*(v*T*(r/x))*(v*T*(r/x))^2 := by unfold motionHC; ring
    _ ≤ _ := (agm_four (by positivity) (by positivity) (by positivity)).trans
      (pow_le_pow_left₀ hpos hsum _)
end

/- Exact signed integer form. All parameters except the rank strip use scale S. -/
def motionSlopeZ (S a T u : ℕ) : ℤ := (T:ℤ)*((S:ℤ)^2+(u:ℤ)^2)-2*(u:ℤ)*S*a
def motionGKZ (S a T u v b : ℕ) : ℤ :=
  3*(b:ℤ)*T*(S:ℤ)^2-2*(v:ℤ)*motionSlopeZ S a T u
def motionGWZ (S a T L p u v b : ℕ) : ℤ :=
  (T:ℤ)*S*((S:ℤ)^2+b*(4*(p:ℤ)-S))+4*(v:ℤ)*u*S*((a:ℤ)-L)
def motionHKZ (S a T u v : ℕ) : ℤ :=
  (T:ℤ)*(S:ℤ)^3-3*(v:ℤ)*motionSlopeZ S a T u
def motionHWZ (S a T L p u v : ℕ) : ℤ :=
  (p:ℤ)*T*(S:ℤ)^2+6*(v:ℤ)*u*S*((a:ℤ)-L)

def motionGTest (n S a T L p u v b i : ℕ) : Bool :=
  let k := motionGKZ S a T u v b
  let w := motionGWZ S a T L p u v b
  decide (0 < T ∧ 0 < v ∧ b ≤ S ∧ 0 < k ∧
    (w < 0 ∨ w^4*n ≤ 256*k*(v:ℤ)^2*(T:ℤ)^3*(S:ℤ)^7*i))

def motionHTest (n S a T L p u v i : ℕ) : Bool :=
  let k := motionHKZ S a T u v
  let w := motionHWZ S a T L p u v
  decide (0 < T ∧ 0 < v ∧ 0 < k ∧
    (w < 0 ∨ w^4*n ≤ 256*k*(v:ℤ)^3*(T:ℤ)^3*(S:ℤ)^6*i))

section
variable {n S a T L p u v b i : ℕ} {R x y r m : ℚ}

private theorem cert_contra {w c : ℤ} {W C : ℚ} (hS : 0 < S) (hn : 0 < n)
    (hr : strip n i < R)
    (hw : (w:ℚ) = W*(S:ℚ)^4)
    (hc : (c:ℚ) = C*(S:ℚ)^16)
    (ht : w < 0 ∨ w^4*n ≤ c*i)
    (hC : 0 < C) (h : 0 ≤ W ∧ C*R ≤ W^4) : False := by
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  rcases ht with ht | ht
  · have hw' : (w:ℚ) < 0 := by exact_mod_cast ht
    rw [hw] at hw'
    exact not_lt_of_ge (mul_nonneg h.1 (by positivity)) hw'
  · have htt : (w:ℚ)^4*(n:ℚ) ≤ (c:ℚ)*(i:ℚ) := by exact_mod_cast ht
    rw [hw,hc] at htt
    have hh : W^4*(n:ℚ) ≤ C*i := by
      apply le_of_mul_le_mul_left _ (pow_pos hS' 16)
      linarith only [htt]
    have hi := (div_lt_iff₀ hn').mp hr
    linarith only [hh, mul_lt_mul_of_pos_left hi hC, mul_le_mul_of_nonneg_right h.2 hn'.le]

private theorem cost_mono {a T L : ℚ} (hL : L ≤ m)
    (hcost : (max 0 (m-a*(1-x)))^2 ≤ T^2*(x^2-r)) :
    (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r) := by
  exact (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hL _)) 2).trans hcost

theorem motionGTest.sound (hS : 0 < S) (hn : 0 < n)
    (htest : motionGTest n S a T L p u v b i = true) (hr : strip n i < R)
    (hx : 0 < x) (hy : 0 < y) (hr₂ : 0 ≤ r) (hy1 : y ≤ 1)
    (hcap : 3*x+y ≤ 4*rat S p) (hvol : x*R ≤ y*r^2)
    (hcost : (max 0 (m-rat S a*(1-x)))^2 ≤ (rat S T)^2*(x^2-r)) :
    m < rat S L := by
  simp only [motionGTest, decide_eq_true_eq] at htest
  obtain ⟨hT,hv,hb,hk,htest⟩ := htest
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS
  have hT' : 0 < rat S T := by unfold rat; positivity
  have hv' : 0 < rat S v := by unfold rat; positivity
  have hb' : rat S b ≤ 1 := by
    unfold rat
    rw [div_le_iff₀ hS',one_mul]
    exact_mod_cast hb
  have heq :
      (motionGKZ S a T u v b : ℚ) =
        motionGK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b)*(S:ℚ)^4 := by
    unfold motionGKZ motionSlopeZ motionGK motionSlope rat
    push_cast
    field_simp
  have keys : 0 < motionGK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b) := by
    have hq : 0 < (motionGKZ S a T u v b : ℚ) := by exact_mod_cast hk
    rw [heq] at hq
    exact pos_of_mul_pos_left hq (by positivity)
  by_contra! hL
  have h := motionG_le hT' (rat_nonneg S u) hv' (rat_nonneg S b) hb' keys hx hy hr₂ hy1
    hcap hvol (cost_mono hL hcost)
  refine cert_contra hS hn hr ?_ ?_ htest (by unfold motionGC; positivity) h
  · unfold motionGWZ motionGW rat
    push_cast
    field_simp
  · push_cast
    rw [heq]
    unfold motionGC
    change _ = 256 * _ * ((v:ℚ)/S)^2 * ((T:ℚ)/S)^3 * _
    field_simp

theorem motionHTest.sound (hS : 0 < S) (hn : 0 < n)
    (htest : motionHTest n S a T L p u v i = true) (hr : strip n i < R)
    (hx : 0 < x) (hr₂ : 0 ≤ r) (hcap : x ≤ rat S p) (hvol : x^2*R ≤ r^3)
    (hcost : (max 0 (m-rat S a*(1-x)))^2 ≤ (rat S T)^2*(x^2-r)) :
    m < rat S L := by
  simp only [motionHTest, decide_eq_true_eq] at htest
  obtain ⟨hT,hv,hk,htest⟩ := htest
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS
  have hT' : 0 < rat S T := by unfold rat; positivity
  have hv' : 0 < rat S v := by unfold rat; positivity
  have heq :
      (motionHKZ S a T u v : ℚ) =
        motionHK (rat S a) (rat S T) (rat S u) (rat S v)*(S:ℚ)^4 := by
    unfold motionHKZ motionSlopeZ motionHK motionSlope rat
    push_cast
    field_simp
  have keys : 0 < motionHK (rat S a) (rat S T) (rat S u) (rat S v) := by
    have hq : 0 < (motionHKZ S a T u v : ℚ) := by exact_mod_cast hk
    rw [heq] at hq
    exact pos_of_mul_pos_left hq (by positivity)
  by_contra! hL
  have h := motionH_le hT' (rat_nonneg S u) hv' keys hx hr₂ hcap hvol (cost_mono hL hcost)
  refine cert_contra hS hn hr ?_ ?_ htest (by unfold motionHC; positivity) h
  · unfold motionHWZ motionHW rat
    push_cast
    field_simp
  · push_cast
    rw [heq]
    unfold motionHC
    change _ = 256 * _ * ((v:ℚ)/S)^3 * ((T:ℚ)/S)^3 * _
    field_simp

end
end Iris71.Certificate

namespace Iris71.Certificate
variable {n S a T L p u v b i : ℕ} {R x y r m a₀ : ℚ}

theorem motionGTest.sound_of_le (hS : 0 < S) (hn : 0 < n)
    (htest : motionGTest n S a T L p u v b i = true) (hr : strip n i < R)
    (hx : 0 < x) (hy : 0 < y) (hr₂ : 0 ≤ r) (hy1 : y ≤ 1)
    (hcap : 3*x+y ≤ 4*rat S p) (hvol : x*R ≤ y*r^2)
    (hx1 : x ≤ 1) (ha : a₀ ≤ rat S a)
    (hcost : (max 0 (m-a₀*(1-x)))^2 ≤ (rat S T)^2*(x^2-r)) :
    m < rat S L := by
  refine motionGTest.sound hS hn htest hr hx hy hr₂ hy1 hcap hvol (le_trans ?_ hcost)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
    (sub_le_sub_left (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx1)) _)) 2

theorem motionHTest.sound_of_le (hS : 0 < S) (hn : 0 < n)
    (htest : motionHTest n S a T L p u v i = true) (hr : strip n i < R)
    (hx : 0 < x) (hr₂ : 0 ≤ r) (hcap : x ≤ rat S p) (hvol : x^2*R ≤ r^3)
    (hx1 : x ≤ 1) (ha : a₀ ≤ rat S a)
    (hcost : (max 0 (m-a₀*(1-x)))^2 ≤ (rat S T)^2*(x^2-r)) :
    m < rat S L := by
  refine motionHTest.sound hS hn htest hr hx hr₂ hcap hvol (le_trans ?_ hcost)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
    (sub_le_sub_left (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx1)) _)) 2

end Iris71.Certificate
end UnitMotionAGM

section UnitJointCap
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

namespace Iris71.Certificate
variable {n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable {R Q w : ℚ} {P : Residual4 R} {U : Residual3 R}

/-- A residual cap at the proposed row width. Taking p at least S
recovers the unconditional unit upper bound. -/
def jointLimit (n S t s b v r «X» p p₂ p₃ i : ℕ) : Bool :=
  decide (S ≤ p ∨
    ((s = shadowBase ∧ 100*S + shadowSlope*(shadowHigh+250100) ≤ 100*p+shadowSlope*«X») ∨
    (s = shadowHigh ∧ 100*S + shadowSlope*(shadowTop+250100) ≤ 100*p+shadowSlope*«X»)) ∨
    t ≤ «X» ∧ 0 < v ∧ capTest n S s b v r («X»-t) p p₂ p₃ i)

theorem jointLimit.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r)
    (h : jointLimit n S t s b v r «X» p p₂ p₃ i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R) (hw : rat S «X» < w) :
    P.r₁ ≤ rat S p := by
  have hS₀ : 0 < S := by omega
  unfold jointLimit at h
  rcases of_decide_eq_true h with hp | hshade | ⟨ht,hv,hc⟩
  · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀ : 0 < (S:ℚ))).mpr
      (by exact_mod_cast hp))
  · exact shadowLimit hS hshade hSlope hw
  have htw : rat S t < w := ((rat_le hS₀).mpr ht).trans_lt hw
  exact (capTest.sound hn hS hs hb hr hv hc (hP htw) hQ hR
    (by rw [rat_sub ht]; linarith only [hw])).le

def jointGTest (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
    motionGTest n S a T («X»-z) p u l f i

def jointHTest (n S t s b v r z a T «X» p p₂ p₃ u l i : ℕ) : Bool :=
  decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
    motionHTest n S a T («X»-z) p u l i

theorem jointGTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r)
    (h : jointGTest n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : R ≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃)
    (hcost : (max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤
      (rat S T)^2*(U.r₁^2-U.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [jointGTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
  let y := min 1 (4*P.r₁-3*U.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
  have hy₁ : y ≤ 1 := min_le_left ..
  have ha : 3*U.r₁+y ≤ 4*rat S p := by
    have hd : y ≤ 4*P.r₁-3*U.r₁ := min_le_right ..
    linarith only [hd,hcap]
  have hvol : U.r₁*R ≤ y*U.r₂^2 := by
    calc
      U.r₁*R ≤ U.r₁*(y*U.r₃) := mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
      _ = y*(U.r₁*U.r₃) := by ring
      _ ≤ y*U.r₂^2 := mul_le_mul_of_nonneg_left U.hodge₂ hy.le
  have hlt := motionGTest.sound hS₀ hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
    hy₁ ha hvol hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

theorem jointHTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r)
    (h : jointHTest n S t s b v r z a T «X» p p₂ p₃ u l i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hcost : (max 0 (w-rat S z-rat S a*(1-P.r₁)))^2 ≤
      (rat S T)^2*(P.r₁^2-P.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [jointHTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
  have hlt := motionHTest.sound hS₀ hn hm hR (P.toResidual3.pos₁ hR₀)
    (P.toResidual3.pos₂ hR₀).le hcap (P.rank₂ hR₀) hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

end Iris71.Certificate
end UnitJointCap

section UnitMotionJ
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Iris71.Certificate
section
variable {x y r R p a T L u v b : ℚ}

private theorem agm_five {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3125*x*y*z^3 ≤ (x+y+3*z)^5 := by
  have h₁ := mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
  have h₂ := mul_nonneg (sq_nonneg (x+y-2*z))
    (show 0 ≤ 4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
  linarith only [h₁,h₂]

def motionJK (a T u v b : ℚ) : ℚ := 4*b*T-3*v*motionSlope a T u
def motionJW (a T L p u v b : ℚ) : ℚ := T*(1+4*b*p)+6*v*u*(a-L)
def motionJC (a T u v b : ℚ) : ℚ := 3125*motionJK a T u v b*v^3*T^4

theorem motionJ_le (hT : 0 < T) (hu : 0 ≤ u) (hv : 0 < v)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 0 < motionJK a T u v b)
    (hx : 0 < x) (hy : 0 < y) (hr₂ : 0 ≤ r) (hy1 : y ≤ 1)
    (hcap : 4*x+y ≤ 1+4*p) (hvol : x^2*R ≤ y*r^3)
    (hcost : (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r)) :
    0 ≤ motionJW a T L p u v b ∧ motionJC a T u v b*R ≤ motionJW a T L p u v b ^ 5 := by
  have htan := motion_tangent hT hu hx hcost
  have hsum : motionJK a T u v b*x + T*y + 3*(v*T*(r/x)) ≤ motionJW a T L p u v b := by
    unfold motionJK motionJW
    linarith only [mul_le_mul_of_nonneg_left htan hv.le,
      mul_le_mul_of_nonneg_left hcap (show 0 ≤ b*T by positivity),
      mul_le_mul_of_nonneg_left hy1 (show 0 ≤ (1-b)*T from mul_nonneg (by linarith) hT.le)]
  have hpos : 0 ≤ motionJK a T u v b*x + T*y + 3*(v*T*(r/x)) := by positivity
  have hpr : R ≤ x*y*(r/x)^3 := by field_simp; linarith only [hvol]
  refine ⟨hpos.trans hsum,?_⟩
  calc
    _ ≤ motionJC a T u v b*(x*y*(r/x)^3) :=
      mul_le_mul_of_nonneg_left hpr (by unfold motionJC; positivity)
    _ = 3125*(motionJK a T u v b*x)*(T*y)*(v*T*(r/x))^3 := by unfold motionJC; ring
    _ ≤ _ := (agm_five (by positivity) (by positivity) (by positivity)).trans
      (pow_le_pow_left₀ hpos hsum _)


end

def motionJKZ (S a T u v b : ℕ) : ℤ :=
  4*(b:ℤ)*T*(S:ℤ)^2-3*(v:ℤ)*motionSlopeZ S a T u
def motionJWZ (S a T L p u v b : ℕ) : ℤ :=
  (T:ℤ)*S*((S:ℤ)^2+4*(b:ℤ)*p)+6*(v:ℤ)*u*S*((a:ℤ)-L)

def motionJTest (n S a T L p u v b i : ℕ) : Bool :=
  let k := motionJKZ S a T u v b
  let w := motionJWZ S a T L p u v b
  decide (0 < T ∧ 0 < v ∧ b ≤ S ∧ 0 < k ∧
    (w < 0 ∨ w^5*n ≤ 3125*k*(v:ℤ)^3*(T:ℤ)^4*(S:ℤ)^9*i))

section
variable {n S a T L p u v b i : ℕ} {R x y r m : ℚ}

private theorem cert_J_contra {w c : ℤ} {W C : ℚ} (hS : 0 < S) (hn : 0 < n)
    (hr : strip n i < R)
    (hw : (w:ℚ) = W*(S:ℚ)^4)
    (hc : (c:ℚ) = C*(S:ℚ)^20)
    (ht : w < 0 ∨ w^5*n ≤ c*i)
    (hC : 0 < C) (h : 0 ≤ W ∧ C*R ≤ W^5) : False := by
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  rcases ht with ht | ht
  · have hw' : (w:ℚ) < 0 := by exact_mod_cast ht
    rw [hw] at hw'
    exact not_lt_of_ge (mul_nonneg h.1 (by positivity)) hw'
  · have htt : (w:ℚ)^5*(n:ℚ) ≤ (c:ℚ)*(i:ℚ) := by exact_mod_cast ht
    rw [hw,hc] at htt
    have hh : W^5*(n:ℚ) ≤ C*i := by
      apply le_of_mul_le_mul_left _ (pow_pos hS' 20)
      linarith only [htt]
    have hi := (div_lt_iff₀ hn').mp hr
    linarith only [hh, mul_lt_mul_of_pos_left hi hC, mul_le_mul_of_nonneg_right h.2 hn'.le]

private theorem cost_J_mono {a T L : ℚ} (hL : L ≤ m)
    (hcost : (max 0 (m-a*(1-x)))^2 ≤ T^2*(x^2-r)) :
    (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r) := by
  exact (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hL _)) 2).trans hcost

theorem motionJTest.sound (hS : 0 < S) (hn : 0 < n)
    (htest : motionJTest n S a T L p u v b i = true) (hr : strip n i < R)
    (hx : 0 < x) (hy : 0 < y) (hr₂ : 0 ≤ r) (hy1 : y ≤ 1)
    (hcap : 4*x+y ≤ 1+4*rat S p) (hvol : x^2*R ≤ y*r^3)
    (hcost : (max 0 (m-rat S a*(1-x)))^2 ≤ (rat S T)^2*(x^2-r)) :
    m < rat S L := by
  simp only [motionJTest, decide_eq_true_eq] at htest
  obtain ⟨hT,hv,hb,hk,htest⟩ := htest
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS
  have hT' : 0 < rat S T := by unfold rat; positivity
  have hv' : 0 < rat S v := by unfold rat; positivity
  have hb' : rat S b ≤ 1 := by
    unfold rat
    rw [div_le_iff₀ hS',one_mul]
    exact_mod_cast hb
  have heq :
      (motionJKZ S a T u v b : ℚ) =
        motionJK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b)*(S:ℚ)^4 := by
    unfold motionJKZ motionSlopeZ motionJK motionSlope rat
    push_cast
    field_simp
  have keys : 0 < motionJK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b) := by
    have hq : 0 < (motionJKZ S a T u v b : ℚ) := by exact_mod_cast hk
    rw [heq] at hq
    exact pos_of_mul_pos_left hq (by positivity)
  by_contra! hL
  have h := motionJ_le hT' (rat_nonneg S u) hv' (rat_nonneg S b) hb' keys hx hy hr₂ hy1
    hcap hvol (cost_J_mono hL hcost)
  refine cert_J_contra hS hn hr ?_ ?_ htest (by unfold motionJC; positivity) h
  · unfold motionJWZ motionJW rat
    push_cast
    field_simp
  · push_cast
    rw [heq]
    unfold motionJC
    change _ = 3125 * _ * ((v:ℚ)/S)^3 * ((T:ℚ)/S)^4 * _
    field_simp

variable {a₀ : ℚ}

theorem motionJTest.sound_of_le (hS : 0 < S) (hn : 0 < n)
    (htest : motionJTest n S a T L p u v b i = true) (hr : strip n i < R)
    (hx : 0 < x) (hy : 0 < y) (hr₂ : 0 ≤ r) (hy1 : y ≤ 1)
    (hcap : 4*x+y ≤ 1+4*rat S p) (hvol : x^2*R ≤ y*r^3)
    (hx1 : x ≤ 1) (ha : a₀ ≤ rat S a)
    (hcost : (max 0 (m-a₀*(1-x)))^2 ≤ (rat S T)^2*(x^2-r)) :
    m < rat S L := by
  refine motionJTest.sound hS hn htest hr hx hy hr₂ hy1 hcap hvol (le_trans ?_ hcost)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
    (sub_le_sub_left (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx1)) _)) 2

end
end Iris71.Certificate
end UnitMotionJ
