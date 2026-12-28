import ProximityPrize.SubmissionLower.CroppedFee
set_option linter.all false
set_option Elab.async false
/-! Compare two correction terms before taking an upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Aster71.Trim
open Finset Biv Contact
variable {n k x y r R K a b w v z j d : ℕ}

def pulse (x : ℕ) := if x=0 then 0 else 1

theorem series_pulse (n k x : ℕ) :
    576*series 2 k (series 4 n (series 3 n (series 1 n pulse))) x ≤ (x+10)^4 := by
  have h₀ : pulse 0 = 0 := rfl
  have h₁ (x : ℕ) : 1 * series 1 n pulse x ≤ (x+1)^1 := by
    simpa using series_est (p:=1) (n:=0) (s:=0) (c:=1) (f:=pulse) h₀
      (fun i => by simp [pulse]; split <;> decide) (fun t => by simp) n x
  have h₂ (x : ℕ) : 6 * series 3 n (series 1 n pulse) x ≤ (x+4)^2 := by
    simpa only [Nat.add_assoc] using series_est (p:=3) (series_zero h₀ 1 n) h₁
      (fun t => by ring_nf; omega) n x
  have h₃ (x : ℕ) : 72 * series 4 n (series 3 n (series 1 n pulse)) x ≤ (x+8)^3 := by
    simpa only [Nat.add_assoc] using series_est (p:=4) (series_zero (series_zero h₀ 1 n) 3 n) h₂
      (fun t => by ring_nf; omega) n x
  simpa only [Nat.add_assoc] using series_est (p:=2)
    (series_zero (series_zero (series_zero h₀ 1 n) 3 n) 4 n) h₃
    (fun t => by ring_nf; omega) k x

def cellLoss (R x e p q z : ℕ) :=
  let u := R-(3*p+2*q+2*z)
  let h := x-(2*e+4*p+3*q+z)
  if 3*p+2*q+2*z ≤ R then h+(if 0 < u then h-2*u else 0) else 0

theorem one_cell (hr : r ≤ R) (hd : y+2*(R-r) ≤ x+d) (e p q z : ℕ) :
    cellLoss r y e p q z ≤ cellLoss R x e p q z +
      2*d*pulse (y-2*e-4*p-3*q-1*z) := by
  by_cases hh : y-2*e-4*p-3*q-1*z = 0
  · rw [hh,show pulse 0=0 from rfl]
    simp only [cellLoss,mul_zero,add_zero]
    split_ifs <;> omega
  rw [show pulse (y-2*e-4*p-3*q-1*z) = 1 by simp only [pulse,if_neg hh],mul_one]
  simp only [cellLoss]
  split_ifs <;> omega

private theorem sum_extend {f g : ℕ → ℕ} (hr : r ≤ R)
    (h : ∀ i, f i ≤ g i) : ∑ i ∈ range (r+1), f i ≤ ∑ i ∈ range (R+1), g i := by
  refine (sum_le_sum (s:=range (r+1)) (fun i _ => h i)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)

theorem compare_loss (hr : r ≤ R) (hk : k ≤ K) (hd : y+2*(R-r) ≤ x+d) :
    correction r k y ≤ correction R K x + d*(y+10)^4/288 := by
  have h : correction r k y ≤ correction R K x +
      2*d*series 2 (K+1) (series 4 (R+1) (series 3 (R+1) (series 1 (R+1) pulse))) y := by
    change (∑ e ∈ range (k+1), ∑ p ∈ range (r+1), ∑ q ∈ range (r+1),
      ∑ z ∈ range (r+1), cellLoss r y e p q z) ≤
      (∑ e ∈ range (K+1), ∑ p ∈ range (R+1), ∑ q ∈ range (R+1),
      ∑ z ∈ range (R+1), cellLoss R x e p q z) + _
    simp only [series,mul_sum,← sum_add_distrib]
    exact sum_extend hk fun e => sum_extend hr fun p =>
      sum_extend hr fun q => sum_extend hr fun z => one_cell hr hd e p q z
  apply h.trans
  apply Nat.add_le_add_left
  rw [Nat.le_div_iff_mul_le (by decide)]
  apply le_trans _ (Nat.mul_le_mul_left d (series_pulse (R+1) (K+1) y))
  exact le_of_eq (by ring)

def changeFee (R r x y : ℕ) :=
  if y = 0 then 0 else min (error y) ((y + 2*(R-r)-x)*(y+10)^4/288)

theorem change_bound (hr : r ≤ R) (hk : k ≤ K) :
    correction r k y ≤ correction R K x + changeFee R r x y := by
  unfold changeFee
  split
  · subst y
    simp [correction]
  have h := compare_loss (x:=x) (y:=y) (d:=y+2*(R-r)-x) hr hk (by omega)
  have := correction_le r k y
  omega

def testStep (a w k b u m e δ j : ℕ) : Bool :=
  let v := m-e*j
  let z := m-(e+1)*j
  pass a w k v && pass (a-b) (w-u) (k-2) z && decide (
    w-u-3*(k-2+1) ≤ w-3*(k+1) ∧
    price a w k v + (changeFee (w-3*(k+1)) (w-u-3*(k-2+1))
      (arg w v a k) (arg (w-u) z (a-b) (k-2)) : ℤ) ≤ (δ:ℤ) + price (a-b) (w-u) (k-2) z)

theorem checked_step {m e δ u : ℕ} (h : testStep a w k b u m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-u) (k-2) (m-(e+1)*j) := by
  simp only [testStep,pass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩ := h
  have h₁ := price_eq ha hb hc hd
  have h₂ := price_eq hi hj hl hn
  have h₃ := change_bound (x:=arg w (m-e*j) a k)
    (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-2)) hr (Nat.sub_le k 2)
  unfold errorFix at h₁ h₂
  omega

def testStepAt (t a w k b u m e δ j : ℕ) : Bool :=
  let v := m-e*j
  let z := m-(e+1)*j
  pass a w k v && pass (a-b) (w-u) (k-t) z && decide (
    w-u-3*(k-t+1) ≤ w-3*(k+1) ∧
    price a w k v + (changeFee (w-3*(k+1)) (w-u-3*(k-t+1))
      (arg w v a k) (arg (w-u) z (a-b) (k-t)) : ℤ) ≤ (δ:ℤ) + price (a-b) (w-u) (k-t) z)

theorem checked_stepAt {m e δ u t : ℕ} (h : testStepAt t a w k b u m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-u) (k-t) (m-(e+1)*j) := by
  simp only [testStepAt,pass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩ := h
  have h₁ := price_eq ha hb hc hd
  have h₂ := price_eq hi hj hl hn
  have h₃ := change_bound (x:=arg w (m-e*j) a k)
    (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-t)) hr (Nat.sub_le k t)
  unfold errorFix at h₁ h₂
  omega

end Aster71.Trim
