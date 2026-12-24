import ProximityPrize.SubmissionLower.BookPersistentChain7064

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 18000

namespace Koala7054.Layer.Persistent
noncomputable section
open Finset
open scoped BigOperators

/-- Multiplicity at layer r of a divisor becoming fixed at layer v. -/
def copies (r v : ℕ) := (r + 47729 - v) / 47729

lemma copies_mono {r s : ℕ} (h : r ≤ s) (v : ℕ) :
    copies r v ≤ copies s v := Nat.div_le_div_right (by omega)

def used (v : ℕ → ℕ) (seriesX : ℕ → ℚ) (n r : ℕ) : ℚ :=
  ∑ i ∈ range n, (copies r (v i) : ℚ) * seriesX i

def posted (r : ℕ) : List Pulse → ℕ
  | [] => 0
  | (u,d) :: p => posted r p + copies r u * d

lemma posted_eq (r : ℕ) (p : List Pulse) :
    norm (posted r p) = value (fun u => (copies r u : ℚ)) p := by
  induction p with
  | nil => simp [posted,value,norm]
  | cons x p ih =>
    obtain ⟨u,d⟩ := x
    simp only [posted,value,←ih,norm,Nat.cast_add,Nat.cast_mul]
    ring

def gap (m x : ℚ) : ℚ := max 0 (m - x)
def slope (m x : ℚ) := 3 * gap m x ^ 2

lemma slope_nn (m x : ℚ) : 0 ≤ slope m x := by unfold slope; positivity

/-- Support the convex function x ↦ (m-x)₊³ at the actual usage x.
    Keeping the tangent on the same side for every time is crucial. -/
lemma tangent (m x y : ℚ) :
    gap m x ^ 3 + slope m x * x ≤ gap m y ^ 3 + slope m x * y := by
  have hy : 0 ≤ gap m y := le_max_left _ _
  by_cases h : m ≤ x
  · rw [show gap m x = 0 from max_eq_left (sub_nonpos.mpr h)]
    have hs : slope m x = 0 := by
      unfold slope
      rw [show gap m x = 0 from max_eq_left (sub_nonpos.mpr h)]
      norm_num
    rw [hs]
    simpa using pow_nonneg hy 3
  have hx : 0 ≤ gap m x := le_max_left _ _
  have e : gap m x = m-x := max_eq_right (by linarith)
  have hdiff : gap m x - gap m y ≤ y - x := by
    rw [e]
    linarith only [show m-y ≤ gap m y from le_max_right _ _]
  have hg := mul_le_mul_of_nonneg_left hdiff (sq_nonneg (gap m x))
  have hp := mul_nonneg (sq_nonneg (gap m x-gap m y))
    (add_nonneg (mul_nonneg (show (0:ℚ) ≤ 2 by decide) hx) hy)
  unfold slope
  linarith only [hg,hp]

/-- The schedule lists a left endpoint and a duration for each block. -/
abbrev Schedule := List (ℕ × ℕ)

def spent (m : ℚ) (seriesX : ℕ → ℚ) : Schedule → ℚ
  | [] => 0
  | (t,d)::s => (d:ℚ) * gap m (seriesX t)^3 + spent m seriesX s

def bill (m : ℕ) (p : List Pulse) : Schedule → ℕ
  | [] => 0
  | (t,d)::s => d * (m - posted t p)^3 + bill m p s

def weight (m : ℚ) (seriesX : ℕ → ℚ) : Schedule → ℕ → ℚ
  | [], _ => 0
  | (t,d)::s, v => (d:ℚ) * slope m (seriesX t) * copies t v + weight m seriesX s v

lemma weight_nn (m : ℚ) (seriesX : ℕ → ℚ) (s : Schedule) (v : ℕ) :
    0 ≤ weight m seriesX s v := by
  induction s with
  | nil => simp [weight]
  | cons td s ih =>
    obtain ⟨t,d⟩ := td
    rw [weight]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (slope_nn ..))
      (Nat.cast_nonneg _)) ih

lemma bill_eq (m : ℕ) (p : List Pulse) (s : Schedule) :
    spent (norm m) (fun t => norm (posted t p)) s = (bill m p s : ℚ) / 1000000^3 := by
  induction s with
  | nil => simp [spent,bill]
  | cons td s ih =>
    obtain ⟨t,d⟩ := td
    have he : gap (norm m) (norm (posted t p)) = norm (m-posted t p) := by
      unfold gap norm
      rcases le_total m (posted t p) with h|h
      · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_left]
        exact sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
      · rw [Nat.cast_sub h,sub_div,max_eq_right]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
    rw [spent,bill,he,ih,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,norm]
    ring

lemma value_add (f g : ℕ → ℚ) (a : ℚ) (p : List Pulse) :
    value (fun i => a * f i + g i) p = a * value f p + value g p := by
  induction p with
  | nil => simp [value]
  | cons x p ih => simp only [value,ih]; ring

variable {v : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {seriesX seriesY z : ℕ → ℚ} {n : ℕ}

lemma weighted (m : ℚ) (s : Schedule) (v : ℕ → ℕ) (seriesX : ℕ → ℚ) (n : ℕ)
    (p : List Pulse) :
    let u := used v seriesX n
    spent m u s + ∑ i ∈ range n, weight m u s (v i) * seriesX i ≤
      spent m (fun t => norm (posted t p)) s + value (weight m u s) p := by
  let u := used v seriesX n
  change spent m u s + ∑ i ∈ range n, weight m u s (v i) * seriesX i ≤
      spent m (fun t => norm (posted t p)) s + value (weight m u s) p
  induction s with
  | nil =>
    have hz : value (fun _ => 0) p = 0 := by
      induction p with
      | nil => rfl
      | cons x p ih => simp [value,ih]
    have he : weight m u [] = fun _ => 0 := funext fun _ => rfl
    simp [spent,he,hz]
  | cons td s ih =>
    obtain ⟨t,d⟩ := td
    let a := (d:ℚ) * slope m (u t)
    have he : weight m u ((t,d)::s) =
        fun i => a * (copies t i : ℚ) + weight m u s i := funext fun _ => rfl
    have hs : ∑ i ∈ range n, (a * (copies t (v i):ℚ) + weight m u s (v i)) * seriesX i =
        a * u t + ∑ i ∈ range n, weight m u s (v i) * seriesX i := by
      simp only [u,used,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    rw [spent,spent,he,hs,value_add (fun i => (copies t i:ℚ)) (weight m u s) a p,←posted_eq]
    have h := mul_le_mul_of_nonneg_left (tangent m (u t) (norm (posted t p)))
      (Nat.cast_nonneg (α:=ℚ) d)
    unfold a
    linarith only [ih,h]

/-- A single partition bounds the full integrated bill. Every block uses
    the same underlying factor chain, even when its left endpoints have
    distinct residues modulo the differentiation cost. -/
theorem worst {G B : ℚ} (hg : 0 < G) (hb : 0 ≤ B) (hz : z 0 = 0) (hY : seriesY 0 = 0)
    (hX : ∀ i < n, 0 ≤ seriesX i) (hf : ∀ j ≤ n, z j ≤ seriesY j)
    (hx : ∀ i < n, seriesY (i+1) - seriesY i ≤ price G B (seriesX i))
    (he : ∀ j ≤ n, ∀ i < j, z i + price G B (norm (e i j)) ≤ z j)
    (v : ℕ → ℕ) (m : ℕ) (s : Schedule) :
    ∃ p, Path v e n p ∧
      spent (norm m) (used v seriesX n) s ≤ (bill m p s : ℚ) / 1000000^3 := by
  obtain ⟨p,hp,hle⟩ := select hg hb hz hY hX (weight_nn (norm m) (used v seriesX n) s)
    hf hx he v
  refine ⟨p,hp,?_⟩
  have hw := weighted (norm m) s v seriesX n p
  rw [←bill_eq]
  dsimp only at hw
  linarith only [hw,hle]

end
end Koala7054.Layer.Persistent
