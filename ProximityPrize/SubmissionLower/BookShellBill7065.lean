import ProximityPrize.SubmissionLower.BookPersistentBill7064

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset
open scoped BigOperators

def shell (m l x : ℚ) := gap m x ^ 3 - gap l x ^ 3
def pace (m l x : ℚ) := slope m x - slope l x

lemma shell_nn {m l : ℚ} (h : l ≤ m) (x : ℚ) : 0 ≤ shell m l x := by
  have ht : gap l x ≤ gap m x := by unfold gap; exact max_le_max le_rfl (by linarith)
  exact sub_nonneg.mpr <| pow_le_pow_left₀ (le_max_left _ _) ht 3

lemma pace_nn {m l : ℚ} (h : l ≤ m) (x : ℚ) : 0 ≤ pace m l x := by
  have ht : gap l x ≤ gap m x := by unfold gap; exact max_le_max le_rfl (by linarith)
  exact sub_nonneg.mpr <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_left _ _) ht 2) (by norm_num)

/-- A tangent to the shell price supports it on the entire rational line,
    including the two points where the active cubic changes. -/
lemma shell_tangent {m l : ℚ} (h : l ≤ m) (x y : ℚ) :
    shell m l x + pace m l x * x ≤ shell m l y + pace m l x * y := by
  by_cases hl : l ≤ x
  · have he : gap l x = 0 := max_eq_left (sub_nonpos.mpr hl)
    by_cases hly : l ≤ y
    · have h1 : gap l y = 0 := max_eq_left (sub_nonpos.mpr hly)
      simpa [shell,pace,slope,he,h1] using tangent m x y
    by_cases hmx : m ≤ x
    · have h₀ : gap m x = 0 := max_eq_left (sub_nonpos.mpr hmx)
      simpa [shell,pace,slope,he,h₀] using shell_nn h y
    have h₀ : gap m x = m-x := max_eq_right (by linarith)
    have h₁ : gap m y = m-y := max_eq_right (by linarith)
    have h₂ : gap l y = l-y := max_eq_right (by linarith)
    have h₃ : (l-y)^3 ≤ (x-y)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h₄ := mul_nonneg (show 0 ≤ m-x by linarith) (sq_nonneg (x-y))
    simp only [shell,pace,slope,h₀,h₁,h₂,he]
    linarith only [h₃,h₄]
  have h₀ : gap m x = m-x := max_eq_right (by linarith)
  have h₁ : gap l x = l-x := max_eq_right (by linarith)
  by_cases hmy : m ≤ y
  · have hy := mul_le_mul_of_nonneg_left hmy (pace_nn h x)
    have h₂ := shell_nn h y
    have h₃ := mul_nonneg (show 0 ≤ m-l by linarith) (sq_nonneg (m-x))
    have h₄ := mul_nonneg (show 0 ≤ m-l by linarith)
      (mul_nonneg (show 0 ≤ l-x by linarith) (show 0 ≤ m-l by linarith))
    have h₅ := mul_nonneg (show 0 ≤ m-l by linarith) (sq_nonneg (l-x))
    simp only [shell,pace,slope,h₀,h₁] at hy h₂ ⊢
    linarith only [hy,h₂,h₃,h₄,h₅]
  have h₂ : gap m y = m-y := max_eq_right (by linarith)
  have h₃ := mul_nonneg (show 0 ≤ m-l by linarith) (sq_nonneg (x-y))
  by_cases hly : l ≤ y
  · have he : gap l y = 0 := max_eq_left (sub_nonpos.mpr hly)
    have h₄ := mul_nonneg (show 0 ≤ m-y by linarith) (sq_nonneg (x-y))
    have h₆ : (y-l)^2 ≤ (x-y)^2 := by
      rw [show (x-y)^2=(y-x)^2 by ring]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ y-l by linarith)
    simp only [shell,pace,slope,h₀,h₁,h₂,he]
    linarith only [h₃,h₄,h₇]
  have h₄ : gap l y = l-y := max_eq_right (by linarith)
  simp only [shell,pace,slope,h₀,h₁,h₂,h₄]
  linarith only [h₃]

lemma falling {m l x y : ℚ} (h : l ≤ m) (hle : x ≤ y) :
    shell m l y ≤ shell m l x := by
  have h₀ := mul_le_mul_of_nonneg_left hle (pace_nn h y)
  linarith only [h₀,shell_tangent h y x]

def total (m l : ℚ) (a : ℕ → ℚ) : Schedule → ℚ
  | [] => 0
  | (t,d)::s => (d:ℚ) * shell m l (a t) + total m l a s

def tariff (m l : ℚ) (a : ℕ → ℚ) : Schedule → ℕ → ℚ
  | [], _ => 0
  | (t,d)::s, v => (d:ℚ) * pace m l (a t) * copies t v + tariff m l a s v

lemma tariff_nn {m l : ℚ} (h : l ≤ m) (a : ℕ → ℚ) (s : Schedule) (v : ℕ) :
    0 ≤ tariff m l a s v := by
  induction s with
  | nil => simp [tariff]
  | cons td s ih =>
    obtain ⟨t,d⟩ := td
    rw [tariff]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pace_nn h _))
      (Nat.cast_nonneg _)) ih

lemma total_eq (m l : ℚ) (a : ℕ → ℚ) (s : Schedule) :
    total m l a s = spent m a s - spent l a s := by
  induction s with
  | nil => simp [total,spent]
  | cons td s ih =>
    obtain ⟨t,d⟩ := td
    rw [total,spent,spent,ih,shell]
    ring

variable {v : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {seriesX seriesY z : ℕ → ℚ} {n : ℕ}

lemma charged {m l : ℚ} (hl : l ≤ m) (s : Schedule) (v : ℕ → ℕ) (seriesX : ℕ → ℚ) (n : ℕ)
    (p : List Pulse) :
    let u := used v seriesX n
    total m l u s + ∑ i ∈ range n, tariff m l u s (v i) * seriesX i ≤
      total m l (fun t => norm (posted t p)) s + value (tariff m l u s) p := by
  let u := used v seriesX n
  change total m l u s + ∑ i ∈ range n, tariff m l u s (v i) * seriesX i ≤
      total m l (fun t => norm (posted t p)) s + value (tariff m l u s) p
  induction s with
  | nil =>
    have hz : value (fun _ => 0) p = 0 := by
      induction p with
      | nil => rfl
      | cons x p ih => simp [value,ih]
    have he : tariff m l u [] = fun _ => 0 := funext fun _ => rfl
    simp [total,he,hz]
  | cons td s ih =>
    obtain ⟨t,d⟩ := td
    let a := (d:ℚ) * pace m l (u t)
    have he : tariff m l u ((t,d)::s) =
        fun i => a * (copies t i : ℚ) + tariff m l u s i := funext fun _ => rfl
    have hs : ∑ i ∈ range n, (a * (copies t (v i):ℚ) + tariff m l u s (v i)) * seriesX i =
        a * u t + ∑ i ∈ range n, tariff m l u s (v i) * seriesX i := by
      simp only [u,used,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    rw [total,total,he,hs,value_add (fun i => (copies t i:ℚ)) (tariff m l u s) a p,←posted_eq]
    have h := mul_le_mul_of_nonneg_left (shell_tangent hl (u t) (norm (posted t p)))
      (Nat.cast_nonneg (α:=ℚ) d)
    unfold a
    linarith only [ih,h]

/-- A single partition bounds the full integrated bill. Every block uses
    the same underlying factor chain, even when its left endpoints have
    distinct residues modulo the differentiation cost. -/
theorem worst_shell {G B : ℚ} (hg : 0 < G) (hb : 0 ≤ B) (hz : z 0 = 0) (hY : seriesY 0 = 0)
    (hX : ∀ i < n, 0 ≤ seriesX i) (hf : ∀ j ≤ n, z j ≤ seriesY j)
    (hx : ∀ i < n, seriesY (i+1) - seriesY i ≤ price G B (seriesX i))
    (he : ∀ j ≤ n, ∀ i < j, z i + price G B (norm (e i j)) ≤ z j)
    (v : ℕ → ℕ) (m l : ℕ) (hl : norm l ≤ norm m) (s : Schedule) :
    ∃ p, Path v e n p ∧
      total (norm m) (norm l) (used v seriesX n) s ≤ ((bill m p s : ℚ) - bill l p s) / 1000000^3 := by
  obtain ⟨p,hp,hle⟩ := select hg hb hz hY hX (tariff_nn hl (used v seriesX n) s)
    hf hx he v
  refine ⟨p,hp,?_⟩
  have hw := charged hl s v seriesX n p
  rw [sub_div,←bill_eq,←bill_eq,←total_eq]
  dsimp only at hw
  linarith only [hw,hle]

end
end Koala7054.Layer.Persistent.Shell
