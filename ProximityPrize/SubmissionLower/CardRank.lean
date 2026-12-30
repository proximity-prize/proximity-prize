import Mathlib.Tactic
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Koala29.Sections

theorem rank_jump_nat {n l v w m a b : ℕ} (ha : 0 < a)
    (hv : 69200*n.factorial*v ≤ 69200*n.factorial*w+103*m*b)
    (hs : 6*a*m=(n+1)*n.factorial*(92151602049024*l)) (hm : 0 < m) :
    6*(v:ℚ)/(92151602049024*l) ≤
     6*(w:ℚ)/(92151602049024*l)+ (n+1:ℚ)*(103/69200)*(b/a) := by
  have haa : 0 < (a:ℚ) := Nat.cast_pos.mpr ha
  have hmm : 0 < (m:ℚ) := Nat.cast_pos.mpr hm
  have he : 6*(a:ℚ)*m = (n+1:ℚ)*n.factorial*(92151602049024*l) := by exact_mod_cast hs
  have vs : 69200*(n.factorial:ℚ)*v ≤ 69200*n.factorial*w+103*m*b := by exact_mod_cast hv

  have hx : (6:ℚ)/(92151602049024*l) = (n+1:ℚ)*n.factorial/(a*m) := by
    have hl : (92151602049024:ℚ)*l ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at he
      exact (mul_pos (mul_pos (by norm_num) haa) hmm).ne' he
    apply (div_eq_div_iff hl (mul_pos haa hmm).ne').mpr
    rw [← mul_assoc]
    exact he
  rw [mul_comm (6:ℚ),mul_div_assoc,hx,mul_comm (6:ℚ),mul_div_assoc (w:ℚ) 6,hx]
  have hi := mul_le_mul_of_nonneg_left vs (show 0 ≤ (n+1:ℚ) by positivity)
  field_simp
  linarith only [hi,vs]

theorem prev_le {n : ℕ} {q : ℕ → ℚ}
    (hd : n = 3 ∨ n = 4) (hx : 0 < q 1)
    (hh : q 1*q 3 ≤ (q 2)^2) :
    q (n-1) ≤ q 1*(q 2/q 1)^(n-2) := by
  rcases hd with rfl|rfl
  · norm_num
    field_simp
    exact le_rfl
  norm_num
  field_simp
  linarith only [hh]

theorem price_height {w x y T : ℚ} (hx : 0 < x) (h : w^2 ≤ T^2*(x^2-y)) :
    w^2 ≤ T^2*x*(x-y/x) := by
  exact h.trans_eq (by field_simp)
end Koala29.Sections
