import ProximityPrize.SubmissionLower.QuinticScene
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n : ℕ} {a T g ρ X₀ k L : ℚ}

def force (n : ℕ) (a T k : ℚ) : ℚ :=
  T*((n:ℚ)+1+((n:ℚ)-1)*k^2)-2*n*k*a

theorem boundary (hn : n=2 ∨ n=3) (hx : 0 < X₀) (hk : 0 < k) (hu : k ≤ 1)
    (ht : 0 ≤ T) (hρ : X₀*(X₀*(1-k^2))^n ≤ ρ)
    (h₁ : 0 ≤ force n a T k) (h₂ : force n a T k ≤ ((n:ℚ)+1)*(T*(X₀*(1-k^2))))
    (hg : if n=2 then 4*g ≤ 3*X₀+1 else g ≤ X₀)
    (hp : a*(1-X₀)+T*X₀*k ≤ L) :
    ∃ α β, Face n ρ a T g L X₀ 1 (X₀*(1-k^2)) k α β := by
  let m := X₀*(1-k^2)
  let w : ℚ := 2*n*k
  have hn' : 0 < (n:ℚ) := by rcases hn with rfl|rfl <;> norm_num
  have hw : 0 < w := by unfold w;positivity
  have hm : 0 ≤ m := mul_nonneg hx.le (sub_nonneg.mpr (pow_le_one₀ hk.le hu))
  let α := force n a T k / w
  let β := T*m / w
  have ha : 0 ≤ α := div_nonneg h₁ hw.le
  have hb : 0 ≤ β := div_nonneg (mul_nonneg ht hm) hw.le
  have hα : w*α = force n a T k := mul_div_cancel₀ _ hw.ne'
  have hβ : w*β = T*m := mul_div_cancel₀ _ hw.ne'
  have hab : α ≤ ((n:ℚ)+1)*β := by
    apply le_of_mul_le_mul_left _ hw
    rw [hα,mul_left_comm w,hβ]
    exact h₂
  have hc : (if n=2 then capThree α β g else capFour α β g) ≤ α*X₀+β := by
    rcases hn with rfl|rfl
    · rw [if_pos rfl] at hg ⊢
      norm_num at hab
      unfold capThree
      apply le_trans (min_le_right ..)
      apply le_trans (min_le_right ..)
      rw [max_eq_right (by linarith only [hab] : 0 ≤ 3*β-α)]
      linarith only [mul_le_mul_of_nonneg_left hg ha]
    rw [if_neg (by decide : ¬(3:ℕ)=2)] at hg ⊢
    norm_num at hab
    unfold capFour
    rw [max_eq_left (by linarith only [hab] : α-4*β ≤ 0),zero_mul]
    linarith only [mul_le_mul_of_nonneg_left hg ha]
  refine ⟨α,β,hn,hx,by norm_num,hm,by rw [mul_one];exact hρ,hk,ha,hb,?_,?_,?_⟩
  · change _ ≤ w*α
    rw [hα,force,motionSlope]
    field_simp
    exact le_of_eq (by ring)
  · rw [div_one]
    exact hβ.ge
  have hy : w*(a+ (α*X₀+β) - L) ≤ ((n:ℚ)+2)*T*m := by
    rw [mul_sub,mul_add,mul_add,← mul_assoc w α,hα,hβ]
    unfold w force m
    linarith only [mul_le_mul_of_nonneg_left hp hw.le]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl hc) le_rfl) hw.le).trans hy
end Iris71.Certificate.Tangent
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n N i S a T g z x k : ℕ}

def boundaryTest (n N i S a T g z x k : ℕ) : Bool :=
  let h := S^2-k^2
  let d := T*((n+1)*S^2+(n-1)*k^2)
  let b := 2*n*k*a*S
  decide (0 < x ∧ x ≤ S ∧ 0 < k ∧ k ≤ S ∧ g ≤ S ∧
    N*x*(x*h)^n ≤ i*S*(S^3)^n ∧ b ≤ d ∧ d*S ≤ b*S+(n+1)*T*x*h ∧
    (if n=2 then 4*g ≤ 3*x+S else g ≤ x) ∧ a*(S-x)*S+T*x*k ≤ z*S*S)

theorem boundaryTest.sound (hn : n=2 ∨ n=3) (hN : 0 < N) (hs : 0 < S)
    (h : boundaryTest n N i S a T g z x k = true) :
    rat S g ≤ 1 ∧ ∃ X₀ U m k α β, Face n (strip N i) (rat S a) (rat S T) (rat S g)
      (rat S z) X₀ U m k α β := by
  simp only [boundaryTest,decide_eq_true_eq] at h
  obtain ⟨hx,hx',hk,hk',hg,hr,hd,hu,hb,hp⟩ := h
  have h₀ : (0:ℚ) < S := by exact_mod_cast hs
  have h₁ : (0:ℚ) < x := by exact_mod_cast hx
  have h₂ : (0:ℚ) < k := by exact_mod_cast hk
  have h₃ : (0:ℚ) < N := by exact_mod_cast hN
  have hw : k^2 ≤ S^2 := Nat.pow_le_pow_left hk' _
  have h₄ : 1 ≤ n := by omega
  refine ⟨(div_le_one h₀).mpr (by exact_mod_cast hg),rat S x,1,rat S x*(1-(rat S k)^2),rat S k,?_⟩
  apply boundary hn (div_pos h₁ h₀) (div_pos h₂ h₀)
    ((div_le_one h₀).mpr (by exact_mod_cast hk')) (rat_nonneg _ _)
  · have u : (N:ℚ)*x*(x*((S:ℚ)^2-(k:ℚ)^2))^n ≤ i*(S:ℚ)*((S:ℚ)^3)^n := by
      exact_mod_cast show N*x*(x*(S^2-k^2))^n ≤ i*S*(S^3)^n from hr
    unfold strip
    rw [show (x:ℚ)/S*(1-((k:ℚ)/S)^2)=x*((S:ℚ)^2-(k:ℚ)^2)/(S:ℚ)^3 by field_simp,div_pow]
    field_simp
    linarith only [u]
  · have u : 2*(n:ℚ)*k*a*S ≤ T*(((n:ℚ)+1)*S^2+((n:ℚ)-1)*k^2) := by
      exact_mod_cast hd
    unfold force rat
    field_simp
    linarith only [u]
  · have u : T*(((n:ℚ)+1)*S^2+((n:ℚ)-1)*k^2)*S ≤
        2*(n:ℚ)*k*a*S*S+((n:ℚ)+1)*T*x*((S:ℚ)^2-(k:ℚ)^2) := by
      exact_mod_cast hu
    unfold force rat
    field_simp
    linarith only [u]
  · split <;> rename_i he
    · rw [if_pos he] at hb
      have u : 4*(g:ℚ) ≤ 3*x+S := by exact_mod_cast hb
      unfold rat
      field_simp
      linarith only [u]
    rw [if_neg he] at hb
    exact (rat_le hs).mpr hb
  have u : (a:ℚ)*((S:ℚ)-x)*S+T*x*k ≤ (z:ℚ)*S*S := by exact_mod_cast hp
  unfold rat
  field_simp
  linarith only [u]
end Iris71.Certificate.Tangent
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n N i S a T g t s δ b v r z Z₀ X₀ U m k α β u p₂ p₃ : ℕ} {Q : ℚ}

/-- A zero U selects the analytic boundary, all other values use the full plane. -/
def boundaryLine (n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u : ℕ) : Bool :=
  if U = 0 then decide (z ≤ Z₀) && timedLimit N S t s δ b v r Z₀ g p₂ p₃ i &&
    boundaryTest n N i S a T g (Z₀-z) X₀ k
  else clockLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u

theorem boundaryLine.sound (hn : n=2 ∨ n=3) (hN : 0 < N) (hS : S=100000000)
    (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < r) (hQ : rat r v ≤ Q)
    (h : boundaryLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u = true) :
    ClockRoute n (rat S t) (rat S s) (rat S δ) (rat S b) Q (strip N i) (rat S a) (rat S T) (rat S z) (rat S Z₀) := by
  unfold boundaryLine at h
  by_cases hu : U = 0
  · rw [if_pos hu] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hz,hc⟩,hf⟩ := h
    have hp : 0 < S := by omega
    obtain ⟨hg,X₁,Y₁,m',k',α',β',f⟩ := boundaryTest.sound hn hN hp hf
    refine ⟨rat_nonneg _ _,rat S g,X₁,Y₁,m',k',α',β',hg,
      fun hR hw P hP => timedLimit.sound hN hS hs hδ hδs hb hr hc hP hQ hR hw,?_⟩
    rwa [← rat_sub hz]
  rw [if_neg hu] at h
  exact clockLine.sound hn hN hS hs hδ hδs hb hr hQ h

end Iris71.Certificate.Tangent
end
