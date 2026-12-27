import ProximityPrize.SubmissionLower.TwiceMotionAGM
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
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
end Twice
