import ProximityPrize.SubmissionLower.Sky002
set_option linter.all false
set_option Elab.async false

section AgMerge_MotionAGM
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
end AgMerge_MotionAGM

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
