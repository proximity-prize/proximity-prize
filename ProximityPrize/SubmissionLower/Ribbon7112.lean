-- Optimized kernel evaluator (strict Quad4 / pure-Nat comparisons / split certificates) over
-- iwantaname21's 71.12 submission be9d010b (commit 31573dfd5); all mathematical statements preserved.
import ProximityPrize.SubmissionLower.QuinticSpectrum
import ProximityPrize.SubmissionLower.PriceRules7112
import ProximityPrize.SubmissionLower.RibbonTables
import Mathlib.Analysis.Convex.Mul
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
namespace Iris71.Certificate.Ribbon
open Tangent Motion


structure Blend where
  t : ℚ
  lo : 0 ≤ t
  hi : t ≤ 1

def Blend.atQ (p : Blend) (a b : ℚ) : ℚ := (1-p.t)*a+p.t*b

variable {a b c e g h v w r s x y z k T α β ρ : ℚ}

theorem Blend.mono (p : Blend) (ha : a ≤ c) (hb : b ≤ e) :
    p.atQ a b ≤ p.atQ c e :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr p.hi))
    (mul_le_mul_of_nonneg_left hb p.lo)

@[simp] theorem Blend.const (p : Blend) (a : ℚ) : p.atQ a a = a := by
  unfold atQ
  ring

theorem Blend.power (p : Blend) (n : ℕ) (a b : ℚ) :
    (max 0 (p.atQ a b))^n ≤ p.atQ ((max 0 a)^n) ((max 0 b)^n) := by
  have ha := le_max_left 0 a
  have hb := le_max_left 0 b
  have h₀ := p.mono ha hb
  rw [p.const] at h₀
  apply (pow_le_pow_left₀ (le_max_left 0 _) (max_le h₀
    (p.mono (le_max_right 0 a) (le_max_right 0 b))) n).trans
  simpa only [Blend.atQ,smul_eq_mul] using
    (convexOn_pow (𝕜:=ℚ) n).2 (show max 0 a ∈ Set.Ici (0:ℚ) from ha)
      (show max 0 b ∈ Set.Ici (0:ℚ) from hb)
      (sub_nonneg.mpr p.hi) p.lo (sub_add_cancel 1 p.t)

def corner (d : ℕ) (g : ℚ) := if d=2 then (4*g-1)/3 else g

theorem corner_mix (p : Blend) (d : ℕ) (g h : ℚ) :
    corner d (p.atQ g h) = p.atQ (corner d g) (corner d h) := by
  unfold corner Blend.atQ
  split <;> ring

structure Mark (d : ℕ) (ρ g x y r v : ℚ) : Prop where
  first : 0 < x
  second : 0 ≤ y
  bound : y ≤ 1
  third : 0 ≤ r
  gain : v^2 ≤ x^2-r
  volume : ρ ≤ x*y*(r/x)^d
  axis : ((d:ℚ)+1)*x + y ≤ ((d:ℚ)+1)*corner d g + 1

def excess (a T k α : ℚ) := 2*k*(a+α)-T*(1+k^2)

structure Support (d : ℕ) (a T k α β : ℚ) : Prop where
  dim : d=2 ∨ d=3
  positive : 0 < k
  rate : 0 < T
  slope : 0 ≤ α
  price : 0 ≤ β
  link : α ≤ ((d:ℚ)+1)*β
  excess_nn : 0 ≤ excess a T k α

def Income (d : ℕ) (a T z k α β ρ g w : ℚ) :=
  (d:ℚ)^d*(max 0 (2*k*(z+a+β+α*corner d g-w)))^(d+2) ≤
    ((d:ℚ)+2)^(d+2)*excess a T k α*(2*k*β)*T^d*ρ

variable {d : ℕ}

theorem Income.mix {ρ' g' w' : ℚ} (p : Blend) (h : Income d a T z k α β ρ g w)
    (h' : Income d a T z k α β ρ' g' w') :
    Income d a T z k α β (p.atQ ρ ρ') (p.atQ g g') (p.atQ w w') := by
  have h₁ := mul_le_mul_of_nonneg_left
    (p.power (d+2) (2*k*(z+a+β+α*corner d g-w)) (2*k*(z+a+β+α*corner d g'-w')))
    (show 0 ≤ (d:ℚ)^d by positivity)
  unfold Income at *
  rw [corner_mix, show 2*k*(z+a+β+α*p.atQ (corner d g) (corner d g')-p.atQ w w') =
    p.atQ (2*k*(z+a+β+α*corner d g-w)) (2*k*(z+a+β+α*corner d g'-w')) by unfold Blend.atQ;ring]
  refine h₁.trans ?_
  have h₂ := p.mono h h'
  unfold Blend.atQ at h₂ ⊢
  linarith only [h₂]

theorem Support.bound {g' : ℚ} (h : Support d a T k α β)
    (f : Income d a T z k α β ρ g w) (m : Mark d ρ g' x y r v) :
    z + a*(1-x) + T*v ≤ w + α*(corner d g'-corner d g) := by
  have hx := m.first
  have hy := m.second
  have hr := m.third
  have hk := h.positive
  have hT := h.rate
  have hd : 0 < (d:ℚ) := by rcases h.dim with h|h <;> norm_num [h]
  have hβ := h.price
  have hξ := h.excess_nn
  have hn := mul_nonneg (sub_nonneg.mpr h.link) (sub_nonneg.mpr m.bound)
  have hcap : α*x+β*y ≤ α*corner d g'+β := by
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℚ)+1 by positivity)
    linarith only [hn,mul_le_mul_of_nonneg_left m.axis h.slope]
  have hcost : (max 0 ((a*(1-x)+T*v)-a*(1-x)))^2 ≤ T^2*(x^2-r) := by
    rw [add_sub_cancel_left]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left m.gain (sq_nonneg T))
    rw [←mul_pow]
    rcases le_total 0 (T*v) with hh|hh
    · rw [max_eq_right hh]
    rw [max_eq_left hh]
    simpa using sq_nonneg (T*v)
  have ht := motion_tangent hT hk.le hx hcost
  let «X» := excess a T k α*x
  let «Y» := 2*k*β*y
  let «Z» := T*(r/x)
  have hX : 0 ≤ «X» := by unfold «X»;positivity
  have hY : 0 ≤ «Y» := by unfold «Y»;positivity
  have hZ : 0 ≤ «Z» := by unfold «Z»;positivity
  have hc : max 0 (2*k*(z+a+β+α*corner d g-w)) ≤ «X»+«Y»+«Z» := by
    apply le_of_pow_le_pow_left₀ (show d+2 ≠ 0 by omega) (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℚ)^d by positivity)
    unfold Income at f
    refine f.trans ((mul_le_mul_of_nonneg_left m.volume
      (show 0 ≤ ((d:ℚ)+2)^(d+2)*excess a T k α*(2*k*β)*T^d by positivity)).trans ?_)
    rcases h.dim with rfl|rfl
    · have hi := four hX hY (show 0 ≤ «Z»/2 by positivity)
      norm_num
      unfold «X» «Y» «Z» at hi ⊢
      linarith only [hi]
    · have hi := five hX hY (show 0 ≤ «Z»/3 by positivity)
      norm_num
      unfold «X» «Y» «Z» at hi ⊢
      linarith only [hi]
  have hfinal := (le_max_right ..).trans hc
  unfold «X» «Y» «Z» excess at hfinal
  unfold motionSlope at ht
  apply le_of_mul_le_mul_left _ hk
  linarith only [hfinal,ht,mul_le_mul_of_nonneg_left hcap hk.le]

/-- Values at two times and two ranks. -/
abbrev Patch := Bool → Bool → ℚ
def mix (p q : Blend) (f : Patch) :=
  p.atQ (q.atQ (f false false) (f false true)) (q.atQ (f true false) (f true true))

variable {f g₀ h₀ : Patch} (p q : Blend)

theorem mix_mono (h : ∀ i j, f i j ≤ g₀ i j) : mix p q f ≤ mix p q g₀ :=
  p.mono (q.mono (h _ _) (h _ _)) (q.mono (h _ _) (h _ _))

@[simp] theorem mix_const (r : ℚ) : mix p q (fun _ _ => r) = r := by simp [mix]
theorem mix_low (h : ∀ i j, a ≤ f i j) : a ≤ mix p q f := by
  simpa using mix_mono p q (f:=fun _ _ => a) h
theorem mix_high (h : ∀ i j, f i j ≤ a) : mix p q f ≤ a := by
  simpa using mix_mono p q (g₀:=fun _ _ => a) h

theorem mix_add (f g₀ : Patch) :
    mix p q (fun i j => f i j + g₀ i j) = mix p q f + mix p q g₀ := by
  unfold mix Blend.atQ
  ring
theorem mix_sub (f g₀ : Patch) :
    mix p q (fun i j => f i j - g₀ i j) = mix p q f - mix p q g₀ := by
  unfold mix Blend.atQ
  ring
theorem mix_mul (t : ℚ) (f : Patch) :
    mix p q (fun i j => t * f i j) = t * mix p q f := by
  unfold mix Blend.atQ
  ring

theorem mix_product {l u b c : ℚ}
    (h : ∀ i j, l ≤ f i j ∧ f i j ≤ u)
    (h' : ∀ i j, b ≤ g₀ i j ∧ g₀ i j ≤ c) :
    mix p q (fun i j => f i j*g₀ i j) ≤
      mix p q f * mix p q g₀ + (u-l)*(c-b)/4 := by
  let «X» := mix p q f-l
  let «Y» := mix p q g₀-b
  let U := u-l
  let V := c-b
  have hX : 0 ≤ «X» := sub_nonneg.mpr (mix_low p q (fun i j => (h i j).1))
  have hY : 0 ≤ «Y» := sub_nonneg.mpr (mix_low p q (fun i j => (h' i j).1))
  have hU : «X» ≤ U := by unfold «X» U;linarith only [mix_high p q (f:=f) (a:=u) (fun i j => (h i j).2)]
  have hV : «Y» ≤ V := by unfold «Y» V;linarith only [mix_high p q (f:=g₀) (a:=c) (fun i j => (h' i j).2)]
  have h₁ := mix_mono p q (f:=fun i j => f i j*g₀ i j)
    (g₀:=fun i j => (c*f i j+l*g₀ i j)-c*l)
    (fun i j => by linarith only [mul_nonneg (sub_nonneg.mpr (h i j).1) (sub_nonneg.mpr (h' i j).2)])
  have h₂ := mix_mono p q (f:=fun i j => f i j*g₀ i j)
    (g₀:=fun i j => (b*f i j+u*g₀ i j)-u*b)
    (fun i j => by linarith only [mul_nonneg (sub_nonneg.mpr (h i j).2) (sub_nonneg.mpr (h' i j).1)])
  rw [mix_sub,mix_add,mix_mul,mix_mul,mix_const] at h₁ h₂
  rcases le_total (V*«X») (U*«Y») with h₃ | h₃
  · have h₄ : «X»*(V-«Y») ≤ U*V/4 := by
      by_cases hv : 0 < V
      · apply le_of_mul_le_mul_left _ hv
        linarith only [mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hV),
          mul_nonneg (hX.trans hU) (sq_nonneg (V-2*«Y»))]
      have he : V=0 := by linarith
      have he' : «Y»=0 := by linarith
      simp [he,he']
    unfold «X» V «Y» U at h₄
    linarith only [h₁,h₄]
  · have h₄ : «Y»*(U-«X») ≤ U*V/4 := by
      by_cases hu : 0 < U
      · apply le_of_mul_le_mul_left _ hu
        linarith only [mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hU),
          mul_nonneg (hY.trans hV) (sq_nonneg (U-2*«X»))]
      have he : U=0 := by linarith
      have he' : «X»=0 := by linarith
      simp [he,he']
    unfold «X» V «Y» U at h₄
    linarith only [h₂,h₄]

theorem mix_positive (h : ∀ i j, 0 < f i j) : 0 < mix p q f := by
  have hn : (0:ℚ) < min (min (f false false) (f false true)) (min (f true false) (f true true)) :=
    lt_min (lt_min (h ..) (h ..)) (lt_min (h ..) (h ..))
  apply hn.trans_le
  apply mix_low
  intro i j
  cases i <;> cases j <;> simp <;> grind

theorem mix_cs (hf : ∀ i j, 0 < f i j) (g : Patch) :
    (mix p q fun i j => f i j*g i j)^2 ≤
    mix p q f * (mix p q fun i j => f i j*(g i j)^2) := by
  let A := mix p q f
  let B := mix p q fun i j => f i j*g i j
  have ha : 0 < A := mix_positive p q hf
  have h := mix_low p q (a:=0)
    (f:=fun i j => A^2*(f i j*(g i j)^2)+B^2*f i j-2*A*B*(f i j*g i j))
    (fun i j => by linarith only [mul_nonneg (hf i j).le (sq_nonneg (A*g i j-B))])
  rw [mix_sub,mix_add,mix_mul,mix_mul,mix_mul] at h
  apply le_of_mul_le_mul_left _ ha
  unfold A B at *
  linarith only [h]

theorem mix_cubes (hf : ∀ i j, 0 < f i j) (hg : ∀ i j, 0 < g₀ i j)
    (h : ∀ i j, f i j*(g₀ i j)^3 ≤ h₀ i j) :
    let A := mix p q f
    let B := mix p q fun i j => f i j*g₀ i j
    let C := mix p q fun i j => f i j*(g₀ i j)^2
    let D := mix p q h₀
    B^3 ≤ A^2*D ∧ C^3 ≤ A*D^2 := by
  let A := mix p q f
  let B := mix p q fun i j => f i j*g₀ i j
  let C := mix p q fun i j => f i j*(g₀ i j)^2
  let D := mix p q h₀
  have ha : 0 < A := mix_positive p q hf
  have hb : 0 < B := mix_positive p q fun i j => mul_pos (hf i j) (hg i j)
  have hc : 0 < C := mix_positive p q fun i j => mul_pos (hf i j) (sq_pos_of_pos (hg i j))
  have hbc : B^2 ≤ A*C := mix_cs p q hf g₀
  have hcd : C^2 ≤ B*D := by
    have h' := mix_cs p q (f:=fun i j => f i j*g₀ i j)
      (fun i j => mul_pos (hf i j) (hg i j)) g₀
    simp_rw [mul_assoc,←sq,←pow_succ'] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (mix_mono p q h) hb.le)
  constructor
  · apply le_of_mul_le_mul_left _ hb
    linarith only [pow_le_pow_left₀ (sq_nonneg B) hbc 2,
      mul_le_mul_of_nonneg_left hcd (sq_nonneg A)]
  apply le_of_mul_le_mul_left _ hc
  linarith only [pow_le_pow_left₀ (sq_nonneg C) hcd 2,
    mul_le_mul_of_nonneg_right hbc (sq_nonneg D)]


structure Fee (a : ℚ) («X» «Y» «Z» : Patch) : Prop where
  valid : ∃ l u b c e : ℚ, 0 < l ∧ 0 ≤ e ∧ (u-l)*(c-b) ≤ 4*l*e ∧
    (∀ i j, l ≤ «X» i j ∧ «X» i j ≤ u) ∧ (∀ i j, b ≤ «Z» i j ∧ «Z» i j ≤ c) ∧
    (∀ i j, a*«Y» i j ≤ «X» i j*(«Z» i j-e)) ∧ (∀ i j, 0 ≤ «Z» i j)

variable {«X» «Y» «Z» : Patch}

theorem Fee.le (h : Fee a «X» «Y» «Z») (hx : mix p q «X» ≤ x) (hp : 0 < x) :
    a/x * mix p q «Y» ≤ mix p q «Z» := by
  obtain ⟨l,u,b,c,e,hl,he,hh,hX,hZ,hct,h₀⟩ := h.valid
  have h₁ := mix_mono p q hct
  simp_rw [mul_sub] at h₁
  rw [mix_mul,mix_sub] at h₁
  have heq : mix p q (fun i j => «X» i j * e) = e*mix p q «X» := by
    rw [← mix_mul]
    simp [mul_comm]
  rw [heq] at h₁
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith only [h₁,mix_product p q hX hZ,hh,
    mul_le_mul_of_nonneg_right (mix_low p q (f:=«X») (fun i j => (hX i j).1)) he,
    mul_le_mul_of_nonneg_right hx (mix_low p q (f:=«Z») h₀)]

structure Clock (s δ b Q T₀ : ℚ) (R G W «X» D U V H : Patch) : Prop where
  floor : ∀ i j, s+b ≤ «X» i j
  cap : ∀ i j, «X» i j ≤ D i j-T₀+b
  positive : ∀ i j, 0 < G i j
  weight : ∀ i j, 0 < W i j
  mass : ∀ i j, G i j*(W i j)^3 ≤ R i j
  inner : Fee b «X» (fun i j => G i j*W i j^2-R i j) U
  middle : Fee (δ+b) «X» (fun i j => G i j*W i j-G i j*W i j^2+U i j) V
  outer : Fee (s+b) «X» (fun i j => G i j-G i j*W i j+V i j) H
  budget : ∀ i j, 1-G i j+H i j ≤ Q*(D i j-T₀)*s

def Pressure (s δ b Q T₀ r g v : ℚ) :=
  s ≤ v-T₀ ∧ 0 ≤ g ∧ ∃ y z, y^3 ≤ g^2*r ∧ z^3 ≤ g*r^2 ∧
    1-g+(s+b)/(v-T₀+b)*(g-y+(δ+b)/(v-T₀+b)*(y-z+b/(v-T₀+b)*(z-r))) ≤ Q*(v-T₀)*s

theorem Clock.bound {δ Q T₀ : ℚ} {R G W D U V H : Patch}
    (hs : 0 < s) (hb : 0 < b) (hd : 0 < δ) (h : Clock s δ b Q T₀ R G W «X» D U V H) :
    Pressure s δ b Q T₀ (mix p q R) (mix p q G) (mix p q D) := by
  have hx := mix_mono p q h.cap
  rw [mix_add,mix_sub,mix_const,mix_const] at hx
  have hw : s ≤ mix p q D-T₀ := by linarith only [mix_low p q h.floor,hx]
  have hn : 0 < mix p q D-T₀+b := by linarith only [hs,hb,hw]
  have h₁ := h.inner.le p q hx hn
  have h₂ := h.middle.le p q hx hn
  have h₃ := h.outer.le p q hx hn
  rw [mix_sub] at h₁
  rw [mix_add,mix_sub] at h₂ h₃
  have ht := mix_mono p q h.budget
  simp_rw [mul_comm (Q * _) s] at ht
  rw [mix_add,mix_sub,mix_const,mix_mul,mix_mul,mix_sub,mix_const] at ht
  obtain ⟨hq,hr⟩ := mix_cubes p q h.positive h.weight h.mass
  refine ⟨hw,(mix_positive p q h.positive).le,_,_,hq,hr,?_⟩
  have h₄ := (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁)
    (div_nonneg (add_pos hd hb).le hn.le)).trans h₂
  have h₅ := (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₄)
    (div_nonneg (add_pos hs hb).le hn.le)).trans h₃
  linarith only [h₅,ht]


def Blend.side (p : Blend) (f : Bool → ℚ) := p.atQ (f false) (f true)

structure Span (d : ℕ) (R : Bool → ℚ) (G D : Patch)
    (z a T k α β E : Bool → ℚ) : Prop where
  support : ∀ i, Support d (a i) (T i) (k i) (α i) (β i)
  income : ∀ i j, Income d (a i) (T i) (z i) (k i) (α i) (β i)
    (R j) (G i j) (D i j-E j)
  nonneg : ∀ j, 0 ≤ E j
  diff : ∀ j, (α false-α true)*(corner d (G true j)-corner d (G false j)) ≤ 4*E j

variable {R z₀ a₀ T₁ k₀ α₀ β₀ E : Bool → ℚ} {G D : Patch}
theorem Span.bound (t : Span d R G D z₀ a₀ T₁ k₀ α₀ β₀ E)
    (hz : z ≤ p.side z₀) (ha : a ≤ p.side a₀) (ht : T ≤ p.side T₁)
    (m : Mark d (q.side R) (mix p q G) x y r v)
    (hx : x ≤ 1) (hv : 0 ≤ v) : z+a*(1-x)+T*v ≤ mix p q D := by
  have he : 0 ≤ q.side E := by
    simpa [Blend.side] using q.mono (t.nonneg false) (t.nonneg true)
  have h₁ : (α₀ false-α₀ true)*(corner d (q.side (G true))-corner d (q.side (G false))) ≤ 4*q.side E := by
    have heq := q.mono (t.diff false) (t.diff true)
    unfold Blend.side
    rw [corner_mix,corner_mix]
    unfold Blend.atQ at heq ⊢
    linarith only [heq]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg p.lo (sub_nonneg.mpr p.hi))
  have h₃ := mul_nonneg he (sq_nonneg (2*p.t-1))
  have h₄ (i : Bool) :
      z₀ i+a₀ i*(1-x)+T₁ i*v ≤
      q.side (D i)-q.side E+α₀ i*(corner d (mix p q G)-corner d (q.side (G i))) := by
    have hh := (t.income i false).mix q (t.income i true)
    rw [show q.atQ (D i false-E false) (D i true-E true) = q.side (D i)-q.side E by
      unfold Blend.side Blend.atQ; ring] at hh
    exact (t.support i).bound hh m
  have h₅ := p.mono (h₄ false) (h₄ true)
  rw [show mix p q G = p.atQ (q.side (G false)) (q.side (G true)) by rfl,corner_mix] at h₅
  have h₆ := add_le_add (add_le_add hz (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx)))
    (mul_le_mul_of_nonneg_right ht hv)
  refine h₆.trans ?_
  change _ ≤ p.atQ (q.side (D false)) (q.side (D true))
  unfold Blend.side Blend.atQ at *
  linarith only [h₂,h₃,h₅]


namespace Store
def S : ℕ := 100000000
def N : ℕ := 8192
def W : ℕ := 1000000
def B : ℕ := 170000
def T₀ : ℕ := 215000
def up (a b : ℕ) := (a+b-1)/b

structure Env where
  d : ℕ
  s : ℕ
  δ : ℕ
  v : ℕ

structure Ray where
  z : ℕ
  a : ℕ
  T : ℕ

structure Plane where
  k : ℕ
  α : ℕ
  β : ℕ

def plane (d : ℕ) (r : Ray) (k b : ℕ) : Plane :=
  let m := up (r.T*((d+1)*S^2+(d-1)*k^2)) (2*d*k*S)-r.a
  ⟨k,m,max b (up m (d+1))⟩

def testPlane (d : ℕ) (r : Ray) (p : Plane) : Bool :=
  Nat.blt 0 r.T && Nat.blt 0 p.k && p.α.ble ((d+1)*p.β) &&
    (r.T*(10000000000000000+p.k*p.k)).ble (2*p.k*(r.a+p.α)*S)

def lhs (d : ℕ) := if d=2 then 4 else 3
def rhs (d : ℕ) := if d=2 then 1 else 0

def cPow2 : ℕ := 791015625000000000000000000000000000000
def cPow3 : ℕ := 21457672119140625000000000000000000000000000000000000000
def cPow2L : ℕ := 26214400000000000000000000000000000000
def cPow3L : ℕ := 353894400000000000000000000000000000000

def testPow2 (lk rb za a4 aS j g v e : ℕ) : Bool :=
  let num := (za + e) * 300000000 + a4 * g - (v * 300000000 + aS)
  let n2 := num * num
  (lk * (n2 * n2)).ble (rb * j)

def testPow3 (lk rb za a3 j g v e : ℕ) : Bool :=
  let num := (za + e) * 300000000 + a3 * g - v * 300000000
  let n2 := num * num
  (lk * (n2 * n2 * num)).ble (rb * j)

def testPow2Pair (lk rb za a4 aS j0 g0 v0 e0 j1 g1 v1 e1 : ℕ) : Bool :=
  testPow2 lk rb za a4 aS j0 g0 v0 e0 && testPow2 lk rb za a4 aS j1 g1 v1 e1

def testPow3Pair (lk rb za a3 j0 g0 v0 e0 j1 g1 v1 e1 : ℕ) : Bool :=
  testPow3 lk rb za a3 j0 g0 v0 e0 && testPow3 lk rb za a3 j1 g1 v1 e1

def testPowerAux (d : ℕ) (r : Ray) (p : Plane) (k2 xi za j g v e : ℕ) : Bool :=
  bif d.beq 2 then
    testPow2 (k2 * p.k) (xi * p.β * (r.T * r.T) * cPow2) za (p.α * 4) (p.α * S) j g v e
  else
    testPow3 (k2 * k2) (xi * p.β * (r.T * r.T * r.T) * cPow3) za (p.α * 3) j g v e

def testPowerPairAux (d : ℕ) (r : Ray) (p : Plane) (k2 xi za j0 g0 v0 e0 j1 g1 v1 e1 : ℕ) : Bool :=
  bif d.beq 2 then
    testPow2Pair (k2 * p.k) (xi * p.β * (r.T * r.T) * cPow2) za (p.α * 4) (p.α * S) j0 g0 v0 e0 j1 g1 v1 e1
  else
    testPow3Pair (k2 * k2) (xi * p.β * (r.T * r.T * r.T) * cPow3) za (p.α * 3) j0 g0 v0 e0 j1 g1 v1 e1

def testPowerWithK2 (d : ℕ) (r : Ray) (p : Plane) (k2 j g v e : ℕ) : Bool :=
  testPowerAux d r p k2
    (2 * p.k * (r.a + p.α) * S - r.T * (10000000000000000 + k2))
    (r.z + r.a + p.β) j g v e

def testPowerPairWithK2 (d : ℕ) (r : Ray) (p : Plane) (k2 j0 g0 v0 e0 j1 g1 v1 e1 : ℕ) : Bool :=
  testPowerPairAux d r p k2
    (2 * p.k * (r.a + p.α) * S - r.T * (10000000000000000 + k2))
    (r.z + r.a + p.β) j0 g0 v0 e0 j1 g1 v1 e1

def testPower (d : ℕ) (r : Ray) (p : Plane) (j g v e : ℕ) : Bool :=
  testPowerWithK2 d r p (p.k * p.k) j g v e

def testPowerPair (d : ℕ) (r : Ray) (p : Plane)
    (j0 g0 v0 e0 j1 g1 v1 e1 : ℕ) : Bool :=
  testPowerPairWithK2 d r p (p.k * p.k) j0 g0 v0 e0 j1 g1 v1 e1

def correction (d : ℕ) (a b : Plane) (g h : ℕ) :=
  up (lhs d*(a.α*h+b.α*g-(a.α*g+b.α*h))) (12*S)

abbrev Table := Bool → Bool → ℕ

def bottom (f : Table) := min (min (f false false) (f false true)) (min (f true false) (f true true))
def top (f : Table) := max (max (f false false) (f false true)) (max (f true false) (f true true))

def tax («X» : Table) (a : ℕ) («Y» «Z» F : Table) : Table :=
  let H := fun i j => up (a*(«Y» i j+1+F i j-«Z» i j)) («X» i j)
  let fee := up ((top «X»-bottom «X»)*(top H-bottom H)) (4*bottom «X»)
  fun i j => H i j+fee

def forBoth (f : Bool → Bool) := f false && f true

def field (slot width data : ℕ) := (data >>> slot) % (1 <<< width)
def atSlot (i j : Bool) : ℕ := (if i then 118 else 0)+(if j then 59 else 0)
def which (i : Bool) : ℕ := if i then 275 else 236
def point (w : ℕ) (i j : Bool) := field (atSlot i j) 20 w * 100
def root (w : ℕ) (i j : Bool) := field (atSlot i j+20) 20 w
def width (w : ℕ) (i j : Bool) := field (atSlot i j+40) 19 w * 100
def piece (d w : ℕ) (r : Bool → Ray) (i : Bool) :=
  plane d (r i) (field (which i) 17 w * 1000) (field (which i+17) 22 w * 1000)
def right (w : ℕ) := w >>> 314

structure Output where
  accept : Bool
  left : ℕ
  right : ℕ

def nMin (a b : ℕ) : ℕ := bif a.ble b then a else b
def nMax (a b : ℕ) : ℕ := bif a.ble b then b else a

structure Quad4 where
  ff : ℕ
  ft : ℕ
  tf : ℕ
  tt : ℕ

def Quad4.at (q : Quad4) : Table
  | false, false => q.ff
  | false, true  => q.ft
  | true,  false => q.tf
  | true,  true  => q.tt

def Quad4.bot (q : Quad4) : ℕ := nMin (nMin q.ff q.ft) (nMin q.tf q.tt)
def Quad4.top (q : Quad4) : ℕ := nMax (nMax q.ff q.ft) (nMax q.tf q.tt)

def taxQWith (qX : Quad4) (dx bx4 a : ℕ) (qY qZ qF : Quad4) : Quad4 :=
  let h00 := up (a * (qY.ff + 1 + qF.ff - qZ.ff)) qX.ff
  let h01 := up (a * (qY.ft + 1 + qF.ft - qZ.ft)) qX.ft
  let h10 := up (a * (qY.tf + 1 + qF.tf - qZ.tf)) qX.tf
  let h11 := up (a * (qY.tt + 1 + qF.tt - qZ.tt)) qX.tt
  let bh := nMin (nMin h00 h01) (nMin h10 h11)
  let th := nMax (nMax h00 h01) (nMax h10 h11)
  let fee := up (dx * (th - bh)) bx4
  ⟨h00 + fee, h01 + fee, h10 + fee, h11 + fee⟩

def tax3 (m : Env) (qX qG qY qZ qR : Quad4) : Quad4 :=
  let bx := qX.bot
  let dx := qX.top - bx
  let bx4 := 4 * bx
  let qU := taxQWith qX dx bx4 B qZ qR ⟨0, 0, 0, 0⟩
  let qV := taxQWith qX dx bx4 (m.δ + B) qY qZ qU
  taxQWith qX dx bx4 (m.s + B) qG qY qV

def checkOfY (m : Env) (r0 r1 : Ray) (l rw : ℕ) (p0 p1 : Plane)
    (g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11 y00 y01 y10 y11 : ℕ) : Output :=
  let e0 := correction m.d p0 p1 g00 g10
  let e1 := correction m.d p0 p1 g01 g11
  let jL := l * 100000000000000000000000000
  let jR := rw * 100000000000000000000000000
  let test :=
    l.blt rw && rw.ble N &&
    testPlane m.d r0 p0 &&
    m.s.ble wd00 && Nat.blt 0 g00 && Nat.blt 0 u00 && (g00 * (u00_2 * u00) * N).ble jL &&
    m.s.ble wd01 && Nat.blt 0 g01 && Nat.blt 0 u01 && (g01 * (u01_2 * u01) * N).ble jR &&
    testPowerPair m.d r0 p0 l g00 y00 e0 rw g01 y01 e1 &&
    testPlane m.d r1 p1 &&
    m.s.ble wd10 && Nat.blt 0 g10 && Nat.blt 0 u10 && (g10 * (u10_2 * u10) * N).ble jL &&
    m.s.ble wd11 && Nat.blt 0 g11 && Nat.blt 0 u11 && (g11 * (u11_2 * u11) * N).ble jR &&
    testPowerPair m.d r1 p1 l g10 y10 e0 rw g11 y11 e1
  let dw := rw - l
  ⟨test, (dw + 1) * y00 + (dw - 1) * y01, (dw + 1) * y10 + (dw - 1) * y11⟩

def checkOfH (m : Env) (r0 r1 : Ray) (l rw : ℕ) (p0 p1 : Plane)
    (g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11 vs : ℕ) (qH : Quad4) : Output :=
  checkOfY m r0 r1 l rw p0 p1 g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11
    (T₀ + nMax wd00 (up (20000000000 * (S + qH.ff - g00)) vs))
    (T₀ + nMax wd01 (up (20000000000 * (S + qH.ft - g01)) vs))
    (T₀ + nMax wd10 (up (20000000000 * (S + qH.tf - g10)) vs))
    (T₀ + nMax wd11 (up (20000000000 * (S + qH.tt - g11)) vs))

def checkOfU (m : Env) (r0 r1 : Ray) (l rw : ℕ) (p0 p1 : Plane)
    (g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11 rL rR : ℕ) : Output :=
  checkOfH m r0 r1 l rw p0 p1 g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11
    (m.v * m.s)
    (tax3 m
      ⟨wd00 + B, wd01 + B, wd10 + B, wd11 + B⟩
      ⟨g00, g01, g10, g11⟩
      ⟨g00 * u00 / W, g01 * u01 / W, g10 * u10 / W, g11 * u11 / W⟩
      ⟨g00 * u00_2 / 1000000000000, g01 * u01_2 / 1000000000000,
       g10 * u10_2 / 1000000000000, g11 * u11_2 / 1000000000000⟩
      ⟨rL, rR, rL, rR⟩)

def checkOfW (m : Env) (r0 r1 : Ray) (l rw : ℕ) (p0 p1 : Plane)
    (g00 g01 g10 g11 u00 u01 u10 u11 wd00 wd01 wd10 wd11 : ℕ) : Output :=
  checkOfU m r0 r1 l rw p0 p1 g00 g01 g10 g11 u00 u01 u10 u11
    (u00 * u00) (u01 * u01) (u10 * u10) (u11 * u11)
    wd00 wd01 wd10 wd11 (l * S / N) (rw * S / N)

def check (m : Env) (r : Bool → Ray) (l w : ℕ) : Output :=
  checkOfW m (r false) (r true) l (right w)
    (piece m.d w r false) (piece m.d w r true)
    (point w false false) (point w false true) (point w true false) (point w true true)
    (root w false false) (root w false true) (root w true false) (root w true true)
    (width w false false) (width w false true) (width w true false) (width w true true)

def cascade (m : Env) (r : Bool → Ray) (h : ℕ) : ℕ → List ℕ → Output
  | l,[] => ⟨l.beq h,0,0⟩
  | l,w::ws =>
    let o := check m r l w
    let t := cascade m r h (right w) ws
    ⟨o.accept && t.accept,o.left+t.left,o.right+t.right⟩

/-- A common scale for all dimensionless prices and layer widths. -/
def val (u : ℕ) : ℚ := (u:ℚ)/S
def rank (u : ℕ) : ℚ := (u:ℚ)/N
def unit (u : ℕ) : ℚ := (u:ℚ)/W
theorem sp : 0 < (S:ℚ) := by norm_num [S]
theorem np : 0 < (N:ℚ) := by norm_num [N]
theorem wp : 0 < (W:ℚ) := by norm_num [W]
theorem sn : 0 < S := by decide
theorem nn : 0 < N := by decide
theorem wn : 0 < W := by decide
theorem val_nn (u : ℕ) : 0 ≤ val u := div_nonneg (Nat.cast_nonneg u) sp.le
theorem val_pos {u : ℕ} (hu : 0 < u) : 0 < val u := div_pos (by exact_mod_cast hu) sp
theorem val_mono {u v : ℕ} (h : u ≤ v) : val u ≤ val v :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) sp.le
theorem val_add (u v : ℕ) : val (u+v) = val u + val v := by
  simp [val,add_div]
theorem val_sub (u v : ℕ) (h : v ≤ u) : val (u-v) = val u-val v := by
  simp [val,Nat.cast_sub h,sub_div]
theorem bound_up {a b : ℕ} (hb : 0 < b) : (a:ℚ) ≤ (up a b:ℚ)*b := by
  have h : a+b-1 < (up a b+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (by unfold up;omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  exact_mod_cast (by omega : a ≤ up a b*b)

variable {n j g y w v e : ℕ} {r : Ray} {u : Plane}

theorem testPlane.sound (hd : n=2 ∨ n=3) (h : testPlane n r u = true) :
    Support n (val r.a) (val r.T) (val u.k) (val u.α) (val u.β) := by
  simp only [testPlane, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hT,hk⟩,h₁⟩,h₂⟩ := h
  have h₂' : r.T * (S ^ 2 + u.k ^ 2) ≤ 2 * u.k * (r.a + u.α) * S := by
    simpa [S, sq] using h₂
  refine ⟨hd,val_pos hk,val_pos hT,val_nn _,val_nn _,?_,?_⟩
  · unfold val
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ sp.le
    exact_mod_cast h₁
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h₂'
  push_cast at hh
  have hS := sp
  unfold excess val
  field_simp
  linarith only [hh]

theorem co (n : ℕ) (g : ℕ) :
    corner n (val g) = ((lhs n:ℚ)*g-rhs n*S)/(3*S) := by
  have hs := sp
  unfold corner lhs rhs val
  split <;> push_cast <;> field_simp <;> ring

theorem diff_bound (n : ℕ) (a b : Plane) (g h : ℕ) :
    (val a.α-val b.α)*(corner n (val h)-corner n (val g)) ≤
      4*val (correction n a b g h) := by
  let q := (a.α*h+b.α*g-(a.α*g+b.α*h))
  have hx : a.α*h+b.α*g ≤ q+(a.α*g+b.α*h) := by unfold q;omega
  have hh := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left (lhs n) hx)
  have hu := bound_up (a:=lhs n*q) (b:=12*S) (by decide)
  push_cast at hh hu
  rw [co,co]
  have hS := sp
  change _ ≤ 4*val (up (lhs n*q) (12*S))
  unfold val
  field_simp
  linarith only [hh,hu]

def widthNum (n : ℕ) (r : Ray) (p : Plane) (g v e : ℕ) :=
  (r.z+r.a+p.β+e)*(3*S)+p.α*lhs n*g-(v*(3*S)+p.α*rhs n*S)

theorem gamma (n : ℕ) (r : Ray) (p : Plane) (g v e : ℕ) :
    max 0 (2*val p.k*(val r.z+val r.a+val p.β+val p.α*corner n (val g)-(val v-val e))) ≤
      (2*p.k*widthNum n r p g v e:ℕ)/(S*(3*S):ℚ)/S := by
  let L := (r.z+r.a+p.β+e)*(3*S)+p.α*lhs n*g
  let J := v*(3*S)+p.α*rhs n*S
  have hi : 2*p.k*L ≤ 2*p.k*widthNum n r p g v e+2*p.k*J := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by change L ≤ L-J+J;omega)
  have h₀ := Nat.cast_le (α:=ℚ) |>.mpr hi
  unfold L J at h₀
  push_cast at h₀
  rw [co]
  have hS := sp
  apply max_le (by positivity)
  unfold val
  push_cast
  field_simp
  linarith only [h₀]

def Xn (r : Ray) (p : Plane) := 2*p.k*(r.a+p.α)*S-r.T*(S^2+p.k^2)
def Yn (p : Plane) := 2*p.k*p.β*S

theorem excess_eq (h : testPlane n r u = true) :
    excess (val r.a) (val r.T) (val u.k) (val u.α) = (Xn r u:ℚ)/(S:ℚ)^3 := by
  simp only [testPlane, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  have h₁ : r.T * (S ^ 2 + u.k ^ 2) ≤ 2 * u.k * (r.a + u.α) * S := by
    simpa [S, sq] using h.2
  have hS := sp
  unfold excess val Xn
  rw [Nat.cast_sub h₁]
  push_cast
  field_simp

theorem price_eq (p : Plane) :
    2*val p.k*val p.β = (Yn p:ℚ)/(S:ℚ)^3 := by
  have hS := sp
  unfold val Yn
  push_cast
  field_simp

theorem energy {s j N c A B x y T : ℚ} (n : ℕ) (hs : 0 < s) (hn : 0 < N)
    (h : c^(n+2)*A*s^4*N ≤ B*x*y*T^n*j*(s*(3*s))^(n+2)) :
    A*(c/(s*(3*s))/s)^(n+2) ≤ B*(x/s^3)*(y/s^3)*(T/s)^n*(j/N) := by
  rw [show s*(3*s)=s^2*3 by ring] at h
  rw [div_pow,div_pow,div_pow,pow_add s n 2]
  field_simp
  linarith only [h]

private theorem testPow2Pair_iff (lk rb za a4 aS j0 g0 v0 e0 j1 g1 v1 e1 : ℕ) :
    testPow2Pair lk rb za a4 aS j0 g0 v0 e0 j1 g1 v1 e1 = true ↔
    testPow2 lk rb za a4 aS j0 g0 v0 e0 = true ∧ testPow2 lk rb za a4 aS j1 g1 v1 e1 = true := by
  unfold testPow2Pair
  exact (Bool.and_eq_true (testPow2 lk rb za a4 aS j0 g0 v0 e0) (testPow2 lk rb za a4 aS j1 g1 v1 e1)).to_iff

private theorem testPow3Pair_iff (lk rb za a3 j0 g0 v0 e0 j1 g1 v1 e1 : ℕ) :
    testPow3Pair lk rb za a3 j0 g0 v0 e0 j1 g1 v1 e1 = true ↔
    testPow3 lk rb za a3 j0 g0 v0 e0 = true ∧ testPow3 lk rb za a3 j1 g1 v1 e1 = true := by
  unfold testPow3Pair
  exact (Bool.and_eq_true (testPow3 lk rb za a3 j0 g0 v0 e0) (testPow3 lk rb za a3 j1 g1 v1 e1)).to_iff

private theorem testPowerPairAux_iff (d : ℕ) (r : Ray) (p : Plane) (k2 xi za j0 g0 v0 e0 j1 g1 v1 e1 : ℕ) :
    testPowerPairAux d r p k2 xi za j0 g0 v0 e0 j1 g1 v1 e1 = true ↔
    testPowerAux d r p k2 xi za j0 g0 v0 e0 = true ∧ testPowerAux d r p k2 xi za j1 g1 v1 e1 = true := by
  unfold testPowerPairAux testPowerAux
  cases d.beq 2
  · rw [Bool.cond_false, Bool.cond_false, Bool.cond_false]
    exact testPow3Pair_iff _ _ _ _ _ _ _ _ _ _ _ _
  · rw [Bool.cond_true, Bool.cond_true, Bool.cond_true]
    exact testPow2Pair_iff _ _ _ _ _ _ _ _ _ _ _ _ _

theorem testPowerPair_iff (d : ℕ) (r : Ray) (p : Plane)
    (j0 g0 v0 e0 j1 g1 v1 e1 : ℕ) :
    testPowerPair d r p j0 g0 v0 e0 j1 g1 v1 e1 = true ↔
    testPower d r p j0 g0 v0 e0 = true ∧ testPower d r p j1 g1 v1 e1 = true :=
  testPowerPairAux_iff d r p _ _ _ j0 g0 v0 e0 j1 g1 v1 e1

private theorem testPow2_le {lk rb za a4 aS j g v e : ℕ}
    (h : testPow2 lk rb za a4 aS j g v e = true) :
    lk * (((za + e) * 300000000 + a4 * g - (v * 300000000 + aS)) *
          ((za + e) * 300000000 + a4 * g - (v * 300000000 + aS)) *
          (((za + e) * 300000000 + a4 * g - (v * 300000000 + aS)) *
           ((za + e) * 300000000 + a4 * g - (v * 300000000 + aS)))) ≤ rb * j := by
  exact Nat.ble_eq.mp h

private theorem testPow3_le {lk rb za a3 j g v e : ℕ}
    (h : testPow3 lk rb za a3 j g v e = true) :
    lk * (((za + e) * 300000000 + a3 * g - v * 300000000) *
          ((za + e) * 300000000 + a3 * g - v * 300000000) *
          (((za + e) * 300000000 + a3 * g - v * 300000000) *
           ((za + e) * 300000000 + a3 * g - v * 300000000)) *
          ((za + e) * 300000000 + a3 * g - v * 300000000)) ≤ rb * j := by
  exact Nat.ble_eq.mp h

private theorem pow2_lhs_const :
    (2 : ℕ) ^ 4 * 2 ^ 2 * S ^ 4 * N = 2 * cPow2L := by decide

private theorem pow2_rhs_const :
    (4 : ℕ) ^ 4 * (2 * S) * (S * (3 * S)) ^ 4 = 2 * cPow2L * cPow2 := by decide

private theorem pow3_lhs_const :
    (2 : ℕ) ^ 5 * 3 ^ 3 * S ^ 4 * N = 2 * cPow3L := by decide

private theorem pow3_rhs_const :
    (5 : ℕ) ^ 5 * (2 * S) * (S * (3 * S)) ^ 5 = 2 * cPow3L * cPow3 := by decide

private theorem mul_reassoc2 (k w xi b T j cL cR : ℕ)
    (h : 2 * k * cL * (k * k * k * (w * w * (w * w))) ≤
      2 * k * cL * (xi * b * (T * T) * cR * j)) :
    (2 * cL) * (k ^ 4 * w ^ 4) ≤ (2 * cL * cR) * (xi * k * b * T ^ 2 * j) := by
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_) <;> ring

private theorem mul_reassoc3 (k w xi b T j cL cR : ℕ)
    (h : 2 * k * cL * (k * k * (k * k) * (w * w * (w * w) * w)) ≤
      2 * k * cL * (xi * b * (T * T * T) * cR * j)) :
    (2 * cL) * (k ^ 5 * w ^ 5) ≤ (2 * cL * cR) * (xi * k * b * T ^ 3 * j) := by
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_) <;> ring

private theorem testPower_two (r : Ray) (p : Plane) (j g v e : ℕ) :
    testPower 2 r p j g v e =
    testPow2 (p.k * p.k * p.k)
      ((2 * p.k * (r.a + p.α) * S - r.T * (10000000000000000 + p.k * p.k)) * p.β * (r.T * r.T) * cPow2)
      (r.z + r.a + p.β) (p.α * 4) (p.α * S) j g v e := by
  unfold testPower testPowerWithK2 testPowerAux
  rw [show Nat.beq 2 2 = true from rfl, Bool.cond_true]

private theorem testPower_three (r : Ray) (p : Plane) (j g v e : ℕ) :
    testPower 3 r p j g v e =
    testPow3 (p.k * p.k * (p.k * p.k))
      ((2 * p.k * (r.a + p.α) * S - r.T * (10000000000000000 + p.k * p.k)) * p.β * (r.T * r.T * r.T) * cPow3)
      (r.z + r.a + p.β) (p.α * 3) j g v e := by
  unfold testPower testPowerWithK2 testPowerAux
  rw [show Nat.beq 3 2 = false from rfl, Bool.cond_false]

theorem testPower.sound (hd : n=2 ∨ n=3) (hp : testPlane n r u = true)
    (h : testPower n r u j g v e = true) :
    Income n (val r.a) (val r.T) (val r.z) (val u.k) (val u.α) (val u.β)
      (rank j) (val g) (val v-val e) := by
  have h' : (2*u.k*widthNum n r u g v e)^(n+2)*n^n*S^4*N ≤
      (n+2)^(n+2)*Xn r u*Yn u*r.T^n*j*(S*(3*S))^(n+2) := by
    rcases hd with rfl | rfl
    · rw [testPower_two] at h
      have h1 := testPow2_le h
      have hnum : (r.z + r.a + u.β + e) * 300000000 + u.α * 4 * g - (v * 300000000 + u.α * S) =
          widthNum 2 r u g v e := by
        unfold widthNum lhs rhs
        simp only [↓reduceIte, mul_one, show 3 * S = 300000000 by decide]
      have hxi : 2 * u.k * (r.a + u.α) * S - r.T * (10000000000000000 + u.k * u.k) = Xn r u := by
        unfold Xn; rw [show S ^ 2 = 10000000000000000 by decide, sq]
      rw [hnum, hxi] at h1
      have hmul := Nat.mul_le_mul_left (2 * u.k * cPow2L) h1
      have hL : (2 * u.k * widthNum 2 r u g v e) ^ (2 + 2) * 2 ^ 2 * S ^ 4 * N =
          (2 ^ 4 * 2 ^ 2 * S ^ 4 * N) * (u.k ^ 4 * widthNum 2 r u g v e ^ 4) := by ring
      have hR : (2 + 2) ^ (2 + 2) * Xn r u * Yn u * r.T ^ 2 * j * (S * (3 * S)) ^ (2 + 2) =
          (4 ^ 4 * (2 * S) * (S * (3 * S)) ^ 4) * (Xn r u * u.k * u.β * r.T ^ 2 * j) := by
        unfold Yn; ring
      rw [hL, hR, pow2_lhs_const, pow2_rhs_const]
      exact mul_reassoc2 u.k (widthNum 2 r u g v e) (Xn r u) u.β r.T j cPow2L cPow2 hmul
    · rw [testPower_three] at h
      have h1 := testPow3_le h
      have hnum : (r.z + r.a + u.β + e) * 300000000 + u.α * 3 * g - v * 300000000 =
          widthNum 3 r u g v e := by
        unfold widthNum lhs rhs
        simp only [show (3 = 2) = False by decide, ite_false, mul_zero, zero_mul, add_zero,
          show 3 * S = 300000000 by decide]
      have hxi : 2 * u.k * (r.a + u.α) * S - r.T * (10000000000000000 + u.k * u.k) = Xn r u := by
        unfold Xn; rw [show S ^ 2 = 10000000000000000 by decide, sq]
      rw [hnum, hxi] at h1
      have hmul := Nat.mul_le_mul_left (2 * u.k * cPow3L) h1
      have hL : (2 * u.k * widthNum 3 r u g v e) ^ (3 + 2) * 3 ^ 3 * S ^ 4 * N =
          (2 ^ 5 * 3 ^ 3 * S ^ 4 * N) * (u.k ^ 5 * widthNum 3 r u g v e ^ 5) := by ring
      have hR : (3 + 2) ^ (3 + 2) * Xn r u * Yn u * r.T ^ 3 * j * (S * (3 * S)) ^ (3 + 2) =
          (5 ^ 5 * (2 * S) * (S * (3 * S)) ^ 5) * (Xn r u * u.k * u.β * r.T ^ 3 * j) := by
        unfold Yn; ring
      rw [hL, hR, pow3_lhs_const, pow3_rhs_const]
      exact mul_reassoc3 u.k (widthNum 3 r u g v e) (Xn r u) u.β r.T j cPow3L cPow3 hmul
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h'
  push_cast at hh
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left 0 _)
    (gamma n r u g v e) (n+2)) (show 0 ≤ (n:ℚ)^n by positivity)).trans
  rw [excess_eq hp,price_eq]
  have hS := sp
  have hN := np
  unfold val rank
  push_cast
  exact energy n hS hN hh

theorem bottom_le (f : Table) (i j : Bool) : bottom f ≤ f i j := by
  cases i <;> cases j <;> simp [bottom] <;> grind
theorem le_top (f : Table) (i j : Bool) : f i j ≤ top f := by
  cases i <;> cases j <;> simp [top] <;> grind
theorem bot_top (f : Table) : bottom f ≤ top f :=
  (bottom_le f false false).trans (le_top f false false)
theorem bot_pos (f : Table) (h : ∀ i j, 0 < f i j) : 0 < bottom f :=
  lt_min (lt_min (h ..) (h ..)) (lt_min (h ..) (h ..))

def values («X» : Table) : Patch := fun i j => val («X» i j)
theorem val_prod (a b : ℕ) : val (a*b) = val a * b := by
  unfold val
  push_cast
  ring

theorem round_bound {u v x a : ℕ} (hx : 0 < x) (h : b ≤ val (u+1)-val v) :
    val a*b ≤ val x*val (up (a*(u+1-v)) x) := by
  have h₀ : u+1 ≤ u+1-v+v := by omega
  have h₁ := val_mono h₀
  rw [val_add (u+1-v)] at h₁
  apply (mul_le_mul_of_nonneg_left (show b ≤ val (u+1-v) by linarith only [h,h₁])
    (val_nn a)).trans
  have hh := bound_up (a:=a*(u+1-v)) hx
  rw [Nat.cast_mul] at hh
  have hS := sp
  unfold val
  rw [←mul_div_mul_comm,←mul_div_mul_comm,mul_comm (x:ℚ)]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem tax.sound {«X» «Y» «Z» F : Table} {J : Patch} {u : ℕ}
    (hx : ∀ i j, 0 < «X» i j)
    (hy : ∀ i j, J i j ≤ val («Y» i j+1)-val («Z» i j)+val (F i j)) :
    Fee (val u) (values «X») J (values (tax «X» u «Y» «Z» F)) := by
  let h := fun i j => up (u*(«Y» i j+1+F i j-«Z» i j)) («X» i j)
  let w := up ((top «X»-bottom «X»)*(top h-bottom h)) (4*bottom «X»)
  have hp := bot_pos «X» hx
  have hh : val (top «X»-bottom «X») * val (top h-bottom h) ≤ 4*val (bottom «X»)*val w := by
    have hd := bound_up (a:=(top «X»-bottom «X»)*(top h-bottom h)) (b:=4*bottom «X»)
      (by positivity)
    change _ ≤ (w:ℚ)*_ at hd
    push_cast only [Nat.cast_mul,Nat.cast_ofNat] at hd
    have hS := sp
    unfold val
    field_simp
    linarith only [hd]
  rw [val_sub _ _ (bot_top «X»),val_sub _ _ (bot_top h)] at hh
  refine ⟨val (bottom «X»),val (top «X»),val (bottom h)+val w,val (top h)+val w,val w,
    val_pos hp,val_nn w,?_,?_,?_,?_,fun i j => val_nn _⟩
  · linarith only [hh]
  · exact fun i j => ⟨val_mono (bottom_le «X» i j),val_mono (le_top «X» i j)⟩
  · intro i j
    change _ ≤ val (h i j+w) ∧ val (h i j+w) ≤ _
    rw [val_add]
    exact ⟨add_le_add (val_mono (bottom_le h i j)) le_rfl,add_le_add (val_mono (le_top h i j)) le_rfl⟩
  intro i j
  change _ ≤ val («X» i j)*(val (h i j+w)-_)
  rw [val_add,add_sub_cancel_right]
  unfold h
  rw [show «Y» i j+1+F i j-«Z» i j = «Y» i j+F i j+1-«Z» i j by omega]
  apply round_bound (hx i j)
  rw [show «Y» i j+F i j+1=«Y» i j+1+F i j by omega,val_add]
  linarith only [hy i j]

theorem unit_pos {u : ℕ} (h : 0 < u) : 0 < unit u := div_pos (by exact_mod_cast h) wp
theorem mass (h : g*w^3*N ≤ j*S*W^3) :
    val g*unit w^3 ≤ rank j := by
  have hs := sp
  have hw := wp
  have hn := np
  unfold val unit rank
  field_simp
  have h₀ := Nat.cast_le (α:=ℚ) |>.mpr h
  push_cast at h₀
  linarith only [h₀]

theorem floor_div {x y : ℕ} (hy : 0 < y) :
    val (x/y) ≤ (x:ℚ)/y/S ∧ (x:ℚ)/y/S ≤ val (x/y+1) := by
  have h : 0 < (y:ℚ) := by exact_mod_cast hy
  constructor
  · apply div_le_div_of_nonneg_right _ sp.le
    rw [le_div_iff₀ h]
    exact_mod_cast Nat.div_mul_le_self x y
  apply div_le_div_of_nonneg_right _ sp.le
  rw [div_le_iff₀ h]
  exact_mod_cast (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self (x/y)) |>.le

theorem floor_Y (g w : ℕ) :
    val (g*w/W) ≤ val g*unit w ∧ val g*unit w ≤ val (g*w/W+1) := by
  rw [show val g*unit w=((g*w:ℕ):ℚ)/W/S by
    have hs := sp;have hw := wp;unfold val unit;push_cast;field_simp]
  exact floor_div wn

theorem floor_Z (g w : ℕ) :
    val (g*w^2/W^2) ≤ val g*unit w^2 ∧ val g*unit w^2 ≤ val (g*w^2/W^2+1) := by
  rw [show val g*unit w^2=((g*w^2:ℕ):ℚ)/(W^2:ℕ)/S by
    have hs := sp;have hw := wp;unfold val unit;push_cast;field_simp]
  exact floor_div (pow_pos wn _)

theorem floor_R (j : ℕ) : val (j*S/N) ≤ rank j := by
  refine (floor_div nn).1.trans_eq ?_
  have hs := sp
  have hn := np
  unfold rank
  push_cast
  field_simp

def spent (m : Env) (x g H : ℕ) :=
  T₀ + max x (up (200*S*(S+H-g)) (m.v*m.s))

theorem spent.pay {m : Env} (hs : 0 < m.s) (hq : 0 < m.v) (x g H : ℕ) :
    1-val g+val H ≤ ((m.v:ℚ)/200)*(val (spent m x g H)-val T₀)*val m.s := by
  have h := bound_up (a:=200*S*(S+H-g)) (b:=m.v*m.s) (Nat.mul_pos hq hs)
  let l := max x (up (200*S*(S+H-g)) (m.v*m.s))
  have hu : 200*S*(S+H-g) ≤ l*(m.v*m.s) := by
    have hi : 200*S*(S+H-g) ≤ up (200*S*(S+H-g)) (m.v*m.s)*(m.v*m.s) := by exact_mod_cast h
    exact hi.trans (Nat.mul_le_mul_right _ (le_max_right ..))
  have hc : 200*S*(S+H) ≤ l*(m.v*m.s)+200*S*g := by
    have hx := Nat.mul_le_mul_left (200*S) (show S+H ≤ S+H-g+g by omega)
    rw [Nat.mul_add _ (S+H-g) g] at hx
    exact hx.trans (Nat.add_le_add_right hu _)
  have h0 := Nat.cast_le (α:=ℚ) |>.mpr hc
  push_cast at h0
  change _ ≤ _*(val (T₀+l)-val T₀)*_
  rw [val_add,add_sub_cancel_left]
  have hS := sp
  unfold val
  field_simp
  linarith only [h0]

def clockFees (m : Env) (j : Bool → ℕ) (x g w : Table) :=
  let «X» := fun i b => x i b+B
  let R : Table := fun _ b => j b*S/N
  let «Y» : Table := fun i b => g i b*w i b/W
  let «Z» : Table := fun i b => g i b*w i b^2/W^2
  let U := tax «X» B «Z» R (fun _ _ => 0)
  let V := tax «X» (m.δ+B) «Y» «Z» U
  tax «X» (m.s+B) g «Y» V

def valuesAt (m : Env) (j : Bool → ℕ) (x g w : Table) : Table :=
  fun i b => spent m (x i b) (g i b) (clockFees m j x g w i b)

theorem totalClock {m : Env} {j : Bool → ℕ} {x g w : Table}
    (hs : 0 < m.s) (hq : 0 < m.v)
    (h : ∀ i b, m.s ≤ x i b ∧ 0 < g i b ∧ 0 < w i b ∧ g i b*w i b^3*N ≤ j b*S*W^3) :
    ∃ «X» U V H, Clock (val m.s) (val m.δ) (val B) ((m.v:ℚ)/200) (val T₀)
      (fun _ b => rank (j b)) (values g) (fun i b => unit (w i b))
      «X» (values (valuesAt m j x g w)) U V H := by
  let «X» := fun i b => x i b+B
  let R : Table := fun _ b => j b*S/N
  let «Y» : Table := fun i b => g i b*w i b/W
  let «Z» : Table := fun i b => g i b*w i b^2/W^2
  let U := tax «X» B «Z» R (fun _ _ => 0)
  let V := tax «X» (m.δ+B) «Y» «Z» U
  let H := tax «X» (m.s+B) g «Y» V
  have hx : ∀ i b, 0 < «X» i b := fun _ _ => Nat.add_pos_right _ (by decide : 0 < B)
  refine ⟨values «X»,values U,values V,values H,?_,?_,fun i b => val_pos (h i b).2.1,
    fun i b => unit_pos (h i b).2.2.1,fun i b => mass (h i b).2.2.2,?_,?_,?_,
    fun i b => spent.pay hs hq (x i b) (g i b) (H i b)⟩
  · intro i b
    rw [←val_add]
    exact val_mono (Nat.add_le_add_right (h i b).1 _)
  · intro i b
    change val (x i b+B) ≤ val (spent m (x i b) (g i b) (H i b))-val T₀+val B
    unfold spent
    rw [val_add,val_add,add_sub_cancel_left]
    exact add_le_add (val_mono (le_max_left _ _)) le_rfl
  · apply tax.sound hx
    intro i b
    exact (sub_le_sub (floor_Z (g i b) (w i b)).2 (floor_R (j b))).trans
      (le_add_of_nonneg_right (val_nn _))
  · rw [←val_add]
    apply tax.sound hx
    intro i b
    exact add_le_add (sub_le_sub (floor_Y (g i b) (w i b)).2
      (floor_Z (g i b) (w i b)).1) le_rfl
  rw [←val_add]
  apply tax.sound hx
  intro i b
  exact add_le_add (sub_le_sub (val_mono (Nat.le_succ _))
    (floor_Y (g i b) (w i b)).1) le_rfl


def front (r : Bool → Ray) := fun i => val (r i).z
def price (r : Bool → Ray) := fun i => val (r i).a
def speed (r : Bool → Ray) := fun i => val (r i).T
def mixRank (l h : ℕ) (p : Blend) := p.atQ (rank l) (rank h)

def total (m : Env) (l w : ℕ) : Table :=
  valuesAt m (fun j => if j then right w else l) (width w) (point w) (root w)

theorem forBoth_iff {f : Bool → Bool} : forBoth f = true ↔ ∀ i, f i = true := by
  simp [forBoth,Bool.forall_bool]

def Admits (m : Env) (d : ℕ) (z a T ρ v : ℚ) :=
  ∃ g, Pressure (val m.s) (val m.δ) (val B) ((m.v:ℚ)/200) (val T₀) ρ g v ∧
    ∀ {x y r t}, Mark d ρ g x y r t → x ≤ 1 → 0 ≤ t → z+a*(1-x)+T*t ≤ v

theorem nMin_eq (a b : ℕ) : nMin a b = min a b := by
  unfold nMin; cases h : a.ble b
  · have h' : b < a := Nat.lt_of_not_ge (fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le hle)))
    simp [min_eq_right h'.le]
  · simp [min_eq_left (Nat.ble_eq.mp h)]

theorem nMax_eq (a b : ℕ) : nMax a b = max a b := by
  unfold nMax; cases h : a.ble b
  · have h' : b < a := Nat.lt_of_not_ge (fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le hle)))
    simp [max_eq_left h'.le]
  · simp [max_eq_right (Nat.ble_eq.mp h)]

theorem taxQWith_at (qX qY qZ qF : Quad4) (a : ℕ) (i j : Bool) :
    (taxQWith qX (qX.top - qX.bot) (4 * qX.bot) a qY qZ qF).at i j =
    tax qX.at a qY.at qZ.at qF.at i j := by
  cases i <;> cases j <;>
    simp only [taxQWith, tax, Quad4.at, Quad4.top, Quad4.bot, bottom, top, nMin_eq, nMax_eq]

theorem tax3_at (m : Env) (qX qG qY qZ qR : Quad4) (i j : Bool) :
    (tax3 m qX qG qY qZ qR).at i j =
    tax qX.at (m.s + B) qG.at qY.at
      (tax qX.at (m.δ + B) qY.at qZ.at
        (tax qX.at B qZ.at qR.at (fun _ _ => 0))) i j := by
  unfold tax3
  dsimp only
  rw [taxQWith_at]
  have hV : (taxQWith qX (qX.top - qX.bot) (4 * qX.bot) (m.δ + B) qY qZ
      (taxQWith qX (qX.top - qX.bot) (4 * qX.bot) B qZ qR ⟨0, 0, 0, 0⟩)).at =
      tax qX.at (m.δ + B) qY.at qZ.at (tax qX.at B qZ.at qR.at (fun _ _ => 0)) := by
    funext a b
    rw [taxQWith_at]
    have hU : (taxQWith qX (qX.top - qX.bot) (4 * qX.bot) B qZ qR ⟨0, 0, 0, 0⟩).at =
        tax qX.at B qZ.at qR.at (fun _ _ => 0) := by
      funext c d
      rw [taxQWith_at]
      have h0 : (Quad4.mk 0 0 0 0).at = fun _ _ => 0 := by
        funext x y; cases x <;> cases y <;> rfl
      rw [h0]
    rw [hU]
  rw [hV]

theorem quad4_at_mk (f : Table) :
    (Quad4.mk (f false false) (f false true) (f true false) (f true true)).at = f := by
  funext x y; cases x <;> cases y <;> rfl

theorem tax3_clockFees (m : Env) (j : Bool → ℕ) (x g u : Table) (i b : Bool) :
    (tax3 m
      ⟨x false false + B, x false true + B, x true false + B, x true true + B⟩
      ⟨g false false, g false true, g true false, g true true⟩
      ⟨g false false * u false false / W, g false true * u false true / W,
       g true false * u true false / W, g true true * u true true / W⟩
      ⟨g false false * (u false false * u false false) / 1000000000000,
       g false true * (u false true * u false true) / 1000000000000,
       g true false * (u true false * u true false) / 1000000000000,
       g true true * (u true true * u true true) / 1000000000000⟩
      ⟨j false * S / N, j true * S / N, j false * S / N, j true * S / N⟩).at i b =
    clockFees m j x g u i b := by
  rw [tax3_at]
  have hX := quad4_at_mk (fun i b => x i b + B)
  have hG := quad4_at_mk g
  have hY := quad4_at_mk (fun i b => g i b * u i b / W)
  have hZ : (Quad4.mk
      (g false false * (u false false * u false false) / 1000000000000)
      (g false true * (u false true * u false true) / 1000000000000)
      (g true false * (u true false * u true false) / 1000000000000)
      (g true true * (u true true * u true true) / 1000000000000)).at =
      fun i b => g i b * u i b ^ 2 / W ^ 2 := by
    rw [quad4_at_mk (fun i b => g i b * (u i b * u i b) / 1000000000000)]
    funext i b
    rw [sq, show W ^ 2 = 1000000000000 by decide]
  have hR := quad4_at_mk (fun _ b => j b * S / N)
  rw [hX, hG, hY, hZ, hR]
  unfold clockFees
  dsimp +zetaHave only

theorem checkH_at (m : Env) (l w : ℕ) (i b : Bool) :
    (tax3 m
      ⟨width w false false + B, width w false true + B, width w true false + B, width w true true + B⟩
      ⟨point w false false, point w false true, point w true false, point w true true⟩
      ⟨point w false false * root w false false / W, point w false true * root w false true / W,
       point w true false * root w true false / W, point w true true * root w true true / W⟩
      ⟨point w false false * (root w false false * root w false false) / 1000000000000,
       point w false true * (root w false true * root w false true) / 1000000000000,
       point w true false * (root w true false * root w true false) / 1000000000000,
       point w true true * (root w true true * root w true true) / 1000000000000⟩
      ⟨l * S / N, right w * S / N, l * S / N, right w * S / N⟩).at i b =
    clockFees m (fun j => if j then right w else l) (width w) (point w) (root w) i b :=
  tax3_clockFees m (fun j => if j then right w else l) (width w) (point w) (root w) i b

private theorem y_eq_spent (m : Env) (wd g h : ℕ) :
    T₀ + nMax wd (up (20000000000 * (S + h - g)) (m.v * m.s)) = spent m wd g h := by
  unfold spent
  rw [nMax_eq, show (20000000000 : ℕ) = 200 * S by decide]

private theorem checkOfY_left (m : Env) (r0 r1 : Ray) (l rw : ℕ) (p0 p1 : Plane)
    (g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11 y00 y01 y10 y11 : ℕ) :
    (checkOfY m r0 r1 l rw p0 p1 g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11 y00 y01 y10 y11).left =
    (rw - l + 1) * y00 + (rw - l - 1) * y01 := rfl

private theorem checkOfY_right (m : Env) (r0 r1 : Ray) (l rw : ℕ) (p0 p1 : Plane)
    (g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11 y00 y01 y10 y11 : ℕ) :
    (checkOfY m r0 r1 l rw p0 p1 g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11 y00 y01 y10 y11).right =
    (rw - l + 1) * y10 + (rw - l - 1) * y11 := rfl

private theorem checkOfY_accept {m : Env} {r0 r1 : Ray} {l rw : ℕ} {p0 p1 : Plane}
    {g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11 y00 y01 y10 y11 : ℕ}
    (h : (checkOfY m r0 r1 l rw p0 p1 g00 g01 g10 g11 u00 u01 u10 u11 u00_2 u01_2 u10_2 u11_2 wd00 wd01 wd10 wd11 y00 y01 y10 y11).accept = true) :
    l < rw ∧ rw ≤ N ∧ testPlane m.d r0 p0 = true ∧
    m.s ≤ wd00 ∧ 0 < g00 ∧ 0 < u00 ∧ g00 * (u00_2 * u00) * N ≤ l * 100000000000000000000000000 ∧
    m.s ≤ wd01 ∧ 0 < g01 ∧ 0 < u01 ∧ g01 * (u01_2 * u01) * N ≤ rw * 100000000000000000000000000 ∧
    testPower m.d r0 p0 l g00 y00 (correction m.d p0 p1 g00 g10) = true ∧
    testPower m.d r0 p0 rw g01 y01 (correction m.d p0 p1 g01 g11) = true ∧
    testPlane m.d r1 p1 = true ∧
    m.s ≤ wd10 ∧ 0 < g10 ∧ 0 < u10 ∧ g10 * (u10_2 * u10) * N ≤ l * 100000000000000000000000000 ∧
    m.s ≤ wd11 ∧ 0 < g11 ∧ 0 < u11 ∧ g11 * (u11_2 * u11) * N ≤ rw * 100000000000000000000000000 ∧
    testPower m.d r1 p1 l g10 y10 (correction m.d p0 p1 g00 g10) = true ∧
    testPower m.d r1 p1 rw g11 y11 (correction m.d p0 p1 g01 g11) = true := by
  unfold checkOfY at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, testPowerPair_iff, and_assoc] at h
  exact h

private theorem quad4_ff_eq (q : Quad4) : q.ff = q.at false false := rfl
private theorem quad4_ft_eq (q : Quad4) : q.ft = q.at false true := rfl
private theorem quad4_tf_eq (q : Quad4) : q.tf = q.at true false := rfl
private theorem quad4_tt_eq (q : Quad4) : q.tt = q.at true true := rfl

private theorem tax3_clockFees_ff (m : Env) (l rw : ℕ) (x g u : Table) :
    (tax3 m
      ⟨x false false + B, x false true + B, x true false + B, x true true + B⟩
      ⟨g false false, g false true, g true false, g true true⟩
      ⟨g false false * u false false / W, g false true * u false true / W,
       g true false * u true false / W, g true true * u true true / W⟩
      ⟨g false false * (u false false * u false false) / 1000000000000,
       g false true * (u false true * u false true) / 1000000000000,
       g true false * (u true false * u true false) / 1000000000000,
       g true true * (u true true * u true true) / 1000000000000⟩
      ⟨l * S / N, rw * S / N, l * S / N, rw * S / N⟩).ff =
    clockFees m (fun j => if j then rw else l) x g u false false :=
  (quad4_ff_eq _).trans (tax3_clockFees m (fun j => if j then rw else l) x g u false false)

private theorem tax3_clockFees_ft (m : Env) (l rw : ℕ) (x g u : Table) :
    (tax3 m
      ⟨x false false + B, x false true + B, x true false + B, x true true + B⟩
      ⟨g false false, g false true, g true false, g true true⟩
      ⟨g false false * u false false / W, g false true * u false true / W,
       g true false * u true false / W, g true true * u true true / W⟩
      ⟨g false false * (u false false * u false false) / 1000000000000,
       g false true * (u false true * u false true) / 1000000000000,
       g true false * (u true false * u true false) / 1000000000000,
       g true true * (u true true * u true true) / 1000000000000⟩
      ⟨l * S / N, rw * S / N, l * S / N, rw * S / N⟩).ft =
    clockFees m (fun j => if j then rw else l) x g u false true :=
  (quad4_ft_eq _).trans (tax3_clockFees m (fun j => if j then rw else l) x g u false true)

private theorem tax3_clockFees_tf (m : Env) (l rw : ℕ) (x g u : Table) :
    (tax3 m
      ⟨x false false + B, x false true + B, x true false + B, x true true + B⟩
      ⟨g false false, g false true, g true false, g true true⟩
      ⟨g false false * u false false / W, g false true * u false true / W,
       g true false * u true false / W, g true true * u true true / W⟩
      ⟨g false false * (u false false * u false false) / 1000000000000,
       g false true * (u false true * u false true) / 1000000000000,
       g true false * (u true false * u true false) / 1000000000000,
       g true true * (u true true * u true true) / 1000000000000⟩
      ⟨l * S / N, rw * S / N, l * S / N, rw * S / N⟩).tf =
    clockFees m (fun j => if j then rw else l) x g u true false :=
  (quad4_tf_eq _).trans (tax3_clockFees m (fun j => if j then rw else l) x g u true false)

private theorem tax3_clockFees_tt (m : Env) (l rw : ℕ) (x g u : Table) :
    (tax3 m
      ⟨x false false + B, x false true + B, x true false + B, x true true + B⟩
      ⟨g false false, g false true, g true false, g true true⟩
      ⟨g false false * u false false / W, g false true * u false true / W,
       g true false * u true false / W, g true true * u true true / W⟩
      ⟨g false false * (u false false * u false false) / 1000000000000,
       g false true * (u false true * u false true) / 1000000000000,
       g true false * (u true false * u true false) / 1000000000000,
       g true true * (u true true * u true true) / 1000000000000⟩
      ⟨l * S / N, rw * S / N, l * S / N, rw * S / N⟩).tt =
    clockFees m (fun j => if j then rw else l) x g u true true :=
  (quad4_tt_eq _).trans (tax3_clockFees m (fun j => if j then rw else l) x g u true true)

private theorem checkOfW_left (m : Env) (r0 r1 : Ray) (l rw : ℕ) (p0 p1 : Plane) (x g u : Table) :
    (checkOfW m r0 r1 l rw p0 p1
      (g false false) (g false true) (g true false) (g true true)
      (u false false) (u false true) (u true false) (u true true)
      (x false false) (x false true) (x true false) (x true true)).left =
    (rw - l + 1) * valuesAt m (fun j => if j then rw else l) x g u false false +
    (rw - l - 1) * valuesAt m (fun j => if j then rw else l) x g u false true := by
  unfold checkOfW checkOfU checkOfH valuesAt
  rw [checkOfY_left]
  exact congrArg₂ (fun a b => (rw - l + 1) * a + (rw - l - 1) * b)
    ((y_eq_spent m (x false false) (g false false) _).trans
      (congrArg (spent m (x false false) (g false false)) (tax3_clockFees_ff m l rw x g u)))
    ((y_eq_spent m (x false true) (g false true) _).trans
      (congrArg (spent m (x false true) (g false true)) (tax3_clockFees_ft m l rw x g u)))

private theorem checkOfW_right (m : Env) (r0 r1 : Ray) (l rw : ℕ) (p0 p1 : Plane) (x g u : Table) :
    (checkOfW m r0 r1 l rw p0 p1
      (g false false) (g false true) (g true false) (g true true)
      (u false false) (u false true) (u true false) (u true true)
      (x false false) (x false true) (x true false) (x true true)).right =
    (rw - l + 1) * valuesAt m (fun j => if j then rw else l) x g u true false +
    (rw - l - 1) * valuesAt m (fun j => if j then rw else l) x g u true true := by
  unfold checkOfW checkOfU checkOfH valuesAt
  rw [checkOfY_right]
  exact congrArg₂ (fun a b => (rw - l + 1) * a + (rw - l - 1) * b)
    ((y_eq_spent m (x true false) (g true false) _).trans
      (congrArg (spent m (x true false) (g true false)) (tax3_clockFees_tf m l rw x g u)))
    ((y_eq_spent m (x true true) (g true true) _).trans
      (congrArg (spent m (x true true) (g true true)) (tax3_clockFees_tt m l rw x g u)))

private theorem checkOfW_accept {m : Env} {r0 r1 : Ray} {l rw : ℕ} {p0 p1 : Plane} {x g u : Table}
    (h : (checkOfW m r0 r1 l rw p0 p1
      (g false false) (g false true) (g true false) (g true true)
      (u false false) (u false true) (u true false) (u true true)
      (x false false) (x false true) (x true false) (x true true)).accept = true) :
    let D := valuesAt m (fun j => if j then rw else l) x g u
    l < rw ∧ rw ≤ N ∧ testPlane m.d r0 p0 = true ∧
    m.s ≤ x false false ∧ 0 < g false false ∧ 0 < u false false ∧
      g false false * (u false false * u false false * u false false) * N ≤ l * 100000000000000000000000000 ∧
    m.s ≤ x false true ∧ 0 < g false true ∧ 0 < u false true ∧
      g false true * (u false true * u false true * u false true) * N ≤ rw * 100000000000000000000000000 ∧
    testPower m.d r0 p0 l (g false false) (D false false) (correction m.d p0 p1 (g false false) (g true false)) = true ∧
    testPower m.d r0 p0 rw (g false true) (D false true) (correction m.d p0 p1 (g false true) (g true true)) = true ∧
    testPlane m.d r1 p1 = true ∧
    m.s ≤ x true false ∧ 0 < g true false ∧ 0 < u true false ∧
      g true false * (u true false * u true false * u true false) * N ≤ l * 100000000000000000000000000 ∧
    m.s ≤ x true true ∧ 0 < g true true ∧ 0 < u true true ∧
      g true true * (u true true * u true true * u true true) * N ≤ rw * 100000000000000000000000000 ∧
    testPower m.d r1 p1 l (g true false) (D true false) (correction m.d p0 p1 (g false false) (g true false)) = true ∧
    testPower m.d r1 p1 rw (g true true) (D true true) (correction m.d p0 p1 (g false true) (g true true)) = true := by
  unfold checkOfW checkOfU checkOfH at h
  rcases checkOfY_accept h with ⟨hlrw, hrwN, hp0,
    hw00, hg00, hu00, hm00,
    hw01, hg01, hu01, hm01,
    htp00, htp01, hp1,
    hw10, hg10, hu10, hm10,
    hw11, hg11, hu11, hm11,
    htp10, htp11⟩
  refine ⟨hlrw, hrwN, hp0, hw00, hg00, hu00, hm00, hw01, hg01, hu01, hm01, ?_, ?_,
    hp1, hw10, hg10, hu10, hm10, hw11, hg11, hu11, hm11, ?_, ?_⟩
  · exact Eq.mp (congrArg (fun v => testPower m.d r0 p0 l (g false false) v
      (correction m.d p0 p1 (g false false) (g true false)) = true)
      ((y_eq_spent m (x false false) (g false false) _).trans
        (congrArg (spent m (x false false) (g false false)) (tax3_clockFees_ff m l rw x g u)))) htp00
  · exact Eq.mp (congrArg (fun v => testPower m.d r0 p0 rw (g false true) v
      (correction m.d p0 p1 (g false true) (g true true)) = true)
      ((y_eq_spent m (x false true) (g false true) _).trans
        (congrArg (spent m (x false true) (g false true)) (tax3_clockFees_ft m l rw x g u)))) htp01
  · exact Eq.mp (congrArg (fun v => testPower m.d r1 p1 l (g true false) v
      (correction m.d p0 p1 (g false false) (g true false)) = true)
      ((y_eq_spent m (x true false) (g true false) _).trans
        (congrArg (spent m (x true false) (g true false)) (tax3_clockFees_tf m l rw x g u)))) htp10
  · exact Eq.mp (congrArg (fun v => testPower m.d r1 p1 rw (g true true) v
      (correction m.d p0 p1 (g false true) (g true true)) = true)
      ((y_eq_spent m (x true true) (g true true) _).trans
        (congrArg (spent m (x true true) (g true true)) (tax3_clockFees_tt m l rw x g u)))) htp11

theorem check_left_eq (m : Env) (r : Bool → Ray) (l w : ℕ) :
    (check m r l w).left =
      (right w - l + 1) * total m l w false false + (right w - l - 1) * total m l w false true :=
  checkOfW_left m (r false) (r true) l (right w) (piece m.d w r false) (piece m.d w r true) (width w) (point w) (root w)

theorem check_right_eq (m : Env) (r : Bool → Ray) (l w : ℕ) :
    (check m r l w).right =
      (right w - l + 1) * total m l w true false + (right w - l - 1) * total m l w true true :=
  checkOfW_right m (r false) (r true) l (right w) (piece m.d w r false) (piece m.d w r true) (width w) (point w) (root w)

theorem check.sound {m : Env} {l w : ℕ} {r : Bool → Ray}
    (hs : 0 < m.s) (hd : 0 < m.δ) (hv : 0 < m.v) (hn : m.d=2 ∨ m.d=3)
    (h : (check m r l w).accept = true)
    (t u : Blend) {z a T : ℚ}
    (hz : z ≤ t.side (front r)) (ha : a ≤ t.side (price r)) (hT : T ≤ t.side (speed r)) :
    l < right w ∧ right w ≤ N ∧
    Admits m m.d z a T (mixRank l (right w) u) (mix t u (values (total m l w))) := by
  rcases checkOfW_accept (x := width w) (g := point w) (u := root w) h with ⟨hlrw, hrwN, hp0,
    hw00, hg00, hu00, hm00,
    hw01, hg01, hu01, hm01,
    htp00, htp01, hp1,
    hw10, hg10, hu10, hm10,
    hw11, hg11, hu11, hm11,
    htp10, htp11⟩
  let j : Bool → ℕ := fun b => if b then right w else l
  let k := piece m.d w r
  let G := point w
  let g := values G
  let R := fun b => rank (j b)
  let C := fun b => val (correction m.d (k false) (k true) (G false b) (G true b))
  let D := values (total m l w)
  have h₁ : ∀ i, testPlane m.d (r i) (k i) = true := by
    intro i; cases i <;> assumption
  have hcube : ∀ (a b c : ℕ), a * (b * b * b) * N ≤ c * 100000000000000000000000000 →
      a * b ^ 3 * N ≤ c * S * W ^ 3 := by
    intro a b c hle
    have hl : a * b ^ 3 * N = a * (b * b * b) * N := by ring
    have hr : c * S * W ^ 3 = c * 100000000000000000000000000 := by simp only [S, W]; ring
    rw [hl, hr]; exact hle
  have h₂ : ∀ i b, m.s ≤ width w i b ∧ 0 < G i b ∧ 0 < root w i b ∧ G i b * root w i b ^ 3 * N ≤ j b * S * W ^ 3 := by
    intro i b; cases i <;> cases b
    · exact ⟨hw00, hg00, hu00, hcube _ _ _ hm00⟩
    · exact ⟨hw01, hg01, hu01, hcube _ _ _ hm01⟩
    · exact ⟨hw10, hg10, hu10, hcube _ _ _ hm10⟩
    · exact ⟨hw11, hg11, hu11, hcube _ _ _ hm11⟩
  have h₃ : ∀ i b, testPower m.d (r i) (k i) (j b) (G i b) (total m l w i b)
      (correction m.d (k false) (k true) (G false b) (G true b)) = true := by
    intro i b; cases i <;> cases b
    · exact htp00
    · exact htp01
    · exact htp10
    · exact htp11
  obtain ⟨«X»,U,V,H,hc⟩ := totalClock (j:=j) (x:=width w) (g:=G) (w:=root w) hs hv h₂
  have hw : Span m.d R g D (front r) (price r) (speed r)
      (fun i => val (k i).k) (fun i => val (k i).α) (fun i => val (k i).β) C := by
    refine ⟨fun i => testPlane.sound hn (h₁ i),?_,fun _ => val_nn _,?_⟩
    · exact fun i b => testPower.sound hn (h₁ i) (h₃ i b)
    exact fun b => diff_bound m.d (k false) (k true) (G false b) (G true b)
  refine ⟨hlrw,hrwN,mix t u g,?_,fun m' hx ht => hw.bound t u hz ha hT m' hx ht⟩
  have hb := hc.bound t u (val_pos hs) (val_pos (by decide : 0 < B)) (val_pos hd)
  rw [show mix t u (fun _ b => rank (j b)) = mixRank l (right w) u by
    unfold mix
    rw [Blend.const]
    rfl] at hb
  exact hb


open Finset
theorem line_cost (l h : ℕ) (hl : l < h) (a b : ℚ) :
    2*segment l h (fun i => a+(((i:ℚ)-l)/(h-l))*(b-a)) =
      ((h:ℚ)-l+1)*a+((h:ℚ)-l-1)*b := by
  let F (j : ℕ) := 2*(j:ℚ)*a+(j:ℚ)*((j:ℚ)-1-2*l)/(h-l)*(b-a)
  have hl' : (0:ℚ) < h-l := sub_pos.mpr (by exact_mod_cast hl)
  have e (i : ℕ) : 2*(a+(((i:ℚ)-l)/(h-l))*(b-a)) = F (i+1)-F i := by
    unfold F
    push_cast
    ring
  rw [segment,mul_sub,mul_sum,mul_sum]
  simp_rw [e]
  rw [sum_range_sub,sum_range_sub]
  unfold F
  field_simp
  ring

def tick (l h i : ℕ) (hl : l ≤ i) (hi : i < h) : Blend where
  t := ((i:ℚ)-l)/(h-l)
  lo := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl))
    (sub_nonneg.mpr (by exact_mod_cast hl.trans hi.le))
  hi := (div_le_one (sub_pos.mpr (by exact_mod_cast hl.trans_lt hi))).mpr
    (by gcongr)

theorem tick_rank (l h i : ℕ) (hl : l ≤ i) (hi : i < h) :
    mixRank l h (tick l h i hl hi) = rank i := by
  have hl' : (0:ℚ) < h-l := sub_pos.mpr (by exact_mod_cast hl.trans_lt hi)
  have hn := np
  unfold mixRank Blend.atQ rank tick
  dsimp
  field_simp
  ring

theorem line_bound (l h : ℕ) (hl : l < h) (t : Blend) (d : Table) (f : ℕ → ℚ)
    (h₀ : ∀ i, ∀ hi : l ≤ i, ∀ hj : i < h,
      f i ≤ mix t (tick l h i hi hj) (values d)) :
    2*segment l h f ≤ t.atQ
      (val ((h-l+1)*d false false+(h-l-1)*d false true))
      (val ((h-l+1)*d true false+(h-l-1)*d true true)) := by
  let A := t.atQ (val (d false false)) (val (d true false))
  let B := t.atQ (val (d false true)) (val (d true true))
  have h₁ : segment l h f ≤ segment l h (fun i => A+(((i:ℚ)-l)/(h-l))*(B-A)) := by
    apply segment_le hl.le
    intro i hi hj
    apply (h₀ i hi hj).trans_eq
    simp only [mix,tick,values,A,B,Blend.atQ]
    ring
  apply (mul_le_mul_of_nonneg_left h₁ (show (0:ℚ) ≤ 2 by norm_num)).trans_eq
  rw [line_cost l h hl]
  unfold A B Blend.atQ val
  have h₁ : 1 ≤ h-l := by omega
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_sub hl.le,Nat.cast_one]
  ring

def Output.cost (o : Output) (t : Blend) := t.atQ (val o.left) (val o.right)

theorem cascade.sound {m : Env} {l h : ℕ} {r : Bool → Ray} {ws : List ℕ}
    (hs : 0 < m.s) (hd : 0 < m.δ) (hv : 0 < m.v) (hn : m.d=2 ∨ m.d=3)
    (ok : (cascade m r h l ws).accept = true)
    (t : Blend) {z a T : ℚ}
    (hz : z ≤ t.side (front r)) (ha : a ≤ t.side (price r)) (hT : T ≤ t.side (speed r))
    (f : ℕ → ℚ)
    (bound : ∀ i < N, ∀ w, Admits m m.d z a T (rank i) w → f i ≤ w) :
    2*segment l h f ≤ (cascade m r h l ws).cost t := by
  induction ws generalizing l with
  | nil =>
    simp [cascade, Nat.beq_eq] at ok
    subst l
    simp [cascade,segment,Output.cost,val,Blend.atQ]
  | cons w ws ih =>
    simp only [cascade,Bool.and_eq_true] at ok
    have hh := ih ok.2
    have hl := (check.sound hs hd hv hn ok.1 t t hz ha hT).1
    have hw := line_bound l (right w) hl t (total m l w) f (by
      intro i h₁ h₂
      obtain ⟨_,hu,hi⟩ := check.sound hs hd hv hn ok.1 t (tick _ _ _ h₁ h₂) hz ha hT
      rw [tick_rank] at hi
      exact bound i (h₂.trans_le hu) _ hi)
    have hw : 2*segment l (right w) f ≤ (check m r l w).cost t := by
      unfold Output.cost
      rw [check_left_eq, check_right_eq]
      exact hw
    rw [show segment l h f = segment l (right w) f + segment (right w) h f by unfold segment;ring,mul_add]
    refine (add_le_add hw hh).trans_eq ?_
    simp only [cascade,Output.cost,Blend.atQ,val_add]
    ring


/-- A bound on the unconstrained part of one profile. -/
def Major (d : ℕ) (r : Ray) (i : ℕ) (w : ℚ) :=
  0 ≤ w ∧ ∀ {R v}, strip N i < R →
    MovingAt d R v (val r.z) (val r.a) (val r.T) → v ≤ w

structure Window where
  u : ℕ
  c : ℕ
  D : ℕ
  cut : ℕ

def Window.audit (f : Window) (d : ℕ) (r : Ray) (P : ℕ → ℕ) :=
  Nat.blt 0 r.T && f.cut.ble N && affineOK d S r.a r.T f.u f.c f.D &&
  (f.cut.beq N || endOK d S r.a r.T (cell P f.cut))

def Window.bill (f : Window) (r : Ray) (R P : ℕ → ℕ) (l h : ℕ) :=
  let m := min h (max l f.cut)
  affineCost S r.z r.a f.D (diff R l m) l m + endCost S r.z r.T (diff P m h) m h

def Window.width (f : Window) (r : Ray) (R P : ℕ → ℕ) (i : ℕ) :=
  if i < f.cut then val r.z + val r.a - val f.D * val (cell R i)
  else val r.z + val r.T * val (cell P i)

variable {l h : ℕ} {R P : ℕ → ℕ} {ray : Ray} {f : Window}

theorem Window.valid (hd : GoodDim d) (hr : Roots N S d R P)
    (hf : f.audit d ray P = true) (i : ℕ) (hi : i < N) :
    Major d ray i (f.width ray R P i) := by
  simp only [audit,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hf
  obtain ⟨⟨⟨ht,hm⟩,ha⟩,he⟩ := hf
  unfold width
  have ht' := val_pos ht
  split
  · have fit := affineOK.sound hd sn ha
    have h₁ := fit.tangent (rat_nonneg _ _) (hr.root i hi).2
    have h₂ := (mul_le_of_le_one_right fit.nonneg (hr.rle hi)).trans fit.bound
    rw [add_sub_assoc]
    exact ⟨add_nonneg (val_nn _) (sub_nonneg.mpr h₂),
      fun hR m => m.height hd ht' hR h₁⟩
  rename_i h
  have hl := le_of_not_gt h
  have hc := hl.trans_lt hi
  have hf := endOK.sound hd sn (he.resolve_left (ne_of_lt hc))
  have hg := hf.mono hd ht' (hr.ppos hc) (hr.ple hc) (hr.ppos hi) (hr.antiP hl hi)
  have h₁ := hg.tangent hd (hr.ppos hi) (hr.ple hi) (hr.endpoint i hi).2.2
  exact ⟨add_nonneg (val_nn _) (mul_nonneg ht'.le (val_nn _)),
    fun hR m => m.height hd ht' hR h₁⟩

theorem Window.integral (hr : Roots N S d R P) (f : Window) (r : Ray)
    (hl : l ≤ h) (hh : h ≤ N) :
    segment l h (f.width r R P) ≤ val (f.bill r R P l h) := by
  let m := min h (max l f.cut)
  have h₁ : l ≤ m := le_min hl (le_max_left ..)
  have h₂ : m ≤ h := min_le_left ..
  have hL : segment l m (f.width r R P) ≤
      val (affineCost S r.z r.a f.D (diff R l m) l m) := by
    rw [segment_eq (g:=fun i => (val r.z+val r.a) - val f.D*rat S (cell R i)) h₁
       (fun i hi hi' => by rw [Window.width,if_pos (show i < f.cut by unfold m at hi'; omega)];rfl)]
    rw [segment_sub,segment_const,segment_mul,segment_cells S hr.rp h₁ (h₂.trans hh)]
    exact affineCost.sound sn h₁
  have hR : segment m h (f.width r R P) ≤
      val (endCost S r.z r.T (diff P m h) m h) := by
    rw [segment_eq (g:=fun i => val r.z + val r.T*rat S (cell P i)) h₂
       (fun i hi hi' => by rw [Window.width,if_neg (show ¬i < f.cut by unfold m at hi; omega)];rfl)]
    rw [segment_add,segment_const,segment_mul,segment_cells S hr.pp h₂ hh]
    exact endCost.sound sn h₂
  unfold bill
  dsimp only
  rw [val_add]
  exact (show segment l h (f.width r R P) = segment l m (f.width r R P) +
    segment m h (f.width r R P) by unfold Iris71.Certificate.segment;ring).le.trans (add_le_add hL hR)


theorem moving_pair {R v z a T : ℚ} {r : Bool → Ray} {i : ℕ} {y : Bool → ℚ}
    (hd : GoodDim d) (hT : 0 < T) (h : MovingAt d R v z a T) (t : Blend)
    (hz : z ≤ t.side (front r)) (ha : a ≤ t.side (price r)) (ht : T ≤ t.side (speed r))
    (hr : strip N i < R) (hy : ∀ b, Major d (r b) i (y b)) :
    v ≤ t.side y := by
  obtain ⟨x,w,hx,hx',hw,hm,hc⟩ := h
  let g := max 0 (v-z-a*(1-x))/T
  have hg : 0 ≤ g := div_nonneg (le_max_left ..) hT.le
  have huv : v ≤ z+a*(1-x)+T*g := by
    unfold g
    rw [mul_div_cancel₀ _ hT.ne']
    linarith only [le_max_right 0 (v-z-a*(1-x))]
  have hv : g^2 ≤ x*(x-w) := by
    unfold g
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith only [hc]
  have hu (b : Bool) :
      front r b + price r b*(1-x) + speed r b*g ≤ y b := by
    refine (hy b).2 hr ⟨x,w,hx,hx',hw,hm,?_⟩
    change (max 0 (front r b + price r b*(1-x) + speed r b*g-front r b-price r b*(1-x)))^2 ≤
      speed r b^2*x*(x-w)
    rw [show front r b + price r b*(1-x) + speed r b*g-front r b-price r b*(1-x) =
      speed r b*g by ring,max_eq_right (mul_nonneg (show 0 ≤ speed r b from val_nn _) hg),mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  apply huv.trans
  have hh := add_le_add (add_le_add hz (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx')))
    (mul_le_mul_of_nonneg_right ht hg)
  apply hh.trans
  have ht' := t.mono (hu false) (hu true)
  unfold Blend.side Blend.atQ at *
  linarith only [ht']

theorem moving_free {m z a T : ℚ} {L : Layers m} {r : Bool → Ray} {u : Bool → Window}
    (hd : GoodDim d) (hT : 0 < T) (h : Moving L d z a T) (t : Blend)
    (hz : z ≤ t.side (front r)) (ha : a ≤ t.side (price r)) (ht : T ≤ t.side (speed r))
    (hr : Roots N S d R P)
    (hu : ∀ b, (u b).audit d (r b) P = true) (hl : l ≤ j) (hj : j ≤ N) :
    segment l j (L.density N) ≤ t.side fun b => val ((u b).bill (r b) R P l j) := by
  let w := fun b i => (u b).width (r b) R P i
  have hc : segment l j (L.density N) ≤ segment l j (fun i => t.atQ (w false i) (w true i)) := by
    apply segment_le hl
    intro i _ hi
    have hy (b) : Major d (r b) i (w b i) := Window.valid hd hr (hu b) i (hi.trans_le hj)
    apply L.density_le
    have hn := t.mono (hy false).1 (hy true).1
    rw [t.const] at hn
    refine ⟨hn,fun k hk hR => ?_⟩
    exact moving_pair (y:=fun b => w b i) hd hT (h k hk ((strip_nonneg N i).trans_lt hR))
      t hz ha ht hR hy
  refine hc.trans ?_
  simp only [Blend.atQ,segment_add,segment_mul]
  exact t.mono (Window.integral hr _ _ hl hj) (Window.integral hr _ _ hl hj)


structure Card where
  rays : Bool → Ray
  fans : Bool → Window
  o : ℕ
  l : ℕ
  h : ℕ
  e : ℕ
  f : ℕ
  tape : List ℕ

def Card.overhead (c : Card) (R P A : ℕ → ℕ) (b : Bool) : ℕ :=
  let bill := (c.fans b).bill (c.rays b) R P
  diff A 0 c.o + bill c.o c.l + bill c.h c.e + diff A c.e c.f + bill c.f N

def Card.cert (c : Card) (m : Env) (M : ℕ) (R P A : ℕ → ℕ) : Bool :=
  let cost := cascade m c.rays c.h c.l c.tape
  let lim := 2 * N * M
  c.o.ble c.l && c.l.ble c.h && c.h.ble c.e && c.e.ble c.f && c.f.ble N &&
    (Nat.blt 0 m.v || c.l.beq c.h) &&
    forBoth (fun b => (c.fans b).audit (m.d+1) (c.rays b) P) &&
    cost.accept &&
    (2*c.overhead R P A false+cost.left).blt lim &&
    (2*c.overhead R P A true+cost.right).blt lim

theorem Blend_strict (p : Blend) (h : a < b) (g : c < b) : p.atQ a c < b := by
  have ht := p.mono (le_max_left a c) (le_max_right a c)
  rw [p.const] at ht
  exact ht.trans_lt (max_lt h g)

theorem bill_bound {M a b : ℕ} (h : 2*a+b < 2*N*M) :
    2*val a+val b < 2*(N:ℚ)*val M := by
  have hs := sp
  unfold val
  rw [←mul_div_assoc,←add_div,←mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right hs).mpr (by exact_mod_cast h)

theorem Card.bound {m : Env} {M : ℕ} {z a T : ℚ}
    {L : Layers (val M)} {c : Card} {A : ℕ → ℕ}
    (hs : 0 < m.s) (hd : 0 < m.δ) (hn : m.d=2 ∨ m.d=3)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (ok : c.cert m M R P A = true)
    (t : Blend) (hz : z ≤ t.side (front c.rays)) (ha : a ≤ t.side (price c.rays))
    (ht : T ≤ t.side (speed c.rays)) (hT : 0 < T)
    (H : Moving L (m.d+1) z a T)
    (hi : 0 < m.v → ∀ i < N, ∀ w, Admits m m.d z a T (rank i) w → L.density N i ≤ w) : False := by
  simp only [cert,Bool.and_eq_true,Bool.or_eq_true,forBoth_iff,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ho,hl⟩,hh⟩,he⟩,hf⟩,hv⟩,hok⟩,hc⟩,hA⟩,hB⟩ := ok
  let J := cascade m c.rays c.h c.l c.tape
  have hj : 2*segment c.l c.h (L.density N) ≤ J.cost t := by
    rcases hv with hv|hv
    · exact cascade.sound hs hd hv hn hc t hz ha ht (L.density N) (hi hv)
    rw [hv]
    have hu := t.mono (val_nn J.left) (val_nn J.right)
    rw [t.const] at hu
    simpa only [segment,sub_self,mul_zero,Output.cost] using hu
  have hdim : GoodDim (m.d+1) := by unfold GoodDim;omega
  have h₁ := hx.segment (Nat.zero_le c.o) (by omega)
  have h₂ := moving_free hdim hT H t hz ha ht hr hok ho (by omega)
  have h₃ := moving_free hdim hT H t hz ha ht hr hok hh (by omega)
  have h₄ := hx.segment he hf
  have h₅ := moving_free hdim hT H t hz ha ht hr hok hf le_rfl
  have hw : t.atQ (2*val (c.overhead R P A false)+val J.left)
      (2*val (c.overhead R P A true)+val J.right) < 2*(N:ℚ)*val M :=
    Blend_strict t (bill_bound hA) (bill_bound hB)
  have ht₀ := L.integrate_density (val_nn M) nn
  change _ ≤ val (diff A 0 c.o) at h₁
  change _ ≤ val (diff A c.e c.f) at h₄
  simp only [Output.cost,segment,Finset.range_zero,Finset.sum_empty,overhead,
    val_add,Blend.side,Blend.atQ] at h₁ h₂ h₃ h₄ h₅ hj hw
  linarith only [h₁,h₂,h₃,h₄,h₅,hj,hw,ht₀]


def stretch (A : ℕ → ℕ) (i : ℕ) :=
  8*A (i/8) + (i%8)*cell A (i/8)

theorem stretch_next (A : ℕ → ℕ) (h : monoN 1024 A = true) {i : ℕ} (hi : i < N) :
    stretch A (i+1) = stretch A i + cell A (i/8) := by
  have hj : i/8 < 1024 := by unfold N at hi;omega
  have hu := Nat.ble_eq.mp (allN_eq.mp h _ hj)
  unfold stretch
  by_cases hl : (i+1)/8 = i/8
  · rw [hl,show (i+1)%8 = i%8+1 by omega,Nat.add_mul]
    omega
  rw [show (i+1)/8=i/8+1 by omega,show (i+1)%8=0 by omega,show i%8=7 by omega]
  unfold cell diff
  omega

theorem stretch_table {M : ℕ} {L : Layers (val M)} {A : ℕ → ℕ}
    (h : monoN 1024 A = true)
    (h₀ : ∀ i < 1024, L.Width (strip 1024 i) (val (cell A i))) :
    PayTable L N S (stretch A) := by
  refine ⟨allN_eq.mpr (fun i hi => Nat.ble_eq.mpr (by rw [stretch_next A h hi];omega)),nn,?_⟩
  intro i hi
  have hj : i/8 < 1024 := by unfold N at hi;omega
  have ht : cell (stretch A) i = cell A (i/8) := by
    unfold cell diff
    rw [stretch_next A h hi]
    simp [cell,diff]
  rw [ht]
  have hs : strip 1024 (i/8) ≤ strip N i := by
    have hu : i/8*8 ≤ i := Nat.div_mul_le_self i 8
    have hv := Nat.cast_le (α:=ℚ) |>.mpr hu
    push_cast at hv
    unfold strip N
    norm_num
    linarith only [hv]
  have hw := h₀ (i/8) hj
  exact Layers.Width.relax L ⟨hw.1,fun k hk hR => hw.2 k hk (hs.trans_lt hR)⟩

theorem letter (r : Bool → Ray) (z : ℕ) (h : z ≤ (r true).z) :
    z-(r false).z ≤ max 1 ((r true).z-(r false).z) := by omega

def amount (r : Bool → Ray) (z : ℕ) (a : Ray → ℕ) :=
  let d := max 1 ((r true).z-(r false).z)
  let u := z-(r false).z
  ((d-u)*a (r false)+u*a (r true))/d

def slice (r : Bool → Ray) (z : ℕ) (h : z ≤ (r true).z) : Blend where
  t := ((z-(r false).z:ℕ):ℚ)/(max 1 ((r true).z-(r false).z):ℕ)
  lo := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  hi := by
    apply (div_le_one (show 0 < ((max 1 ((r true).z-(r false).z):ℕ):ℚ) from
      Nat.cast_pos.mpr (by omega))).mpr
    exact_mod_cast letter r z h

theorem amount.bound (r : Bool → Ray) (z : ℕ) (h : z ≤ (r true).z) (a : Ray → ℕ) :
    val (amount r z a) ≤ (slice r z h).side (fun i => val (a (r i))) := by
  let d := max 1 ((r true).z-(r false).z)
  let u := z-(r false).z
  have hu : u ≤ d := letter r z h
  have hd : 0 < d := by unfold d;omega
  apply (floor_div (x:=(d-u)*a (r false)+u*a (r true)) hd).1.trans_eq
  change _ = (1-(u:ℚ)/d)*val (a (r false))+(u:ℚ)/d*val (a (r true))
  have hs := sp
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hu,val]
  field_simp

theorem slice.bound (r : Bool → Ray) (z : ℕ) (h : z ≤ (r true).z) :
    val z ≤ (slice r z h).side (front r) := by
  apply (val_mono (show z ≤ amount r z Ray.z from ?_)).trans (amount.bound r z h Ray.z)
  unfold amount
  dsimp only
  by_cases hn : z ≤ (r false).z
  · rw [Nat.sub_eq_zero_of_le hn,Nat.sub_zero,Nat.zero_mul,add_zero,Nat.mul_div_cancel_left _ (by omega)]
    exact hn
  rw [max_eq_right (by omega)]
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have hz : (r false).z ≤ z := by omega
  rw [show (r true).z-(r false).z-(z-(r false).z)=(r true).z-z by omega]
  rw [Nat.mul_sub, Nat.sub_mul,Nat.sub_mul]
  have hv := Nat.mul_le_mul_left z h
  have hv' := Nat.mul_le_mul_right (r true).z hz
  have he := Nat.mul_le_mul_right (r false).z h
  rw [Nat.mul_comm (r false).z (r true).z] at hv' ⊢
  omega

abbrev Cards := List Card

def Cards.ok (c : Cards) (m : Env) (M : ℕ) (R P A : ℕ → ℕ) :=
  List.all c (fun y => y.cert m M R P A)

def Card.charge (c : Card) (C : DualRate) (z w : ℕ) :=
  z.ble (c.rays true).z &&
  C.check S w (amount c.rays z Ray.a) (amount c.rays z Ray.T)

def Cards.supports (c : Cards) (C : DualRate) (z w i : ℕ) :=
  match (c : List Card)[i]? with
  | some r => r.charge C z w
  | none => false

theorem Cards.fits {c : Cards} {m : Env} {M i z w : ℕ} {C : DualRate} {A : ℕ → ℕ}
    (hc : c.ok m M R P A = true) (h : c.supports C z w i = true) :
    ∃ y : Card, y.cert m M R P A = true ∧ z ≤ (y.rays true).z ∧
      C.check S w (amount y.rays z Ray.a) (amount y.rays z Ray.T) = true := by
  unfold Cards.supports at h
  split at h
  · rename_i y hy
    simp only [Card.charge,Bool.and_eq_true,Nat.ble_eq] at h
    exact ⟨y,List.all_eq_true.mp hc _ (List.mem_of_getElem? hy),h⟩
  contradiction

open Finset
namespace Blocks

def pivot (l h a n : ℕ) := l+(h-l)*a*(2*n+a)/(3*n*n)
def extra (p : ℕ) := if p >>> 180 = 0 then 0 else 16
def size (p : ℕ) := extra p+13

def edge (p i : ℕ) :=
  let t := extra p
  let j := i-t
  let l := field 28 14 p
  let h := field 42 14 p
  if i = 0 then 0 else
  if i ≤ t then pivot 0 (field 180 14 p) i 16 else
  if j ≤ 9 then pivot l h (j-1) 8 else
  if j = 10 then field 56 14 p else
  if j < 13 then field (142+14*(j-11)) 14 p else 8192

def kind (p i : ℕ) :=
  if i < extra p then 3 else
  let j := i - extra p
  if j = 0 ∨ j = 9 then 0 else
  if j < 9 then 3 else field (170+2*(j-10)) 2 p

def fee (p i : ℕ) := 100000 *
  (if i < extra p then field (194+9*i) 9 p else field (70+9*(i-extra p-1)) 9 p)

def invoice (n m p : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (cost : ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  (edge p (size p)).beq n &&
  allN (size p) (fun i =>
    let l := edge p i
    let r := edge p (i+1)
    l.beq r || (l.blt r && r.ble n && test l r (kind p i) (fee p i))) &&
  (sumN (size p)
    (fun i => cost (edge p i) (edge p (i+1)) (kind p i) (fee p i))).blt (n*m)
theorem segments_telescope (p n : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range n, segment (edge p i) (edge p (i+1)) f) =
      ∑ j ∈ range (edge p n), f j := by
  induction n with
  | zero => simp [edge]
  | succ n ih => rw [sum_range_succ,ih,segment]; ring
theorem invoice.sound {n m p s : ℕ} {test : ℕ → ℕ → ℕ → ℕ → Bool}
    {cost : ℕ → ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℚ} (hs : 0 < s)
    (hblock : ∀ l r t q, l < r → r ≤ n → test l r t q = true →
      segment l r f ≤ rat s (cost l r t q))
    (h : invoice n m p test cost = true) :
    ∑ j ∈ range n, f j < (n : ℚ) * rat s m := by
  simp only [invoice,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Nat.ble_eq,allN_eq] at h
  obtain ⟨⟨hend,hblocks⟩,hsum⟩ := h
  let C := fun i => cost (edge p i) (edge p (i+1)) (kind p i) (fee p i)
  have hc : sumN (size p) C < n*m := hsum
  have hrat : rat s (sumN (size p) C) < (n : ℚ) * rat s m := by
    have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
    rw [rat, rat, ← mul_div_assoc,div_lt_div_iff_of_pos_right hs']
    exact_mod_cast hc
  rw [rat_sum] at hrat
  have heq := segments_telescope p (size p) f
  rw [hend] at heq
  rw [← heq]
  apply lt_of_le_of_lt _ hrat
  refine sum_le_sum fun i hi => ?_
  rcases hblocks i (mem_range.mp hi) with e | ⟨⟨hlr,hr⟩,h₀⟩
  · rw [e,segment,sub_self]
    exact rat_nonneg _ _
  exact hblock _ _ _ _ hlr hr h₀
variable {S n T₀ s v T k : ℕ} {R P «X» U V : ℕ → ℕ}
def account (n S M T₀ s v T k p : ℕ) (R P «X» U V : ℕ → ℕ) : Bool :=
  invoice n M p (coarseTest S s v k R) (coarseCost S T₀ s v T k P «X» U V)
theorem account.sound {M p : ℕ} {L : Layers (rat S M)} {z : ℚ}
    (H : Quad n S R P U V) (hX : PayTable L n S «X»)
    (F : CoarseFit (rat S s) (rat S v) (rat S T) (rat S k))
    (hM : Coarse L (rat S T₀) (rat S s) z (rat S T))
    (h : account n S M T₀ s v T k p R P «X» U V = true) :
    rat S T₀ + rat S v < z := by
  by_contra! hz
  have hS := H.roots.scale
  apply (L.integrate_density (rat_nonneg _ _) H.roots.count).not_gt
  apply invoice.sound hS _ h
  intro l r t q hlr hr ht
  unfold coarseTest at ht
  unfold coarseCost
  rcases t with _ | _ | _ | t
  · simp only [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
    exact hX.segment hlr.le hr
  · simp only [show Nat.beq 1 0 = false from rfl, show Nat.ble 1 2 = true from rfl,
      show Nat.beq 1 1 = true from rfl, Bool.cond_false, Bool.cond_true] at ht ⊢
    obtain ⟨h₁,_⟩ := H.pre_segment hM F (rat_nonneg _ _) hz hlr hr (preOK.sound hS ht)
    rw [← rat_add] at h₁
    exact h₁.trans (endCost.sound hS hlr.le)
  · simp only [show Nat.beq 2 0 = false from rfl, show Nat.ble 2 2 = true from rfl,
      show Nat.beq 2 1 = false from rfl, Bool.cond_false, Bool.cond_true] at ht ⊢
    obtain ⟨_,h₂⟩ := H.pre_segment hM F (rat_nonneg _ _) hz hlr hr (preOK.sound hS ht)
    apply h₂.trans_eq
    rw [← rat_add]
    unfold rat
    rw [Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
  · have hb0 : Nat.beq (t + 3) 0 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
    have hb2 : Nat.ble (t + 3) 2 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
    simp only [hb0, hb2, Bool.cond_false] at ht ⊢
    obtain ⟨hq,hs⟩ := postOK.sound hS ht
    exact (H.post_segment hM F (rat_nonneg _ _) hz (rat_pos hS hq) hlr hr hs).trans
      (postCost.sound hS hq hlr.le)
end Blocks

section
variable {u ℓ g : ℚ} {P : Residual4 u}

theorem lift_base {V : Residual3 u} (hu : 0 < u) (hr : ρ ≤ u) (hg : P.r₁ ≤ g)
    (hl : u ≤ min 1 (4*P.r₁-3*V.r₁)*V.r₃) (ht : ℓ^2 ≤ V.r₁^2-V.r₂) :
    ∃ y, Mark 2 ρ g V.r₁ y V.r₂ ℓ := by
  let y := min 1 (4*P.r₁-3*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hu.trans_le hl) (V.pos₃ hu).le
  have hx := V.pos₁ hu
  refine ⟨y,hx,hy.le,min_le_left ..,(V.pos₂ hu).le,ht,?_,?_⟩
  · refine (hr.trans hl).trans ?_
    change y*V.r₃ ≤ _
    field_simp
    linarith only [V.hodge₂]
  norm_num [corner]
  linarith only [hg,show y ≤ 4*P.r₁-3*V.r₁ from min_le_right ..]

theorem lift_other {V : Residual4 u} (hu : 0 < u) (hr : ρ ≤ u) (hg : P.r₁ ≤ g)
    (hl : u ≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄) (ht : ℓ^2 ≤ V.r₁^2-V.r₂) :
    ∃ y, Mark 3 ρ g V.r₁ y V.r₂ ℓ := by
  let y := min 1 (1+4*P.r₁-4*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hu.trans_le hl) (hu.le.trans V.rank₄)
  have hx := V.toResidual3.pos₁ hu
  have hs := V.toResidual3.pos₂ hu
  have hz := V.toResidual3.pos₃ hu
  refine ⟨y,hx,hy.le,min_le_left ..,hs.le,ht,?_,?_⟩
  · have hv : V.r₁^2*V.r₄ ≤ V.r₂^3 := by
      apply le_of_mul_le_mul_left _ hs
      calc
        _ = V.r₁^2*(V.r₂*V.r₄) := by ring
        _ ≤ V.r₁^2*V.r₃^2 := mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
        _ = (V.r₁*V.r₃)^2 := by ring
        _ ≤ (V.r₂^2)^2 := pow_le_pow_left₀ (mul_nonneg hx.le hz.le) V.hodge₂ _
        _ = _ := by ring
    refine (hr.trans hl).trans ?_
    change y*V.r₄ ≤ _
    field_simp
    linarith only [hv]
  norm_num [corner]
  linarith only [hg,show y ≤ 1+4*P.r₁-4*V.r₁ from min_le_right ..]

theorem lift_aligned {V : Residual3 u} {mode : ℕ}
    (hu : 0 < u) (hr : ρ ≤ u) (hg : P.r₁ ≤ g)
    (hl : Motion.Alignment P mode V) (ht : ℓ^2 ≤ V.r₁^2-V.r₂)
    (hd : d = if mode=3 then 2 else 3) :
    ∃ y, Mark d ρ g V.r₁ y V.r₂ ℓ := by
  subst d
  cases hl with
  | base V h => exact lift_base hu hr hg h ht
  | left => exact lift_other (V:=P) hu hr hg (by simpa using P.rank₄) ht
  | right V h => exact lift_other (V:=V) hu hr hg h ht
end

section
variable {M mode : ℕ} {F : Motion} {cut z a T ρ v price₀ : ℚ} {m : Env}
variable {L : Layers (val M)} {ι : Type} {I J : Finset ι} {w t n : ι → ℚ}

theorem traverse
    (h : F.Timed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (rate : SharpRate F cut price₀ a T) (hJ : J ⊆ I) (hw : price₀ ≤ ∑ i ∈ J, w i)
    (hd : m.d = if mode = 3 then 2 else 3) (ht : mean J w t ≤ z) :
    Moving L (m.d+1) z a T := by
  apply moving_increase _ ht
  intro i hi hr
  obtain ⟨P,V,_,link,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi hr
  have hc := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw (fun j hj => h.price j (hJ hj))
  rw [hd]
  cases link with
  | base V _ => exact V.moving hr hc
  | left => exact P.moving hr hc
  | right V _ => exact V.moving hr hc

theorem width_of_admits
    (h : F.Timed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (rate : SharpRate F cut price₀ a T) (hJ : J ⊆ I) (hw : price₀ ≤ ∑ i ∈ J, w i)
    (hd : m.d = if mode = 3 then 2 else 3) (ht : mean J w t ≤ z)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s) (hq : 0 < m.v)
    (hr : 0 ≤ ρ) (ha : Admits m m.d z a T ρ v) : L.Width ρ v := by
  obtain ⟨g,⟨hx,hg,y,r,h₂,h₃,hp⟩,hb⟩ := ha
  have hx' := (val_pos hs).trans_le hx
  refine ⟨by linarith only [hx',val_nn T₀],?_⟩
  intro i hi hiR
  by_contra! hv
  obtain ⟨P,V,hp',link,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi (hr.trans_lt hiR)
  have hc' := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw (fun j hj => h.price j (hJ hj))
  have hg' := P.clock_cap (hp' (by linarith)) (val_pos hs) (val_pos hc) (val_mono hδ)
    (val_pos (by decide)) (rat_pos (by decide : 0 < 200) hq) le_rfl hr hiR hx
    (by linarith only [hv]) hg h₂ h₃
    (by exact le_trans (le_of_eq (by unfold Residual4.postBound; ring)) hp)
  let r₀ := max 0 (L.level i-mean J w t-a*(1-V.r₁))
  have hT := rate.scale
  have hb₀ : (r₀/T)^2 ≤ V.r₁^2-V.r₂ := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hT),mul_comm _ (T^2)]
    exact hc'
  obtain ⟨y₀,hy⟩ := lift_aligned (hr.trans_lt hiR) hiR.le hg'.le link hb₀ hd
  have hy' := hb hy V.bound (div_nonneg (le_max_left ..) hT.le)
  rw [mul_div_cancel₀ _ hT.ne'] at hy'
  linarith only [hy',ht,hv,show L.level i-mean J w t-a*(1-V.r₁) ≤ r₀ from le_max_right ..]
end

section
variable {M mode idx w₀ z₀ : ℕ} {F : Motion} {cut : ℚ} {m : Env} {C : DualRate}
variable {L : Layers (val M)} {ι : Type} {I : Finset ι} {w t n : ι → ℚ} {A : ℕ → ℕ}

theorem pay {c : Cards}
    (h : F.Timed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (hd : m.d = if mode = 3 then 2 else 3)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (hC : C.Valid F S cut) (ok : c.ok m M R P A = true)
    (hit : c.supports C z₀ w₀ idx = true) : AtMass I w t (val w₀) (val z₀) := by
  obtain ⟨y,cert,hz,charge⟩ := Cards.fits ok hit
  have rate := DualRate.check.sound sn hC charge
  intro J hJ hp hw
  by_contra! hz'
  have hn : m.d = 2 ∨ m.d = 3 := by rw [hd]; split <;> simp
  apply Card.bound hs hc hn hr hx cert (slice y.rays z₀ hz) (slice.bound y.rays z₀ hz)
    (amount.bound y.rays z₀ hz Ray.a) (amount.bound y.rays z₀ hz Ray.T)
    rate.scale (traverse h rate hJ hw hd hz'.le)
  intro hq i hi v hh
  exact L.density_le (width_of_admits h rate hJ hw hd hz'.le hs hc hδ hq (strip_nonneg _ _) hh)
end

section
variable {M w₀ z₀ s₀ : ℕ} {F : Motion} {cut : ℚ} {C : DualRate}
variable {L : Layers (val M)} {ι : Type} {I : Finset ι} {w t : ι → ℚ} {A U V : ℕ → ℕ}

def chargeOuter (C : DualRate) (s M z w p : ℕ) (R P A U V : ℕ → ℕ) :=
  let T := field 0 28 p
  let k := up (T*T) (s-(z-T₀))
  outerRate C S T₀ s w z T k &&
  Blocks.account N S M T₀ s (z-T₀) T k p R P A U V

theorem payOuter {p : ℕ}
    (h : CoarseSource L (val T₀) (val s₀) (F.E*F.V) I w t)
    (hr : Quad N S R P U V) (hx : PayTable L N S A)
    (hC : C.Valid F S cut) (ok : chargeOuter C s₀ M z₀ w₀ p R P A U V = true) :
    AtMass I w t (val w₀) (val z₀) := by
  simp only [chargeOuter,Bool.and_eq_true] at ok
  obtain ⟨hz,hF,hT⟩ := outerRate.sound sn hC ok.1
  intro K hK hp hm
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have Hc := coarse_of_debit h.gap (fun i hi => h.nonneg i (hK hi)) hp hT'
    (h.layer K hK hp)
  have hb := Blocks.account.sound hr hx hF Hc ok.2
  rw [rat_sub hz,add_sub_cancel] at hb
  exact hb.le
end

end Store

end Iris71.Certificate.Ribbon


namespace Iris71.Certificate.Interval
open Iris71.Geo
def mG0 : Motion :=
  ⟨3,(15959/1000),(179983597752/1332089297027),(88024/21672),(359044779565521/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dG0 : DualRate := ⟨1000000000000000000000,4061646363971945367294,2156280545857391139494,2300426581411732414946,23168789,10328497009004204,22587668,5981749139843208,1066849388328096797915,196025504168853739954,424589783367142790636⟩
theorem okG0 : dG0.Valid mG0 100000000 (109/100) := by
  constructor <;> norm_num [dG0,mG0,rat]
def mH0 : Motion :=
  ⟨4,(15959/1000),(179983597752/1332089297027),(88024/28896),(478726372754028/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dH0 : DualRate := ⟨1000000000000000000000,3046234772978959025470,2156280545857391139494,2300426581411732414946,30891719,7746372756753153,30116891,4486311854882406,1066849388328096797915,261367338891804986606,996470338668761958221⟩
theorem okH0 : dH0.Valid mH0 100000000 (109/100) := by
  constructor <;> norm_num [dH0,mH0,rat]
def highBill0 : Terms (15959/1000) where
  g := mG0
  h := mH0
  gl := dG0
  hl := dH0
  gc := by constructor <;> norm_num [mG0,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mH0,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mG0]
  hm := by norm_num [Projection.lens,mH0]
  limits := rfl
  amount := rfl
  gv := by
    convert okG0 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mG0]
  hv := by
    convert okH0 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mH0]
def mG1 : Motion :=
  ⟨3,(8187/500),(179983597752/1332089297027),(88024/21672),(368381428698906/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dG1 : DualRate := ⟨1000000000000000000000,4061646363971945367294,2212352757558050160917,2356254979332347686669,23203466,10343955949762820,22587668,5981749139843208,1065044880967867828802,201122977959822741902,458581862446623207292⟩
theorem okG1 : dG1.Valid mG1 100000000 (109/100) := by
  constructor <;> norm_num [dG1,mG1,rat]
def mH1 : Motion :=
  ⟨4,(8187/500),(179983597752/1332089297027),(88024/28896),(491175238265208/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dH1 : DualRate := ⟨1000000000000000000000,3046234772978959025470,2212352757558050160917,2356254979332347686669,30937955,7757966962322115,30116891,4486311854882406,1065044880967867828802,268163970613096989202,1076246395180927219166⟩
theorem okH1 : dH1.Valid mH1 100000000 (109/100) := by
  constructor <;> norm_num [dH1,mH1,rat]
def highBill1 : Terms (16374/1000) where
  g := mG1
  h := mH1
  gl := dG1
  hl := dH1
  gc := by constructor <;> norm_num [mG1,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mH1,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mG1]
  hm := by norm_num [Projection.lens,mH1]
  limits := rfl
  amount := rfl
  gv := by
    convert okG1 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mG1]
  hv := by
    convert okH1 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mH1]
def mG2 : Motion :=
  ⟨3,(4371/250),(179983597752/1332089297027),(88024/21672),(393354152886996/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dG2 : DualRate := ⟨1000000000000000000000,4061646363971945367294,2362329034636921278458,2505639458965780856137,23288566,10381892592554001,22587668,5981749139843208,1060664887163309876244,214757184966992843497,558309360331308065293⟩
theorem okG2 : dG2.Valid mG2 100000000 (109/100) := by
  constructor <;> norm_num [dG2,mG2,rat]
def mH2 : Motion :=
  ⟨4,(4371/250),(179983597752/1332089297027),(88024/28896),(524472203849328/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dH2 : DualRate := ⟨1000000000000000000000,3046234772978959025470,2362329034636921278458,2505639458965780856137,31051421,7786419444415501,30116891,4486311854882406,1060664887163309876244,286342913289323791329,1310296995276997292949⟩
theorem okH2 : dH2.Valid mH2 100000000 (109/100) := by
  constructor <;> norm_num [dH2,mH2,rat]
def highBill2 : Terms (17484/1000) where
  g := mG2
  h := mH2
  gl := dG2
  hl := dH2
  gc := by constructor <;> norm_num [mG2,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mH2,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mG2]
  hm := by norm_num [Projection.lens,mH2]
  limits := rfl
  amount := rfl
  gv := by
    convert okG2 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mG2]
  hv := by
    convert okH2 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mH2]
def mG3 : Motion :=
  ⟨3,(3219/200),(179983597752/1332089297027),(88024/21672),(72420900145461/33302232425675),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dG3 : DualRate := ⟨1000000000000000000000,4061646363971945367294,2174656017643631204346,2318720675983719392775,23180339,10333645752503031,22587668,5981749139843208,1066247101689301093078,197696001603966473123,435537404482674506908⟩
theorem okG3 : dG3.Valid mG3 100000000 (109/100) := by
  constructor <;> norm_num [dG3,mG3,rat]
def mH3 : Motion :=
  ⟨4,(3219/200),(179983597752/1332089297027),(88024/28896),(96561200193948/33302232425675),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dH3 : DualRate := ⟨1000000000000000000000,3046234772978959025470,2174656017643631204346,2318720675983719392775,30907118,7750234314377273,30116891,4486311854882406,1066247101689301093078,263594668805288630830,1022163325518561365680⟩
theorem okH3 : dH3.Valid mH3 100000000 (109/100) := by
  constructor <;> norm_num [dH3,mH3,rat]
def highBill3 : Terms (16095/1000) where
  g := mG3
  h := mH3
  gl := dG3
  hl := dH3
  gc := by constructor <;> norm_num [mG3,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mH3,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mG3]
  hm := by norm_num [Projection.lens,mH3]
  limits := rfl
  amount := rfl
  gv := by
    convert okG3 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mG3]
  hv := by
    convert okH3 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mH3]
def mG4 : Motion :=
  ⟨3,(1107/100),(179983597752/1332089297027),(88024/21672),(49810460677866/33302232425675),11,(773/500000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dG4 : DualRate := ⟨1000000000000000000000,4061646363971945367294,1495709357894687631694,1644240575163276274364,22580744,10066350414335992,22587668,5981749139843208,1099304865938430983119,135973577990426148336,172436765261582070382⟩
theorem okG4 : dG4.Valid mG4 100000000 (109/100) := by
  constructor <;> norm_num [dG4,mG4,rat]
def mH4 : Motion :=
  ⟨4,(1107/100),(179983597752/1332089297027),(88024/28896),(66413947570488/33302232425675),11,(773/500000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dH4 : DualRate := ⟨1000000000000000000000,3046234772978959025470,1495709357894687631694,1644240575163276274364,30107659,7549762810751994,30116891,4486311854882406,1099304865938430983119,181298103987234864448,404692078355014759971⟩
theorem okH4 : dH4.Valid mH4 100000000 (109/100) := by
  constructor <;> norm_num [dH4,mH4,rat]
def highBill4 : Terms (11070/1000) where
  g := mG4
  h := mH4
  gl := dG4
  hl := dH4
  gc := by constructor <;> norm_num [mG4,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mH4,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mG4]
  hm := by norm_num [Projection.lens,mH4]
  limits := rfl
  amount := rfl
  gv := by
    convert okG4 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mG4]
  hv := by
    convert okH4 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mH4]
end Iris71.Certificate.Interval

namespace Iris71.Certificate.Corridor.Auction
open Ribbon.Store
open Interval

def maxClock (i : Bin) (xx : ℕ → ℕ) :=
  if i.lo = 0 then unbounded N S else stretch xx

structure Trail where
  cards : Cards
  tick : ℕ → ℕ
  time : ℕ → ℕ

structure Bundle72 where
  G : Trail
  H : Trail
  g : Trail
  h : Trail
  side : ℕ → ℕ

def config (i : Bin) (d : ℕ) : Env := ⟨d,i.gap,i.stop-215000,i.lo⟩

def Trail.test (v : Trail) (i : Bin) (M d : ℕ) (u : Span → ℕ) (factor : ℕ)
    (C : DualRate) (R P xx : ℕ → ℕ) (p : Sheet) :=
  v.cards.ok (config i d) M R P (maxClock i xx) &&
  allN (p.n+1) fun j =>
    if u (p.row j) < factor*(p.row j).C then
      v.cards.supports C (p.tick j+1) (u (p.row j)) (v.tick j)
    else true

def Trail.timed (v : Trail) (C : DualRate) (r : Sequence72) (limit : ℕ) :=
  allN (r.last+1) fun j => if r.w j ≤ limit then
    v.cards.supports C (r.z (j+1)) (r.w j) (v.time j)
  else true

def Bundle72.outer (u : Bundle72) (M : ℕ) (i : Bin) (p : Sheet) (C : DualRate) (xx : ℕ → ℕ) :=
  allN (p.n+1) fun j =>
    let z := p.tick (max 1 j)+1
    decide (p.tick j+1 ≤ z) &&
    chargeOuter C i.gap M z (p.row j).C (u.side (max 1 j-1)) r4 p4 (maxClock i xx) u4 v4

def Bundle72.test {E : ℚ} (u : Bundle72) (k M : ℕ) (i : Bin) (p : Sheet)
    (a b : Terms E) (d : Docket) :=
  let xx := d.parcel.cap i
  u.G.test i M 2 Span.G 2 b.gl r3 p3 xx p &&
  u.H.test i M 3 Span.H 1 b.hl r4 p4 xx p &&
  u.g.test i M 2 Span.g 2 a.gl r3 p3 xx p &&
  u.h.test i M 3 Span.h 1 a.hl r4 p4 xx p &&
  u.outer M i p a.hl xx &&
  (if Docket.needed k i 0 then u.g.timed a.gl d.jet 292000000000 else true) &&
  (if Docket.needed k i 1 then u.h.timed a.hl d.front 146000000000 else true)

def Stamped {E : ℚ} (k M : ℕ) (i : Bin) (p : Sheet)
    (a b : Terms E) (d : Docket) := ∃ u : Bundle72, u.test k M i p a b d = true

def both {α : Type} (l r : α) (b : Bool) := if b then r else l

theorem Trail.test_of {v : Trail} {i : Bin} {M d : ℕ} {u : Span → ℕ} {factor : ℕ}
    {C : DualRate} {R P xx : ℕ → ℕ} {p : Sheet}
    (h1 : v.cards.ok (config i d) M R P (maxClock i xx) = true)
    (h2 : (allN (p.n+1) fun j =>
      if u (p.row j) < factor*(p.row j).C then
        v.cards.supports C (p.tick j+1) (u (p.row j)) (v.tick j)
      else true) = true) :
    v.test i M d u factor C R P xx p = true := by
  unfold Trail.test; rw [h1, h2]; rfl

theorem Bundle72.stamped_of {E : ℚ} {k M : ℕ} {i : Bin} {p : Sheet}
    {a b : Terms E} {d : Docket} (u : Bundle72)
    (hG : u.G.test i M 2 Span.G 2 b.gl r3 p3 (d.parcel.cap i) p = true)
    (hH : u.H.test i M 3 Span.H 1 b.hl r4 p4 (d.parcel.cap i) p = true)
    (hg : u.g.test i M 2 Span.g 2 a.gl r3 p3 (d.parcel.cap i) p = true)
    (hh : u.h.test i M 3 Span.h 1 a.hl r4 p4 (d.parcel.cap i) p = true)
    (ho : u.outer M i p a.hl (d.parcel.cap i) = true)
    (hj : (if Docket.needed k i 0 then u.g.timed a.gl d.jet 292000000000 else true) = true)
    (hf : (if Docket.needed k i 1 then u.h.timed a.hl d.front 146000000000 else true) = true) :
    Stamped k M i p a b d :=
  ⟨u, by simp [Bundle72.test, hG, hH, hg, hh, ho, hj, hf]⟩

end Iris71.Certificate.Corridor.Auction
