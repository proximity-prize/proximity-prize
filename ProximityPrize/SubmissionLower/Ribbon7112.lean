import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.PriceRules7112
import ProximityPrize.SubmissionLower.RibbonTables
import Mathlib.Analysis.Convex.Mul
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
section
set_option maxHeartbeats 1100000
namespace Iris71.SectionLine
variable {d : ℕ} {a₀ T₀ c₀ D₀ a₁ T₁ c₁ D₁ t : ℚ}

private theorem weighted_pos (ht : 0 ≤ t) (hu : t ≤ 1) (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    0 < (1-t)*c₀+t*c₁ := by
  rcases hu.eq_or_lt with rfl|hlt
  · simpa using h₁
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) h₀) (mul_nonneg ht h₁.le)

private theorem weighted_power {n : ℕ} {m A B u v : ℚ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c₀) (hc' : 0 < c₁)
    (ha : 0 ≤ A) (hp : c₀^n*m ≤ A^n) (h : A*c₁ ≤ B*c₀) :
    (u*c₀+v*c₁)^n*m ≤ (u*A+v*B)^n := by
  have hq := mul_le_mul_of_nonneg_left h hv
  have hle : (u*c₀+v*c₁)*A ≤ c₀*(u*A+v*B) := by linarith only [hq]
  apply le_of_mul_le_mul_left _ (pow_pos hc n)
  calc
    _ = (u*c₀+v*c₁)^n*(c₀^n*m) := by ring
    _ ≤ (u*c₀+v*c₁)^n*A^n := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ((u*c₀+v*c₁)*A)^n := (mul_pow ..).symm
    _ ≤ (c₀*(u*A+v*B))^n := pow_le_pow_left₀ (by positivity) hle _
    _ = _ := mul_pow ..

theorem mix (hd : GoodDim d) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h₀ : SectionLine d a₀ T₀ c₀) (h₁ : SectionLine d a₁ T₁ c₁) :
    SectionLine d ((1-t)*a₀+t*a₁) ((1-t)*T₀+t*T₁) ((1-t)*c₀+t*c₁) := by
  refine ⟨weighted_pos ht hu h₀.1 h₁.1,?_⟩
  intro x y g hx hy hg hsq
  obtain ⟨hp,ha⟩ := h₀.2 x y g hx hy hg hsq
  obtain ⟨hq,hb⟩ := h₁.2 x y g hx hy hg hsq
  have hw : 0 ≤ 1-t := sub_nonneg.mpr hu
  rw [show ((1-t)*a₀+t*a₁)*x-((1-t)*T₀+t*T₁)*g =
    (1-t)*(a₀*x-T₀*g)+t*(a₁*x-T₁*g) by ring]
  refine ⟨?_,add_nonneg (mul_nonneg hw ha) (mul_nonneg ht hb)⟩
  rcases le_total ((a₀*x-T₀*g)*c₁) ((a₁*x-T₁*g)*c₀) with h|h
  · exact weighted_power hw ht h₀.1 h₁.1 ha hp h
  rw [add_comm ((1-t)*c₀),add_comm ((1-t)*(a₀*x-T₀*g))]
  exact weighted_power ht hw h₁.1 h₀.1 hb hq h

private theorem weighted_agm {η a c D C B : ℚ} (hd : GoodDim d)
    (hη : 0 < η) (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (hB : 0 ≤ B)
    (hf : η*D^d ≤ a*c^(d-1)) :
    (d:ℚ)*η*C*B^(d-1)*D ≤ a*C^d + ((d:ℚ)-1)*η*B^d*c := by
  have h := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ (η*B^d)^(d-1)*C^d by positivity)
  have hpow : (η*C*B^(d-1)*D)^d ≤ a*C^d * (η*B^d*c)^(d-1) := by
    rcases hd with rfl|rfl <;> norm_num at h ⊢ <;> linarith only [h]
  have q := hd.agm (by positivity) (by positivity) hpow
  linarith only [q]

theorem fit (hd : GoodDim d) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h₀ : SectionLine d a₀ T₀ c₀) (h₁ : SectionLine d a₁ T₁ c₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hf₀ : (672*103/69200:ℚ)*D₀^d ≤ a₀*c₀^(d-1))
    (hf₁ : (672*103/69200:ℚ)*D₁^d ≤ a₁*c₁^(d-1)) :
    (672*103/69200:ℚ)*((1-t)*D₀+t*D₁)^d ≤
      ((1-t)*a₀+t*a₁)*((1-t)*c₀+t*c₁)^(d-1) := by
  let C := (1-t)*c₀+t*c₁
  let B := (1-t)*D₀+t*D₁
  have hC : 0 < C := weighted_pos ht hu h₀.1 h₁.1
  have hw : 0 ≤ 1-t := sub_nonneg.mpr hu
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hw hD₀) (mul_nonneg ht hD₁)
  have p := mul_le_mul_of_nonneg_left (weighted_agm hd (by norm_num) ha₀ h₀.1 hC hB hf₀) hw
  have q := mul_le_mul_of_nonneg_left (weighted_agm hd (by norm_num) ha₁ h₁.1 hC hB hf₁) ht
  apply le_of_mul_le_mul_left _ hC
  have hdB : B^(d-1)*B = B^d := by
    rw [←pow_succ,Nat.sub_add_cancel (by rcases hd with rfl|rfl <;> decide)]
  have hdC : C^(d-1)*C = C^d := by
    rw [←pow_succ,Nat.sub_add_cancel (by rcases hd with rfl|rfl <;> decide)]
  have htB := congrArg (fun b => (d:ℚ)*(672*103/69200:ℚ)*C*b) hdB
  have htC := congrArg (fun c => ((1-t)*a₀+t*a₁)*c) hdC
  dsimp only [B,C] at p q htB htC ⊢
  linarith only [p,q,htB,htC]

end Iris71.SectionLine
end
section
set_option maxHeartbeats 1000000
namespace Iris71.SectionAt
variable {d : ℕ} {a T c D R v z r : ℚ}

private theorem power_midpoint (hd : GoodDim d) {w h : ℚ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (max 0 (w-h))^d + (d:ℚ)*(2*h)*w^(d-1) ≤ (w+h)^d := by
  rcases le_total h w with hle|hle
  · rw [max_eq_right (sub_nonneg.mpr hle)]
    rcases hd with rfl|rfl
    · norm_num
      linarith only [show 0 ≤ h^3 by positivity]
    · norm_num
      linarith only [show 0 ≤ w*h^3 by positivity]
  rw [max_eq_left (sub_nonpos.mpr hle)]
  rcases hd with rfl|rfl
  · norm_num
    linarith only [show 0 ≤ w^3 by positivity,show 0 ≤ h^3 by positivity,
      show 0 ≤ (h-w)*h*w from mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) hh) hw]
  · norm_num
    linarith only [show 0 ≤ (h-w)^4 by positivity,show 0 ≤ h^3*w by positivity]

private theorem line_midpoint (hc : SectionLine d a T c) (hT : 0 < T) {x y t : ℚ}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hp : (max 0 (v-z-a*(t-x)))^2 ≤ T^2*x*(x-y)) :
    0 ≤ a*t-(v-z) ∧ c^(d-1)*(x*y^(d-2)) ≤ (a*t-(v-z))^(d-1) := by
  let g := (max 0 (v-z-a*(t-x)))/T
  have hg : 0 ≤ g := div_nonneg (le_max_left ..) hT.le
  have hsq : g^2 ≤ x*(x-y) := by
    rw [show g=max 0 (v-z-a*(t-x))/T from rfl,div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hT)).mpr
    linarith only [hp]
  obtain ⟨hb,hn⟩ := hc.2 x y g hx hy hg hsq
  have hu : a*x-T*g ≤ a*t-(v-z) := by
    rw [show T*g=max 0 (v-z-a*(t-x)) from mul_div_cancel₀ _ hT.ne']
    linarith only [le_max_right (0:ℚ) (v-z-a*(t-x))]
  exact ⟨hn.trans hu,hb.trans (pow_le_pow_left₀ hn hu _)⟩

private theorem area_midpoint (h : SectionAt d R v z a T) (hd : GoodDim d)
    (ha : 0 < a) (hT : 0 < T) (hc : SectionLine d a T c) :
    a*c^(d-1)*R ≤ (672*103/69200:ℚ)*(max 0 ((1345/1344)*a-(v-z)))^d := by
  obtain ⟨L,h₀,h₁,hstep⟩ := h
  let t (i : ℕ) : ℚ := 1-(i:ℚ)/672
  let u (i : ℕ) := max 0 (a*t i-(v-z)+a/1344)
  have hpos : 0 < a*c^(d-1) := mul_pos ha (pow_pos hc.1 _)
  have next (i : ℕ) : u (i+1) = max 0 (a*t i-(v-z)-a/1344) := by
    unfold u t
    congr 1
    push_cast
    ring
  have bound (i : ℕ) (hi : i ≤ 672) :
      a*c^(d-1)*L i ≤ (672*103/69200:ℚ)*(u i)^d := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [h₁,mul_zero]
      exact mul_nonneg (by norm_num) (pow_nonneg (le_max_left ..) _)
    | of_succ i hi ih =>
      rw [next] at ih
      rcases hstep i hi with hl|⟨x,y,hx,_,hy,hl,hp⟩
      · refine (mul_le_mul_of_nonneg_left hl hpos.le).trans (ih.trans ?_)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (le_max_left ..)
          (max_le_max le_rfl (by linarith only [ha])) _
      obtain ⟨hw,hb⟩ := line_midpoint (t:=t i) hc hT hx hy hp
      unfold u
      rw [max_eq_right (add_nonneg hw (show 0 ≤ a/1344 by positivity))]
      have h₁ := mul_le_mul_of_nonneg_left hl hpos.le
      have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ a*(d:ℚ) by positivity)
      have h₃ := power_midpoint hd hw (show 0 ≤ a/1344 by positivity)
      linarith only [ih,h₁,h₂,h₃]
  have hu : u 0 = max 0 ((1345/1344)*a-(v-z)) := by
    unfold u t
    congr 1
    push_cast
    ring
  have hfin := bound 0 (by decide)
  rwa [h₀,hu] at hfin

theorem midpoint_le (h : SectionAt d R v z a T) (hd : GoodDim d)
    (ha : 0 < a) (hT : 0 < T) (hD : 0 ≤ D) (hc : SectionLine d a T c)
    (fit : (672*103/69200:ℚ)*D^d ≤ a*c^(d-1)) (hr : 0 ≤ r)
    (ht : r^d ≤ R) (hR : 0 < R) : v ≤ z + (1345/1344)*a - D*r := by
  have n : d ≠ 0 := by rcases hd with rfl|rfl <;> decide
  have b := area_midpoint h hd ha hT hc
  have hu : 0 < (1345/1344)*a-(v-z) := by
    by_contra! h'
    rw [max_eq_left h',zero_pow n,mul_zero] at b
    exact (not_lt_of_ge b) (mul_pos (mul_pos ha (pow_pos hc.1 _)) hR)
  rw [max_eq_right hu.le] at b
  have hv : D*r ≤ (1345/1344)*a-(v-z) := by
    apply le_of_pow_le_pow_left₀ n hu.le
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < 672*103/69200 by norm_num)
    rw [mul_pow,←mul_assoc]
    exact (mul_le_mul fit ht (pow_nonneg hr _) (mul_pos ha (pow_pos hc.1 _)).le).trans b
  linarith only [hv]

theorem midpoint (h : SectionAt d R v z a T) (hd : GoodDim d)
    (ha : 0 < a) (hT : 0 < T) (hD : 0 ≤ D) (hc : SectionLine d a T c)
    (fit : (672*103/69200:ℚ)*D^d ≤ a*c^(d-1)) (hr : 0 ≤ r)
    (ht : r^d < R) : v ≤ z + (1345/1344)*a - D*r :=
  h.midpoint_le hd ha hT hD hc fit hr ht.le ((pow_nonneg hr _).trans_lt ht)
end Iris71.SectionAt
end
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
  decide (0 < r.T ∧ 0 < p.k ∧ p.α ≤ (d+1)*p.β ∧
    r.T*(S^2+p.k^2) ≤ 2*p.k*(r.a+p.α)*S)

def lhs (d : ℕ) := if d=2 then 4 else 3
def rhs (d : ℕ) := if d=2 then 1 else 0

def testPower (d : ℕ) (r : Ray) (p : Plane) (j g v e : ℕ) : Bool :=
  let xi := 2*p.k*(r.a+p.α)*S-r.T*(S^2+p.k^2)
  let eta := 2*p.k*p.β*S
  let num := (r.z+r.a+p.β+e)*(3*S)+p.α*lhs d*g-(v*(3*S)+p.α*rhs d*S)
  decide ((2*p.k*num)^(d+2)*d^d*S^4*N ≤
    (d+2)^(d+2)*xi*eta*r.T^d*j*(S*(3*S))^(d+2))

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

def check (m : Env) (r : Bool → Ray) (l w : ℕ) : Output :=
  let j := fun b : Bool => if b then right w else l
  let p := piece m.d w r
  let g := point w
  let u := root w
  let «X» := fun i b => width w i b+B
  let R : Table := fun _ b => j b*S/N
  let «Y» : Table := fun i b => g i b*u i b/W
  let «Z» : Table := fun i b => g i b*u i b^2/W^2
  let U := tax «X» B «Z» R (fun _ _ => 0)
  let V := tax «X» (m.δ+B) «Y» «Z» U
  let H := tax «X» (m.s+B) g «Y» V
  let y := fun i b => T₀ + max (width w i b) (up (200*S*(S+H i b-g i b)) (m.v*m.s))
  let e := fun b => correction m.d (p false) (p true) (g false b) (g true b)
  let test := decide (l < right w ∧ right w ≤ N) && forBoth fun i =>
    testPlane m.d (r i) (p i) && forBoth fun b =>
      decide (m.s ≤ width w i b ∧ 0 < g i b ∧ 0 < u i b ∧
        g i b*u i b^3*N ≤ j b*S*W^3) && testPower m.d (r i) (p i) (j b) (g i b) (y i b) (e b)
  let cost := fun i => (right w-l+1)*y i false+(right w-l-1)*y i true
  ⟨test,cost false,cost true⟩

def cascade (m : Env) (r : Bool → Ray) (h : ℕ) : ℕ → List ℕ → Output
  | l,[] => ⟨decide (l=h),0,0⟩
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
  unfold testPlane at h
  obtain ⟨hT,hk,h₁,h₂⟩ := of_decide_eq_true h
  refine ⟨hd,val_pos hk,val_pos hT,val_nn _,val_nn _,?_,?_⟩
  · unfold val
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ sp.le
    exact_mod_cast h₁
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h₂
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
  have h₁ := (of_decide_eq_true (show decide _ = true from h)).2.2.2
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

theorem testPower.sound (hd : n=2 ∨ n=3) (hp : testPlane n r u = true)
    (h : testPower n r u j g v e = true) :
    Income n (val r.a) (val r.T) (val r.z) (val u.k) (val u.α) (val u.β)
      (rank j) (val g) (val v-val e) := by
  have h' : (2*u.k*widthNum n r u g v e)^(n+2)*n^n*S^4*N ≤
      (n+2)^(n+2)*Xn r u*Yn u*r.T^n*j*(S*(3*S))^(n+2) := of_decide_eq_true h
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

theorem check.sound {m : Env} {l w : ℕ} {r : Bool → Ray}
    (hs : 0 < m.s) (hd : 0 < m.δ) (hv : 0 < m.v) (hn : m.d=2 ∨ m.d=3)
    (h : (check m r l w).accept = true)
    (t u : Blend) {z a T : ℚ}
    (hz : z ≤ t.side (front r)) (ha : a ≤ t.side (price r)) (hT : T ≤ t.side (speed r)) :
    l < right w ∧ right w ≤ N ∧
    Admits m m.d z a T (mixRank l (right w) u) (mix t u (values (total m l w))) := by
  simp only [check,Bool.and_eq_true,forBoth_iff,decide_eq_true_eq] at h
  let j : Bool → ℕ := fun b => if b then right w else l
  let k := piece m.d w r
  let G := point w
  let g := values G
  let R := fun b => rank (j b)
  let C := fun b => val (correction m.d (k false) (k true) (G false b) (G true b))
  let D := values (total m l w)
  have h₁ (i) := (h.2 i).1
  have h₂ (i b) := ((h.2 i).2 b).1
  have h₃ (i b) := ((h.2 i).2 b).2
  obtain ⟨«X»,U,V,H,hc⟩ := totalClock (j:=j) (x:=width w) (g:=G) (w:=root w) hs hv h₂
  have hw : Span m.d R g D (front r) (price r) (speed r)
      (fun i => val (k i).k) (fun i => val (k i).α) (fun i => val (k i).β) C := by
    refine ⟨fun i => testPlane.sound hn (h₁ i),?_,fun _ => val_nn _,?_⟩
    · exact fun i b => testPower.sound hn (h₁ i) (h₃ i b)
    exact fun b => diff_bound m.d (k false) (k true) (G false b) (G true b)
  refine ⟨h.1.1,h.1.2,mix t u g,?_,fun m' hx ht => hw.bound t u hz ha hT m' hx ht⟩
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
    simp [cascade] at ok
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
    change 2*segment l (right w) f ≤ (check m r l w).cost t at hw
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


section
variable {a T c u D : ℚ}

private theorem quadratic_line (ha : 0 < a) (hT : 0 < T) (hc : 0 < c)
    (h : c^2 + T^2 ≤ a^2) : SectionLine 3 a T c := by
  refine ⟨hc,?_⟩
  intro x y g hx hy hg hw
  have he : 0 ≤ a^2-T^2 := by linarith only [h,sq_nonneg c]
  have ht : T ≤ a := by nlinarith only [he,ha,hT]
  have hl : g ≤ x := by nlinarith only [hw,mul_nonneg hx.le hy,hx,hg]
  have hb := mul_le_mul ht hl hg ha.le
  refine ⟨?_,sub_nonneg.mpr hb⟩
  change c^2*(x*y^1) ≤ (a*x-T*g)^2
  rw [pow_one]
  have hc' := mul_le_mul_of_nonneg_right h (mul_nonneg hx.le hy)
  have hw' := mul_le_mul_of_nonneg_left hw he
  linarith only [hc',hw',sq_nonneg (a*g-T*x)]

private theorem cubic_line (hT : 0 < T) (hD : 0 < D)
    (h : AffineFit 3 a T u c D) : SectionLine 4 a T D := by
  refine ⟨hD,?_⟩
  intro x y g hx hy hg hw
  have hu := h.pos
  have hu' : 0 ≤ 1-u^2 := by nlinarith only [hu,h.small]
  have hl : T*(3+u^2) ≤ 4*u*a := by
    have h' := h.line
    norm_num at h'
    linarith only [h']
  have hp : 4*u*D ≤ 3*T*c := by
    have h' := h.slope
    norm_num at h'
    linarith only [h']
  let x₀ := (1-u^2)*x
  have hX : 0 ≤ x₀ := mul_nonneg hu' hx.le
  have hline : T*(x₀+2*y) ≤ 4*u*(a*x-T*g) := by
    have h₁ := mul_le_mul_of_nonneg_right hl hx.le
    have h₂ : 2*u*g ≤ x+x*u^2-y := by
      apply le_of_mul_le_mul_left _ hx
      linarith only [hw,sq_nonneg (g-x*u)]
    unfold x₀
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hT.le]
  have hpos : 0 ≤ T*(x₀+2*y) := by positivity
  refine ⟨?_,nonneg_of_mul_nonneg_right (hpos.trans hline) (by positivity)⟩
  change D^3*(x*y^2) ≤ (a*x-T*g)^3
  apply le_of_mul_le_mul_left _ (show 0 < (4*u)^3 by positivity)
  calc
    _ = (4*u*D)^3 * (x*y^2) := by ring
    _ ≤ (3*T*c)^3 * (x*y^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (by positivity)
    _ = (3*T)^3 * (c^3*x*y^2) := by ring
    _ ≤ (3*T)^3 * (x₀*y^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.power hx.le) (sq_nonneg _)) (by positivity)
    _ ≤ (T*(x₀+2*y))^3 := by
      have hc : 27*x₀*y^2 ≤ (x₀+2*y)^3 := by
        linarith only [mul_nonneg (sq_nonneg (x₀-y)) (show 0 ≤ x₀+8*y by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ T^3 by positivity)]
    _ ≤ (4*u*(a*x-T*g))^3 := pow_le_pow_left₀ hpos hline _
    _ = _ := by ring

private theorem section_mono {d : ℕ} {R v z z' a' T' : ℚ} (h : SectionAt d R v z a T)
    (hz : z ≤ z') (ha : a ≤ a') (hT : 0 < T) (ht : T ≤ T') :
    SectionAt d R v z' a' T' := by
  obtain ⟨L,h₀,h₁,hs⟩ := h
  refine ⟨L,h₀,h₁,?_⟩
  intro i hi
  rcases hs i hi with he|⟨x,y,hx,hx',hy,hl,hw⟩
  · exact Or.inl he
  refine Or.inr ⟨x,y,hx,hx',hy,hl,?_⟩
  have hr := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hw)
    (show 0 < T^2*x by positivity)
  have hx₀ := sub_nonneg.mpr hx'
  calc
    _ ≤ (max 0 (v-z-a*((1-(i:ℚ)/672)-x)))^2 := by gcongr
    _ ≤ T^2*x*(x-y) := hw
    _ ≤ _ := by gcongr

end

def Window.lineC (f : Window) (d : ℕ) := if d=3 then f.c else f.u/10000000000

def Window.sampled (f : Window) (d : ℕ) (r : Ray) :=
  let C := f.lineC d
  decide (0 < C ∧ C ≤ r.a ∧ f.D ≤ r.a ∧ 672*103*f.D^d ≤ 69200*r.a*C^(d-1)) &&
  (if d=3 then decide (C^2+r.T^2 ≤ r.a^2)
   else affineOK 3 S r.a r.T (f.u%10000000000) f.c C)

theorem Window.sampled_sound {f : Window} {ray : Ray} {d : ℕ} (hd : GoodDim d)
    (ht : 0 < ray.T) (hf : f.sampled d ray = true) :
    0 < val ray.a ∧ val f.D ≤ val ray.a ∧
    SectionLine d (val ray.a) (val ray.T) (val (f.lineC d)) ∧
    (672*103/69200:ℚ)*(val f.D)^d ≤ val ray.a*(val (f.lineC d))^(d-1) := by
  simp only [sampled,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨hc,hb,hh,hh'⟩,hl⟩ := hf
  have ha := val_pos (hc.trans_le hb)
  refine ⟨ha,val_mono hh,?_,?_⟩
  · rcases hd with rfl|rfl
    · simp only [if_true,decide_eq_true_eq] at hl
      apply quadratic_line ha (val_pos ht) (val_pos hc)
      unfold val
      rw [div_pow,div_pow,div_pow,← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast hl
    · simp only [show ¬(4:ℕ)=3 by decide,if_false] at hl
      exact cubic_line (val_pos ht) (val_pos hc) (affineOK.sound (.inl rfl) sn hl)
  have h₁ : 1 ≤ d := by rcases hd with rfl|rfl <;> decide
  have hS := sp
  unfold val
  rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,← pow_succ' (S:ℚ),
      Nat.sub_add_cancel h₁,← div_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hS.le _)
  rw [div_le_iff₀ (by norm_num),mul_comm _ (69200:ℚ),← mul_assoc]
  exact_mod_cast hh'

def raised (a : ℕ) := up (1345*a) 1344

theorem raised_le (a : ℕ) : (1345/1344:ℚ)*val a ≤ val (raised a) := by
  have he := bound_up (a:=1345*a) (b:=1344) (by decide)
  push_cast at he
  unfold raised val
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ sp.le
  linarith only [he]

/-- Codes through N keep the original affine and endpoint bounds. -/
def Window.stop (f : Window) := if N < f.cut then f.cut-(N+1) else f.cut
def Window.sliced (f : Window) := if N < f.cut then f.stop else 0
def Window.billed (f : Window) (r : Ray) := if N < f.cut then raised r.a else r.a

def Window.audit (f : Window) (d : ℕ) (r : Ray) (P : ℕ → ℕ) :=
  decide (0 < r.T ∧ f.stop ≤ N) &&
  (if N < f.cut then f.sampled d r else affineOK d S r.a r.T f.u f.c f.D) &&
  (decide (f.stop=N) || endOK d S r.a r.T (cell P f.stop))

def Window.bill (f : Window) (r : Ray) (R P : ℕ → ℕ) (l h : ℕ) :=
  let m := min h (max l f.stop)
  affineCost S r.z (f.billed r) f.D (diff R l m) l m + endCost S r.z r.T (diff P m h) m h

def Window.width (f : Window) (r : Ray) (R P : ℕ → ℕ) (i : ℕ) :=
  if i < f.stop then val r.z + val (f.billed r) - val f.D * val (cell R i)
  else val r.z + val r.T * val (cell P i)

def SectionMajor (d : ℕ) (r : Ray) (ρ w : ℚ) : Prop :=
  ∃ c D : ℚ, 0 < val r.a ∧ 0 ≤ D ∧ SectionLine d (val r.a) (val r.T) c ∧
    (672*103/69200:ℚ)*D^d ≤ val r.a*c^(d-1) ∧
    val r.z+(1345/1344)*val r.a-D*ρ ≤ w

variable {l h : ℕ} {R P : ℕ → ℕ} {ray : Ray} {f : Window}

theorem Window.valid (hd : GoodDim d) (hr : Roots N S d R P)
    (hf : f.audit d ray P = true) (i : ℕ) (hi : i < N) :
    0 ≤ f.width ray R P i ∧
    (if i < f.sliced then SectionMajor d ray (val (cell R i)) (f.width ray R P i)
      else Major d ray i (f.width ray R P i)) := by
  simp only [audit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨ht,hm⟩,ha⟩,he⟩ := hf
  have ht' := val_pos ht
  by_cases hs : i < f.stop
  · rw [width,if_pos hs]
    by_cases hn : N < f.cut
    · rw [if_pos hn] at ha
      rw [billed,if_pos hn,sliced,if_pos hn,if_pos hs]
      obtain ⟨h₁,h₂,h₃,h₄⟩ := sampled_sound hd ht ha
      have hh := (mul_le_of_le_one_right (val_nn f.D) (hr.rle hi)).trans h₂
      have hq := raised_le ray.a
      refine ⟨?_,val (f.lineC d),val f.D,h₁,val_nn _,h₃,h₄,?_⟩
      · change val f.D * val (cell R i) ≤ val ray.a at hh
        linarith only [val_nn ray.z,h₁,hh,hq]
      exact sub_le_sub (add_le_add le_rfl hq) le_rfl
    rw [if_neg hn] at ha
    rw [billed,if_neg hn,sliced,if_neg hn,if_neg (Nat.not_lt_zero i)]
    have fit := affineOK.sound hd sn ha
    have h₁ := fit.tangent (rat_nonneg _ _) (hr.root i hi).2
    have h₂ := (mul_le_of_le_one_right fit.nonneg (hr.rle hi)).trans fit.bound
    have hz := add_nonneg (val_nn ray.z) (sub_nonneg.mpr h₂)
    rw [add_sub_assoc]
    exact ⟨hz,hz,fun hR m => m.height hd ht' hR h₁⟩
  have hl := le_of_not_gt hs
  have hc := hl.trans_lt hi
  have hw : f.sliced ≤ i := by unfold sliced;split <;> omega
  rw [width,if_neg hs,if_neg (not_lt.mpr hw)]
  have hf := endOK.sound hd sn (he.resolve_left (ne_of_lt hc))
  have hg := hf.mono hd ht' (hr.ppos hc) (hr.ple hc) (hr.ppos hi) (hr.antiP hl hi)
  have h₁ := hg.tangent hd (hr.ppos hi) (hr.ple hi) (hr.endpoint i hi).2.2
  have hz := add_nonneg (val_nn ray.z) (mul_nonneg ht'.le (val_nn (cell P i)))
  exact ⟨hz,hz,fun hR m => m.height hd ht' hR h₁⟩

private theorem section_pair {R v z a T ρ : ℚ} {r : Bool → Ray} {y : Bool → ℚ}
    (hd : GoodDim d) (hT : 0 < T) (h : SectionAt d R v z a T) (t : Blend)
    (hz : z ≤ t.side (front r)) (ha : a ≤ t.side (price r)) (ht : T ≤ t.side (speed r))
    (hr : 0 ≤ ρ) (hp : ρ^d < R) (hy : ∀ b, SectionMajor d (r b) ρ (y b)) :
    v ≤ t.side y := by
  obtain ⟨c₀,D₀,ha₀,hd₀,hl₀,hf₀,hw₀⟩ := hy false
  obtain ⟨c₁,D₁,ha₁,hd₁,hl₁,hf₁,hw₁⟩ := hy true
  have pos : 0 < t.side (price r) := by
    have hs := t.mono (min_le_left (val (r false).a) (val (r true).a)) (min_le_right (val (r false).a) (val (r true).a))
    rw [t.const] at hs
    exact (lt_min ha₀ ha₁).trans_le hs
  have hn := t.mono hd₀ hd₁
  rw [t.const] at hn
  have h₁ := SectionLine.mix hd t.lo t.hi hl₀ hl₁
  have h₂ := SectionLine.fit hd t.lo t.hi hl₀ hl₁ ha₀ ha₁ hd₀ hd₁ hf₀ hf₁
  have ub := (section_mono h hz ha hT ht).midpoint hd pos (hT.trans_le ht) hn h₁ h₂ hr hp
  apply ub.trans
  apply le_trans _ (t.mono hw₀ hw₁)
  simp only [front,price,Blend.side,Blend.atQ]
  exact le_of_eq (by ring)

theorem Window.integral (hr : Roots N S d R P) (f : Window) (r : Ray)
    (hl : l ≤ h) (hh : h ≤ N) :
    segment l h (f.width r R P) ≤ val (f.bill r R P l h) := by
  let m := min h (max l f.stop)
  have h₁ : l ≤ m := le_min hl (le_max_left ..)
  have h₂ : m ≤ h := min_le_left ..
  have hL : segment l m (f.width r R P) ≤
      val (affineCost S r.z (f.billed r) f.D (diff R l m) l m) := by
    rw [segment_eq (g:=fun i => (val r.z+val (f.billed r)) - val f.D*rat S (cell R i)) h₁
       (fun i hi hi' => by rw [Window.width,if_pos (show i < f.stop by unfold m at hi'; omega)];rfl)]
    rw [segment_sub,segment_const,segment_mul,segment_cells S hr.rp h₁ (h₂.trans hh)]
    exact affineCost.sound sn h₁
  have hR : segment m h (f.width r R P) ≤
      val (endCost S r.z r.T (diff P m h) m h) := by
    rw [segment_eq (g:=fun i => val r.z + val r.T*rat S (cell P i)) h₂
       (fun i hi hi' => by rw [Window.width,if_neg (show ¬i < f.stop by unfold m at hi; omega)];rfl)]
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
    (sections : ∀ k < L.n, 0 < L.R k → SectionAt d (L.R k) (L.level k) z a T)
    (joint : (u false).sliced = (u true).sliced)
    (hu : ∀ b, (u b).audit d (r b) P = true) (hl : l ≤ j) (hj : j ≤ N) :
    segment l j (L.density N) ≤ t.side fun b => val ((u b).bill (r b) R P l j) := by
  let w := fun b i => (u b).width (r b) R P i
  have hc : segment l j (L.density N) ≤ segment l j (fun i => t.atQ (w false i) (w true i)) := by
    apply segment_le hl
    intro i _ hi
    have hy (b : Bool) := Window.valid hd hr (hu b) i (hi.trans_le hj)
    apply L.density_le
    have hn := t.mono (hy false).1 (hy true).1
    rw [t.const] at hn
    refine ⟨hn,fun k hk hR => ?_⟩
    have shared (b : Bool) : (u b).sliced = (u false).sliced := by
      cases b
      · rfl
      exact joint.symm
    by_cases hs : i < (u false).sliced
    · apply section_pair (r:=r) (y:=fun b => w b i) hd hT
        (sections k hk ((strip_nonneg N i).trans_lt hR)) t hz ha ht
        (val_nn (cell R i)) (((hr.root i (hi.trans_le hj)).2).trans_lt hR)
      intro b
      have h₁ := (hy b).2
      rw [shared b,if_pos hs] at h₁
      exact h₁
    apply moving_pair (r:=r) (y:=fun b => w b i) hd hT
      (h k hk ((strip_nonneg N i).trans_lt hR)) t hz ha ht hR
    intro b
    have h₁ := (hy b).2
    rw [shared b,if_neg hs] at h₁
    exact h₁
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
  decide (c.o ≤ c.l ∧ c.l ≤ c.h ∧ c.h ≤ c.e ∧ c.e ≤ c.f ∧ c.f ≤ N ∧
    (0 < m.v ∨ c.l=c.h) ∧ (c.fans false).sliced = (c.fans true).sliced) &&
    forBoth (fun b => (c.fans b).audit (m.d+1) (c.rays b) P) &&
    cost.accept && decide (2*c.overhead R P A false+cost.left < 2*N*M ∧
      2*c.overhead R P A true+cost.right < 2*N*M)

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
    (sections : ∀ k < L.n, 0 < L.R k → SectionAt (m.d+1) (L.R k) (L.level k) z a T)
    (hi : 0 < m.v → ∀ i < N, ∀ w, Admits m m.d z a T (rank i) w → L.density N i ≤ w) : False := by
  simp only [cert,Bool.and_eq_true,forBoth_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ho,hl,hh,he,hf,hv,joint⟩,hok⟩,hc⟩,hA,hB⟩ := ok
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
  have h₂ := moving_free hdim hT H t hz ha ht hr sections joint hok ho (by omega)
  have h₃ := moving_free hdim hT H t hz ha ht hr sections joint hok hh (by omega)
  have h₄ := hx.segment he hf
  have h₅ := moving_free hdim hT H t hz ha ht hr sections joint hok hf le_rfl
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
  have hu := of_decide_eq_true (allN_eq.mp h _ hj)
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
  refine ⟨allN_eq.mpr (fun i hi => decide_eq_true (by rw [stretch_next A h hi];omega)),nn,?_⟩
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
  decide (z ≤ (c.rays true).z) &&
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
    simp only [Card.charge,Bool.and_eq_true,decide_eq_true_eq] at h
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
  decide (edge p (size p) = n) &&
  allN (size p) (fun i =>
    let l := edge p i
    let r := edge p (i+1)
    decide (l = r) || (decide (l < r ∧ r ≤ n) && test l r (kind p i) (fee p i))) &&
  decide (sumN (size p)
    (fun i => cost (edge p i) (edge p (i+1)) (kind p i) (fee p i)) < n*m)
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
  simp only [invoice,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at h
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
  by_cases ht₀ : t = 0
  · rw [ite_eq_left ht₀]
    exact hX.segment hlr.le hr
  rw [ite_eq_right ht₀] at ht ⊢
  by_cases ht₂ : t ≤ 2
  · rw [ite_eq_left ht₂] at ht ⊢
    obtain ⟨h₁,h₂⟩ := H.pre_segment hM F (rat_nonneg _ _) hz hlr hr (preOK.sound hS ht)
    by_cases ht₁ : t = 1
    · rw [ite_eq_left ht₁]
      rw [← rat_add] at h₁
      exact h₁.trans (endCost.sound hS hlr.le)
    rw [ite_eq_right ht₁]
    apply h₂.trans_eq
    rw [← rat_add]
    unfold rat
    rw [Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
  rw [ite_eq_right ht₂] at ht ⊢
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
  · intro k hk hr₀
    rw [hd]
    exact section_mono (h.sectionAt rate hJ hw k hk hr₀) hz'.le le_rfl rate.scale le_rfl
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
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dG0 : DualRate := ⟨1000000000000000000000,4061646363971945367294,2156280545857391139494,2300426581411732414946,23168789,10328497009004204,22587668,5981749139843208,1069589422407794015310,196025504168853739954,424589783367142790636,1000⟩
theorem okG0 : dG0.Valid mG0 100000000 (109/100) := by
  constructor <;> norm_num [dG0,mG0,rat]
def mH0 : Motion :=
  ⟨4,(15959/1000),(179983597752/1332089297027),(88024/28896),(478726372754028/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dH0 : DualRate := ⟨1000000000000000000000,3046234772978959025470,2156280545857391139494,2300426581411732414946,30891719,7746372756753153,30116891,4486311854882406,1069589422407794015310,261367338891804986606,996470338668761958221,1000⟩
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
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dG1 : DualRate := ⟨1000000000000000000000,4061646363971945367294,2212352757558050160917,2356254979332347686669,23203466,10343955949762820,22587668,5981749139843208,1065044880967867828802,201122977959822741902,458581862446623207292,1000⟩
theorem okG1 : dG1.Valid mG1 100000000 (109/100) := by
  constructor <;> norm_num [dG1,mG1,rat]
def mH1 : Motion :=
  ⟨4,(8187/500),(179983597752/1332089297027),(88024/28896),(491175238265208/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dH1 : DualRate := ⟨1000000000000000000000,3046234772978959025470,2212352757558050160917,2356254979332347686669,30937955,7757966962322115,30116891,4486311854882406,1065044880967867828802,268163970613096989202,1076246395180927219166,1000⟩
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
  ⟨3,(3511/200),(179983597752/1332089297027),(88024/21672),(78990301463409/33302232425675),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dG2 : DualRate := ⟨1000000000000000000000,4061646363971945367294,2371922111819443665256,2515197382844478015316,23293662,10384164722280897,22587668,5981749139843208,1060404711567502265177,215629282892676696842,565138659345063893521,1000⟩
theorem okG2 : dG2.Valid mG2 100000000 (109/100) := by
  constructor <;> norm_num [dG2,mG2,rat]
def mH2 : Motion :=
  ⟨4,(3511/200),(179983597752/1332089297027),(88024/28896),(105320401951212/33302232425675),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dH2 : DualRate := ⟨1000000000000000000000,3046234772978959025470,2371922111819443665256,2515197382844478015316,31058216,7788123541710673,30116891,4486311854882406,1060404711567502265177,287505710523568929122,1326324686398389775773,1000⟩
theorem okH2 : dH2.Valid mH2 100000000 (109/100) := by
  constructor <;> norm_num [dH2,mH2,rat]
def highBill2 : Terms (17555/1000) where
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
  ⟨3,(3219/200),(179983597752/1332089297027),(88024/21672),(72420900145461/33302232425675),11,(1280599063616191/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dG3 : DualRate := ⟨1000000000000000000000,4061646363971945367294,2174656017643631204346,2318720675983719392775,23180339,10333645752503031,22587668,5981749139843208,1066247101689301093078,197696001603966473123,438999108311547900270,1000⟩
theorem okG3 : dG3.Valid mG3 100000000 (109/100) := by
  constructor <;> norm_num [dG3,mG3,rat]
def mH3 : Motion :=
  ⟨4,(3219/200),(179983597752/1332089297027),(88024/28896),(96561200193948/33302232425675),11,(1280599063616191/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dH3 : DualRate := ⟨1000000000000000000000,3046234772978959025470,2174656017643631204346,2318720675983719392775,30907118,7750234314377273,30116891,4486311854882406,1066247101689301093078,263594668805288630830,1030287602931392211854,1000⟩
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
  ⟨3,(10751/1000),(179983597752/1332089297027),(88024/21672),(241875457428969/166511162128375),11,(1553570959901679/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dG4 : DualRate := ⟨1000000000000000000000,4061646363971945367294,1452608067454903950166,1601578231279630024432,22525370,10041665008007021,22587668,5981749139843208,1102553584247769459543,132055278859536722743,158728603486371476629,1000⟩
theorem okG4 : dG4.Valid mG4 100000000 (109/100) := by
  constructor <;> norm_num [dG4,mG4,rat]
def mH4 : Motion :=
  ⟨4,(10751/1000),(179983597752/1332089297027),(88024/28896),(322500609905292/166511162128375),11,(1553570959901679/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dH4 : DualRate := ⟨1000000000000000000000,3046234772978959025470,1452608067454903950166,1601578231279630024432,30033827,7531248756005266,30116891,4486311854882406,1102553584247769459543,176073705146048963657,372520374885506949184,1000⟩
theorem okH4 : dH4.Valid mH4 100000000 (109/100) := by
  constructor <;> norm_num [dH4,mH4,rat]
def highBill4 : Terms (10751/1000) where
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

def Bundle72.outerOrig (u : Bundle72) (M : ℕ) (i : Bin) (p : Sheet) (C : DualRate) (xx : ℕ → ℕ) :=
  allN (p.n+1) fun j =>
    let z := p.tick (max 1 j)+1
    decide (p.tick j+1 ≤ z) &&
    chargeOuter C i.gap M z (p.row j).C (u.side (max 1 j-1)) r4 p4 (maxClock i xx) u4 v4

section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace OuterFast
open Iris71.Certificate Iris71.Certificate.Ribbon.Store

private def fNB (x : Nat) (k : Nat → Bool) : Bool :=
  match Nat.add x 1 with
  | 0 => false
  | n + 1 => k n

private def fNN (x : Nat) (k : Nat → Nat) : Nat :=
  match Nat.add x 1 with
  | 0 => 0
  | n + 1 => k n

private theorem fNB_eq (x : Nat) (k : Nat → Bool) : fNB x k = k x := rfl
private theorem fNN_eq (x : Nat) (k : Nat → Nat) : fNN x k = k x := rfl

private theorem nb_add (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nb_sub (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nb_mul (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nb_div (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nb_mod (a b : Nat) : Nat.mod a b = a % b := rfl
private theorem nb_shr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
private theorem nb_pow2 (x : Nat) : x ^ 2 = x * x := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem ble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.ble_eq.mp h
private theorem ble_succ_lt {a b : Nat} (h : Nat.ble (Nat.add a 1) b = true) : a < b := by
  have := Nat.ble_eq.mp h; rw [nb_add] at this; omega
private theorem beq_true_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
private theorem beq_false_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro he; subst he; rw [Nat.beq_refl] at h; exact Bool.noConfusion h
private theorem ble_false_gt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  have hne : ¬(Nat.ble a b = true) := by rw [h]; decide
  rw [Nat.ble_eq] at hne; omega

private def andBle (a b : Nat) (k : Bool) : Bool :=
  match Nat.ble a b with | false => false | true => k

private theorem andBle_true {a b : Nat} {k : Bool} (h : andBle a b k = true) :
    a ≤ b ∧ k = true := by
  unfold andBle at h
  cases hb : Nat.ble a b with
  | false => rw [hb] at h; exact Bool.noConfusion h
  | true => rw [hb] at h; exact ⟨Nat.ble_eq.mp hb, h⟩

private theorem andBle_succ_true {a b : Nat} {k : Bool} (h : andBle (Nat.add a 1) b k = true) :
    a < b ∧ k = true := by
  obtain ⟨hle, hk⟩ := andBle_true h
  rw [nb_add] at hle
  exact ⟨by omega, hk⟩

private theorem c_S2 : (100000000 : Nat) ^ 2 = 10000000000000000 := by decide
private theorem c_S3 : (100000000 : Nat) ^ 3 = 1000000000000000000000000 := by decide
private theorem c_2S : (2 : Nat) * 100000000 = 200000000 := by decide
private theorem c_4S2 : (4 : Nat) * 10000000000000000 = 40000000000000000 := by decide
private theorem c_2T0 : (2 : Nat) * 215000 = 430000 := by decide

private def outerRateFast (C : DualRate) (s W z v T k : Nat) : Bool :=
  andBle 215000 z <|
  andBle (Nat.add v 1) s <|
  andBle 1 T <|
  let T2 := Nat.mul T T
  andBle (Nat.add T2 (Nat.mul k v)) (Nat.mul k s) <|
  Nat.ble (Nat.mul C.second 1000000000000000000000000) (Nat.mul (Nat.mul T2 W) C.d)

private theorem outerRateFast_sound (C : DualRate) (s W z T k : Nat)
    (h : outerRateFast C s W z (z - 215000) T k = true) :
    outerRate C S T₀ s W z T k = true := by
  unfold outerRateFast at h
  obtain ⟨c1, h⟩ := andBle_true h
  obtain ⟨c2, h⟩ := andBle_succ_true h
  obtain ⟨c3, h⟩ := andBle_true h
  obtain ⟨c4, h⟩ := andBle_true h
  have c5 := Nat.ble_eq.mp h
  rw [nb_add, nb_mul, nb_mul, nb_mul] at c4
  rw [nb_mul, nb_mul, nb_mul, nb_mul] at c5
  unfold outerRate
  simp only [Bool.and_eq_true, Nat.ble_eq, nb_add, nb_mul, nb_sub]
  refine ⟨⟨⟨⟨c1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have h2 : z - 215000 < s := c2
    change z - 215000 + 1 ≤ s
    omega
  · omega
  · exact c4
  · change C.second * (100000000 * 100000000 * 100000000) ≤ T * T * W * C.d
    rw [show (100000000 : Nat) * 100000000 * 100000000 = 1000000000000000000000000 from by decide]
    exact c5

private def postBlockCost (k c2T0vS v2 c2vkS k2 c4ks l r fe ul ur vl vr : Nat) : Nat :=
  let m := Nat.sub r l
  let u := Nat.sub ur ul
  let w := Nat.sub vr vl
  let num :=
    Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul (Nat.mul 200000000 fe) (Nat.add (Nat.mul c2T0vS m) (Nat.mul k u)))
      (Nat.mul (Nat.mul m (Nat.add v2 (Nat.mul fe fe))) 10000000000000000))
      (Nat.mul c2vkS u))
      (Nat.mul k2 w))
      (Nat.mul c4ks (Nat.sub (Nat.mul 100000000 u) w))
  let den := Nat.mul 40000000000000000 fe
  Nat.div (Nat.sub (Nat.add num den) 1) den

private theorem postBlockCost_eq (s v k l r fe ul ur vl vr : Nat) :
    postBlockCost k ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
      l r fe ul ur vl vr =
    postCost S T₀ s v k fe (r - l) (ur - ul) (vr - vl) := by
  rw [postBlockCost, postCost, ceiling, quadNum, S, T₀]
  simp only [nb_add, nb_sub, nb_mul, nb_div]
  rw [c_S2, c_2T0, nb_pow2 v, nb_pow2 fe, nb_pow2 k, ← c_2S, ← c_4S2]
  generalize (100000000 : Nat) = S0
  generalize (10000000000000000 : Nat) = S2
  generalize (430000 : Nat) = T2
  generalize (r - l) = m
  generalize (ur - ul) = u
  generalize (vr - vl) = w
  generalize (S0 * u - w) = uw
  have hden : 4 * S2 * fe = 4 * fe * S2 := by ac_rfl
  have h1 : 2 * S0 * fe = 2 * fe * S0 := by ac_rfl
  have h2 : (T2 + v) * S0 * m = (T2 + v) * m * S0 := by ac_rfl
  have h3 : 2 * S0 * v * k * u = 2 * v * k * S0 * u := by ac_rfl
  rw [hden, h1, h2, h3]

private theorem coarseCost_diag_post (s v T k : Nat) (P Xf U V : Nat → Nat) (l fe : Nat) :
    coarseCost S T₀ s v T k P Xf U V l l 3 fe = 0 := by
  rw [coarseCost, if_neg (by decide : (3 : Nat) ≠ 0), if_neg (by decide : ¬(3 ≤ 2))]
  rw [postCost, ceiling, quadNum, diff, diff, S, T₀]
  rw [Nat.sub_self l, Nat.sub_self (U l), Nat.sub_self (V l), c_S2, c_2T0]
  generalize (100000000 : Nat) = S0
  generalize (10000000000000000 : Nat) = S2
  generalize (430000 : Nat) = T2
  have hnum : 2 * fe * S0 * ((T2 + v) * 0 * S0 + k * 0) +
      0 * (v ^ 2 + fe ^ 2) * S2 + 2 * v * k * S0 * 0 +
      k ^ 2 * 0 + 4 * k * s * (S0 * 0 - 0) = 0 := by
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
  rw [hnum, Nat.zero_add]
  cases hd : 4 * fe * S2 with
  | zero => rfl
  | succ d => exact Nat.div_eq_of_lt (Nat.lt_succ_self d)

private def pivotChain (s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks base_l span twoN denP p sh : Nat)
    (R U V : Nat → Nat) (cont : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, l, _, _, acc => cont l acc
  | rem + 1, a1, l, ul, vl, acc =>
    fNB (Nat.add base_l (Nat.div (Nat.mul (Nat.mul span a1) (Nat.add twoN a1)) denP)) fun r =>
    match Nat.beq l r with
    | true =>
      pivotChain s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks base_l span twoN denP p (Nat.add sh 9) R U V cont rem (Nat.add a1 1) r ul vl acc
    | false =>
      andBle (Nat.add l 1) r <|
      andBle r 8192 <|
      fNB (Nat.mod (Nat.shiftRight p sh) 512) fun q0 =>
      andBle 1 q0 <|
      fNB (Nat.sub (R r) (R (Nat.sub r 1))) fun rw =>
      andBle (Nat.add sS2 (Nat.mul k (Nat.mul rw rw))) kvS2 <|
      fNB (U r) fun ur =>
      fNB (V r) fun vr =>
      fNB (Nat.add acc (postBlockCost k c2T0vS v2 c2vkS k2 c4ks l r (Nat.mul 100000 q0) ul ur vl vr)) fun acc1 =>
      pivotChain s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks base_l span twoN denP p (Nat.add sh 9) R U V cont rem (Nat.add a1 1) r ur vr acc1

private def blockOK (s v k pk : Nat) (R : Nat → Nat) (i : Nat) : Bool :=
  let l := Blocks.edge pk i
  let r := Blocks.edge pk (i + 1)
  decide (l = r) || (decide (l < r ∧ r ≤ 8192) && coarseTest S s v k R l r (Blocks.kind pk i) (Blocks.fee pk i))

private def blockCost (s v T k pk : Nat) (P Xf U V : Nat → Nat) (i : Nat) : Nat :=
  coarseCost S T₀ s v T k P Xf U V (Blocks.edge pk i) (Blocks.edge pk (i + 1)) (Blocks.kind pk i) (Blocks.fee pk i)

private theorem postOK_from_le (s v k : Nat) (R : Nat → Nat) (r q0 : Nat)
    (hq : 1 ≤ q0) (hr : 1 ≤ r)
    (hle : Nat.add (s * 10000000000000000) (Nat.mul k (Nat.mul (Nat.sub (R r) (R (Nat.sub r 1))) (Nat.sub (R r) (R (Nat.sub r 1))))) ≤
          (k + v) * 10000000000000000) :
    postOK S s v k (cell R (r - 1)) (100000 * q0) = true := by
  rw [nb_add, nb_mul, nb_mul, nb_sub, nb_sub] at hle
  unfold postOK cell diff S
  have hrr : r - 1 + 1 = r := by omega
  rw [hrr, c_S2, nb_pow2]
  refine decide_eq_true ⟨by omega, ?_⟩
  rw [Nat.add_mul] at hle
  exact hle

private theorem preOK_from_le (s v k : Nat) (R : Nat → Nat) (l : Nat)
    (hle : (k + v) * 10000000000000000 ≤
          Nat.add (s * 10000000000000000) (Nat.mul k (Nat.mul (Nat.sub (R (Nat.add l 1)) (R l)) (Nat.sub (R (Nat.add l 1)) (R l))))) :
    preOK S s v k (cell R l) = true := by
  rw [nb_add, nb_mul, nb_mul, nb_sub, nb_add] at hle
  unfold preOK cell diff S
  rw [c_S2, nb_pow2]
  refine decide_eq_true ?_
  rw [Nat.add_mul] at hle
  exact hle

private theorem pivotChain_sound
    (s v T k base_l span twoN denP pk : Nat) (R P Xf U V : Nat → Nat)
    (cont : Nat → Nat → Bool) :
    ∀ rem idx0 sh0 a0 l ul vl acc,
      (∀ j < rem, Blocks.edge pk (idx0 + j + 1) = base_l + span * (a0 + j) * (twoN + (a0 + j)) / denP) →
      (∀ j < rem, Blocks.kind pk (idx0 + j) = 3) →
      (∀ j < rem, Blocks.fee pk (idx0 + j) = 100000 * ((pk >>> (sh0 + 9 * j)) % 512)) →
      l = Blocks.edge pk idx0 → ul = U l → vl = V l →
      pivotChain s k (s * 10000000000000000) ((k + v) * 10000000000000000)
        ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
        base_l span twoN denP pk sh0 R U V cont rem a0 l ul vl acc = true →
      (∀ j < rem, blockOK s v k pk R (idx0 + j) = true) ∧
      cont (Blocks.edge pk (idx0 + rem)) (acc + ∑ j ∈ Finset.range rem, blockCost s v T k pk P Xf U V (idx0 + j)) = true
  | 0, idx0, sh0, a0, l, ul, vl, acc, _, _, _, hl, _, _, h => by
    rw [pivotChain] at h
    refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    rw [Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.add_zero, ← hl]
    exact h
  | rem + 1, idx0, sh0, a0, l, ul, vl, acc, hE, hK, hF, hl, hul, hvl, h => by
    rw [pivotChain, fNB_eq] at h
    have hr_eq : Nat.add base_l (Nat.div (Nat.mul (Nat.mul span a0) (Nat.add twoN a0)) denP) =
        Blocks.edge pk (idx0 + 1) := by
      have := hE 0 (Nat.zero_lt_succ rem)
      rw [Nat.add_zero, Nat.add_zero] at this
      exact this.symm
    rw [hr_eq] at h
    have hk0 : Blocks.kind pk idx0 = 3 := by
      have := hK 0 (Nat.zero_lt_succ rem); rwa [Nat.add_zero] at this
    have hf0 : Blocks.fee pk idx0 = 100000 * ((pk >>> sh0) % 512) := by
      have := hF 0 (Nat.zero_lt_succ rem); rwa [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at this
    have hE' : ∀ j < rem, Blocks.edge pk ((idx0 + 1) + j + 1) = base_l + span * ((a0 + 1) + j) * (twoN + ((a0 + 1) + j)) / denP := by
      intro j hj
      have := hE (j + 1) (Nat.succ_lt_succ hj)
      rw [show idx0 + (j + 1) + 1 = (idx0 + 1) + j + 1 by omega,
          show a0 + (j + 1) = (a0 + 1) + j by omega] at this
      exact this
    have hK' : ∀ j < rem, Blocks.kind pk ((idx0 + 1) + j) = 3 := by
      intro j hj
      have := hK (j + 1) (Nat.succ_lt_succ hj)
      rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega] at this
      exact this
    have hF' : ∀ j < rem, Blocks.fee pk ((idx0 + 1) + j) = 100000 * ((pk >>> ((sh0 + 9) + 9 * j)) % 512) := by
      intro j hj
      have := hF (j + 1) (Nat.succ_lt_succ hj)
      rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega,
          show sh0 + 9 * (j + 1) = (sh0 + 9) + 9 * j by omega] at this
      exact this
    cases heq : Nat.beq l (Blocks.edge pk (idx0 + 1)) with
    | true =>
      rw [heq] at h
      have hlr : l = Blocks.edge pk (idx0 + 1) := beq_true_eq heq
      have hok0 : blockOK s v k pk R idx0 = true := by
        unfold blockOK; dsimp only
        rw [← hl, decide_eq_true hlr, Bool.true_or]
      have hcost0 : blockCost s v T k pk P Xf U V idx0 = 0 := by
        unfold blockCost
        rw [← hl, ← hlr, hk0]
        exact coarseCost_diag_post s v T k P Xf U V l _
      have ⟨hokR, hcont⟩ := pivotChain_sound s v T k base_l span twoN denP pk R P Xf U V cont
        rem (idx0 + 1) (sh0 + 9) (a0 + 1) (Blocks.edge pk (idx0 + 1)) ul vl acc
        hE' hK' hF' rfl (hlr ▸ hul) (hlr ▸ hvl) h
      refine ⟨?_, ?_⟩
      · intro j hj
        cases j with
        | zero => rw [Nat.add_zero]; exact hok0
        | succ j =>
          rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega]
          exact hokR j (Nat.lt_of_succ_lt_succ hj)
      · rw [Finset.sum_range_succ', Nat.add_zero idx0, hcost0, Nat.add_zero]
        rw [show idx0 + (rem + 1) = (idx0 + 1) + rem by omega]
        have hs : ∑ j ∈ Finset.range rem, blockCost s v T k pk P Xf U V (idx0 + (j + 1)) =
            ∑ j ∈ Finset.range rem, blockCost s v T k pk P Xf U V ((idx0 + 1) + j) :=
          Finset.sum_congr rfl fun j _ => by rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega]
        rw [hs]; exact hcont
    | false =>
      rw [heq] at h
      obtain ⟨hlt', h⟩ := andBle_succ_true h
      obtain ⟨hle', h⟩ := andBle_true h
      rw [fNB_eq] at h
      obtain ⟨hq', h⟩ := andBle_true h
      rw [fNB_eq] at h
      obtain ⟨hok, h⟩ := andBle_true h
      rw [fNB_eq, fNB_eq, fNB_eq] at h
      have hok0 : blockOK s v k pk R idx0 = true := by
        unfold blockOK; dsimp only
        rw [← hl, hk0, hf0, Bool.or_eq_true]; right; rw [Bool.and_eq_true]
        refine ⟨decide_eq_true ⟨hlt', hle'⟩, ?_⟩
        rw [coarseTest, if_neg (by decide : (3 : Nat) ≠ 0), if_neg (by decide : ¬(3 ≤ 2))]
        exact postOK_from_le s v k R (Blocks.edge pk (idx0 + 1)) _ hq' (by omega) hok
      have hcost0 : postBlockCost k ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
          l (Blocks.edge pk (idx0 + 1)) (Nat.mul 100000 (Nat.mod (Nat.shiftRight pk sh0) 512)) ul (U (Blocks.edge pk (idx0 + 1))) vl (V (Blocks.edge pk (idx0 + 1))) =
          blockCost s v T k pk P Xf U V idx0 := by
        unfold blockCost
        rw [coarseCost, ← hl, hk0, hf0, hul, hvl, if_neg (by decide : (3 : Nat) ≠ 0), if_neg (by decide : ¬(3 ≤ 2))]
        exact postBlockCost_eq s v k l (Blocks.edge pk (idx0 + 1)) _ (U l) (U (Blocks.edge pk (idx0 + 1))) (V l) (V (Blocks.edge pk (idx0 + 1)))
      rw [hcost0] at h
      have ⟨hokR, hcont⟩ := pivotChain_sound s v T k base_l span twoN denP pk R P Xf U V cont
        rem (idx0 + 1) (sh0 + 9) (a0 + 1) (Blocks.edge pk (idx0 + 1))
        (U (Blocks.edge pk (idx0 + 1))) (V (Blocks.edge pk (idx0 + 1)))
        (acc + blockCost s v T k pk P Xf U V idx0)
        hE' hK' hF' rfl rfl rfl h
      refine ⟨?_, ?_⟩
      · intro j hj
        cases j with
        | zero => rw [Nat.add_zero]; exact hok0
        | succ j =>
          rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega]
          exact hokR j (Nat.lt_of_succ_lt_succ hj)
      · rw [Finset.sum_range_succ', Nat.add_zero idx0]
        rw [show idx0 + (rem + 1) = (idx0 + 1) + rem by omega]
        have hs : ∑ x ∈ Finset.range rem, blockCost s v T k pk P Xf U V (idx0 + (x + 1)) =
            ∑ x ∈ Finset.range rem, blockCost s v T k pk P Xf U V ((idx0 + 1) + x) :=
          Finset.sum_congr rfl fun x _ => by rw [show idx0 + (x + 1) = (idx0 + 1) + x by omega]
        rw [hs, show acc + (∑ x ∈ Finset.range rem, blockCost s v T k pk P Xf U V ((idx0 + 1) + x) +
            blockCost s v T k pk P Xf U V idx0) =
          (acc + blockCost s v T k pk P Xf U V idx0) +
            ∑ x ∈ Finset.range rem, blockCost s v T k pk P Xf U V ((idx0 + 1) + x) by omega]
        exact hcont

private def tailOK (s k sS2 kvS2 l r kd q0 : Nat) (R : Nat → Nat) : Bool :=
  match Nat.beq l r with
  | true => true
  | false =>
    andBle (Nat.add l 1) r <|
    andBle r 8192 <|
    match Nat.beq kd 0 with
    | true => true
    | false =>
      match Nat.ble kd 2 with
      | true =>
        fNB (Nat.sub (R (Nat.add l 1)) (R l)) fun rw =>
        Nat.ble kvS2 (Nat.add sS2 (Nat.mul k (Nat.mul rw rw)))
      | false =>
        andBle 1 q0 <|
        fNB (Nat.sub (R r) (R (Nat.sub r 1))) fun rw =>
        Nat.ble (Nat.add sS2 (Nat.mul k (Nat.mul rw rw))) kvS2

private def tailCost (v T k c2T0vS v2 c2vkS k2 c4ks s l r kd q0 : Nat) (P Xf U V : Nat → Nat) : Nat :=
  match Nat.beq kd 0 with
  | true => Nat.sub (Xf r) (Xf l)
  | false =>
    let m := Nat.sub r l
    match Nat.ble kd 2 with
    | true =>
      match Nat.beq kd 1 with
      | true =>
        let y := Nat.sub (P r) (P l)
        Nat.div (Nat.add (Nat.add (Nat.mul (Nat.mul m (Nat.add 215000 v)) 100000000) (Nat.mul T y)) 99999999) 100000000
      | false => Nat.mul m (Nat.add 215000 s)
    | false =>
      fNN (U l) fun ul => fNN (U r) fun ur => fNN (V l) fun vl => fNN (V r) fun vr =>
      postBlockCost k c2T0vS v2 c2vkS k2 c4ks l r (Nat.mul 100000 q0) ul ur vl vr

private def tailBlock (s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l r kd q0 : Nat)
    (R P Xf U V : Nat → Nat) (acc : Nat) (cont : Nat → Bool) : Bool :=
  match tailOK s k sS2 kvS2 l r kd q0 R with
  | false => false
  | true => fNB (Nat.add acc (tailCost v T k c2T0vS v2 c2vkS k2 c4ks s l r kd q0 P Xf U V)) cont

private theorem tailOK_sound (s v k pk idx l r kd q0 : Nat) (R : Nat → Nat)
    (hl : l = Blocks.edge pk idx) (hr : r = Blocks.edge pk (idx + 1))
    (hkd : kd = Blocks.kind pk idx) (hfe : 100000 * q0 = Blocks.fee pk idx)
    (h : tailOK s k (s * 10000000000000000) ((k + v) * 10000000000000000) l r kd q0 R = true) :
    blockOK s v k pk R idx = true := by
  rw [tailOK] at h
  cases heq : Nat.beq l r with
  | true =>
    unfold blockOK; dsimp only; rw [← hl, ← hr, decide_eq_true (beq_true_eq heq), Bool.true_or]
  | false =>
    rw [heq] at h
    obtain ⟨hlt', h⟩ := andBle_succ_true h
    obtain ⟨hle', h⟩ := andBle_true h
    unfold blockOK coarseTest; dsimp only
    rw [← hl, ← hr, ← hkd, ← hfe, Bool.or_eq_true]; right; rw [Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨hlt', hle'⟩, ?_⟩
    cases h0 : Nat.beq kd 0 with
    | true => rw [beq_true_eq h0, if_pos rfl]
    | false =>
      rw [h0] at h
      rw [if_neg (beq_false_ne h0)]
      cases h2 : Nat.ble kd 2 with
      | true =>
        rw [h2, fNB_eq] at h
        rw [if_pos (ble_true_le h2), preOK_from_le s v k R l (Nat.ble_eq.mp h)]
      | false =>
        rw [h2] at h
        obtain ⟨hq', h⟩ := andBle_true h
        rw [fNB_eq] at h
        have hk2 : ¬(kd ≤ 2) := by have := ble_false_gt h2; omega
        rw [if_neg hk2, postOK_from_le s v k R r q0 hq' (by omega) (Nat.ble_eq.mp h)]

private theorem tailCost_eq (s v T k pk idx l r kd q0 : Nat) (P Xf U V : Nat → Nat)
    (hl : l = Blocks.edge pk idx) (hr : r = Blocks.edge pk (idx + 1))
    (hkd : kd = Blocks.kind pk idx) (hfe : 100000 * q0 = Blocks.fee pk idx) :
    tailCost v T k ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s) s l r kd q0 P Xf U V =
    blockCost s v T k pk P Xf U V idx := by
  rw [tailCost, blockCost, coarseCost, ← hl, ← hr, ← hkd, ← hfe]
  cases h0 : Nat.beq kd 0 with
  | true => rw [beq_true_eq h0, if_pos rfl]; rfl
  | false =>
    rw [if_neg (beq_false_ne h0)]
    cases h2 : Nat.ble kd 2 with
    | true =>
      rw [if_pos (ble_true_le h2)]
      cases h1 : Nat.beq kd 1 with
      | true =>
        rw [beq_true_eq h1, if_pos rfl]
        rw [endCost, diff, S, T₀]
        simp only [nb_add, nb_sub, nb_mul, nb_div]
      | false => rw [if_neg (beq_false_ne h1)]; rfl
    | false =>
      have hk2 : ¬(kd ≤ 2) := by have := ble_false_gt h2; omega
      rw [if_neg hk2, fNN_eq, fNN_eq, fNN_eq, fNN_eq]
      exact postBlockCost_eq s v k l r (100000 * q0) (U l) (U r) (V l) (V r)

private theorem tailBlock_sound
    (s v T k pk idx l r kd q0 : Nat) (R P Xf U V : Nat → Nat) (acc : Nat) (cont : Nat → Bool)
    (hl : l = Blocks.edge pk idx) (hr : r = Blocks.edge pk (idx + 1))
    (hkd : kd = Blocks.kind pk idx) (hfe : 100000 * q0 = Blocks.fee pk idx)
    (h : tailBlock s v T k (s * 10000000000000000) ((k + v) * 10000000000000000)
          ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
          l r kd q0 R P Xf U V acc cont = true) :
    blockOK s v k pk R idx = true ∧ cont (acc + blockCost s v T k pk P Xf U V idx) = true := by
  rw [tailBlock] at h
  cases hok : tailOK s k (s * 10000000000000000) ((k + v) * 10000000000000000) l r kd q0 R with
  | false => rw [hok] at h; exact Bool.noConfusion h
  | true =>
    rw [hok, fNB_eq] at h
    rw [tailCost_eq s v T k pk idx l r kd q0 P Xf U V hl hr hkd hfe] at h
    exact ⟨tailOK_sound s v k pk idx l r kd q0 R hl hr hkd hfe hok, h⟩

private def doMainFast (s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l0 h0 f56 f142 f156 pk limit : Nat)
    (R P Xf U V : Nat → Nat) (startEdge startAcc : Nat) : Bool :=
  andBle startEdge l0 <|
  andBle l0 8192 <|
  fNB (Nat.add startAcc (Nat.sub (Xf l0) (Xf startEdge))) fun acc0 =>
  fNB (U l0) fun ul0 =>
  fNB (V l0) fun vl0 =>
  pivotChain s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l0 (Nat.sub h0 l0) 16 192 pk 70 R U V
    (fun e8 acc8 =>
      andBle e8 f56 <|
      andBle f56 8192 <|
      fNB (Nat.add acc8 (Nat.sub (Xf f56) (Xf e8))) fun acc9 =>
      tailBlock s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks f56 f142 (Nat.mod (Nat.shiftRight pk 170) 4) (Nat.mod (Nat.shiftRight pk 151) 512) R P Xf U V acc9 fun acc10 =>
      tailBlock s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks f142 f156 (Nat.mod (Nat.shiftRight pk 172) 4) (Nat.mod (Nat.shiftRight pk 160) 512) R P Xf U V acc10 fun acc11 =>
      tailBlock s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks f156 8192 (Nat.mod (Nat.shiftRight pk 174) 4) (Nat.mod (Nat.shiftRight pk 169) 512) R P Xf U V acc11 fun acc12 =>
      Nat.ble (Nat.add acc12 1) limit)
    8 1 l0 ul0 vl0 acc0

private def chargeOuterFast (C : DualRate) (s M z w pk : Nat) (R P Xf U V : Nat → Nat) : Bool :=
  fNB pk fun pk =>
  fNB (Nat.mod pk 268435456) fun T =>
  fNB (Nat.sub z 215000) fun v =>
  fNB (Nat.sub s v) fun d =>
  fNB (Nat.div (Nat.sub (Nat.add (Nat.mul T T) d) 1) d) fun k =>
  match outerRateFast C s w z v T k with
  | false => false
  | true =>
    fNB (Nat.mod (Nat.shiftRight pk 28) 16384) fun l0 =>
    fNB (Nat.mod (Nat.shiftRight pk 42) 16384) fun h0 =>
    fNB (Nat.mod (Nat.shiftRight pk 56) 16384) fun f56 =>
    fNB (Nat.mod (Nat.shiftRight pk 142) 16384) fun f142 =>
    fNB (Nat.mod (Nat.shiftRight pk 156) 16384) fun f156 =>
    fNB (Nat.mul s 10000000000000000) fun sS2 =>
    fNB (Nat.mul (Nat.add k v) 10000000000000000) fun kvS2 =>
    fNB (Nat.mul (Nat.add 430000 v) 100000000) fun c2T0vS =>
    fNB (Nat.mul v v) fun v2 =>
    fNB (Nat.mul (Nat.mul 200000000 v) k) fun c2vkS =>
    fNB (Nat.mul k k) fun k2 =>
    fNB (Nat.mul (Nat.mul 4 k) s) fun c4ks =>
    let limit := Nat.mul 8192 M
    match Nat.beq (Nat.shiftRight pk 180) 0 with
    | true =>
      doMainFast s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l0 h0 f56 f142 f156 pk limit R P Xf U V 0 0
    | false =>
      fNB (Nat.mod (Nat.shiftRight pk 180) 16384) fun f180 =>
      fNB (U 0) fun u0 =>
      fNB (V 0) fun v0 =>
      pivotChain s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks 0 f180 32 768 pk 194 R U V
        (doMainFast s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l0 h0 f56 f142 f156 pk limit R P Xf U V)
        16 1 0 u0 v0 0

private theorem block0_sound (s v T k pk : Nat) (R P Xf U V : Nat → Nat) (idx l r : Nat)
    (hl : l = Blocks.edge pk idx) (hr : r = Blocks.edge pk (idx + 1)) (hk : Blocks.kind pk idx = 0)
    (hle1 : l ≤ r) (hle2 : r ≤ 8192) :
    blockOK s v k pk R idx = true ∧ Xf r - Xf l = blockCost s v T k pk P Xf U V idx := by
  constructor
  · unfold blockOK coarseTest; dsimp only
    rw [← hl, ← hr, hk, if_pos rfl]
    rcases Nat.eq_or_lt_of_le hle1 with rfl | hlt
    · rw [decide_eq_true rfl, Bool.true_or]
    · rw [Bool.or_eq_true]; right; rw [Bool.and_eq_true]; exact ⟨decide_eq_true ⟨hlt, hle2⟩, rfl⟩
  · unfold blockCost coarseCost diff
    rw [← hl, ← hr, hk, if_pos rfl]

private theorem doMainFast_sound (s M v T k pk : Nat) (R P Xf U V : Nat → Nat) (t startEdge startAcc : Nat)
    (ht : Blocks.extra pk = t)
    (hsE : startEdge = Blocks.edge pk t)
    (h : doMainFast s v T k (s * 10000000000000000) ((k + v) * 10000000000000000)
          ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
          ((pk >>> 28) % 16384) ((pk >>> 42) % 16384) ((pk >>> 56) % 16384)
          ((pk >>> 142) % 16384) ((pk >>> 156) % 16384) pk (8192 * M) R P Xf U V startEdge startAcc = true) :
    (∀ j < 13, blockOK s v k pk R (t + j) = true) ∧
    startAcc + ∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V (t + j) < 8192 * M := by
  rw [doMainFast] at h
  have he1 : Blocks.edge pk (t + 1) = (pk >>> 28) % 16384 := by
    unfold Blocks.edge Blocks.pivot field; rw [ht]
    simp only [show t + 1 ≠ 0 by omega, ↓reduceIte, show ¬(t + 1 ≤ t) by omega,
               show t + 1 - t = 1 by omega, show (1 : Nat) ≤ 9 by decide, Nat.sub_self,
               Nat.mul_zero, Nat.zero_mul, Nat.zero_div, Nat.add_zero]; rfl
  have he10 : Blocks.edge pk (t + 10) = (pk >>> 56) % 16384 := by
    unfold Blocks.edge field; rw [ht]
    simp only [show t + 10 ≠ 0 by omega, ↓reduceIte, show ¬(t + 10 ≤ t) by omega,
               show t + 10 - t = 10 by omega, show ¬(10 ≤ 9) by decide]; rfl
  have he11 : Blocks.edge pk (t + 11) = (pk >>> 142) % 16384 := by
    unfold Blocks.edge field; rw [ht]
    simp only [show t + 11 ≠ 0 by omega, ↓reduceIte, show ¬(t + 11 ≤ t) by omega,
               show t + 11 - t = 11 by omega, show ¬(11 ≤ 9) by decide, show (11 : Nat) ≠ 10 by decide,
               show (11 : Nat) < 13 by decide, Nat.sub_self, Nat.mul_zero, Nat.add_zero]; rfl
  have he12 : Blocks.edge pk (t + 12) = (pk >>> 156) % 16384 := by
    unfold Blocks.edge field; rw [ht]
    simp only [show t + 12 ≠ 0 by omega, ↓reduceIte, show ¬(t + 12 ≤ t) by omega,
               show t + 12 - t = 12 by omega, show ¬(12 ≤ 9) by decide, show (12 : Nat) ≠ 10 by decide,
               show (12 : Nat) < 13 by decide]; rfl
  have he13 : Blocks.edge pk (t + 13) = 8192 := by
    unfold Blocks.edge; rw [ht]
    simp only [show t + 13 ≠ 0 by omega, ↓reduceIte, show ¬(t + 13 ≤ t) by omega,
               show t + 13 - t = 13 by omega, show ¬(13 ≤ 9) by decide, show (13 : Nat) ≠ 10 by decide,
               show ¬(13 < 13) by decide]
  have hk0 : Blocks.kind pk t = 0 := by
    unfold Blocks.kind; rw [ht]; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, true_or]
  have hk9 : Blocks.kind pk (t + 9) = 0 := by
    unfold Blocks.kind; rw [ht]; simp only [show ¬(t + 9 < t) by omega, ↓reduceIte, show t + 9 - t = 9 by omega, or_true]
  have hk10 : Blocks.kind pk (t + 10) = (pk >>> 170) % 4 := by
    unfold Blocks.kind field; rw [ht]
    simp only [show ¬(t + 10 < t) by omega, ↓reduceIte, show t + 10 - t = 10 by omega,
               show ¬(10 = 0 ∨ 10 = 9) by decide, show ¬(10 < 9) by decide, Nat.sub_self, Nat.mul_zero, Nat.add_zero]; rfl
  have hk11 : Blocks.kind pk (t + 11) = (pk >>> 172) % 4 := by
    unfold Blocks.kind field; rw [ht]
    simp only [show ¬(t + 11 < t) by omega, ↓reduceIte, show t + 11 - t = 11 by omega,
               show ¬(11 = 0 ∨ 11 = 9) by decide, show ¬(11 < 9) by decide]; rfl
  have hk12 : Blocks.kind pk (t + 12) = (pk >>> 174) % 4 := by
    unfold Blocks.kind field; rw [ht]
    simp only [show ¬(t + 12 < t) by omega, ↓reduceIte, show t + 12 - t = 12 by omega,
               show ¬(12 = 0 ∨ 12 = 9) by decide, show ¬(12 < 9) by decide]; rfl
  have hf10 : Blocks.fee pk (t + 10) = 100000 * ((pk >>> 151) % 512) := by
    unfold Blocks.fee field; rw [ht]
    simp only [show ¬(t + 10 < t) by omega, ↓reduceIte, show t + 10 - t - 1 = 9 by omega]; rfl
  have hf11 : Blocks.fee pk (t + 11) = 100000 * ((pk >>> 160) % 512) := by
    unfold Blocks.fee field; rw [ht]
    simp only [show ¬(t + 11 < t) by omega, ↓reduceIte, show t + 11 - t - 1 = 10 by omega]; rfl
  have hf12 : Blocks.fee pk (t + 12) = 100000 * ((pk >>> 169) % 512) := by
    unfold Blocks.fee field; rw [ht]
    simp only [show ¬(t + 12 < t) by omega, ↓reduceIte, show t + 12 - t - 1 = 11 by omega]; rfl
  obtain ⟨hb1, h⟩ := andBle_true h
  obtain ⟨hb2, h⟩ := andBle_true h
  rw [fNB_eq, fNB_eq, fNB_eq] at h
  have ⟨hok0, hc0⟩ := block0_sound s v T k pk R P Xf U V t startEdge ((pk >>> 28) % 16384)
    hsE he1.symm hk0 hb1 hb2
  have hEp : ∀ j < 8, Blocks.edge pk ((t + 1) + j + 1) =
      (pk >>> 28) % 16384 + ((pk >>> 42) % 16384 - (pk >>> 28) % 16384) * (1 + j) * (16 + (1 + j)) / 192 := by
    intro j hj
    unfold Blocks.edge Blocks.pivot field; rw [ht]
    simp only [show (t + 1) + j + 1 ≠ 0 by omega, ↓reduceIte, show ¬((t + 1) + j + 1 ≤ t) by omega,
               show (t + 1) + j + 1 - t = j + 2 by omega, show j + 2 ≤ 9 by omega,
               show j + 2 - 1 = 1 + j by omega]; rfl
  have hKp : ∀ j < 8, Blocks.kind pk ((t + 1) + j) = 3 := by
    intro j hj
    unfold Blocks.kind; rw [ht]
    simp only [show ¬((t + 1) + j < t) by omega, ↓reduceIte,
               show (t + 1) + j - t = j + 1 by omega, show ¬(j + 1 = 0 ∨ j + 1 = 9) by omega,
               show j + 1 < 9 by omega]
  have hFp : ∀ j < 8, Blocks.fee pk ((t + 1) + j) = 100000 * ((pk >>> (70 + 9 * j)) % 512) := by
    intro j hj
    unfold Blocks.fee field; rw [ht]
    simp only [show ¬((t + 1) + j < t) by omega, ↓reduceIte,
               show (t + 1) + j - t - 1 = j by omega]; rfl
  have ⟨hokP, hcont⟩ := pivotChain_sound s v T k ((pk >>> 28) % 16384)
    ((pk >>> 42) % 16384 - (pk >>> 28) % 16384) 16 192 pk R P Xf U V _
    8 (t + 1) 70 1 ((pk >>> 28) % 16384) (U ((pk >>> 28) % 16384)) (V ((pk >>> 28) % 16384))
    (startAcc + (Xf ((pk >>> 28) % 16384) - Xf startEdge))
    hEp hKp hFp he1.symm rfl rfl h
  rw [show (t + 1) + 8 = t + 9 by omega] at hcont
  obtain ⟨hb9a, hcont⟩ := andBle_true hcont
  obtain ⟨hb9b, hcont⟩ := andBle_true hcont
  rw [fNB_eq] at hcont
  have ⟨hok9, hc9⟩ := block0_sound s v T k pk R P Xf U V (t + 9) (Blocks.edge pk (t + 9))
    ((pk >>> 56) % 16384) rfl (by rw [show t + 9 + 1 = t + 10 by omega]; exact he10.symm) hk9 hb9a hb9b
  have ⟨hok10, hcont10⟩ := tailBlock_sound s v T k pk (t + 10) _ _ _ _ R P Xf U V _ _
    he10.symm (by rw [show t + 10 + 1 = t + 11 by omega]; exact he11.symm) hk10.symm hf10.symm hcont
  have ⟨hok11, hcont11⟩ := tailBlock_sound s v T k pk (t + 11) _ _ _ _ R P Xf U V _ _
    he11.symm (by rw [show t + 11 + 1 = t + 12 by omega]; exact he12.symm) hk11.symm hf11.symm hcont10
  have ⟨hok12, hcont12⟩ := tailBlock_sound s v T k pk (t + 12) _ _ _ _ R P Xf U V _ _
    he12.symm (by rw [show t + 12 + 1 = t + 13 by omega]; exact he13.symm) hk12.symm hf12.symm hcont11
  have hlt := ble_succ_lt hcont12
  simp only [nb_add, nb_sub] at hlt
  rw [hc0, hc9] at hlt
  refine ⟨?_, ?_⟩
  · intro j hj
    rcases (show j = 0 ∨ (1 ≤ j ∧ j ≤ 8) ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 by omega) with
      rfl | ⟨hj1, hj8⟩ | rfl | rfl | rfl | rfl
    · rw [Nat.add_zero]; exact hok0
    · have := hokP (j - 1) (by omega); rwa [show t + 1 + (j - 1) = t + j by omega] at this
    · exact hok9
    · exact hok10
    · exact hok11
    · exact hok12
  · have hsum13 : ∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V (t + j) =
        blockCost s v T k pk P Xf U V t +
        (∑ j ∈ Finset.range 8, blockCost s v T k pk P Xf U V ((t + 1) + j)) +
        blockCost s v T k pk P Xf U V (t + 9) +
        blockCost s v T k pk P Xf U V (t + 10) +
        blockCost s v T k pk P Xf U V (t + 11) +
        blockCost s v T k pk P Xf U V (t + 12) := by
      rw [show (13 : Nat) = 12 + 1 by rfl, Finset.sum_range_succ,
          show (12 : Nat) = 11 + 1 by rfl, Finset.sum_range_succ,
          show (11 : Nat) = 10 + 1 by rfl, Finset.sum_range_succ,
          show (10 : Nat) = 9 + 1 by rfl, Finset.sum_range_succ,
          show (9 : Nat) = 8 + 1 by rfl, Finset.sum_range_succ', Nat.add_zero]
      have hs8 : ∑ j ∈ Finset.range 8, blockCost s v T k pk P Xf U V (t + (j + 1)) =
          ∑ j ∈ Finset.range 8, blockCost s v T k pk P Xf U V ((t + 1) + j) :=
        Finset.sum_congr rfl fun j _ => by rw [show t + (j + 1) = (t + 1) + j by omega]
      rw [hs8]; omega
    rw [hsum13]
    omega

private theorem chargeOuterFast_sound (C : DualRate) (s M z w pk : Nat) (R P Xf U V : Nat → Nat)
    (h : chargeOuterFast C s M z w pk R P Xf U V = true) :
    chargeOuter C s M z w pk R P Xf U V = true := by
  rw [chargeOuterFast] at h
  rw [fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq] at h
  have hT : Nat.mod pk 268435456 = field 0 28 pk := by
    unfold field; rw [Nat.shiftRight_zero, show (1 <<< 28 : Nat) = 268435456 by decide]; rfl
  have hk : Nat.div (Nat.sub (Nat.add (Nat.mul (field 0 28 pk) (field 0 28 pk)) (Nat.sub s (Nat.sub z 215000))) 1)
      (Nat.sub s (Nat.sub z 215000)) = up (field 0 28 pk * field 0 28 pk) (s - (z - T₀)) := rfl
  rw [hT, hk] at h
  unfold chargeOuter; dsimp only
  generalize field 0 28 pk = T at h ⊢
  generalize up (T * T) (s - (z - T₀)) = k at h ⊢
  cases hor : outerRateFast C s w z (Nat.sub z 215000) T k with
  | false => rw [hor] at h; exact Bool.noConfusion h
  | true =>
    rw [hor] at h
    have hor' := outerRateFast_sound C s w z T k hor
    rw [fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq] at h
    have hv_eq : Nat.sub z 215000 = z - T₀ := rfl
    rw [hv_eq] at h
    generalize (z - T₀) = v at h ⊢
    simp only [nb_add, nb_sub, nb_mul, nb_div, nb_mod, nb_shr] at h
    have hInv : Blocks.account N S M T₀ s v T k pk R P Xf U V = true := by
      unfold Blocks.account Blocks.invoice
      have hEnd : Blocks.edge pk (Blocks.size pk) = 8192 := by
        unfold Blocks.edge Blocks.size
        generalize Blocks.extra pk = t
        simp only [show t + 13 ≠ 0 by omega, ↓reduceIte, show ¬(t + 13 ≤ t) by omega,
                   show t + 13 - t = 13 by omega, show ¬(13 ≤ 9) by decide, show (13 : Nat) ≠ 10 by decide,
                   show ¬(13 < 13) by decide]
      rw [show N = 8192 by rfl, decide_eq_true hEnd, Bool.true_and, Bool.and_eq_true, allN_eq, decide_eq_true_eq, sumN_eq]
      cases hex : Nat.beq (pk >>> 180) 0 with
      | true =>
        rw [hex] at h
        have ht0 : Blocks.extra pk = 0 := by unfold Blocks.extra; rw [if_pos (beq_true_eq hex)]
        have hsz : Blocks.size pk = 13 := by unfold Blocks.size; rw [ht0]
        rw [hsz]
        have ⟨hok, hsum⟩ := doMainFast_sound s M v T k pk R P Xf U V 0 0 0 ht0
          (by unfold Blocks.edge; rfl) h
        refine ⟨fun i hi => by have := hok i hi; rwa [Nat.zero_add] at this, ?_⟩
        rw [Nat.zero_add] at hsum
        have hs : ∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V (0 + j) =
            ∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V j :=
          Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add]
        rw [hs] at hsum; exact hsum
      | false =>
        rw [hex] at h
        rw [fNB_eq, fNB_eq, fNB_eq] at h
        simp only [nb_mod, nb_shr] at h
        have ht16 : Blocks.extra pk = 16 := by unfold Blocks.extra; rw [if_neg (beq_false_ne hex)]
        have hsz : Blocks.size pk = 29 := by unfold Blocks.size; rw [ht16]
        rw [hsz]
        have hEp : ∀ j < 16, Blocks.edge pk (0 + j + 1) =
            0 + ((pk >>> 180) % 16384) * (1 + j) * (32 + (1 + j)) / 768 := by
          intro j hj
          unfold Blocks.edge Blocks.pivot field; rw [ht16]
          rw [show 0 + j + 1 = 1 + j by omega]
          simp only [show 1 + j ≠ 0 by omega, ↓reduceIte, show 1 + j ≤ 16 by omega, Nat.sub_zero, Nat.zero_add]
          rw [show (1 <<< 14 : Nat) = 16384 by decide, show 2 * 16 = 32 by decide, show 3 * 16 * 16 = 768 by decide]
        have hKp : ∀ j < 16, Blocks.kind pk (0 + j) = 3 := by
          intro j hj; unfold Blocks.kind; rw [ht16]; simp only [show 0 + j < 16 by omega, ↓reduceIte]
        have hFp : ∀ j < 16, Blocks.fee pk (0 + j) = 100000 * ((pk >>> (194 + 9 * j)) % 512) := by
          intro j hj; unfold Blocks.fee field; rw [ht16]
          rw [show (1 <<< 9 : Nat) = 512 by decide]
          simp only [Nat.zero_add, hj, ↓reduceIte]
        let cont := doMainFast s v T k (s * 10000000000000000) ((k + v) * 10000000000000000)
          ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
          (pk >>> 28 % 16384) (pk >>> 42 % 16384) (pk >>> 56 % 16384) (pk >>> 142 % 16384)
          (pk >>> 156 % 16384) pk (8192 * M) R P Xf U V
        have ⟨hok16, hcont16⟩ := pivotChain_sound s v T k 0 ((pk >>> 180) % 16384) 32 768 pk R P Xf U V cont
          16 0 194 1 0 (U 0) (V 0) 0 hEp hKp hFp (by unfold Blocks.edge; rfl) rfl rfl h
        rw [Nat.zero_add, Nat.zero_add] at hcont16
        have ⟨hok13, hsum13⟩ := doMainFast_sound s M v T k pk R P Xf U V 16 (Blocks.edge pk 16)
          (∑ j ∈ Finset.range 16, blockCost s v T k pk P Xf U V (0 + j)) ht16 rfl hcont16
        refine ⟨?_, ?_⟩
        · intro i hi
          by_cases h16 : i < 16
          · have := hok16 i h16; rwa [Nat.zero_add] at this
          · have := hok13 (i - 16) (by omega); rwa [show 16 + (i - 16) = i by omega] at this
        · have hsp : ∑ j ∈ Finset.range 29, blockCost s v T k pk P Xf U V j =
              (∑ j ∈ Finset.range 16, blockCost s v T k pk P Xf U V (0 + j)) +
              (∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V (16 + j)) := by
            generalize blockCost s v T k pk P Xf U V = f
            rw [show (29 : Nat) = 16 + 13 by decide, Finset.sum_range_add]
            have h0 : ∑ j ∈ Finset.range 16, f j = ∑ j ∈ Finset.range 16, f (0 + j) :=
              Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add]
            rw [h0]
          rw [← hsp] at hsum13
          exact hsum13
    rw [hor', hInv]; rfl

private def outerFastLoop (u : Bundle72) (M : Nat) (i : Bin) (p : Sheet) (C : DualRate) (R P A U V : Nat → Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let mj := match Nat.ble 1 j with | true => j | false => 1
    fNB (Nat.add (p.tick mj) 1) fun z =>
    andBle (Nat.add (p.tick j) 1) z <|
    fNB (p.row j).C fun w =>
    match chargeOuterFast C i.gap M z w (u.side (Nat.sub mj 1)) R P A U V with
    | false => false
    | true => outerFastLoop u M i p C R P A U V j

private theorem outerFastLoop_sound (u : Bundle72) (M : Nat) (i : Bin) (p : Sheet) (C : DualRate) (R P A U V : Nat → Nat) :
    ∀ n, outerFastLoop u M i p C R P A U V n = true →
      ∀ j < n,
        let z := p.tick (max 1 j) + 1
        (decide (p.tick j + 1 ≤ z) &&
          chargeOuter C i.gap M z (p.row j).C (u.side (max 1 j - 1)) R P A U V) = true
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, h, j, hj => by
    rw [outerFastLoop] at h
    rw [fNB_eq] at h
    have hmj : (match Nat.ble 1 n with | true => n | false => 1) = max 1 n := by
      cases h1 : Nat.ble 1 n with
      | true => exact (Nat.max_eq_right (ble_true_le h1)).symm
      | false => have := ble_false_gt h1; exact (Nat.max_eq_left (by omega)).symm
    rw [hmj] at h
    obtain ⟨hz, h⟩ := andBle_true h
    rw [fNB_eq] at h
    generalize hco : chargeOuterFast C i.gap M (Nat.add (p.tick (max 1 n)) 1) (p.row n).C
        (u.side (Nat.sub (max 1 n) 1)) R P A U V = b at h
    cases b with
    | false => exact Bool.noConfusion h
    | true =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact outerFastLoop_sound u M i p C R P A U V n h j hlt
      · rw [nb_add, nb_sub] at hco
        have hc := chargeOuterFast_sound C i.gap M (p.tick (max 1 j) + 1) (p.row j).C
          (u.side (max 1 j - 1)) R P A U V hco
        dsimp only
        rw [nb_add, nb_add] at hz
        rw [decide_eq_true hz, hc]; rfl

def outerFast (u : Bundle72) (M : Nat) (i : Bin) (p : Sheet) (C : DualRate) (xx : Nat → Nat) : Bool :=
  outerFastLoop u M i p C r4 p4 (maxClock i xx) u4 v4 (p.n + 1)

theorem outerFast_sound (u : Bundle72) (M : Nat) (i : Bin) (p : Sheet) (C : DualRate) (xx : Nat → Nat)
    (h : outerFast u M i p C xx = true) :
    u.outerOrig M i p C xx = true := by
  unfold Bundle72.outerOrig
  unfold outerFast at h
  exact allN_eq.mpr (outerFastLoop_sound u M i p C r4 p4 (maxClock i xx) u4 v4 (p.n + 1) h)


end OuterFast
end

def Bundle72.outer (u : Bundle72) (M : ℕ) (i : Bin) (p : Sheet) (C : DualRate) (xx : ℕ → ℕ) :=
  OuterFast.outerFast u M i p C xx

theorem Bundle72.outer_sound {u : Bundle72} {M : ℕ} {i : Bin} {p : Sheet} {C : DualRate} {xx : ℕ → ℕ}
    (h : u.outer M i p C xx = true) :
    u.outerOrig M i p C xx = true :=
  OuterFast.outerFast_sound u M i p C xx h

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
end Iris71.Certificate.Corridor.Auction
