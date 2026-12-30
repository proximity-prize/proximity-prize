import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.PriceKernel7114
import ProximityPrize.SubmissionLower.Sky101
set_option Elab.async false
set_option linter.all false

section
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Tangent
variable {x y r R a T L X₀ U m k g α β : ℚ}

theorem pair (x y : ℚ) : 4*x*y ≤ (x+y)^2 := by
  linarith only [sq_nonneg (x-y)]

theorem four {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    256*x*y*z^2 ≤ (x+y+2*z)^4 := by
  have h₁ := mul_le_mul_of_nonneg_right (pair x y) (sq_nonneg (8*z))
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 4*(x+y)*(2*z) by positivity) (pair (x+y) (2*z)) 2
  linarith only [h₁,h₂]

theorem five {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3125*x*y*z^3 ≤ (x+y+3*z)^5 := by
  have h₁ := mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
  have h₂ := mul_nonneg (sq_nonneg (x+y-2*z))
    (show 0 ≤ 4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
  linarith only [h₁,h₂]

theorem support (n : ℕ) (hn : n=2 ∨ n=3)
    (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hX : 0 < X₀) (hU : 0 < U) (hm : 0 ≤ m)
    (hroot : X₀*U*m^n ≤ R) (hvol : R ≤ x*y*(r/x)^n) :
    (n+2:ℚ)*m ≤ m*x/X₀ + m*y/U + n*(r/x) := by
  have h := hroot.trans hvol
  have hp : m^(n+2) ≤ (m*x/X₀)*(m*y/U)*(r/x)^n := by
    calc
      _ = m^2/(X₀*U)*(X₀*U*m^n) := by rw [pow_add];field_simp
      _ ≤ m^2/(X₀*U)*(x*y*(r/x)^n) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  rcases hn with rfl|rfl
  · norm_num at hp ⊢
    have h₁ := four (x:=m*x/X₀) (y:=m*y/U) (z:=r/x) (by positivity) (by positivity) (by positivity)
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    linarith only [hp,h₁]
  · norm_num at hp ⊢
    have h₁ := five (x:=m*x/X₀) (y:=m*y/U) (z:=r/x) (by positivity) (by positivity) (by positivity)
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    linarith only [hp,h₁]

theorem plane (n : ℕ) (hn : n=2 ∨ n=3)
    (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hX : 0 < X₀) (hU : 0 < U) (hm : 0 ≤ m)
    (hroot : X₀*U*m^n ≤ R) (hvol : R ≤ x*y*(r/x)^n)
    (hT : 0 < T) (hk : 0 < k)
    (hcost : (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r))
    (hα : (n:ℚ)*motionSlope a T k+T*m/X₀ ≤ 2*n*k*α)
    (hβ : T*m/U ≤ 2*n*k*β) :
    2*n*k*(L-a) + (n+2:ℚ)*T*m ≤ 2*n*k*(α*x+β*y) := by
  have h₁ := support n hn hx hy hr hX hU hm hroot hvol
  have h₂ := motion_tangent hT hk.le hx hcost
  simp only [div_eq_mul_inv] at h₁ h₂ hα hβ
  linarith only [mul_le_mul_of_nonneg_left h₁ hT.le,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hα hx.le,mul_le_mul_of_nonneg_right hβ hy]

def capThree (α β g : ℚ) :=
  min (α+β) (min (4*g*β+max 0 (α-3*β)) ((4*g*α+max 0 (3*β-α))/3))
def capFour (α β g : ℚ) :=
  β + α*g + max 0 (α-4*β)*min (1-g) (1/4)

lemma mul_step {c z : ℚ} (hz : 0 ≤ z) (hz' : z ≤ 1) : c*z ≤ max 0 c :=
  calc
    _ ≤ max 0 c*z := mul_le_mul_of_nonneg_right (le_max_right _ _) hz
    _ ≤ max 0 c := mul_le_of_le_one_right (le_max_left ..) hz'

theorem three_le (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (h : 3*x+y ≤ 4*g) : α*x+β*y ≤ capThree α β g := by
  refine le_min (add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')) (le_min ?_ ?_)
  · linarith only [mul_le_mul_of_nonneg_left h hb,mul_step (c:=α-3*β) hx hx']
  · linarith only [mul_le_mul_of_nonneg_left h ha,mul_step (c:=3*β-α) hy hy']

theorem four_le (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hg : g ≤ 1)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (h : 4*x+y ≤ 1+4*g) : α*x+β*y ≤ capFour α β g := by
  unfold capFour
  rcases le_total x g with h₀|h₀
  · have he := mul_nonneg (le_max_left 0 (α-4*β)) (le_min (sub_nonneg.mpr hg) (by norm_num : (0:ℚ) ≤ 1/4))
    linarith only [mul_le_mul_of_nonneg_left h₀ ha,mul_le_of_le_one_right hb hy',he]
  · have he := mul_le_mul (le_max_right 0 (α-4*β))
      (show x-g ≤ min (1-g) (1/4) from le_min (by linarith) (by linarith))
      (sub_nonneg.mpr h₀) (le_max_left ..)
    linarith only [mul_le_mul_of_nonneg_left h hb,he]
end Iris71.Certificate.Tangent
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Tangent
variable {x y r R a T L X₀ U m k g α β v z : ℚ}

/-- One rational supporting plane for either dimension. No inverse radicals are evaluated in Lean. -/
structure Face (n : ℕ) (ρ a T g L X₀ U m k α β : ℚ) : Prop where
  dim : n=2 ∨ n=3
  low : 0 < X₀
  high : 0 < U
  nonneg : 0 ≤ m
  radius : X₀*U*m^n ≤ ρ
  scale : 0 < k
  left : 0 ≤ α
  right : 0 ≤ β
  slope : (n:ℚ)*motionSlope a T k+T*m/X₀ ≤ 2*n*k*α
  price : T*m/U ≤ 2*n*k*β
  pay : 2*n*k*(a + (if n=2 then capThree α β g else capFour α β g) - L) ≤ (n+2:ℚ)*T*m

variable {n : ℕ} {ρ : ℚ}
theorem Face.sound (f : Face n ρ a T g L X₀ U m k α β)
    (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hT : 0 < T)
    (hvol : ρ ≤ x*y*(r/x)^n)
    (hc : α*x+β*y ≤ if n=2 then capThree α β g else capFour α β g)
    (hcost : (max 0 (v-a*(1-x)))^2 ≤ T^2*(x^2-r)) :
    v ≤ L := by
  have hn : 0 < (n:ℚ) := by rcases f.dim with he|he <;> norm_num [he]
  have hk := f.scale
  have h := plane n f.dim hx hy hr f.low f.high f.nonneg f.radius hvol hT hk hcost f.slope f.price
  have hp : (0:ℚ) < 2*n*k := by positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,f.pay,mul_le_mul_of_nonneg_left hc hp.le]

theorem Face.base {P : Residual4 R} {V : Residual3 R}
    (f : Face 2 ρ a T g L X₀ U m k α β)
    (hR : 0 < R) (hρ : ρ ≤ R) (hT : 0 < T) (hg : P.r₁ ≤ g)
    (hc : R ≤ min 1 (4*P.r₁-3*V.r₁)*V.r₃)
    (hcost : (max 0 (v-a*(1-V.r₁)))^2 ≤ T^2*(V.r₁^2-V.r₂)) :
    v ≤ L := by
  let y := min 1 (4*P.r₁-3*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR.trans_le hc) (V.pos₃ hR).le
  have hh : 3*V.r₁+y ≤ 4*g := by
    linarith only [hg,show y ≤ 4*P.r₁-3*V.r₁ from min_le_right ..]
  have hx := V.pos₁ hR
  refine f.sound hx hy.le (V.pos₂ hR).le hT ?_
    (three_le hx.le V.bound hy.le (min_le_left ..) f.left f.right hh) hcost
  calc
    _ ≤ y*V.r₃ := hρ.trans hc
    _ ≤ V.r₁*y*(V.r₂/V.r₁)^2 := by
      field_simp
      linarith only [V.hodge₂]

theorem Face.other {P V : Residual4 R}
    (f : Face 3 ρ a T g L X₀ U m k α β)
    (hR : 0 < R) (hρ : ρ ≤ R) (hT : 0 < T) (hg : P.r₁ ≤ g) (hg' : g ≤ 1)
    (hc : R ≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
    (hcost : (max 0 (v-a*(1-V.r₁)))^2 ≤ T^2*(V.r₁^2-V.r₂)) :
    v ≤ L := by
  let y := min 1 (1+4*P.r₁-4*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR.trans_le hc) (hR.le.trans V.rank₄)
  have hh : 4*V.r₁+y ≤ 1+4*g := by
    linarith only [hg,show y ≤ 1+4*P.r₁-4*V.r₁ from min_le_right ..]
  have hx := V.toResidual3.pos₁ hR
  have hr := V.toResidual3.pos₂ hR
  have hz := V.toResidual3.pos₃ hR
  refine f.sound hx hy.le hr.le hT ?_
    (four_le V.bound hy.le (min_le_left ..) hg' f.left f.right hh) hcost
  have hv : V.r₁^2*V.r₄ ≤ V.r₂^3 := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = V.r₁^2*(V.r₂*V.r₄) := by ring
      _ ≤ V.r₁^2*V.r₃^2 := mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
      _ = (V.r₁*V.r₃)^2 := by ring
      _ ≤ (V.r₂^2)^2 := pow_le_pow_left₀ (mul_nonneg hx.le hz.le) V.hodge₂ _
      _ = _ := by ring
  calc
    _ ≤ y*V.r₄ := hρ.trans hc
    _ ≤ V.r₁*y*(V.r₂/V.r₁)^3 := by
      field_simp
      linarith only [hv]
end Iris71.Certificate.Tangent
end

section
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Iris71.Geo.Lens
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open MvPolynomial (degreeOf pderiv rename)
open Iris71.Geo.Transverse
theorem flight_thin : baseProjection.Thin := by
  intro f i
  change intrinsic _ ≤ 1 * intrinsic _ + 2*(intrinsic f-1*intrinsic f)
  simp
theorem project_thin (p : Projection) : p.lens.Thin := by
  intro f i
  let j := p.o (.inl 0)
  let C₀ : ℚ := 4*((rest p.o Atlas71.Physical.Revised.limits 0:ℚ)+1)
  have hd : (wt (seedF slots j) (minor f (pderiv i f)):ℚ) ≤ 2*(wt (seedF slots j) f:ℚ) :=
    by exact_mod_cast minorSeed f i j
  have hs : 0 < C₀ := by unfold C₀; positivity
  change p.rate _ ≤ 3/4 * intrinsic _ + 2*(p.rate f-3/4 * intrinsic f)
  unfold Projection.rate
  rw [add_sub_cancel_left]
  apply add_le_add_right
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hs.le
  linarith only [hd]

end Iris71.Geo.Lens
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate.Corridor Iris71.Dual
open Iris71.Certificate (rat)
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
variable {G C M : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {rows : Layers (value M)}
variable {z s : ℚ} {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop}
variable {F : Motion}

theorem WindowSurvey.inside (u : WindowSurvey N G C E rows) (a : ℕ) :
    N.V a ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.limits := by
  intro f hf
  obtain ⟨ha,hb,hc⟩ := (box_mem slots).mp (u.box a hf)
  refine (box_mem slots).mpr ⟨ha,hb,fun n => (hc n).trans ?_⟩
  fin_cases n <;> decide

/-- The zero ideal is reserved for the unassigned part of the count. -/
structure Register (N : Net Ω (Fin 5)) (C : ℕ) (E : ℚ) (i : Bin)
    (pool : Finset (Ideal R)) (b : Ideal R → Bool) (r : Ideal R → Entry) : Prop where
  time : ∀ P ∈ pool, value 215000 ≤ (r P).t
  stop : ∀ P ∈ pool, (r P).t ≤ value i.stop
  samples : ∀ P ∈ pool, 0 ≤ (r P).N
  idle : ∀ P ∈ pool, P = ⊥ → (r P).family = .base ∧ (r P).H = 0 ∧ (r P).J = 0
  parent : ∀ P ∈ pool, P ≠ ⊥ → Parent P (b P)
  start : ∀ P ∈ pool, P ≠ ⊥ → Early N C P (value 215000) (value i.gap) (r P).t
  jet : ∀ P ∈ pool, P ≠ ⊥ → (r P).G = multiplier (b P) E*degreeG P
  first : ∀ P ∈ pool, P ≠ ⊥ → (r P).H = firstProjection.actual E (b P) P
  second : ∀ P ∈ pool, P ≠ ⊥ → (r P).J = secondProjection.actual E (b P) P

namespace Register
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {l₀ : Lens τ ι ν}
theorem tight (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ F.Y) (hc : l₀.Compatible F E)
    (hz : Lens.Invoices F pool id (fun P => (r P).N))
    (w : Entry → ℚ)
    (reb : l₀.Rebates F pool id (fun P => w (r P)))
    (ha : ∀ P ∈ pool, w (r P) ≠ 0 → P ≠ ⊥ ∧ w (r P) = l₀.bill E (b P) P ∧
      l₀.Screen F P ∧ F.f * w (r P) ≤ (r P).N) :
    l₀.TightSource N C F rows pool (fun P => w (r P)) (fun P => (r P).t) (fun P => (r P).N) := by
  apply l₀.source_tight (M:=id) (ax:=b) thin minY ss.weights ss.scale hc ss.inside _ _ _ _ _ hz reb
  · intro P hp
    by_cases hw : w (r P) = 0
    · exact hw.ge
    obtain ⟨hn,he,_⟩ := ha P hp hw
    rw [he]
    exact l₀.nn ss.scale.large (reg.parent P hp hn)
  · intro P hp
    exact (Dual.val_nn _).trans (reg.time P hp)
  · intro P hp
    by_cases hw : w (r P) = 0
    · rw [hw,mul_zero]
      exact reg.samples P hp
    exact (ha P hp hw).2.2.2
  · exact fun _ _ _ _ _ _ h => h
  intro P hp hw
  obtain ⟨hn,he,hs,_⟩ := ha P hp hw
  exact ⟨reg.parent P hp hn,he,hs,(reg.start P hp hn).1⟩

theorem outer (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (hp : i.check = true) (p : Projection) (w : Entry → ℚ)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (ha : ∀ P ∈ pool, P ≠ ⊥ → w (r P) = p.actual E (b P) P)
    (hz : ∀ P ∈ pool, P = ⊥ → w (r P) = 0) :
    CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
      (fun P => w (r P)) (fun P => (r P).t) := by
  let U := pool.filter (· ≠ ⊥)
  have hv (P) (h : P ∈ U) := mem_filter.mp h
  have hc := p.coarse (U₀:=U) (M:=id) (f:=b) (t:=fun P => (r P).t) ss.weights ss.scale
    (Dual.val_nn 215000) (clock_range hp).1 hF (fun _ _ _ _ h => h)
    (fun P h => reg.parent P (hv P h).1 (hv P h).2)
    (fun P h => reg.start P (hv P h).1 (hv P h).2)
    (fun P h => reg.time P (hv P h).1)
  refine extend_coarse hc (fun P h => (ha P (hv P h).1 (hv P h).2).symm) ?_ ?_
  · intro P h hn
    exact hz P h (by by_contra h₀;exact hn (mem_filter.mpr ⟨h,h₀⟩))
  intro P h
  by_cases he : P = ⊥
  · exact (hz P h he).ge
  rw [ha P h he]
  exact p.actual_nn ss.scale.large (reg.parent P h he)

end Register
end Iris71.Geo
end
end
namespace Iris71
namespace Motion
open Finset
structure Timed (F : Motion) (cut : ℚ) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type} (I : Finset ι) (w t n : ι → ℚ) (z s c b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ w i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*w i ≤ n i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (z < L.level i → P.atClock (L.level i-z) s c b Q) ∧
      Alignment P mode U ∧
      F.SharpLayer ℕ cut U.r₁ U.r₂ J w t n (L.R i) (L.level i)

  sectionAt : ∀ {W a T : ℚ} {J : Finset ι}, SharpRate F cut W a T →
    J ⊆ I → W ≤ (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
      SectionAt ((if mode = 3 then 2 else 3)+1) (L.R i) (L.level i) (mean J w t) a T

end Motion
end Iris71
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
local instance tightBothInf : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

variable {z s c b Q : ℚ} {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {F : Motion}

theorem WindowSurvey.massWitness (ss : WindowSurvey N G C E tab) :
    ∀ i < tab.n, 0 < tab.R i → ∃ j : ℕ, j ≤ N.T ∧ (j:ℚ)/unitC C = tab.level i ∧
      tab.R i ≤ Lens.localMass (N.V j) := by
  intro i hi hR
  obtain ⟨j,he,hr⟩ := ss.raw i hi
  obtain ⟨k,d,hk,hk',_⟩ := ss.base.layer i hi hR
  have heq := he.trans hk'.symm
  rw [div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
  have hjk : j = k := Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
  exact ⟨j,hjk.symm ▸ hk,he,hr⟩

theorem WindowSurvey.tightBase (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : baseProjection.TightSource N C F tab I w t n) :
    F.Timed (baseProjection.cutoff F) 3 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_,h.sectioned
    ⟨orderBoth,alignBoth,rfl⟩ ss.box ss.massWitness⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.otherSynchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

theorem WindowSurvey.tightLeft (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : firstProjection.lens.TightSource N C F tab I w t n) :
    F.Timed (firstProjection.lens.cutoff F) 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_,h.sectioned
    ⟨orderS,alignS,rfl⟩ ss.box ss.massWitness⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.oppositeSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

end Iris71.Geo
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι : Type} {F : Motion} {mode n : ℕ} {m t₀ s δ b Q cut : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β : ℚ}

/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem Timed.stop (h : F.Timed cut mode L I weight t N t₀ s δ b Q)
    (rate : SharpRate F cut W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    {i : ℕ} (hi : i < L.n) (hR : 0 < L.R i) (hρ : ρ ≤ L.R i)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (cap : ∀ P : Residual4 (L.R i),
      (t₀ < L.level i → P.atClock (L.level i-t₀) s δ b Q) →
      z < L.level i-mean J weight t → P.r₁ ≤ g)
    (f : Face n ρ a T g z X₀ U m₀ k α β) :
    L.level i ≤ mean J weight t+z := by
  obtain ⟨P,V,hp,hlink,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi hR
  have hc := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw
    (fun j hj => h.price j (hJ hj))
  by_contra! hz
  have h₀ := cap P hp (by linarith only [hz])
  suffices L.level i-mean J weight t ≤ z by linarith only [this,hz]
  subst n
  cases hlink with
  | base V hv => exact Face.base f hR hρ rate.scale h₀ hv hc
  | left => exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
  | right V hv => exact Face.other f hR hρ rate.scale h₀ hg hv hc
end Iris71.Motion
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι : Type} {F : Motion} {mode n : ℕ} {m t₀ s δ b Q cut : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β v : ℚ}

def StrictCap (t₀ s δ b Q ρ v g : ℚ) : Prop :=
  ∀ {R w : ℚ}, ρ < R → v < w → ∀ P : Residual4 R,
    (t₀ < w → P.atClock (w-t₀) s δ b Q) → P.r₁ ≤ g

theorem cap_strict_one : StrictCap t₀ s δ b Q ρ v 1 := fun _ _ P _ => P.bound

theorem Timed.width (h : F.Timed cut mode L I weight t N t₀ s δ b Q)
    (rate : SharpRate F cut W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    (ht : mean J weight t ≤ z) (hρ : 0 ≤ ρ)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (hv : 0 ≤ v) (cap : StrictCap t₀ s δ b Q ρ v g)
    (f : Face n ρ a T g (v-z) X₀ U m₀ k α β) :
    L.Width ρ v := by
  refine ⟨hv,?_⟩
  intro i hi hr
  by_contra! hh
  have hc := h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
    (fun P hp _ => cap hr hh P hp) f
  linarith

def StrictRoute (n : ℕ) (t₀ s δ b Q ρ a T z v : ℚ) : Prop :=
  0 ≤ v ∧ ∃ g X₀ U m₀ k α β, g ≤ (1:ℚ) ∧ StrictCap t₀ s δ b Q ρ v g ∧
    Face n ρ a T g (v-z) X₀ U m₀ k α β

theorem Timed.average (h : F.Timed cut mode L I weight t N t₀ s δ b Q)
    (rate : SharpRate F cut W a T) (hn : n = if mode = 3 then 2 else 3)
    {D : ℕ} (hd : 0 < D) (x : ℕ → ℚ)
    (paths : ∀ j < D, L.Width (strip D j) (x j) ∨ StrictRoute n t₀ s δ b Q (strip D j) a T z (x j))
    (budget : ∑ j ∈ range D, x j < (D:ℚ)*m) :
    AtMass I weight t W z := by
  intro J hJ _ hw
  by_contra! hh
  apply not_le_of_gt budget
  apply L.integrate hd
  intro j hj
  rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
  · exact hw'
  exact h.width rate hJ hw hh.le (strip_nonneg _ _) hn hg hv hc hf
end Iris71.Motion
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
structure Terms (E : ℚ) where
  g : Motion
  h : Motion
  gl : DualRate
  hl : DualRate
  gc : baseProjection.Compatible g E
  hc : firstProjection.lens.Compatible h E
  gm : baseProjection.coeff * 3 ≤ g.Y
  hm : firstProjection.lens.coeff * 3 ≤ h.Y
  limits : h.L = g.L
  amount : h.A = g.A
  gv : gl.Valid g 100000000 (baseProjection.cutoff g)
  hv : hl.Valid h 100000000 (firstProjection.lens.cutoff h)

def bill0 : Terms (15959/1000) where
  g := mg0
  h := mh0
  gl := dg0
  hl := dh0
  gc := by constructor <;> norm_num [mg0,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh0,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg0]
  hm := by norm_num [Projection.lens,mh0]
  limits := rfl
  amount := rfl
  gv := by
    convert okg0 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg0]
  hv := by
    convert okh0 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh0]

def bill1 : Terms (16374/1000) where
  g := mg1
  h := mh1
  gl := dg1
  hl := dh1
  gc := by constructor <;> norm_num [mg1,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh1,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg1]
  hm := by norm_num [Projection.lens,mh1]
  limits := rfl
  amount := rfl
  gv := by
    convert okg1 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg1]
  hv := by
    convert okh1 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh1]

def bill2 : Terms (17555/1000) where
  g := mg2
  h := mh2
  gl := dg2
  hl := dh2
  gc := by constructor <;> norm_num [mg2,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh2,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg2]
  hm := by norm_num [Projection.lens,mh2]
  limits := rfl
  amount := rfl
  gv := by
    convert okg2 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg2]
  hv := by
    convert okh2 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh2]

def bill3 : Terms (16095/1000) where
  g := mg3
  h := mh3
  gl := dg3
  hl := dh3
  gc := by constructor <;> norm_num [mg3,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh3,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg3]
  hm := by norm_num [Projection.lens,mh3]
  limits := rfl
  amount := rfl
  gv := by
    convert okg3 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg3]
  hv := by
    convert okh3 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh3]

def bill4 : Terms (10751/1000) where
  g := mg4
  h := mh4
  gl := dg4
  hl := dh4
  gc := by constructor <;> norm_num [mg4,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh4,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg4]
  hm := by norm_num [Projection.lens,mh4]
  limits := rfl
  amount := rfl
  gv := by
    convert okg4 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg4]
  hv := by
    convert okh4 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh4]
end Iris71.Certificate.Interval
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate.Corridor Iris71.Dual
open Iris71.Certificate (rat)
open scoped Classical
variable {G C M : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {rows : Layers (value M)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop}
variable {a : Certificate.Interval.Terms E}

structure Screening {E : ℚ} (a : Certificate.Interval.Terms E)
    (pool : Finset (Ideal R)) (r : Ideal R → Entry) : Prop where
  invoices : Lens.Invoices a.g pool id (fun P => (r P).N)
  base : ∀ P ∈ pool, (r P).g ≠ 0 →
    baseProjection.Screen a.g P ∧ a.g.f * (r P).g ≤ (r P).N
  projected : ∀ P ∈ pool, (r P).h ≠ 0 →
    firstProjection.lens.Screen a.h P ∧ a.h.f * (r P).h ≤ (r P).N

structure FourSources {E : ℚ} (a : Certificate.Interval.Terms E) (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ}
    (rows : Layers (value M)) (i : Bin) (pool : Finset (Ideal R)) (r : Ideal R → Entry) : Prop where
  g : baseProjection.TightSource N C a.g rows pool (fun P => (r P).g)
    (fun P => (r P).t) (fun P => (r P).N)
  h : firstProjection.lens.TightSource N C a.h rows pool (fun P => (r P).h)
    (fun P => (r P).t) (fun P => (r P).N)
  B : CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
    (fun P => (r P).H) (fun P => (r P).t)
  J : CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
    (fun P => (r P).J) (fun P => (r P).t)
  jet : a.g.Timed (baseProjection.cutoff a.g) 3 rows pool (fun P => (r P).g)
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
  plane : a.h.Timed (firstProjection.lens.cutoff a.h) 5 rows pool (fun P => (r P).h)
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)

theorem Register.sources (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (loc : Located N C rows fees l i j) (bill : Screening a pool r)
    (sg : baseProjection.Rebates a.g pool id (fun P => (r P).g))
    (sh : firstProjection.lens.Rebates a.h pool id (fun P => (r P).h)) :
    FourSources a N C rows i pool r := by
  have hg := reg.tight ss Lens.flight_thin a.gm a.gc bill.invoices Entry.g sg (by
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Entry.g,(reg.idle P hp he).1]
      rfl
    refine ⟨hn,?_,bill.base P hp hw⟩
    unfold Entry.g at hw ⊢
    split_ifs at hw ⊢
    · exact reg.jet P hp hn
    contradiction)
  have inv : Lens.Invoices a.h pool id (fun P => (r P).N) := by
    intro F hf hu hs hcost I hI hi
    rw [a.amount]
    rw [a.limits] at hcost
    exact bill.invoices F hf hu hs hcost I hI hi
  have hh := reg.tight ss (Lens.project_thin firstProjection) a.hm a.hc inv Entry.h sh (by
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Entry.h,(reg.idle P hp he).1]
      rfl
    refine ⟨hn,?_,bill.projected P hp hw⟩
    unfold Entry.h at hw ⊢
    split_ifs at hw ⊢
    · exact reg.first P hp hn
    contradiction)
  exact ⟨hg,hh,reg.outer ss loc.valid firstProjection Entry.H ss.left reg.first
    (fun P hp he => (reg.idle P hp he).2.1),
    reg.outer ss loc.valid secondProjection Entry.J ss.right reg.second
      (fun P hp he => (reg.idle P hp he).2.2),
    ss.tightBase loc.lower hg,ss.tightLeft loc.lower hh⟩
end Iris71.Geo
end
end
section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance tagShadowInf : Infinite (Generic 1) :=
  Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f F : R} {r : ℚ} {d : ℕ → ℕ}

/-- The loss in first mixed degree for a factor that survives restriction of
the first seed. The normalization is chosen so the whole box has cost 88024. -/
def tagLoss (f : R) : ℚ :=
  3/4 * (staticFee slots f / spaceVolume) + (wt (seedF slots 1) f:ℚ)*88024/(4*276800)

theorem tagLoss_nn (f : R) : 0 ≤ tagLoss f :=
  add_nonneg (mul_nonneg (by norm_num) (div_nonneg (area_pos _ _) (by norm_num [spaceVolume])))
    (by positivity)

theorem tagLoss_mul (hc : c ≠ 0) (hf : f ≠ 0) :
    tagLoss (c*f) = tagLoss c + tagLoss f := by
  simp only [tagLoss,staticFee,area_formula,wt,
    sup_weight_mul_field _ (jetF_add slots) hc hf,
    sup_weight_mul_field _ (idxF_add slots) hc hf,
    sup_weight_mul_field _ (seedF_add slots 1) hc hf,Nat.cast_add]
  ring

theorem tagLoss_pow (hc : c ≠ 0) (n : ℕ) : tagLoss (c^n) = n*tagLoss c := by
  unfold tagLoss staticFee
  rw [area_formula,area_formula,wt_pow (jetF_add slots) hc,wt_pow (idxF_add slots) hc,
    wt_pow (seedF_add slots 1) hc]
  push_cast
  ring

theorem tagLoss_max (hf : f ∈ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits) :
    tagLoss f ≤ 88024 - (3/4 * (jetArea 3 3 / spaceVolume) + 88024/(4*276800)) := by
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  have h₁' : (wt (jetF slots) f:ℚ) ≤ 88021 := by exact_mod_cast h₁
  have h₂' : (wt (idxF slots) f:ℚ) ≤ 28892 := by exact_mod_cast h₂
  have h₃' : (wt (seedF slots 1) f:ℚ) ≤ 276799 :=
    by exact_mod_cast (show wt (seedF slots 1) f ≤ 276799 from h₃ 1)
  norm_num [tagLoss,staticFee,area_formula,spaceVolume]
  linarith only [h₁',h₂',h₃']

theorem tagLoss_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d) :
    ratio d 1 * 88024 = tagLoss f +
      (3/4 * (jetArea 3 3 / spaceVolume) + 88024/(4*276800)) := by
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₄ := unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) hb
  have he : d 0 = spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₄
  rw [mul_div_right_comm] at ht₄
  unfold ratio
  rw [ht₄]
  simp only [tagLoss,staticFee,area_formula,Nat.cast_add]
  push_cast
  ring

theorem tag_forced_width (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits) (hF : F ≠ 0)
    (hd : ∀ f ∈ U, F ∣ f)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d) :
    p.four.r₁ * 88024 + tagLoss F ≤ 88024 := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsS Ω) U = ⊥ := by simp [liftSystem,hz]
    apply p.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  have hV := discount_ne hn hd
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hV
  let V := discount (discount U F) c
  have hm : multiple (F*c) V = U := by
    rw [show multiple (F*c) V = multiple F (multiple c V) from by
      apply le_antisymm
      · rintro _ ⟨g,hg,rfl⟩
        exact ⟨c*g,⟨g,hg,rfl⟩,(mul_assoc F c g).symm⟩
      rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,mul_assoc F c g⟩]
    rw [show multiple c V = discount U F from multiple_discount _ hdiv,
      multiple_discount _ hd]
  have hsub : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (divide_box slots hF (hv h))
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hsub
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hV hdiv)).choose
  have hh := tagLoss_width (d:=d) (r:=r) (mul_ne_zero hF hc) hpr hf ht
    (by rw [hm];exact p)
  have hcf : F*(c*f) ∈ U := hf
  have hk := tagLoss_max (hv hcf)
  rw [tagLoss_mul hF (mul_ne_zero hc ht.1),tagLoss_mul hc ht.1] at hk
  change ratio d 1 * 88024 + tagLoss F ≤ 88024
  linarith only [hk,hh,tagLoss_nn c]

variable {N : Net Ω (Fin 5)} {C D : ℕ} {z k : ℚ}
local notation "unitC" => Atlas71.Physical.factor

/-- A common factor accumulating after time z forces an affine upper
bound on the first residual of each section. -/
def TagShadow (N : Net Ω (Fin 5)) (C : ℕ) (z k : ℚ) : Prop :=
  ∀ {t : ℕ} {r : ℚ} {d : ℕ → ℕ}, t ≤ N.T →
  ∀ p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 r d,
    p.four.r₁ ≤ 1 - k*((t:ℚ)/unitC C - z)

theorem tag_shadow_of_force (hc : 0 < C) (hd : 0 < D) (hk : 0 ≤ k)
    (hcost : k*D ≤ tagLoss F*C)
    (hb : ∀ t, N.V t ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hn : F ≠ 0) (hf : ∀ i ≤ N.T, ∀ j : ℕ,
      z*unitC C + (j:ℚ)*D < i → ∀ f ∈ N.V i, F^(j+1) ∣ f) :
    TagShadow N C z k := by
  intro t r d ht p
  have hC : 0 < (C:ℚ) := by exact_mod_cast hc
  have hD : 0 < (D:ℚ) := by exact_mod_cast hd
  have hcu : 0 < unitC C := by unfold Atlas71.Physical.factor; positivity
  rcases le_or_gt ((t:ℚ)/unitC C) z with h|h
  · linarith only [p.four.bound,mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr h)]
  let y := ((t:ℚ)-z*unitC C)/D
  have hy : 0 < y := div_pos (sub_pos.mpr ((lt_div_iff₀ hcu).mp h)) hD
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hy).ne'
  have hj₁ : (j:ℚ) < y := Nat.lt_ceil.mp (by rw [hj]; omega)
  have hj₂ := Nat.le_ceil y
  rw [hj,Nat.cast_succ] at hj₂
  have hlt : z*unitC C + (j:ℚ)*D < t := by
    linarith only [(lt_div_iff₀ hD).mp hj₁]
  have hh := tag_forced_width (hb t) (pow_ne_zero (j+1) hn) (hf t ht j hlt) p
  rw [tagLoss_pow hn,Nat.cast_succ] at hh
  have hs := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hj₂) hk
  have hs' := mul_le_mul_of_nonneg_left hcost (show 0 ≤ (j:ℚ)+1 by positivity)
  have he : ((t:ℚ)/unitC C)*unitC C = t := div_mul_cancel₀ _ hcu.ne'
  unfold Atlas71.Physical.factor at *
  apply le_of_mul_le_mul_right _ hC
  linarith only [mul_le_mul_of_nonneg_right hh hC.le,hs,hs',congrArg (fun a : ℚ => k*a) he]

open DivisorBox
open Iris71.Certificate.Corridor (Bounded)
variable {G M : ℕ} {E : ℚ} {tab : Layers (Iris71.Dual.val M)}

theorem tagLoss_min (hx : 4 ≤ wt (jetF slots) F) (hy : 1 ≤ wt (idxF slots) F)
    (hb : 6 ≤ wt (seedF slots 1) F) : (304:ℚ)/100 ≤ tagLoss F := by
  have hx' : (4:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast hx
  have hy' : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast hy
  have hb' : (6:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast hb
  rw [tagLoss,staticFee,area_formula,spaceVolume]
  linarith only [hx',hy',hb']

/-- A divisor outside the two smaller tag classes reduces the first
    residual of the section in every subsequent layer. -/
theorem WindowSurvey.tagAlternative (ss : WindowSurvey N G C E tab)
    (b : Bounded N (z*unitC C) G C) :
    TagShadow N C z (304/100) ∨
    ∀ {F}, Force N (z*unitC C) C F → Slim F ∧
      (4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → wt (seedF slots 1) F ≤ 5) := by
  by_cases h : TagShadow N C z (304/100)
  · exact .inl h
  right
  intro F hf
  refine ⟨b.moving hf,?_⟩
  intro hx hy
  by_contra! h'
  exact h (tag_shadow_of_force ss.weights.pos ss.weights.pos (by norm_num)
    (mul_le_mul_of_nonneg_right (tagLoss_min hx hy h') (Nat.cast_nonneg _)) ss.box hf.1 hf.2)

variable {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {H : Motion}

/-- The pressure witness and this shadow witness may use different
    projections, so each estimate can be applied independently. -/
theorem WindowSurvey.tightTag (ss : WindowSurvey N G C E tab)
    (hs : TagShadow N C z k)
    (h : baseProjection.TightSource N C H tab I w t n)
    {J : Finset κ} (hJ : J ⊆ I) (hpos : 0 < ∑ j ∈ J, w j)
    {i : ℕ} (hi : i < tab.n) (hR : 0 < tab.R i) :
    ∃ (P : Residual4 (tab.R i)) (U : Residual3 (tab.R i)),
      P.r₁ ≤ 1-k*(tab.level i-z) ∧
      Motion.Alignment P 3 U ∧
      H.SharpLayer ℕ (baseProjection.cutoff H) U.r₁ U.r₂ J w t n (tab.R i) (tab.level i) := by
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
  have htop := hs hj u
  rw [he] at htop
  exact ⟨u.four,q.three,htop,.base q.three hc,h.layer J hJ hpos i hi hR j d hj he q⟩
end Iris71.Geo
end
end
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
def budget (n : ℕ) : ℚ := (n:ℚ)/10000000000000000
end Iris71.Certificate.Corridor.Auction
namespace Iris71.Residual4
variable {R s h u q Q x y z ρ d b D : ℚ} {P : Residual4 R}

lemma clock_short (hP : P.atClock u s d b Q) (hd : 0 < d) (hs : h ≤ s) (hl : d ≤ h)
    (hb : 0 < b) (hu : s < u) :
    P.atClock u h d b Q := by
  have h₀ := hd.trans_le hl
  have h₁ := h₀.trans_le hs
  have h₂ := h₁.trans hu
  have h₃ := hs.trans_lt hu
  have h₄ := hl.trans h₃.le
  unfold atClock at *
  rw [min_eq_right hu.le,min_eq_right h₄,mul_div_cancel_right₀ _ hd.ne',ite_eq_right hu.not_ge] at hP
  rw [min_eq_right h₃.le,min_eq_right h₄,mul_div_cancel_right₀ _ hd.ne',ite_eq_right h₃.not_ge]
  apply le_of_mul_le_mul_right _ h₁
  have hA := sub_nonneg.mpr P.step₂
  have hB := sub_nonneg.mpr P.step₃
  have hC := sub_nonneg.mpr P.step₄
  have hc : 0 ≤ (d+b)/(u+b) := by positivity
  have he : 0 ≤ b/(u+b) := by positivity
  have hm : 0 ≤ (h+b)/(u+b)*s-(s+b)/(u+b)*h := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div]
    exact div_nonneg (by linarith only [mul_le_mul_of_nonneg_right hs hb.le]) (by positivity)
  unfold post at *
  linarith only [mul_le_mul_of_nonneg_right hP h₀.le,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr P.bound),
    mul_nonneg hm hA,mul_nonneg hm (mul_nonneg hc hB),
    mul_nonneg hm (mul_nonneg hc (mul_nonneg he hC))]

/-- A test at the largest pre-cutoff permits the post-cutoff estimate
    at the smallest gap, without assuming continuity at the switch. -/
lemma atClock.restrict (hP : P.atClock u s d b Q) (hd : 0 < d) (hdD : d ≤ D)
    (hD : D ≤ h) (hs : h ≤ s) (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q)
    (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z^3 ≤ ρ^2) (hz₁ : z ≤ 1) (hz₂ : ρ ≤ z)
    (hx : 0 ≤ x) (hu : x < u)
    (hpre : x < s → earlyUpper (clockBand D b x) (b/(x+b)) z ρ ≤ q*x^2*min x D/D) :
    P.atClock u h D b Q := by
  have h₀ := hd.trans_le hdD
  have h₁ := h₀.trans_le hD
  have h₂ := h₁.trans_le hs
  have h₃ := hx.trans_lt hu
  have hd' := hP.widen h₃ h₂ hd hb.le (hq.le.trans hQ) hdD
  rcases lt_or_ge s u with hh|hh
  · exact clock_short hd' h₀ hs hD hb hh
  unfold atClock at hd'
  rw [min_eq_left hh,ite_eq_left hh] at hd'
  have hP' := (hd'.trans (P.early_cap hρ hR hz hz₁ hz₂ hx hu h₀ hb)).trans
    (hpre (hu.trans_le hh))
  exfalso
  apply hP'.not_gt
  apply (div_lt_div_iff_of_pos_right h₀).mpr
  have hx' := le_min hx h₀.le
  have hu' := lt_min h₃ h₀
  calc
    _ ≤ q*x^2*min u D := by gcongr
    _ < q*u^2*min u D := by gcongr
    _ ≤ Q*u^2*min u D := by gcongr
    _ = _ := by ring
end Iris71.Residual4
namespace Iris71.Certificate.Corridor.ExtraJet
open Residual4
set_option maxHeartbeats 2300000

structure Range where
  n : ℕ
  q : ℕ
  first : ℕ
  top : ℕ
  gap : ℕ

structure Valid (r : Range) (s d Q z : ℚ) : Prop where
  count : 0 < r.n
  active : 0 < r.q
  low : 215000 < r.top
  good : r.top-215000 ≤ r.first
  positive : 0 < d
  cap : d ≤ value (r.top-215000)
  price : rat 200 r.q ≤ Q
  prior : value r.first ≤ s
  limit : s ≤ value r.gap
  shade : z ≤ value (r.gap+215100)

structure Witness where
  kind : ℕ
  x : ℕ
  p : ℕ
  y : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  b : ℕ

def before (r : Range) (w : Witness) (a i : ℕ) :=
  w.x-215000 < r.gap →
  clockPre r.n 100000000 (r.top-215000) 170000 r.q 200 (w.x-215000) a i
instance (r : Range) (w : Witness) (a i : ℕ) : Decidable (before r w a i) := by
  unfold before;infer_instance

def Witness.test (r : Range) (m A T a : ℕ) (w : Witness) (i : ℕ) : Bool :=
  decide (215000 ≤ w.x) &&
  if w.kind = 0 then
    decide (before r w a i ∧ w.p ≤ 100000000 ∧ w.p^4*r.n ≤ i*100000000^4 ∧
      clockPost 100000000 r.first (r.top-215000) 170000 r.q 200 (max (w.x-215000) r.first) w.p)
  else if w.kind = 4 then decide (T ≤ A ∧ m+A ≤ w.x)
  else
    (decide (m ≤ w.x) && motionGTest r.n 100000000 A T (w.x-m) w.p w.u w.v w.b i) &&
    if w.kind = 3 then decide (100*100000000 + 304*(r.gap+215100) ≤ 100*w.p + 304*w.x)
    else decide (100000000 ≤ w.p ∨ before r w a i ∧
      clockTest r.n 100000000 r.first (r.top-215000) 170000 r.q 200 (w.x-215000) w.p w.y w.t i)

variable {r : Range} {w : Witness} {s d Q z R l : ℚ} {i m A T : ℕ}
variable {root : ℕ → ℕ} {P : Residual4 R}

lemma cap (h : Valid r s d Q z) (hZ : rankTest r.n 100000000 root = true)
    (hi : i < r.n) (hR : strip r.n i < R) (hx : value w.x < l) (ht : 215000 ≤ w.x)
    (hP : value 215000 < l → P.atClock (l-value 215000) s d (value 170000) Q)
    (hc : before r w (root i) i) :
    P.atClock (l-value 215000) (value r.first) (value (r.top-215000)) (value 170000) Q ∧
    (value (w.x-215000) < value r.first →
      earlyUpper (clockBand (value (r.top-215000)) (value 170000) (value (w.x-215000)))
        (value 170000 / (value (w.x-215000)+value 170000)) (value (root i)) (strip r.n i) ≤
      rat 200 r.q * value (w.x-215000)^2 * min (value (w.x-215000)) (value (r.top-215000)) /
        value (r.top-215000)) := by
  have hS : 0 < (100000000:ℕ) := by decide
  have hv := h.low
  have hd : 0 < r.top-215000 := by omega
  have hg := (rat_le hS).mpr h.good
  obtain ⟨hz,hz₁,hz₂⟩ := rankTest.sound h.count hS hZ hi
  have pre : value (w.x-215000) < s →
      earlyUpper (clockBand (value (r.top-215000)) (value 170000) (value (w.x-215000)))
        (value 170000 / (value (w.x-215000)+value 170000)) (value (root i)) (strip r.n i) ≤
      rat 200 r.q * value (w.x-215000)^2 * min (value (w.x-215000)) (value (r.top-215000)) /
        value (r.top-215000) := by
    intro hlt
    have hu : w.x-215000 < r.gap :=
      lt_of_not_ge fun he => (hlt.trans_le h.limit).not_ge ((rat_le hS).mpr he)
    simpa only [rat_min_cap hS] using
      clockPre.sound hS h.count (by decide) hd (by decide) hi hz (hc hu)
  have ht' := ((rat_le hS).mpr ht).trans_lt hx
  exact ⟨(hP ht').restrict h.positive h.cap hg h.prior (rat_pos hS (by decide))
    (rat_pos (by decide) h.active) h.price (strip_nonneg _ _) hR hz₂ (rat_one hS hz) hz₁
    (rat_nonneg _ _) (by rw [rat_sub ht];linarith only [hx]) pre,
    fun u => pre (u.trans_le h.prior)⟩

lemma pure (h : Valid r s d Q z) (hZ : rankTest r.n 100000000 root = true)
    (hi : i < r.n) (hR : strip r.n i < R) (hx : value w.x < l) (ht : 215000 ≤ w.x)
    (hP : value 215000 < l → P.atClock (l-value 215000) s d (value 170000) Q)
    (hc : before r w (root i) i) (hp : w.p ≤ 100000000)
    (hr : w.p^4*r.n ≤ i*100000000^4)
    (hh : clockPost 100000000 r.first (r.top-215000) 170000 r.q 200 (max (w.x-215000) r.first) w.p) :
    False := by
  have hS : 0 < (100000000:ℕ) := by decide
  have h₀ := h.low
  have hd : 0 < r.top-215000 := by omega
  have hs := hd.trans_le h.good
  obtain ⟨hz,hz₁,hz₂⟩ := rankTest.sound h.count hS hZ hi
  obtain ⟨ha,hb⟩ := cap h hZ hi hR hx ht hP hc
  have hv : ClockCheck (rat 200 r.q) (value r.first) (value (r.top-215000))
      (value 170000) (strip r.n i) (value (w.x-215000)) (value w.p) (value (root i)) := by
    refine ⟨rat_nonneg _ _,pow_fraction h.count hS hr,hz₂,rat_nonneg _ _,rat_one hS hp,
      hz₁,rat_one hS hz,hb,?_⟩
    unfold value
    rw [←rat_max hS]
    exact clockPost.sound (s:=r.first) (v:=r.q) (r:=200) (b:=170000) (u:=max (w.x-215000) r.first) hS (by decide) (by decide) hp hh
  have hu := clock_le ⟨P,ha⟩ (sub_pos.mpr (((rat_le hS).mpr ht).trans_lt hx))
    (rat_pos hS hs) (rat_pos hS hd) ((rat_le hS).mpr h.good) (rat_pos hS (by decide))
    (rat_pos (by decide) h.active) h.price (strip_nonneg _ _) hR hv
  change l - value 215000 ≤ rat 100000000 (w.x-215000) at hu
  rw [rat_sub ht] at hu
  unfold value at hx hu
  linarith only [hu,hx]
end Iris71.Certificate.Corridor.ExtraJet
namespace Iris71.Certificate.Corridor.ExtraJet
set_option maxHeartbeats 2600000
variable {r : Range} {w : Witness} {s d Q z R l : ℚ} {i m A T : ℕ}
variable {root : ℕ → ℕ} {P D : Residual4 R} {U V : Residual3 R}

def Move (U : Residual3 R) (l : ℚ) (m A T : ℕ) :=
  (max 0 (l-value m-value A*(1-U.r₁)))^2 ≤ (value T)^2*(U.r₁^2-U.r₂)

lemma base (hn : 0 < r.n) (hR : strip r.n i < R) (hx : value w.x < l)
    (hz : m ≤ w.x)
    (hm : motionGTest r.n 100000000 A T (w.x-m) w.p w.u w.v w.b i = true)
    (hp : P.r₁ ≤ value w.p) (ha : Motion.Alignment P 3 U) (hc : Move U l m A T) : False := by
  cases ha with
  | base U hlink =>
    have hS : 0 < (100000000:ℕ) := by decide
    have hR₀ := (strip_nonneg r.n i).trans_lt hR
    let y := min 1 (4*P.r₁-3*U.r₁)
    have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
    have hy₁ : y ≤ 1 := min_le_left ..
    have ha : 3*U.r₁+y ≤ 4*rat 100000000 w.p := by
      have hd : y ≤ 4*P.r₁-3*U.r₁ := min_le_right ..
      unfold value at hp
      linarith only [hd,hp]
    have hvol : U.r₁*R ≤ y*U.r₂^2 := by
      calc
        U.r₁*R ≤ U.r₁*(y*U.r₃) := mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
        _ = y*(U.r₁*U.r₃) := by ring
        _ ≤ y*U.r₂^2 := mul_le_mul_of_nonneg_left U.hodge₂ hy.le
    have hlt := motionGTest.sound (m:=l-value m) hS hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
      hy₁ ha hvol hc
    rw [rat_sub hz] at hlt
    unfold value at hlt hx
    linarith only [hlt,hx]

lemma trivial_bound (hR : 0 < R) (hm : Move U l m A T) (ht : T ≤ A) :
    l ≤ value (m+A) := by
  have ha : 0 ≤ value A := rat_nonneg _ _
  have hu : 0 < U.r₁ := U.pos₁ hR
  have hv : 0 ≤ U.r₂ := (U.pos₂ hR).le
  have hle : value T ≤ value A := (rat_le (by decide : (0:ℕ)<100000000)).mpr ht
  have ht' : 0 ≤ value T := rat_nonneg _ _
  have hmax : max 0 (l-value m-value A*(1-U.r₁)) ≤ value A * U.r₁ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_trans hm
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hv) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht' hle 2) (sq_nonneg _)
  change l ≤ rat 100000000 (m+A)
  rw [rat_add]
  have h := (le_max_right _ _).trans hmax
  unfold value at h
  linarith only [h]

theorem Witness.sound (h : Valid r s d Q z) (hZ : rankTest r.n 100000000 root = true)
    (hi : i < r.n) (hR : strip r.n i < R)
    (hP : value 215000 < l → P.atClock (l-value 215000) s d (value 170000) Q)
    (hu : Motion.Alignment P 3 U) (hc : Move U l m A T)
    (hD : D.r₁ ≤ 1-(304/100)*(l-z))
    (hv : Motion.Alignment D 3 V) (hd : Move V l m A T)
    (ht : w.test r m A T (root i) i = true) : l ≤ value w.x := by
  have hS : 0 < (100000000:ℕ) := by decide
  by_contra! hx
  unfold test at ht
  obtain ⟨ht,hh⟩ := (Bool.and_eq_true _ _).mp ht
  have ht' := of_decide_eq_true ht
  split at hh
  · obtain ⟨hb,hp,hr,hf⟩ := of_decide_eq_true hh
    exact pure h hZ hi hR hx ht' hP hb hp hr hf
  split at hh
  · obtain ⟨hb,hx'⟩ := of_decide_eq_true hh
    exact hx.not_ge ((trivial_bound ((strip_nonneg _ _).trans_lt hR) hc hb).trans ((rat_le hS).mpr hx'))
  obtain ⟨hh,hj⟩ := (Bool.and_eq_true _ _).mp hh
  obtain ⟨hz,hm⟩ := (Bool.and_eq_true _ _).mp hh
  have hz' := of_decide_eq_true hz
  split at hj
  · apply base h.count hR hx hz' hm _ hv hd
    have hx' := (Nat.cast_le (α:=ℚ)).mpr (of_decide_eq_true hj)
    push_cast at hx'
    have hs := h.shade
    unfold value rat at hx hs ⊢
    push_cast at hs
    linarith only [hx',hx,hs,hD]
  apply base h.count hR hx hz' hm _ hu hc
  rcases of_decide_eq_true hj with hp|⟨hpre,ct⟩
  · exact P.bound.trans ((one_le_div (by norm_num : (0:ℚ) < (100000000:ℕ))).mpr
      (by exact_mod_cast hp))
  have h₁ := h.low
  have h₂ : 0 < r.top-215000 := by omega
  have hg := h.good
  have hs := h₂.trans_le hg
  exact (clockTest.sound h₂ hg h.count rfl hs h₂ hg (by decide) (by decide) h.active ct
    (cap h hZ hi hR hx ht' hP hpre).1 h.price hR
    (by rw [rat_sub ht'];unfold value at hx; exact sub_lt_sub_right hx _)).le
end Iris71.Certificate.Corridor.ExtraJet
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def S : ℕ := 100000000
def rates : DualRate := Iris71.Certificate.Interval.dg0

structure Record where
  A : ℕ
  T : ℕ
  witnesses : ℕ → Witness

def Record.checked (o : Record) (r : Range) (M W z : ℕ) (root : ℕ → ℕ) : Bool :=
  rates.check S W o.A o.T &&
  decide (sumN r.n (fun i => (o.witnesses i).x) < r.n*M) &&
  allN r.n (fun i => (o.witnesses i).test r z o.A o.T (root i) i)

variable {M G C : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {E s d Q z : ℚ} {F : Motion} {ι : Type} {I : Finset ι} {w t v : ι → ℚ}
variable {r : Range} {root : ℕ → ℕ} {o : Record} {W y : ℕ}

structure Source (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ} (L : Layers (value M))
    (I : Finset ι) (w t v : ι → ℚ) (s d Q z : ℚ) (F : Motion) : Prop where
  origin : baseProjection.TightSource N C F L I w t v
  lower : EitherPane N C L (value 215000) s d (value 170000) Q
  tag : TagShadow N C z (304/100)
  rate : rates.Valid F S (baseProjection.cutoff F)

theorem Record.bound (sv : WindowSurvey N G C E L) (h : Valid r s d Q z)
    (src : Source N C L I w t v s d Q z F) (hZ : rankTest r.n S root = true)
    (hk : o.checked r M W y root = true) : AtMass I w t (value W) (value y) := by
  intro J hJ hp hW
  by_contra! hy
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hk
  obtain ⟨⟨hs,hc⟩,hd⟩ := hk
  have hs₀ : 0 < S := by decide
  have hr := DualRate.check.sound hs₀ src.rate hs
  have together := sv.tightBase src.lower src.origin
  have hw := fun i hi => together.nonneg i (hJ hi)
  have hprice := fun i hi => together.price i (hJ hi)
  have bound (j : ℕ) (hj : j < r.n) :
      L.Width (strip r.n j) (value (o.witnesses j).x) := by
    refine ⟨rat_nonneg _ _,?_⟩
    intro i hi hh
    have hR := (strip_nonneg _ _).trans_lt hh
    obtain ⟨P,U,hP,ha,hf⟩ := together.layer J hJ hp i hi hR
    obtain ⟨D,V,hD,hb,hg⟩ := sv.tightTag src.tag src.origin hJ hp hi hR
    refine Witness.sound h hZ hj hh hP ha ?_ hD hb ?_ (hd j hj)
    · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hf.moving hr hw hW hprice)
    · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hg.moving hr hw hW hprice)
  have hl := L.integrate h.count bound
  have hl' := rat_lt hs₀ hc
  rw [rat_sum] at hl'
  apply hl'.not_ge
  refine le_trans ?_ hl
  unfold value rat S
  push_cast
  exact le_of_eq (by ring)
end Iris71.Certificate.Corridor.ExtraJet
end
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
open Auction
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

inductive Every (p : ℕ → Prop) : ℕ → Prop
  | nil : Every p 0
  | step {j : ℕ} (prev : Every p j) (here : p j) : Every p (j+1)

theorem Every.get {p : ℕ → Prop} {n : ℕ} (h : Every p n) (j : ℕ) (hj : j < n) : p j := by
  induction h with
  | nil => omega
  | @step n _ here ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
    · exact he.symm ▸ here
    · exact ih hl

structure Complete (r : Range) (M : ℕ) (root : ℕ → ℕ) (J : Rows) : Prop where
  rank : rankTest r.n S root = true
  ends : J.z 0 ≤ 215000 ∧ r.top < J.z (J.last+1)
  lines : Every (fun j => ∃ o : Record, o.checked r M (J.w j) (J.z (j+1)) root = true) (J.last+1)

def pulse (J : Rows) (U B : ℕ) : Bool :=
  allN (J.last+1) fun j => decide (J.w j * (U - J.z j) ≤ B)

variable {M G C : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {E s d Q z : ℚ} {F : Motion} {ι : Type} {I : Finset ι} {w t v : ι → ℚ}
variable {r : Range} {root : ℕ → ℕ} {J : Rows} {U B : ℕ}

theorem Complete.ready (hc : Complete r M root J) (sv : WindowSurvey N G C E L)
    (h : Valid r s d Q z) (src : Source N C L I w t v s d Q z F) :
    J.Ready S 215000 r.top I w t := by
  refine ⟨Dual.val_le.mpr hc.ends.1,rat_lt (by decide : 0 < S) hc.ends.2,?_⟩
  intro j hj
  obtain ⟨o,ho⟩ := hc.lines.get j (Nat.lt_succ_of_le hj)
  exact Record.bound sv h src hc.rank ho

theorem Complete.moment (hc : Complete r M root J) (sv : WindowSurvey N G C E L)
    (h : Valid r s d Q z) (src : Source N C L I w t v s d Q z F)
    (hm : Mass I w t (value 215000) (value r.top)) (hB : pulse J U B = true) :
    (∑ a ∈ I, w a * max 0 (value U - t a)) ≤ Auction.budget B := by
  have hb : 0 ≤ Auction.budget B := by unfold Auction.budget; positivity
  apply Grid.moment (hc.ready sv h src) hm hb
  intro j hj
  have hx : J.w j * (U-J.z j) ≤ B :=
    of_decide_eq_true (allN_eq.mp hB j (Nat.lt_succ_of_le hj))
  change value (J.w j) * max 0 (value U - value (J.z j)) ≤ Auction.budget B
  unfold value
  rcases le_total U (J.z j) with hle|hle
  · rw [max_eq_left (sub_nonpos.mpr ((rat_le (by decide : 0 < 100000000)).mpr hle)),mul_zero]
    exact hb
  · rw [max_eq_right (sub_nonneg.mpr ((rat_le (by decide : 0 < 100000000)).mpr hle)), ← rat_sub hle]
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hx
    unfold rat Auction.budget
    push_cast at hc' ⊢
    linarith only [hc']

end Iris71.Certificate.Corridor.ExtraJet
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mgPeak : Motion :=
  ⟨3,(15480/1000),(179983597752/1332089297027),(95307986/24914673),(69653652330024/33302232425675),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1061/1000)⟩
def dgPeak : DualRate := ⟨1000000000000000000000,3825375753476676173915,2091561053316148558141,2236005877440191966852,24554984,9709959878970549,22587668,5981749139843208,1069060773480662983426,190141913937831687104,387494359063028600089,1061⟩
theorem okgPeak : dgPeak.Valid mgPeak 100000000 (1002473/866200) := by
  constructor <;> norm_num [dgPeak,mgPeak,rat]

def mhPeak : Motion :=
  ⟨4,(15480/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(92871536440032/33302232425675),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dhPeak : DualRate := ⟨1000000000000000000000,2948533260194212332748,2091561053316148558141,2236005877440191966852,31857209,7484268606103768,30116891,4486311854882406,1069060773480662983426,253522551917108916139,909411037038277609301,1000⟩
theorem okhPeak : dhPeak.Valid mhPeak 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dhPeak,mhPeak,rat]

def billPeak : Terms (15480/1000) where
  g := mgPeak
  h := mhPeak
  gl := dgPeak
  hl := dhPeak
  gc := by constructor <;> norm_num [mgPeak,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mhPeak,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mgPeak]
  hm := by norm_num [Projection.lens,mhPeak]
  limits := rfl
  amount := rfl
  gv := by
    convert okgPeak using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mgPeak]
  hv := by
    convert okhPeak using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mhPeak]

end Iris71.Certificate.Interval
end
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def peakRates : DualRate := Iris71.Certificate.Interval.dgPeak

structure PeakRecord where
  A : ℕ
  T : ℕ
  witnesses : ℕ → Witness

def PeakRecord.checked (o : PeakRecord) (r : Range) (M W z : ℕ) (root : ℕ → ℕ) : Bool :=
  peakRates.check S W o.A o.T &&
  decide (sumN r.n (fun i => (o.witnesses i).x) < r.n*M) &&
  allN r.n (fun i => (o.witnesses i).test r z o.A o.T (root i) i)

variable {M G C : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {E s d Q z : ℚ} {F : Motion} {ι : Type} {I : Finset ι} {w t v : ι → ℚ}
variable {r : Range} {root : ℕ → ℕ} {o : PeakRecord} {W y : ℕ}

structure PeakSource (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ} (L : Layers (value M))
    (I : Finset ι) (w t v : ι → ℚ) (s d Q z : ℚ) (F : Motion) : Prop where
  origin : baseProjection.TightSource N C F L I w t v
  lower : EitherPane N C L (value 215000) s d (value 170000) Q
  tag : TagShadow N C z (304/100)
  rate : peakRates.Valid F S (baseProjection.cutoff F)

theorem PeakRecord.bound (sv : WindowSurvey N G C E L) (h : Valid r s d Q z)
    (src : PeakSource N C L I w t v s d Q z F) (hZ : rankTest r.n S root = true)
    (hk : o.checked r M W y root = true) : AtMass I w t (value W) (value y) := by
  intro J hJ hp hW
  by_contra! hy
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hk
  obtain ⟨⟨hs,hc⟩,hd⟩ := hk
  have hs₀ : 0 < S := by decide
  have hr := DualRate.check.sound hs₀ src.rate hs
  have together := sv.tightBase src.lower src.origin
  have hw := fun i hi => together.nonneg i (hJ hi)
  have hprice := fun i hi => together.price i (hJ hi)
  have bound (j : ℕ) (hj : j < r.n) :
      L.Width (strip r.n j) (value (o.witnesses j).x) := by
    refine ⟨rat_nonneg _ _,?_⟩
    intro i hi hh
    have hR := (strip_nonneg _ _).trans_lt hh
    obtain ⟨P,U,hP,ha,hf⟩ := together.layer J hJ hp i hi hR
    obtain ⟨D,V,hD,hb,hg⟩ := sv.tightTag src.tag src.origin hJ hp hi hR
    refine Witness.sound h hZ hj hh hP ha ?_ hD hb ?_ (hd j hj)
    · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hf.moving hr hw hW hprice)
    · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hg.moving hr hw hW hprice)
  have hl := L.integrate h.count bound
  have hl' := rat_lt hs₀ hc
  rw [rat_sum] at hl'
  apply hl'.not_ge
  refine le_trans ?_ hl
  unfold value rat S
  push_cast
  exact le_of_eq (by ring)
end Iris71.Certificate.Corridor.ExtraJet
end
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
open Auction
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

structure PeakComplete (r : Range) (M : ℕ) (root : ℕ → ℕ) (J : Rows) : Prop where
  rank : rankTest r.n S root = true
  ends : J.z 0 ≤ 215000 ∧ r.top < J.z (J.last+1)
  lines : Every (fun j => ∃ o : PeakRecord, o.checked r M (J.w j) (J.z (j+1)) root = true) (J.last+1)

variable {M G C : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {E s d Q z : ℚ} {F : Motion} {ι : Type} {I : Finset ι} {w t v : ι → ℚ}
variable {r : Range} {root : ℕ → ℕ} {J : Rows} {U B : ℕ}

theorem PeakComplete.ready (hc : PeakComplete r M root J) (sv : WindowSurvey N G C E L)
    (h : Valid r s d Q z) (src : PeakSource N C L I w t v s d Q z F) :
    J.Ready S 215000 r.top I w t := by
  refine ⟨Dual.val_le.mpr hc.ends.1,rat_lt (by decide : 0 < S) hc.ends.2,?_⟩
  intro j hj
  obtain ⟨o,ho⟩ := hc.lines.get j (Nat.lt_succ_of_le hj)
  exact PeakRecord.bound sv h src hc.rank ho

theorem PeakComplete.moment (hc : PeakComplete r M root J) (sv : WindowSurvey N G C E L)
    (h : Valid r s d Q z) (src : PeakSource N C L I w t v s d Q z F)
    (hm : Mass I w t (value 215000) (value r.top)) (hB : pulse J U B = true) :
    (∑ a ∈ I, w a * max 0 (value U - t a)) ≤ Auction.budget B := by
  have hb : 0 ≤ Auction.budget B := by unfold Auction.budget; positivity
  apply Grid.moment (hc.ready sv h src) hm hb
  intro j hj
  have hx : J.w j * (U-J.z j) ≤ B :=
    of_decide_eq_true (allN_eq.mp hB j (Nat.lt_succ_of_le hj))
  change value (J.w j) * max 0 (value U - value (J.z j)) ≤ Auction.budget B
  unfold value
  rcases le_total U (J.z j) with hle|hle
  · rw [max_eq_left (sub_nonpos.mpr ((rat_le (by decide : 0 < 100000000)).mpr hle)),mul_zero]
    exact hb
  · rw [max_eq_right (sub_nonneg.mpr ((rat_le (by decide : 0 < 100000000)).mpr hle)), ← rat_sub hle]
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hx
    unfold rat Auction.budget
    push_cast at hc' ⊢
    linarith only [hc']

end Iris71.Certificate.Corridor.ExtraJet
end
end

section
section
set_option maxRecDepth 32000
set_option maxHeartbeats 2600000
set_option autoImplicit false
namespace Iris71.Certificate.Corridor
namespace Settlement

def V : ℚ := 92151602049024/682029720077824
def A : ℚ := 3120000/88024
def B : ℚ := 276800/88024
def H : ℚ := 20*A*B*V
def scale : ℚ := 1000000000000000
def p : ℚ := 2130706433
def start : ℚ := 215/100000
def mid : ℚ := 9/1000
def last : ℚ := 45/100000
def frac : ℚ := 1673/10000

structure Frame where
  mass : ℚ
  slope : ℚ
  gate : ℚ
  stop : ℚ
  upper : ℚ

def mkFrame (M E : ℕ) (i j : Bin) : Frame :=
  ⟨value (M-1),E/1000,value (j.gap+215100),value i.stop,i.hi/200⟩
namespace Frame
variable (d : Frame)
def cut := d.gate - 1/1000000
def blend (x : ℚ) := frac / (d.mass-d.gate+frac*(d.gate-x))
def points := H*d.slope^3/(last*start*mid*d.cut)/scale
def curves := H*d.slope^2*710000000/(d.cut-last)/scale
def j := max d.points (2*d.curves)
def coeff := max 371882391 (6700000*d.slope)
def firstPay := d.j*(d.mass-d.gate)/d.mass
def reserve := max (d.coeff*H*d.slope/scale/(d.gate-d.stop))
    ((95/100-d.firstPay)*(d.mass-d.stop)/(d.mass-d.gate))
def secondPay := d.reserve*(d.mass-d.gate)/(d.mass-d.stop)
def pay := d.firstPay+d.secondPay
def four (b : ℚ) : ℚ := (392000*(p*b+30100)+296000000000)/scale
def trim := max (617/1000) (max (four 5-2373/1000*d.pay) (four 4-2055/1000*d.pay))
def left := d.upper*4*B*V*d.slope^2/(mid-start)
def right := d.upper*4*A*V*d.slope^2/(mid-start)
def surfaces := H*d.slope^3*d.blend start/((mid-start)*(d.cut-start))
def lines := H*d.slope^3*d.blend last/((start-last)*(mid-last)*(d.cut-last))
def rate := max 14175 (16/10000*(d.surfaces/p)^2*scale/p)
def extra := max 0 (14860000000-(mid-start)*scale/(4*B*V*d.slope^2))*d.left
def irregular := (29300000*d.right+d.rate*d.surfaces+d.extra)/scale
def fixedCharge : ℚ := if d.slope = 15255/1000 then 965/1000 else 940/1000
def bill := d.j*d.blend 0+d.reserve*d.blend d.stop+d.trim+d.irregular+(d.fixedCharge+33/1000)
def safe (cost : ℕ) : Prop :=
  0 < d.slope ∧ d.slope ≤ 20 ∧ mid < d.stop ∧ d.stop < d.cut ∧ d.gate < d.mass ∧
  95/100 ≤ d.pay ∧ d.left ≤ 3160590 ∧ d.right ≤ 35650000 ∧
  d.surfaces ≤ 11*p ∧ 61/10*d.lines ≤ 33/1000*scale ∧
  (cost:ℚ)/10000000000000000 + d.bill < 26494/100
instance (cost : ℕ) : Decidable (d.safe cost) := by unfold safe;infer_instance
end Frame
end Settlement
end Iris71.Certificate.Corridor
end

section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Iris71.Certificate.Corridor.Settlement
def audit (M E : ℕ) (cost : Bin → ℕ) (l : List Bin) :=
  l.all fun i => l.all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide ((mkFrame M E i j).safe (cost i)) else true

theorem audit.safe {M E : ℕ} {cost : Bin → ℕ} {l : List Bin}
    (ok : audit M E cost l = true) {i j : Bin} (hi : i ∈ l) (hj : j ∈ l)
    (adjacent : i = j ∨ i.hi = j.lo) :
    (mkFrame M E i j).safe (cost i) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo = j.lo ∨ i.hi = j.lo := adjacent.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,decide_eq_true_eq] using h

def lane : ℕ → List Bin
  | 0 => []
  | 1 => b1_0::lane1
  | 2 => b2_0::lane2
  | 3 => b3_0::lane3
  | 4 => b4_0::lane4
  | _ => []
def price0 (i : Bin) : ℕ :=
  if i.lo = 0 then 1900709614484941729 else
  if i.lo = 1900 then 2168009658641072340 else
  if i.lo = 3000 then 2348088376808221344 else
  if i.lo = 3900 then 2474769109274653100 else
  if i.lo = 4500 then 2523553097143623508 else
  if i.lo = 4830 then 2536225156429050356 else
  if i.lo = 5080 then 2525828433547881501 else
  if i.lo = 5250 then 2528975425424893941 else
  if i.lo = 5380 then 2537978417285935867 else
  if i.lo = 5480 then 2527179010991181037 else
  if i.lo = 5570 then 2535504213290731965 else
  if i.lo = 5650 then 2541378875190387715 else
  if i.lo = 5720 then 2536999002616422410 else
  if i.lo = 5780 then 2540229188360534195 else
  if i.lo = 5830 then 2537846459044870200 else
  if i.lo = 5870 then 2540265583043564607 else
  if i.lo = 5910 then 2536495532948798543 else
  if i.lo = 5940 then 2539480068860953227 else
  if i.lo = 5970 then 2538644362130120267 else
  if i.lo = 5987 then 2538917025011845084 else
  if i.lo = 6004 then 2539625695865883193 else
  if i.lo = 6021 then 2541709898774819058 else
  if i.lo = 6038 then 2542690319871076157 else
  if i.lo = 6055 then 2543160376664974468 else
  if i.lo = 6072 then 2544458793957595582 else
  if i.lo = 6089 then 2545490922815341072 else
  if i.lo = 6106 then 2535776277309535697 else
  if i.lo = 6123 then 2536749302658292205 else
  if i.lo = 6140 then 2538375293998572271 else
  if i.lo = 6160 then 2540252535330562591 else
  if i.lo = 6190 then 2542445057048082906 else
  if i.lo = 6220 then 2542906685854269299 else
  if i.lo = 6250 then 2543366398643218044 else
  if i.lo = 6280 then 2542465305802457542 else
  if i.lo = 6300 then 2541092694863517938 else
  if i.lo = 6320 then 2542244693885320835 else
  if i.lo = 6340 then 2543343713344814969 else
  if i.lo = 6360 then 2542718662789393170 else
  if i.lo = 6380 then 2543747434222878610 else
  if i.lo = 6400 then 2543615490662789342 else
  if i.lo = 6420 then 2544515802008730100 else
  if i.lo = 6440 then 2544549120216460983 else
  if i.lo = 6460 then 2544873746549516054 else
  if i.lo = 6480 then 2545171479492927022 else
  if i.lo = 6500 then 2539513336338939446 else
  if i.lo = 6520 then 2540331708791365913 else
  if i.lo = 6545 then 2539365769773241971 else
  if i.lo = 6570 then 2535900137478704832 else
  if i.lo = 6600 then 2534656616180969696 else
  if i.lo = 6630 then 2532401925997209347 else
  if i.lo = 6660 then 2522038118514146323 else
  if i.lo = 6700 then 2530490924737926858 else
  if i.lo = 6760 then 2535007496399450179 else
  if i.lo = 6820 then 2538511770858357517 else
  if i.lo = 6880 then 2540654475976279180 else
  if i.lo = 6920 then 2541305668315316956 else
  if i.lo = 6960 then 2545048875893549552 else
  if i.lo = 7000 then 2487610185011470853 else
  if i.lo = 7100 then 2496479402448435613 else
  if i.lo = 7250 then 2462472673897816042 else
  if i.lo = 7500 then 2364225381958846645 else
  if i.lo = 7800 then 1724058945992075257 else
  0
theorem audited0 : audit 11912438 15959 price0 (lane 0) = true := by decide +kernel
def price1 (i : Bin) : ℕ :=
  if i.lo = 0 then 1909110305197872769 else
  if i.lo = 2500 then 2156042963403686527 else
  if i.lo = 3700 then 2310320847954496948 else
  if i.lo = 4500 then 2372091339420444358 else
  if i.lo = 5000 then 2403947454323119289 else
  if i.lo = 5400 then 2402474646962995505 else
  if i.lo = 5700 then 2405879433240781472 else
  if i.lo = 6000 then 2398495011855641820 else
  if i.lo = 6300 then 2397525970506952728 else
  if i.lo = 6600 then 2319787218238301920 else
  if i.lo = 6900 then 2245029817749626123 else
  if i.lo = 7200 then 2009665261617661813 else
  if i.lo = 7500 then 1481617363927935696 else
  0
theorem audited1 : audit 12176043 16374 price1 (lane 1) = true := by decide +kernel
def price2 (i : Bin) : ℕ :=
  if i.lo = 0 then 1845179429756741846 else
  if i.lo = 2500 then 2080734691142889476 else
  if i.lo = 3700 then 2250865909115257835 else
  if i.lo = 4500 then 2300079520270654108 else
  if i.lo = 5000 then 2280127171113216079 else
  if i.lo = 5400 then 2296560983268128549 else
  if i.lo = 5700 then 2257299954507161728 else
  if i.lo = 6000 then 2214043118653298897 else
  if i.lo = 6300 then 2162735038303650563 else
  if i.lo = 6600 then 1931915761916935160 else
  if i.lo = 6900 then 1553424805352037095 else
  0
theorem audited2 : audit 12559854 17555 price2 (lane 2) = true := by decide +kernel
def price3 (i : Bin) : ℕ :=
  if i.lo = 0 then 1943336112980918697 else
  if i.lo = 2500 then 2189487287297946772 else
  if i.lo = 3700 then 2321950490927330345 else
  if i.lo = 4500 then 2397170595186930660 else
  if i.lo = 5000 then 2451560019122768708 else
  if i.lo = 5400 then 2430324965106989970 else
  if i.lo = 5700 then 2430143891890804236 else
  if i.lo = 6000 then 2436938466125136041 else
  if i.lo = 6300 then 2427119539348004027 else
  if i.lo = 6600 then 2362088696274946081 else
  if i.lo = 6900 then 2290424131457790329 else
  if i.lo = 7200 then 2171220079227773515 else
  if i.lo = 7500 then 1434321727370460064 else
  0
theorem audited3 : audit 12096628 16095 price3 (lane 3) = true := by decide +kernel
def price4 (_ : Bin) : ℕ := 2537474575885438349
theorem audited4 : audit 13706000 10751 price4 (lane 4) = true := by decide +kernel

def price (k : ℕ) : Bin → ℕ :=
  match k with
  | 0 => price0
  | 1 => price1
  | 2 => price2
  | 3 => price3
  | _ => price4
end Iris71.Certificate.Corridor.Settlement
end
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

namespace Iris71.Certificate.Corridor
open Finset Iris71.Dual
namespace Auction
def coord (j : ℕ) (r : Entry) : ℚ := match j with
  | 0 => r.g
  | 1 => r.h
  | 2 => r.H
  | _ => r.J

namespace Lot
def pay (a : Lot) (r : Entry) := coord a.slot r * max 0 (value a.stop - r.t)
def price (a : Lot) :=
  a.weight * (if a.steps=0 then (a.denom+99999999)/100000000 else 100000000)

variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {a : Lot}
def Full (a : Lot) (I : Finset ι) (r : ι → Entry) : Prop :=
  (∀ i ∈ I, 0 ≤ a.pay (r i)) ∧ (∑ i ∈ I, a.pay (r i)) ≤ budget a.denom

/-- Strict rounding lets us charge at most m units, even at equality in the moment bound. -/
theorem split (ha : a.Full I r) (u : ι → ℕ)
    (h : ∀ i ∈ I, 0 < u i → (u i:ℚ)*budget a.denom < ((a.steps:ℚ)+1)*a.pay (r i)) :
    ∑ i ∈ I, u i ≤ a.steps := by
  by_contra! bad
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ I, 0 < u i := by
    by_contra! hz
    rw [sum_eq_zero (fun j hj => Nat.eq_zero_of_le_zero (hz j hj))] at bad
    omega
  have lt : (∑ i ∈ I, (u i:ℚ)*budget a.denom) <
      ∑ i ∈ I, ((a.steps:ℚ)+1)*a.pay (r i) := by
    apply sum_lt_sum _ ⟨i,hi,h i hi hi'⟩
    intro j hj
    by_cases hu : 0 < u j
    · exact (h j hj hu).le
    rw [show u j = 0 by omega,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (ha.1 j hj)
  rw [← sum_mul,← Nat.cast_sum,← mul_sum] at lt
  have hu : (a.steps:ℚ)+1 ≤ (∑ i ∈ I, u i : ℕ) := by exact_mod_cast bad
  apply lt.not_ge
  exact le_trans (mul_le_mul_of_nonneg_left ha.2 (by positivity))
    (mul_le_mul_of_nonneg_right hu (by unfold budget;positivity))

def units (a : Lot) (r : Entry) : ℕ :=
  min a.steps (⌈(((a.steps:ℚ)+1)*a.pay r / budget a.denom)⌉₊ - 1)
def collect (a : Lot) (r : Entry) : ℚ :=
  if a.steps=0 then value a.weight * a.pay r else value a.weight * a.units r / a.steps

theorem earns (hd : 0 < a.denom) {i : Entry} {n : ℕ} (hn : n ≤ a.steps)
    (h : (n:ℚ)*budget a.denom < ((a.steps:ℚ)+1)*a.pay i) : n ≤ a.units i := by
  unfold units
  refine le_min hn (Nat.le_sub_one_of_lt ?_)
  exact Nat.lt_ceil.mpr ((lt_div_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mpr h)

theorem total (ha : a.Full I r) (hd : 0 < a.denom) :
    ∑ i ∈ I, a.collect (r i) ≤ budget a.price := by
  unfold collect price
  by_cases h : a.steps = 0
  · simp only [h,ite_true,← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left ha.2 (Dual.val_nn _)) ?_
    have hceil : a.denom ≤ (a.denom+99999999)/100000000*100000000 := by omega
    have hq := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hceil)
    unfold value rat budget
    push_cast at hq ⊢
    linarith only [hq]
  simp only [h,ite_false,← sum_div,← mul_sum,← Nat.cast_sum]
  have hu : ∑ i ∈ I, a.units (r i) ≤ a.steps := by
    apply split ha
    intro i _ hi
    have hlt : a.units (r i) < ⌈(((a.steps:ℚ)+1)*a.pay (r i) / budget a.denom)⌉₊ := by
      unfold units at *
      omega
    exact (lt_div_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mp (Nat.lt_ceil.mp hlt)
  apply (div_le_iff₀ (by positivity : (0:ℚ) < a.steps)).mpr
  have hq := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hu)
  unfold value rat budget
  push_cast at hq ⊢
  linarith only [hq]

end Lot
end Auction
end Iris71.Certificate.Corridor
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual
namespace Scheme
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {s : Scheme}

def price (s : Scheme) (upper : ℕ) :=
  s.main * upper * 500000 + (s.lots.map Lot.price).sum
def charge (s : Scheme) (r : Entry) :=
  value s.main*r.Q + (s.lots.map (fun a => a.collect r)).sum
def valid (s : Scheme) (upper limit : ℕ) : Bool :=
  decide (s.price upper = limit) && s.lots.all (fun a => decide (0 < a.denom))

def Covers (s : Scheme) (I : Finset ι) (r : ι → Entry) : Prop :=
  (∀ a ∈ s.lots, a.Full I r) ∧ ∀ i ∈ I, (r i).N ≤ s.charge (r i)

theorem total_lots {l : List Lot}
    (h : ∀ a ∈ l, a.Full I r) (hd : ∀ a ∈ l, 0 < a.denom) :
    ∑ i ∈ I, (l.map (fun a => a.collect (r i))).sum ≤ budget (l.map Lot.price).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (a.price+(l.map Lot.price).sum) =
      budget a.price + budget (l.map Lot.price).sum by unfold budget;push_cast;ring]
    exact add_le_add (Lot.total (h a (by simp)) (hd a (by simp)))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx)))

theorem total {upper limit : ℕ} (hs : s.valid upper limit = true) (hc : s.Covers I r)
    (hq : (∑ i ∈ I, (r i).Q) ≤ rat 200 upper) :
    ∑ i ∈ I, (r i).N ≤ budget limit := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  rw [← hs.1,price]
  apply le_trans (sum_le_sum hc.2)
  unfold charge
  rw [sum_add_distrib,← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
    (total_lots hc.1 hs.2)) ?_
  unfold budget value rat
  push_cast
  exact le_of_eq (by ring)

theorem below {i j : Bin} {limit M E : ℕ} (hs : s.valid i.hi limit = true)
    (hc : s.Covers I r) (hq : (∑ a ∈ I, (r a).Q) ≤ rat 200 i.hi)
    (hf : (Settlement.mkFrame M E i j).safe limit)
    {card : ℕ} (he : (card:ℚ)/Settlement.scale ≤
        (∑ a ∈ I, (r a).N) + (Settlement.mkFrame M E i j).bill) :
    card < 264940000000000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hf
  have hu := total hs hc hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  unfold budget at hu
  unfold Settlement.scale at he
  push_cast
  linarith only [he,hu,hb]
end Scheme
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
set_option autoImplicit false
namespace Iris71.Certificate.Corridor.Auction
open Settlement
def fees0 (b : Bin) : Scheme :=
  if b.lo = 0 then a0_0 else
  if b.lo = 1900 then a0_1 else
  if b.lo = 3000 then a0_2 else
  if b.lo = 3900 then a0_3 else
  if b.lo = 4500 then a0_4 else
  if b.lo = 4830 then a0_5 else
  if b.lo = 5080 then a0_6 else
  if b.lo = 5250 then a0_7 else
  if b.lo = 5380 then a0_8 else
  if b.lo = 5480 then a0_9 else
  if b.lo = 5570 then a0_10 else
  if b.lo = 5650 then a0_11 else
  if b.lo = 5720 then a0_12 else
  if b.lo = 5780 then a0_13 else
  if b.lo = 5830 then a0_14 else
  if b.lo = 5870 then a0_15 else
  if b.lo = 5910 then a0_16 else
  if b.lo = 5940 then a0_17 else
  if b.lo = 5970 then a0_18 else
  if b.lo = 5987 then a0_19 else
  if b.lo = 6004 then a0_20 else
  if b.lo = 6021 then a0_21 else
  if b.lo = 6038 then a0_22 else
  if b.lo = 6055 then a0_23 else
  if b.lo = 6072 then a0_24 else
  if b.lo = 6089 then a0_25 else
  if b.lo = 6106 then a0_26 else
  if b.lo = 6123 then a0_27 else
  if b.lo = 6140 then a0_28 else
  if b.lo = 6160 then a0_29 else
  if b.lo = 6190 then a0_30 else
  if b.lo = 6220 then a0_31 else
  if b.lo = 6250 then a0_32 else
  if b.lo = 6280 then a0_33 else
  if b.lo = 6300 then a0_34 else
  if b.lo = 6320 then a0_35 else
  if b.lo = 6340 then a0_36 else
  if b.lo = 6360 then a0_37 else
  if b.lo = 6380 then a0_38 else
  if b.lo = 6400 then a0_39 else
  if b.lo = 6420 then a0_40 else
  if b.lo = 6440 then a0_41 else
  if b.lo = 6460 then a0_42 else
  if b.lo = 6480 then a0_43 else
  if b.lo = 6500 then a0_44 else
  if b.lo = 6520 then a0_45 else
  if b.lo = 6545 then a0_46 else
  if b.lo = 6570 then a0_47 else
  if b.lo = 6600 then a0_48 else
  if b.lo = 6630 then a0_49 else
  if b.lo = 6660 then a0_50 else
  if b.lo = 6700 then a0_51 else
  if b.lo = 6760 then a0_52 else
  if b.lo = 6820 then a0_53 else
  if b.lo = 6880 then a0_54 else
  if b.lo = 6920 then a0_55 else
  if b.lo = 6960 then a0_56 else
  if b.lo = 7000 then a0_57 else
  if b.lo = 7100 then a0_58 else
  if b.lo = 7250 then a0_59 else
  if b.lo = 7500 then a0_60 else
  if b.lo = 7800 then a0_61 else
  ⟨0,[]⟩
def fees1 (b : Bin) : Scheme :=
  if b.lo = 0 then a1_0 else
  if b.lo = 2500 then a1_1 else
  if b.lo = 3700 then a1_2 else
  if b.lo = 4500 then a1_3 else
  if b.lo = 5000 then a1_4 else
  if b.lo = 5400 then a1_5 else
  if b.lo = 5700 then a1_6 else
  if b.lo = 6000 then a1_7 else
  if b.lo = 6300 then a1_8 else
  if b.lo = 6600 then a1_9 else
  if b.lo = 6900 then a1_10 else
  if b.lo = 7200 then a1_11 else
  if b.lo = 7500 then a1_12 else
  ⟨0,[]⟩
def fees2 (b : Bin) : Scheme :=
  if b.lo = 0 then a2_0 else
  if b.lo = 2500 then a2_1 else
  if b.lo = 3700 then a2_2 else
  if b.lo = 4500 then a2_3 else
  if b.lo = 5000 then a2_4 else
  if b.lo = 5400 then a2_5 else
  if b.lo = 5700 then a2_6 else
  if b.lo = 6000 then a2_7 else
  if b.lo = 6300 then a2_8 else
  if b.lo = 6600 then a2_9 else
  if b.lo = 6900 then a2_10 else
  ⟨0,[]⟩
def fees3 (b : Bin) : Scheme :=
  if b.lo = 0 then a3_0 else
  if b.lo = 2500 then a3_1 else
  if b.lo = 3700 then a3_2 else
  if b.lo = 4500 then a3_3 else
  if b.lo = 5000 then a3_4 else
  if b.lo = 5400 then a3_5 else
  if b.lo = 5700 then a3_6 else
  if b.lo = 6000 then a3_7 else
  if b.lo = 6300 then a3_8 else
  if b.lo = 6600 then a3_9 else
  if b.lo = 6900 then a3_10 else
  if b.lo = 7200 then a3_11 else
  if b.lo = 7500 then a3_12 else
  ⟨0,[]⟩
def fees4 (_ : Bin) : Scheme := a4_0

def fees (k : ℕ) :=
  match k with
  | 0 => fees0
  | 1 => fees1
  | 2 => fees2
  | 3 => fees3
  | _ => fees4
def ready (k : ℕ) := (lane k).all fun b => (fees k b).valid b.hi (price k b)
theorem verified (k : ℕ) (hk : k ≤ 4) (i : Bin) (hi : i ∈ lane k) :
    (fees k i).valid i.hi (price k i) = true := by
  have h : ready k = true := by interval_cases k <;> decide +kernel
  exact List.all_eq_true.mp h i hi
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual

/-- Each motion grid bounds *all* moments in the corresponding direction. -/
theorem Lot.of_grid {ι : Type*} {I : Finset ι} {r : ι → Entry} {a : Lot} {T₀ TE : ℚ}
    {n : ℕ} {w ℓ : ℕ → ℚ}
    (grid : Grid I (fun i => coord a.slot (r i)) (fun i => (r i).t) T₀ TE n w ℓ)
    (times : Mass I (fun i => coord a.slot (r i)) (fun i => (r i).t) T₀ TE)
    (cap : ∀ j ≤ n, w j * max 0 (value a.stop-ℓ j) ≤ budget a.denom) :
    a.Full I r := by
  refine ⟨fun i hi => mul_nonneg (times.nonneg i hi) (le_max_left ..),?_⟩
  exact grid.moment times (by unfold budget;positivity) cap

namespace Quote
structure Applies (x : Quote) (r : Entry) : Prop where
  nonneg : 0 ≤ r.N
  late : r.t ≤ value x.time
  child : value x.q * r.N ≤ r.Q
  slope : ∀ j, value (x.rate j) * r.N ≤ coord j r
  base : ∀ j, value (x.one j) ≤ coord j r
  count : value x.size * r.N ≤ 1
variable {x : Quote} {r : Entry} {a : Lot}
theorem time_pay (u : x.Applies r) : value (a.stop-x.time) ≤ max 0 (value a.stop-r.t) := by
  rcases le_total x.time a.stop with h|h
  · rw [value,rat_sub h]
    exact (sub_le_sub_left u.late _).trans (le_max_right ..)
  rw [Nat.sub_eq_zero_of_le h]
  simpa [value,rat] using (le_max_left (0:ℚ) (value a.stop-r.t))

theorem earns (u : x.Applies r) (hd : 0 < a.denom) : x.steps a ≤ a.units r := by
  by_cases hn : x.steps a = 0
  · rw [hn];exact Nat.zero_le _
  have ht : x.steps a*a.denom < x.one a.slot*((a.steps+1)*(a.stop-x.time)) := by
    have hm := Nat.mul_le_mul_right a.denom (min_le_right a.steps
      ((x.one a.slot*((a.steps+1)*(a.stop-x.time))-1)/a.denom))
    have hl := hm.trans (Nat.div_mul_le_self _ _)
    change x.steps a*a.denom ≤ _ at hl
    have hp : 0 < x.steps a*a.denom := Nat.mul_pos (Nat.pos_of_ne_zero hn) hd
    omega
  apply Lot.earns (n:=x.steps a) hd (min_le_left ..)
  have hh : value (x.one a.slot)*value (a.stop-x.time) ≤ a.pay r :=
    mul_le_mul (u.base _) (time_pay u) (Dual.val_nn _) ((Dual.val_nn _).trans (u.base _))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (a.steps:ℚ)+1))
  have hq := (Nat.cast_lt (α:=ℚ)).mpr ht
  unfold budget value rat
  push_cast [Nat.cast_sub] at hq ⊢
  linarith only [hq]

theorem ordinary (u : x.Applies r) :
    budget (a.weight*(a.stop-x.time)/100000000*x.rate a.slot)*r.N ≤
      value a.weight*a.pay r := by
  have hw := (Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (a.weight*(a.stop-x.time)) 100000000)
  have hb : budget (a.weight*(a.stop-x.time)/100000000*x.rate a.slot) ≤
      value a.weight*(value (x.rate a.slot)*value (a.stop-x.time)) := by
    have ha := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℚ) (x.rate a.slot))
    unfold value rat budget
    push_cast at ha ⊢
    linarith only [ha]
  have hx : 0 ≤ coord a.slot r := (Dual.val_nn _).trans (u.base _)
  apply le_trans (mul_le_mul_of_nonneg_right hb u.nonneg)
  rw [mul_assoc,mul_right_comm _ (value (a.stop-x.time))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (u.slope _) (time_pay u) (Dual.val_nn _) hx) (Dual.val_nn _)
end Quote
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual
namespace Quote
variable {x : Quote} {r : Entry} {a : Lot} {s : Scheme}

theorem lower (u : x.Applies r) (hd : 0 < a.denom) :
    budget (x.earned a)*r.N ≤ a.collect r := by
  unfold earned Lot.collect
  by_cases h : a.steps = 0
  · simp only [h,ite_true]
    exact ordinary u
  simp only [h,ite_false]
  apply (le_div_iff₀ (by positivity : (0:ℚ) < a.steps)).mpr
  have hw := (Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (x.size*a.weight*x.steps a) a.steps)
  have hl : budget (x.size*a.weight*x.steps a/a.steps)*r.N*a.steps ≤
      (value x.size*r.N)*(value a.weight*x.steps a) := by
    have hy := mul_le_mul_of_nonneg_right hw u.nonneg
    unfold value rat budget
    push_cast at hy ⊢
    linarith only [hy]
  apply hl.trans
  apply le_trans (mul_le_mul_of_nonneg_right u.count (mul_nonneg (Dual.val_nn _) (Nat.cast_nonneg _)))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (earns u hd)) (Dual.val_nn _)

theorem all (u : x.Applies r) {l : List Lot} (hd : ∀ a ∈ l, 0 < a.denom) :
    budget (l.map x.earned).sum*r.N ≤ (l.map (fun a => a.collect r)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    rw [show budget (x.earned a+(l.map x.earned).sum) =
      budget (x.earned a)+budget (l.map x.earned).sum by unfold budget;push_cast;ring,add_mul]
    exact add_le_add (lower u (hd a (by simp))) (ih (fun i hi => hd i (List.mem_cons_of_mem _ hi)))

theorem charge (u : x.Applies r) {upper limit : ℕ} (hs : s.valid upper limit = true)
    (hc : 10000000000000000 ≤ x.score s) : r.N ≤ s.charge r := by
  simp only [Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  have hb : 1 ≤ budget (x.score s) := by
    unfold budget
    exact (one_le_div (by norm_num : (0:ℚ) < 10000000000000000)).mpr (by exact_mod_cast hc)
  have hp : budget (x.score s) = value s.main*value x.q + budget (s.lots.map x.earned).sum := by
    unfold score budget value rat;push_cast;ring
  rw [hp] at hb
  apply le_trans (le_mul_of_one_le_left u.nonneg hb)
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left u.child (Dual.val_nn _)) (all u hs.2)
end Quote
theorem complete {ι : Type*} {I : Finset ι} {r : ι → Entry}
    {i j : Bin} {k M E card : ℕ} (hk : k ≤ 4) (hi : i ∈ Settlement.lane k)
    (hf : (Settlement.mkFrame M E i j).safe (Settlement.price k i))
    (hq : (∑ a ∈ I, (r a).Q) ≤ rat 200 i.hi)
    (hgrid : ∀ a ∈ (fees k i).lots, a.Full I r)
    (hrow : ∀ a ∈ I, ∃ x : Quote, x.Applies (r a) ∧ 10000000000000000 ≤ x.score (fees k i))
    (he : (card:ℚ)/Settlement.scale ≤ (∑ a ∈ I, (r a).N)+(Settlement.mkFrame M E i j).bill) :
    card < 264940000000000000 := by
  have hv := verified k hk i hi
  refine Scheme.below hv ⟨hgrid,?_⟩ hq hf he
  intro a ha
  obtain ⟨_,u,c⟩ := hrow a ha
  exact Quote.charge u hv c
end Iris71.Certificate.Corridor.Auction
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {M C G : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {L : Layers (value M)}
variable {k f : ℕ} {i j : Bin}

/-- A family of child components at the divisor cutoff. The upper time
    limit still belongs to the original motion window. -/
structure Children (N : Net Ω (Fin 5)) (C : ℕ) (i j : Bin) where
  nodes : Finset (Ideal R)
  dim : Ideal R → ℕ
  hours : Ideal R → ℚ
  separate : ∀ a ∈ nodes, ∀ b ∈ nodes, a ≤ b → a = b
  valid : ∀ a ∈ nodes, Child a (dim a)
  later : ∀ a ∈ nodes, Later N C a (dim a) (value 215000) (value j.gap) (value 170000) (hours a)
  nonneg : ∀ a ∈ nodes, 0 ≤ hours a
  stop : ∀ a ∈ nodes, hours a ≤ value (i.stop-215000)

def Children.due (c : Children N C i j) (p : Projection) (E : ℚ) :=
  ∑ a ∈ c.nodes, p.payment E (value 170000) (c.hours a) a (c.dim a)

theorem Children.both (c : Children N C i j)
    (s : Selection N G C E L f (Settlement.lane k) i j) :
    max (c.due firstProjection E) (c.due secondProjection E) < rat 200 i.hi := by
  apply max_lt
  · exact s.located.payment (Or.inl rfl) s.survey.left s.survey.weights s.survey.scale
      c.separate c.valid c.later c.nonneg c.stop
  exact s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
    c.separate c.valid c.later c.nonneg c.stop

def GridBound {ι : Type} (I : Finset ι) (r : ι → Entry) (a : Lot) :=
  ∃ (n : ℕ) (w ℓ : ℕ → ℚ) (lo hi : ℚ),
    Grid I (fun b => coord a.slot (r b)) (fun b => (r b).t) lo hi n w ℓ ∧
    Mass I (fun b => coord a.slot (r b)) (fun b => (r b).t) lo hi ∧
    ∀ b ≤ n, w b * max 0 (value a.stop-ℓ b) ≤ budget a.denom

/-- The remaining geometric and numerical input for the selected pair of windows. -/
structure Ledger (N : Net Ω (Fin 5)) (C M slope k : ℕ) (E : ℚ) (i j : Bin) (card : ℕ) where
  children : Children N C i j
  roots : Finset (Ideal R)
  row : Ideal R → Entry
  credit : (∑ a ∈ roots, (row a).Q) ≤ children.due firstProjection E
  grid : ∀ a ∈ (fees k i).lots, GridBound roots row a
  quotes : ∀ a ∈ roots, ∃ x : Quote, x.Applies (row a) ∧ 10000000000000000 ≤ x.score (fees k i)
  loss : (card:ℚ)/Settlement.scale ≤ (∑ a ∈ roots, (row a).N)+(Settlement.mkFrame M slope i j).bill

theorem Ledger.bound {slope card : ℕ} (a : Ledger N C M slope k E i j card) (hk : k ≤ 4)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (hf : (Settlement.mkFrame M slope i j).safe (Settlement.price k i)) :
    card < 264940000000000000 := by
  have hq := (max_lt_iff.mp (a.children.both s)).1
  refine complete hk s.located.row hf (a.credit.trans hq.le) ?_ a.quotes a.loss
  intro b hb
  obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := a.grid b hb
  exact Lot.of_grid hg hm hc
end Iris71.Certificate.Corridor.Auction
end
end
end
