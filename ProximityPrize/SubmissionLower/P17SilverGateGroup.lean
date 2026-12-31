import ProximityPrize.SubmissionLower.P16Arc020
import ProximityPrize.SubmissionLower.P16QuinticRelation

section PartP16SilverGate
set_option Elab.async false
set_option linter.all false

section UnitSilverGate
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s : ℚ} {l : ℕ}

def SilvervRate (u : ℕ) := if u ≤ 27 then 50 else max 95 (2*u-5)
def silverFee (u : ℕ) := if u ≤ 27 then 280 else max 108 ((24500+SilvervRate u-1)/SilvervRate u)
def silverFloor (u : ℕ) := max 188 ((48500+silverFee u-1)/silverFee u)
def SilversRate (b u : ℕ) := max (33*SilvervRate u/20) (2*(b-1))

def SilvercostH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := SilvervRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def SilvercostM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := SilvervRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure SilverGauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (SilversRate b u) (SilvervRate u)
  scale : l ≤ 22000
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*SilvervRate u
  low : 3 ≤ u
  high : b ≤ 295

namespace SilverGauge
variable (h : SilverGauge B b u l s)
include h

theorem volume_eq : strength B l b u = SilvercostH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume SilvercostH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = SilvercostM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed SilvercostM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end SilverGauge

theorem Silvergauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 295)
    (hv : 33*(SilvervRate u:ℚ) ≤ s) (hs : 40*((b-1:ℕ):ℚ) ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 295) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, SilverGauge B b u l s := by
  have h₁ : 33*(l*SilvervRate u) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*SilvervRate u) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 40*(l*(b-1)) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ)) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < SilvervRate u := by unfold SilvervRate;split_ifs <;> omega
  have hp : 0 < l*SilvervRate u := by positivity
  have hm : 60*l*SilvervRate u < 3*j := by rw [mul_assoc];omega
  have hn : 6*(10*l*SilvervRate u) = 60*l*SilvervRate u := by ring
  have hd : 6*(10*l*SilvervRate u) ≤ 3*j := hn.le.trans hm.le
  have hq : 60*l*SilversRate b u ≤ 3*j := by
    unfold SilversRate
    rw [mul_max_of_nonneg _ _ (show 0 ≤ 60*l by omega)]
    refine max_le ?_ ?_
    · have h₃ : 20*(33*SilvervRate u/20) ≤ 33*SilvervRate u := by omega
      have h₄ := Nat.mul_le_mul_left l h₃
      rw [show 60*l*(33*SilvervRate u/20) = 3*(l*(20*(33*SilvervRate u/20))) by ring]
      rw [show l*(33*SilvervRate u) = 33*(l*SilvervRate u) by ring] at h₄
      omega
    rw [show 60*l*(2*(b-1))=120*(l*(b-1)) by ring]
    omega
  have h₀ := standard (show 0 < 10*l*SilvervRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,60*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold SilversRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((3*j:ℕ):ℚ)*20 = ((60*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]
variable {v : ℕ} {p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

include hs hb he


theorem SilvercostH_blend (u : ℕ) :
    SilvercostH b u s = p₀*SilvercostH l u s₁+q₀*SilvercostH v u s₂ := by
  unfold SilvercostH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(SilvervRate u:ℚ)^3*hs.symm

theorem SilvercostM_blend (u a w : ℕ) :
    SilvercostM b u s a w = p₀*SilvercostM l u s₁ a w+q₀*SilvercostM v u s₂ a w := by
  unfold SilvercostM
  rw [hb,he]
  linear_combination 20*(SilvervRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Silverself_blend (u : ℕ) :
    SilvercostM b u s b u = p₀*SilvercostM l u s₁ l u+q₀*SilvercostM v u s₂ v u := by
  unfold SilvercostM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(SilvervRate u:ℚ)^2*hs.symm

theorem Silvercenter_blend (u a w r t z : ℕ) (ε : ℚ) :
    SilvercostM b u s (a+3) (w+3) + ε + z*SilvercostM b u s r t =
      p₀*(SilvercostM l u s₁ (a+3) (w+3) + ε + z*SilvercostM l u s₁ r t)+
      q₀*(SilvercostM v u s₂ (a+3) (w+3) + ε + z*SilvercostM v u s₂ r t) := by
  rw [SilvercostM_blend hs hb he,SilvercostM_blend hs hb he]
  linear_combination ε*hs.symm

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p₀ q₀ s s₁ s₂ κ ε τ f σ : ℚ} {l v : ℕ}

variable {L₀ : ℕ}

structure SilverGate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(SilvervRate u:ℚ) ≤ s
  second : 40*(b:ℚ) ≤ s+40
  pos : 0 < SilvercostH b u s
  cap : SilvercostM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*SilvervRate u
  margin : 117820*SilvercostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (SilvercostH b u s) (SilvercostM b u s b u) (SilvercostM b u s r t)
    (SilvercostM b u s (a+3) (w+3) + ε + z*SilvercostM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace SilverGate

theorem blend (h₁ : SilverGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : SilverGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    SilverGate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := SilvercostH_blend hs hb he u
  have hk := Silverself_blend hs hb he u
  have hm := SilvercostM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (SilvercostM_blend hs hb he ..) (Silvercenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [hb];ring
  · rw [he];linarith only [hs]
  · rw [he];ring
  rw [hm];ring

variable (h : SilverGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 295)
    (hl : 1 ≤ l) (hl' : l ≤ 295) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, SilverGauge B b u l s := by
  apply Silvergauge hu hb h.first _ hl hl' he
  rcases b with _|b
  · simp only [Nat.zero_sub,Nat.cast_zero,mul_zero]
    exact le_trans (by positivity) h.first
  have hh := h.second
  rw [Nat.add_sub_cancel]
  push_cast at hh
  linarith only [hh]

theorem fit (hg : SilverGauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
    Margin B b u l a w n f κ ε := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨hε,τ,ht,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_left h.horizontal hl.le
    have h₂ := congrArg (fun x => τ*x) hg.hor
    linarith only [h₁,h₂]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    exact h.vertical
  rw [hg.mixed_eq]
  exact h.margin

end SilverGate

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l v : ℕ}

def SilverLicensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ (silverFloor u:ℚ)*20 ≤ s ∧ SilverGauge B b u l s ∧ SilverGate a w b u r t z n m L₀ s f κ ε τ σ
theorem SilverLicensed.between {s₁ s₂ : ℕ} (hm₁ : (silverFloor u)*20 ≤ s₁) (hm₂ : (silverFloor u)*20 ≤ s₂) (hl₀ : 0 < l)
    (h₁ : SilverGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : SilverGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 295) (hl : l ≤ b) (hv : b ≤ v) :
    SilverLicensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := SilverGate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,blend_le (by exact_mod_cast hm₁) (by exact_mod_cast hm₂) hp hq (blend_const hs _) rfl,hg,hh⟩

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem SilverGate.deny {L₀ : ℕ} (h : SilverGate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : SilverGauge B b u l s)
    (ht : Tested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [center,hg.volume_eq,hg.mixed_eq] at h₁
  exact h₂.not_ge h₁

theorem SilverLicensed.deny (h : SilverLicensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ} {s : ℚ}, SilverGauge B b u l s → (silverFloor u:ℚ)*20 ≤ s →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117820/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hKs,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc hg hKs e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Pine71.Layers
end
end UnitSilverGate

noncomputable section
namespace Pine71.Layers
open Koala73.Geometry Census
theorem SilverGauge.wide {B : Box (Fin 4)} {b u l : ℕ} {s : ℚ}
    (h : SilverGauge B b u l s) (hs : (silverFloor u:ℚ)*20 ≤ s) :
    Speeds B l (max (silverFloor u) (SilversRate b u)) (SilvervRate u) := by
  refine ⟨h.speed.first,h.speed.second,h.speed.pos,by unfold silverFloor;omega,h.speed.index,?_,h.speed.vertical⟩
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
  refine max_le ?_ h.speed.horizontal
  have hx : (l:ℚ)*silverFloor u ≤ B.a := by
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l),h.hor]
  exact_mod_cast hx
end Pine71.Layers
end
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ}  {x : ℚ}
def Silverhv (b u s : ℕ) :=
  let v := SilvervRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Silvermv (b u s a w : ℕ) :=
  let v := SilvervRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Silverhv_eq (hs : 33*SilvervRate u ≤ s) (b : ℕ) : (Silverhv b u s:ℚ) = SilvercostH b u s := by
  have he : 220*u*SilvervRate u ≤ 120*b*SilvervRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*SilvervRate u),Nat.zero_le (b*SilvervRate u)]
  unfold Silverhv SilvercostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Silvermv_eq (hs : 33*SilvervRate u ≤ s) (b a w : ℕ) :
    (Silvermv b u s a w:ℚ) = SilvercostM b u s a w := by
  have he : 220*u*w*SilvervRate u ≤ 20*SilvervRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*SilvervRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*SilvervRate u)]
  unfold Silvermv SilvercostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

end Pine71.Tests
end
end PartP16SilverGate

section PartP16SilverWindow
set_option Elab.async false
set_option linter.all false
section UnitSilverTrial
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact

def silverOK (u : ℕ) :=
  let v := SilvervRate u
  let c := silverFee u
  let s := silverFloor u
  decide (188 ≤ s ∧ (s ≤ 588 ∧ (v = 50 → s ≤ 438)) ∧ 33*v/20 ≤ 588 ∧ 2*(u-3)+1 ≤ v ∧
    108 ≤ c ∧ ((v=50 ∧ 280 ≤ c) ∨ (95 ≤ v ∧ 48500 ≤ c*s ∧ 24500 ≤ c*v)))
theorem silverChecked : Tests.check silverOK 129 = true := by decide +kernel

namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem reserve_silver (mini : Supply f.labels y 540 235 540 (compactRow k f.labels y 540) compactSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (hu : u ≤ 128)
    (hs₀ : (occupancy 540 235 b u 0 0 0 540:ℚ) < compactSum) (hwide : u ≤ 27 → b ≤ 220)
    (hex : ∃ V, Pole.Extra g.d y f.labels V 49)
    (he : SilverLicensed 144500 63000 b u r t z n (graphFee (silverFee u)) longSum) :
    T.card < n := by
  have hx := mini.compactAux (Prior.none _ _ _ _ _) h.toTypeCap h.derivative
    (h.coprime (fun _ _ => by simp)) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine SilverLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht hs e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  let y₀ := max (silverFloor u) (SilversRate b u)
  have he : Speeds B l y₀ (SilvervRate u) := ht.wide hs
  have hii := Tests.checked silverChecked (show u<129 by omega)
  unfold silverOK at hii
  obtain ⟨hs₀',hs₁',hs₂,hu',hfee,hmode⟩ := of_decide_eq_true hii
  have high : SilvervRate u = 50 ∨ SilvervRate u = 76 ∨ 95 ≤ SilvervRate u := by omega
  have hb : 2*(b-1) ≤ y₀ := by unfold y₀ SilversRate;omega
  have hb' : y₀ ≤ 588 := by
    have := h.small
    unfold y₀ SilversRate;omega
  have htight : SilvervRate u < 76 → y₀ ≤ 438 := by
    unfold y₀ SilversRate
    intro hv₁
    have heq : SilvervRate u = 50 := by omega
    have hx : u ≤ 27 := by unfold SilvervRate at heq;split at heq <;> omega
    have hy := hs₁'.2 heq
    have := hwide hx
    omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117820 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l y₀ (SilvervRate u) (silverFee u) g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    rcases hmode with ⟨_,h₂⟩|⟨_,h₂,h₃⟩
    · exact Or.inl ⟨by omega,fun _ => h₂⟩
    exact Or.inr ⟨h₂.trans (Nat.mul_le_mul_left _ (le_max_left ..)),49,by decide,h₃,hex⟩
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced hfee budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) (hs₀'.trans (le_max_left ..)) high hb' htight
      (h.toTypeCap.model ht.toRoom).law
      (Or.inl ⟨hb,hu'⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Pine71.Layers
end
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {b u v i s j m n l r t z a A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window}

def silverGate (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Silvermv b u s b u
  let c := Silvermv b u s r t
  let y := Silvermv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*SilvervRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*SilvervRate u ∧
    117820*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    validI (occI 144500 63000 b u r t z) (Silverhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (silverGate b u r t z n m L₀ s f κ ε p q j) := by
  unfold silverGate;dsimp only;infer_instance

theorem silverGate.sound (hg : silverGate b u r t z n m L₀ s f κ ε p q j) :
    SilverGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Silverhv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Silvermv_eq hs]
    exact_mod_cast hk
  · rw [←Silvermv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Silverhv_eq hs,←Silvermv_eq hs,←Silvermv_eq hs,←Silvermv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Silverhv b u s) (Silvermv b u s b u) (Silvermv b u s r t)
      (↑(Silvermv b u s 144503 63003+ε+z*Silvermv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def silverInterval (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := SilvervRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  silverFloor u*20 ≤ D.left ∧ silverFloor u*20 ≤ D.right ∧ D.hi ≤ 295 ∧ 0 < D.eps ∧
    silverGate D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    silverGate D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (silverInterval D u r t z n f) := by
  unfold silverInterval;dsimp only;infer_instance

theorem silverInterval.sound (h : silverInterval D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Silverhv : b ≤ D.hi) :
    SilverLicensed 144500 63000 b u r t z n f longSum := by
  obtain ⟨h₃,h₄,ha,hb,h₁,h₂⟩ := h
  exact SilverLicensed.between h₃ h₄ h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Silverhv



def silverWindow (W : Trial) (u : ℕ) (D : Window) :=
  if 1500 ≤ D.first then
    u ≤ 128 ∧ compactI D.lo u ∧ (u ≤ 27 → D.hi ≤ 220) ∧
      silverInterval { D with first := D.first-1500 } u W.r W.t W.z (W.price u) (graphFee (silverFee u))
  else highWindow W u D

instance : Decidable (silverWindow W u D) := by unfold silverWindow;infer_instance

theorem silverWindow.sound (h : silverWindow W u D) (hu : 3≤u) (hl : D.lo≤b) (hh : b≤D.hi) :
    Afford b u W.r W.t W.z (W.price u) := by
  unfold silverWindow at h
  split at h
  · obtain ⟨hb,hc,hs,he⟩ := h
    apply Or.inl
    intro E _ _ _ k₀ _ _ _ fam T y H D₀ m hf g hp hd ha hR hm h₀
    obtain ⟨hchar,ρ,fit,heq⟩ := g.fromFamily
    letI : CharP k₀ 2130706433 := hchar
    change y = fieldJet E ρ fam at heq
    subst y
    exact hf.reserve_silver (compact_supply ρ fam (fun {_} hz => fit _ hz))
      g hp hd ha hR hm h₀ hb (hc.sound hl) (by omega) (basin_extra ρ fam fit g)
      (he.sound hu hl hh)
  exact highWindow.sound h hu hl hh

def silverCover (W : Trial) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ silverWindow W u D) && silverCover W u v (D.hi+1) L

theorem silverCover.sound {L : List Window} (hc : silverCover W u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  induction L generalizing l with
  | nil =>
    rw [silverCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [silverCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hn : b≤D.hi
    · exact hc.1.2.sound hu (hc.1.1.trans hl) hn
    exact ih hc.2 (by omega)

def silverScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => silverCover W i (limitA W a) (lowerI W false i) L &&
    silverScan W a v (i+1) M

theorem silverScan.sound {M : List (List Window)} (h : silverScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [silverScan,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [silverScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact silverCover.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def silverTrim (W : Trial) (a v : ℕ) (M : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && silverScan W a v 3 M

theorem silverTrim.sound {M : List (List Window)} (h : silverTrim W a v M = true) :
    Trimmed W a v := by
  simp only [silverTrim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,hs⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤295 at hb
    change u+W.t≤128 at ht
    have hh : u-3 < 126 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  exact fun _ _ hu => silverScan.sound hs hu hu

def silverTax (W : Trial) (a v : ℕ) (M : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && silverScan W a v 3 M

theorem silverTax.sound {M : List (List Window)} (h : silverTax W a v M = true) :
    Taxed W a v := by
  simp only [silverTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,hs⟩ := h
  refine ⟨hc,hp,?_⟩
  exact fun _ _ hu => silverScan.sound hs hu hu

end Pine71.Tests
end
end UnitSilverTrial
end PartP16SilverWindow
