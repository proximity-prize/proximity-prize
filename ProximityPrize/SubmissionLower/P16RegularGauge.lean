import ProximityPrize.SubmissionLower.P16Arc020

set_option linter.all false
set_option Elab.async false

section UnitLevelGate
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

def LevelvRate (u : ℕ) := if u ≤ 40 then 76 else max 95 (2*u-5)
def LevelsRate (b u : ℕ) := max (42*max 90 (LevelvRate u)/20) (2*(b-1))

def LevelcostH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := LevelvRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def LevelcostM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := LevelvRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure LevelGauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (LevelsRate b u) (LevelvRate u)
  scale : l ≤ 22000
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*LevelvRate u
  low : 3 ≤ u
  high : b ≤ 295

namespace LevelGauge
variable (h : LevelGauge B b u l s)
include h

theorem volume_eq : strength B l b u = LevelcostH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume LevelcostH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = LevelcostM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed LevelcostM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end LevelGauge

theorem Levelgauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 295)
    (hv : 42*((max 90 (LevelvRate u):ℕ):ℚ) ≤ s) (hs : 40*((b-1:ℕ):ℚ) ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 295) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, LevelGauge B b u l s := by
  have h₁ : 42*(l*max 90 (LevelvRate u)) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 42*((l:ℚ)*↑(max 90 (LevelvRate u))) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 40*(l*(b-1)) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ)) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < LevelvRate u := by unfold LevelvRate;split <;> omega
  have hp : 0 < l*LevelvRate u := by positivity
  have hvs := Nat.mul_le_mul_left l (show LevelvRate u ≤ max 90 (LevelvRate u) from le_max_right ..)
  have hm : 60*l*LevelvRate u < 3*j := by rw [mul_assoc];omega
  have hn : 6*(10*l*LevelvRate u) = 60*l*LevelvRate u := by ring
  have hd : 6*(10*l*LevelvRate u) ≤ 3*j := hn.le.trans hm.le
  have hq : 60*l*LevelsRate b u ≤ 3*j := by
    unfold LevelsRate
    rw [mul_max_of_nonneg _ _ (show 0 ≤ 60*l by omega)]
    refine max_le ?_ ?_
    · have h₃ : 20*(42*max 90 (LevelvRate u)/20) ≤ 42*max 90 (LevelvRate u) := by omega
      have h₄ := Nat.mul_le_mul_left l h₃
      rw [show 60*l*(42*max 90 (LevelvRate u)/20) = 3*(l*(20*(42*max 90 (LevelvRate u)/20))) by ring]
      rw [show l*(42*max 90 (LevelvRate u)) = 42*(l*max 90 (LevelvRate u)) by ring] at h₄
      omega
    rw [show 60*l*(2*(b-1))=120*(l*(b-1)) by ring]
    omega
  have h₀ := standard (show 0 < 10*l*LevelvRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,60*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold LevelsRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((3*j:ℕ):ℚ)*20 = ((60*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]
variable {v : ℕ} {p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

include hs hb he


theorem LevelcostH_blend (u : ℕ) :
    LevelcostH b u s = p₀*LevelcostH l u s₁+q₀*LevelcostH v u s₂ := by
  unfold LevelcostH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(LevelvRate u:ℚ)^3*hs.symm

theorem LevelcostM_blend (u a w : ℕ) :
    LevelcostM b u s a w = p₀*LevelcostM l u s₁ a w+q₀*LevelcostM v u s₂ a w := by
  unfold LevelcostM
  rw [hb,he]
  linear_combination 20*(LevelvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Levelself_blend (u : ℕ) :
    LevelcostM b u s b u = p₀*LevelcostM l u s₁ l u+q₀*LevelcostM v u s₂ v u := by
  unfold LevelcostM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(LevelvRate u:ℚ)^2*hs.symm

theorem Levelcenter_blend (u a w r t z : ℕ) (ε : ℚ) :
    LevelcostM b u s (a+3) (w+3) + ε + z*LevelcostM b u s r t =
      p₀*(LevelcostM l u s₁ (a+3) (w+3) + ε + z*LevelcostM l u s₁ r t)+
      q₀*(LevelcostM v u s₂ (a+3) (w+3) + ε + z*LevelcostM v u s₂ r t) := by
  rw [LevelcostM_blend hs hb he,LevelcostM_blend hs hb he]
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

structure LevelGate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 42*((max 90 (LevelvRate u):ℕ):ℚ) ≤ s
  second : 40*(b:ℚ) ≤ s+40
  pos : 0 < LevelcostH b u s
  cap : LevelcostM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*LevelvRate u
  margin : 117820*LevelcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (LevelcostH b u s) (LevelcostM b u s b u) (LevelcostM b u s r t)
    (LevelcostM b u s (a+3) (w+3) + ε + z*LevelcostM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace LevelGate

theorem blend (h₁ : LevelGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : LevelGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    LevelGate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := LevelcostH_blend hs hb he u
  have hk := Levelself_blend hs hb he u
  have hm := LevelcostM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (LevelcostM_blend hs hb he ..) (Levelcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [hb];ring
  · rw [he];linarith only [hs]
  · rw [he];ring
  rw [hm];ring

variable (h : LevelGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 295)
    (hl : 1 ≤ l) (hl' : l ≤ 295) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, LevelGauge B b u l s := by
  apply Levelgauge hu hb h.first _ hl hl' he
  rcases b with _|b
  · simp only [Nat.zero_sub,Nat.cast_zero,mul_zero]
    exact le_trans (by positivity) h.first
  have hh := h.second
  rw [Nat.add_sub_cancel]
  push_cast at hh
  linarith only [hh]

theorem fit (hg : LevelGauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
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

end LevelGate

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

def LevelLicensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ LevelGauge B b u l s ∧ LevelGate a w b u r t z n m L₀ s f κ ε τ σ
theorem LevelLicensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : LevelGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : LevelGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 295) (hl : l ≤ b) (hv : b ≤ v) :
    LevelLicensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := LevelGate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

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

theorem LevelGate.deny {L₀ : ℕ} (h : LevelGate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : LevelGauge B b u l s)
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

theorem LevelLicensed.deny (h : LevelLicensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ} {s : ℚ}, LevelGauge B b u l s →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117820/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc hg e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Pine71.Layers
end
end UnitLevelGate

section UnitFineGate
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

def FinevRate (u : ℕ) := if u = 100 then 195 else 193
def FinesRate (_ _ : ℕ) := 454

def FinecostH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := FinevRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def FinecostM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := FinevRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure FineGauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (FinesRate b u) (FinevRate u)
  scale : l ≤ 22000
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*FinevRate u
  low : 3 ≤ u
  high : b ≤ 295

namespace FineGauge
variable (h : FineGauge B b u l s)
include h

theorem volume_eq : strength B l b u = FinecostH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume FinecostH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = FinecostM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed FinecostM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end FineGauge

theorem Finegauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 295)
    (hv : 33*(FinevRate u:ℚ) ≤ s) (hs : 9080 ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 295) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, FineGauge B b u l s := by
  have h₁ : 33*(l*FinevRate u) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*FinevRate u) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 9080*l ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 9080*(l:ℚ) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < FinevRate u := by unfold FinevRate;split <;> omega
  have hp : 0 < l*FinevRate u := by positivity
  have hm : 60*l*FinevRate u < 3*j := by rw [mul_assoc];omega
  have hn : 6*(10*l*FinevRate u) = 60*l*FinevRate u := by ring
  have hd : 6*(10*l*FinevRate u) ≤ 3*j := hn.le.trans hm.le
  have hq : 60*l*FinesRate b u ≤ 3*j := by
    unfold FinesRate
    omega
  have h₀ := standard (show 0 < 10*l*FinevRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,60*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold FinesRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((3*j:ℕ):ℚ)*20 = ((60*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]
variable {v : ℕ} {p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

include hs hb he


theorem FinecostH_blend (u : ℕ) :
    FinecostH b u s = p₀*FinecostH l u s₁+q₀*FinecostH v u s₂ := by
  unfold FinecostH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(FinevRate u:ℚ)^3*hs.symm

theorem FinecostM_blend (u a w : ℕ) :
    FinecostM b u s a w = p₀*FinecostM l u s₁ a w+q₀*FinecostM v u s₂ a w := by
  unfold FinecostM
  rw [hb,he]
  linear_combination 20*(FinevRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Fineself_blend (u : ℕ) :
    FinecostM b u s b u = p₀*FinecostM l u s₁ l u+q₀*FinecostM v u s₂ v u := by
  unfold FinecostM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(FinevRate u:ℚ)^2*hs.symm

theorem Finecenter_blend (u a w r t z : ℕ) (ε : ℚ) :
    FinecostM b u s (a+3) (w+3) + ε + z*FinecostM b u s r t =
      p₀*(FinecostM l u s₁ (a+3) (w+3) + ε + z*FinecostM l u s₁ r t)+
      q₀*(FinecostM v u s₂ (a+3) (w+3) + ε + z*FinecostM v u s₂ r t) := by
  rw [FinecostM_blend hs hb he,FinecostM_blend hs hb he]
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

structure FineGate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(FinevRate u:ℚ) ≤ s
  second : 9080 ≤ s
  pos : 0 < FinecostH b u s
  cap : FinecostM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*FinevRate u
  margin : 117820*FinecostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (FinecostH b u s) (FinecostM b u s b u) (FinecostM b u s r t)
    (FinecostM b u s (a+3) (w+3) + ε + z*FinecostM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace FineGate

theorem blend (h₁ : FineGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : FineGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    FineGate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := FinecostH_blend hs hb he u
  have hk := Fineself_blend hs hb he u
  have hm := FinecostM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (FinecostM_blend hs hb he ..) (Finecenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [he];ring
  rw [hm];ring

variable (h : FineGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 295)
    (hl : 1 ≤ l) (hl' : l ≤ 295) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, FineGauge B b u l s := by
  exact Finegauge hu hb h.first h.second hl hl' he

theorem fit (hg : FineGauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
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

end FineGate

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

def FineLicensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ FineGauge B b u l s ∧ FineGate a w b u r t z n m L₀ s f κ ε τ σ
theorem FineLicensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : FineGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : FineGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 295) (hl : l ≤ b) (hv : b ≤ v) :
    FineLicensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := FineGate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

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

theorem FineGate.deny {L₀ : ℕ} (h : FineGate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : FineGauge B b u l s)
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

theorem FineLicensed.deny (h : FineLicensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ} {s : ℚ}, FineGauge B b u l s →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117820/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc hg e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Pine71.Layers
end
end UnitFineGate

