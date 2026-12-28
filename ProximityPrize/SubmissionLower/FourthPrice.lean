import ProximityPrize.SubmissionLower.HingeShift
set_option linter.all false
set_option Elab.async false

section AgMerge_FourthGate
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Layers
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

def FastvRate (_ : ℕ) := 153
def FastsRate (_ _ : ℕ) := 364

def FastcostH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := FastvRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def FastcostM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := FastvRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure FastGauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (FastsRate b u) (FastvRate u)
  scale : l ≤ 49584
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*FastvRate u
  low : 3 ≤ u
  high : b ≤ 229

namespace FastGauge
variable (h : FastGauge B b u l s)
include h

theorem volume_eq : strength B l b u = FastcostH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume FastcostH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = FastcostM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed FastcostM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end FastGauge

theorem Fastgauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 229)
    (hv : 33*(FastvRate u:ℚ) ≤ s) (hs : 7280 ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 229) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, FastGauge B b u l s := by
  have h₁ : 33*(l*FastvRate u) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*FastvRate u) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 7280*l ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 7280*(l:ℚ) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < FastvRate u := by unfold FastvRate;omega
  have hp : 0 < l*FastvRate u := by positivity
  have hm : 120*l*FastvRate u < 6*j := by rw [mul_assoc];omega
  have hn : 6*(20*l*FastvRate u) = 120*l*FastvRate u := by ring
  have hd : 6*(20*l*FastvRate u) ≤ 6*j := hn.le.trans hm.le
  have hq : 120*l*FastsRate b u ≤ 6*j := by
    unfold FastsRate
    omega
  have h₀ := standard (show 0 < 20*l*FastvRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,120*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold FastsRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((6*j:ℕ):ℚ)*20 = ((120*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]
variable {v : ℕ} {p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

include hs hb he


theorem FastcostH_blend (u : ℕ) :
    FastcostH b u s = p₀*FastcostH l u s₁+q₀*FastcostH v u s₂ := by
  unfold FastcostH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(FastvRate u:ℚ)^3*hs.symm

theorem FastcostM_blend (u a w : ℕ) :
    FastcostM b u s a w = p₀*FastcostM l u s₁ a w+q₀*FastcostM v u s₂ a w := by
  unfold FastcostM
  rw [hb,he]
  linear_combination 20*(FastvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Fastself_blend (u : ℕ) :
    FastcostM b u s b u = p₀*FastcostM l u s₁ l u+q₀*FastcostM v u s₂ v u := by
  unfold FastcostM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(FastvRate u:ℚ)^2*hs.symm

theorem Fastcenter_blend (u a w r t z : ℕ) (ε : ℚ) :
    FastcostM b u s (a+3) (w+3) + ε + z*FastcostM b u s r t =
      p₀*(FastcostM l u s₁ (a+3) (w+3) + ε + z*FastcostM l u s₁ r t)+
      q₀*(FastcostM v u s₂ (a+3) (w+3) + ε + z*FastcostM v u s₂ r t) := by
  rw [FastcostM_blend hs hb he,FastcostM_blend hs hb he]
  linear_combination ε*hs.symm

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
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

structure FastGate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(FastvRate u:ℚ) ≤ s
  second : 7280 ≤ s
  pos : 0 < FastcostH b u s
  cap : FastcostM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*FastvRate u
  margin : 117300*FastcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (FastcostH b u s) (FastcostM b u s b u) (FastcostM b u s r t)
    (FastcostM b u s (a+3) (w+3) + ε + z*FastcostM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace FastGate

theorem blend (h₁ : FastGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : FastGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    FastGate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := FastcostH_blend hs hb he u
  have hk := Fastself_blend hs hb he u
  have hm := FastcostM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (FastcostM_blend hs hb he ..) (Fastcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [he];ring
  rw [hm];ring

variable (h : FastGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 229)
    (hl : 1 ≤ l) (hl' : l ≤ 229) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, FastGauge B b u l s := by
  exact Fastgauge hu hb h.first h.second hl hl' he

theorem fit (hg : FastGauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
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

end FastGate

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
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

def FastLicensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ FastGauge B b u l s ∧ FastGate a w b u r t z n m L₀ s f κ ε τ σ
theorem FastLicensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : FastGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : FastGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 229) (hl : l ≤ b) (hv : b ≤ v) :
    FastLicensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := FastGate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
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

theorem FastGate.deny {L₀ : ℕ} (h : FastGate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : FastGauge B b u l s)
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

theorem FastLicensed.deny (h : FastLicensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ} {s : ℚ}, FastGauge B b u l s →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117300/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc hg e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Aster71.Layers
end
end AgMerge_FourthGate

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window} {x : ℚ}
def fastSlopes : ℕ → List SlopeBand
  | 2 => [⟨221,0,122064472707,122064472707⟩,⟨408,26,118075634690,672673433855⟩,⟨710,13,111633767945,388932667528⟩,⟨1217,7,100819110862,250133902945⟩,⟨1914,4,85951623707,171274362040⟩,⟨1991,3,84309160994,148301214744⟩]
  | 3 => [⟨204,0,124023780925,124023780925⟩,⟨373,28,120418895230,717678063561⟩,⟨631,15,114915578607,434875847356⟩,⟨1088,8,105167455753,275812932419⟩,⟨1846,4,88998796839,174321535172⟩,⟨2004,3,85628548675,149620602425⟩]
  | 4 => [⟨194,0,124635977130,124635977130⟩,⟨350,30,121308390335,761228927833⟩,⟨589,16,116210356720,457501310052⟩,⟨995,9,107550098779,299526260029⟩,⟨1629,5,94026444753,200679867670⟩,⟨2007,3,85963445981,149955499731⟩]
  | 5 => [⟨185,0,125226842652,125226842652⟩,⟨332,31,122091232018,783342454099⟩,⟨552,17,117398481410,480020119326⟩,⟨914,10,109676773590,322983619423⟩,⟨1455,6,98136873231,226120980731⟩,⟨2010,3,86298343287,150290397037⟩]
  | 6 => [⟨229,0,126630391061,126630391061⟩,⟨435,25,122174381009,662952300021⟩,⟨758,13,115187530295,396392048182⟩,⟨1292,7,103636513945,255054331269⟩,⟨2010,4,88105372111,174629839153⟩,⟨2014,3,88018847644,152912197926⟩]
  | _ => []
def Fasthv (b u s : ℕ) :=
  let v := FastvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Fastmv (b u s a w : ℕ) :=
  let v := FastvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Fasthv_eq (hs : 33*FastvRate u ≤ s) (b : ℕ) : (Fasthv b u s:ℚ) = FastcostH b u s := by
  have he : 220*u*FastvRate u ≤ 120*b*FastvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*FastvRate u),Nat.zero_le (b*FastvRate u)]
  unfold Fasthv FastcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Fastmv_eq (hs : 33*FastvRate u ≤ s) (b a w : ℕ) :
    (Fastmv b u s a w:ℚ) = FastcostM b u s a w := by
  have he : 220*u*w*FastvRate u ≤ 20*FastvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*FastvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*FastvRate u)]
  unfold Fastmv FastcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def fastValidI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j = 1 then startCenteredI A h k c z d f κ n
     else scanSlope startBudget A h k z d f κ n 0 (fastSlopes j) = true)
instance : Decidable (fastValidI A h k c z d f κ n l j) := by unfold fastValidI;infer_instance
theorem fastValidI.sound (Fasthv : fastValidI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ freshSum :=
  by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Fasthv
    split at h₅
    · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
    exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l
def fastGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Fastmv b u s b u
  let c := Fastmv b u s r t
  let y := Fastmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*FastvRate u ≤ s ∧ 7280 ≤ s ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*FastvRate u ∧
    117300*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    fastValidI (occI 144500 63000 b u r t z) (Fasthv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (fastGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold fastGateI;dsimp only;infer_instance

theorem fastGateI.sound (hg : fastGateI b u r t z n m L₀ s f κ ε p q j) :
    FastGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Fasthv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Fastmv_eq hs]
    exact_mod_cast hk
  · rw [←Fastmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Fasthv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Fasthv b u s) (Fastmv b u s b u) (Fastmv b u s r t)
      (↑(Fastmv b u s 144503 63003+ε+z*Fastmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := fastValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def fastWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Fastmv D.lo u D.left D.lo u) (Fastmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := FastvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 229 ∧ 0 < D.eps ∧
    fastGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    fastGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (fastWindowI D u r t z n f) := by
  unfold fastWindowI;dsimp only;infer_instance

theorem fastWindowI.sound (h : fastWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Fasthv : b ≤ D.hi) :
    FastLicensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact FastLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Fasthv


def enlarged (b u : ℕ) := max u (3*b-589)

def fastFee (b u : ℕ) :=
  ∃ n : ℕ, 0 < n ∧ n ≤ price7110 (enlarged b u) ∧
    (occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
    FastLicensed 144500 63000 b u 0 0 0 n 6127972100 freshSum

def fastI (u : ℕ) (D : Window) :=
  openingLight D.lo u 0 0 0 ∧ fastWindowI D u 0 0 0 (price7110 (enlarged D.lo u)) 6127972100

instance : Decidable (fastI u D) := by unfold fastI;infer_instance

theorem fastI.sound (h : fastI u D) (hu : 3≤u) (hl : D.lo ≤ b) (hh : b ≤ D.hi) :
    fastFee b u := by
  refine ⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
  · have : 0 < enlarged D.lo u := by unfold enlarged;omega
    unfold price7110
    positivity
  unfold price7110
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold enlarged;omega))

def fastCover (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v<l)
  | l,D::L => decide (D.lo≤l ∧ fastI u D) && fastCover u v (D.hi+1) L

theorem fastCover.sound {L : List Window} (hc : fastCover u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : fastFee b u := by
  induction L generalizing l with
  | nil =>
    rw [fastCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [fastCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he

def fastScan : ℕ → List (List Window × List Window) → Bool
  | i,[] => decide (98 < i)
  | i,L::M =>
      (fastCover i (bottom7110 i-1) ((i+2)/3) L.1 &&
       fastCover i 229 (max ((i+2)/3) (top7110 i+1)) L.2) && fastScan (i+1) M

theorem fastScan.sound {M : List (List Window × List Window)} (hc : fastScan i M=true)
    (hi : i≤u) (hu : 65≤u) (hu' : u≤98) (hh : u≤3*b) (hb : b≤229)
    (he : b < bottom7110 u ∨ top7110 u < b) : fastFee b u := by
  induction M generalizing i with
  | nil =>
    rw [fastScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    simp only [fastScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|hi'
    · rcases he with he|he
      · exact fastCover.sound hc.1.1 (by omega) (by omega) (by omega)
      exact fastCover.sound hc.1.2 (by omega) (by omega) hb
    exact ih hc.2 hi'
def fastRows : List (List Window × List Window) := [
  ([], [⟨228,229,7280,7280,246736618256,1,1⟩]),
  ([], [⟨227,229,7280,7280,245583325470,1,1⟩]),
  ([], [⟨225,229,7280,7280,241391856957,1,1⟩]),
  ([], [⟨223,229,7280,7280,237032491443,1,1⟩]),
  ([], [⟨222,229,7280,7280,235660022516,1,1⟩]),
  ([], [⟨220,220,7280,7280,228220055065,2,2⟩, ⟨221,229,7280,7280,234240836328,1,1⟩]),
  ([], [⟨218,218,7280,7280,229323507346,3,3⟩, ⟨219,219,7280,7280,229637330659,4,4⟩, ⟨220,220,7280,7280,229951128998,5,5⟩, ⟨221,229,7280,7280,235990196136,1,1⟩]),
  ([], [⟨217,219,7280,7280,232446128404,1,1⟩, ⟨220,220,7280,7280,232761853123,6,6⟩, ⟨221,229,7280,7280,237744020662,1,1⟩]),
  ([], [⟨215,223,7280,7280,236527676011,1,1⟩, ⟨224,229,7280,7280,248923135918,1,1⟩]),
  ([], [⟨213,228,7280,7280,240945830417,1,1⟩, ⟨229,229,7280,7280,265676777976,1,1⟩]),
  ([], [⟨211,229,7280,7280,244100037608,1,1⟩]),
  ([], [⟨209,229,7280,7280,246937249960,1,1⟩]),
  ([], [⟨207,229,7280,7280,249776846852,1,1⟩]),
  ([], [⟨206,229,7280,7280,252618866254,1,1⟩]),
  ([], [⟨203,229,7280,7280,255463344380,1,1⟩]),
  ([], [⟨201,229,7280,7280,258310315777,1,1⟩]),
  ([], [⟨199,229,7280,7280,261159813416,1,1⟩]),
  ([], [⟨197,229,7280,7280,264011868774,1,1⟩]),
  ([], [⟨195,229,7280,7280,266866511908,1,1⟩]),
  ([], [⟨192,229,7280,7280,269723771528,1,1⟩]),
  ([], [⟨195,229,7280,7280,272583675067,1,1⟩]),
  ([], [⟨193,229,7280,7280,275446248742,1,1⟩]),
  ([], [⟨190,229,7280,7280,278311517616,1,1⟩]),
  ([], [⟨188,229,7280,7280,281179505652,1,1⟩]),
  ([], [⟨185,229,7280,7280,284050235770,1,1⟩]),
  ([], [⟨182,229,7280,7280,286923729890,1,1⟩]),
  ([], [⟨179,229,7280,7280,289800008989,1,1⟩]),
  ([⟨31,34,7280,7280,223734731164,1,1⟩], [⟨175,229,7280,7280,292679093138,1,1⟩]),
  ([⟨31,44,7280,7280,229861456763,1,1⟩], [⟨172,229,7280,7280,295561001546,1,1⟩]),
  ([⟨32,57,7280,7280,237096689400,1,1⟩], [⟨168,229,7280,7280,298445752602,1,1⟩]),
  ([⟨32,72,7280,7280,245093039766,1,1⟩], [⟨163,229,7280,7280,301333363908,1,1⟩]),
  ([⟨32,91,7280,7280,254580583066,1,1⟩], [⟨156,229,7280,7280,304223852319,1,1⟩]),
  ([], [⟨33,229,7280,7280,307117233976,1,1⟩]),
  ([], [⟨33,229,7280,7280,310013524335,1,1⟩])]

set_option maxHeartbeats 48000000 in
theorem fastReady : fastScan 65 fastRows = true := by decide +kernel

end Aster71.Tests
end
