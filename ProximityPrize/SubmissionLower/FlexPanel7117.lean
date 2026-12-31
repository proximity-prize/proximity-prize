import ProximityPrize.SubmissionLower.MeterFlex7117
import ProximityPrize.SubmissionLower.QuinticScene
set_option linter.all false
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Mixed.Numeric.Flex
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Crop
open K1 (I)

structure Panel where
  x : Stock
  J : ℕ
  lo : ℕ
  top : ℕ
  simple : ℕ
  save : ℕ
  mass : ℕ
  slope : ℕ

namespace Panel
def profit (p : Panel) (h : ℤ) :=
  100000000*gross p.x p.J 3120000 276800 h -
    (p.mass:ℤ)*denominator*(3*h-p.save)*88024*6
def cost (p : Panel) (h : ℕ) := 3*h-p.save
def Conditions (p : Panel) : Prop :=
  p.x.D = 88021 ∧ p.x.W = 28892 ∧
  970 ≤ p.lo ∧ p.lo < p.top ∧ p.top ≤ 5526 ∧
  2*p.J ≤ p.x.W ∧ p.x.W+2*p.J ≤ p.x.D ∧ 2*p.x.S+8*p.J ≤ p.x.W+2*p.x.D ∧
  p.x.D*(131071+p.lo-2*p.lo) ≤ p.x.S*178305+p.x.W ∧
  altitude p.x.S p.x.D p.x.W p.top ≤ 6*K1.p ∧
  1000 ≤ p.slope ∧ 1000*(47236+p.lo-2*p.simple) ≤ p.slope*p.cost p.lo ∧
  p.simple ≤ p.lo ∧ p.save ≤ p.lo ∧ 0 ≤ p.profit p.lo ∧ 0 ≤ p.profit p.top

instance (p : Panel) : Decidable p.Conditions := by unfold Conditions;infer_instance
structure Ready (p : Panel) : Prop where
  stock : p.x.Verified
  data : p.Conditions
variable {p : Panel} {h m : ℕ}

theorem fits (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top) :
    Fits p.x.S p.x.D p.x.W p.J h := by
  obtain ⟨_,_,hl,_,hu,hw,hd,hs,hb,ht,_⟩ := ok.data
  refine ⟨by omega,?_,hw,hd,hs,?_,by omega⟩
  · apply le_trans _ ht
    unfold altitude
    gcongr
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) hb

theorem interpolate (p : Panel) (l t h : ℤ) :
    (t-l)*p.profit h=(t-h)*p.profit l+(h-l)*p.profit t := by
  unfold profit gross Stock.bank
  ring

theorem earn (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top) :
    (p.mass:ℤ)*denominator*p.cost h*88024*6 ≤
      100000000*principal p.x.S p.x.D p.x.W p.J 3119999 276799 h := by
  obtain ⟨_,_,_,h₂,_,_,_,_,_,_,_,_,_,hh,hl,hu⟩ := ok.data
  have h₀ : (p.lo:ℤ) ≤ h := by exact_mod_cast lo
  have h₁ : (h:ℤ) ≤ p.top := by exact_mod_cast hi
  have hp : 0 < (p.top:ℤ)-p.lo := sub_pos.mpr (by exact_mod_cast h₂)
  have hpr : 0 ≤ p.profit h := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [interpolate]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hl) (mul_nonneg (sub_nonneg.mpr h₀) hu)
  have he := gross_le ok.stock p.J 3120000 276800 h (by decide) (by decide) (fits ok lo hi).stop
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℤ) ≤ 100000000))
  unfold profit at hpr
  unfold cost
  push_cast [Nat.cast_sub (show p.save ≤ 3*h by omega)]
  linarith only [hpr]

theorem covers (ok : p.Ready) (lo : p.lo ≤ h) (hm : p.simple ≤ m) :
    1000*(47236+h-2*m) ≤ p.slope*p.cost h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs,hc,ht,hk,_⟩ := ok.data
  have he : p.cost h = p.cost p.lo + 3*(h-p.lo) := by unfold cost; omega
  have hτ : 47236+h-2*m ≤ (47236+p.lo-2*p.simple)+(h-p.lo) := by omega
  rw [he,Nat.mul_add]
  have hw := Nat.mul_le_mul_right (h-p.lo) hs
  linarith only [Nat.mul_le_mul_left 1000 hτ,hc,hw,Nat.zero_le (h-p.lo)]
end Panel
end Atlas71.Physical.Mixed.Numeric.Flex
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric.Flex
open Atlas71.Multi Koala73.Geometry Koala6971.Order2 Koala7000.TriNodeRank
open Koala7054.Columns
open Koala73.Slices Koala73.Slices.Orbit K1 K1_14 Module Finset
variable {h i H : ℕ} {U : Submodule L Source2}

variable {p : Panel} {g : Decoders} {t : Finset K} {w : K} {τ : ℕ}
namespace Panel

def height (p : Panel) (h : ℕ) := altitude p.x.S 88021 28892 h

def Works (p : Panel) (g : Decoders) (w : K) (t : Finset K) (h τ nh : ℕ) (U : Submodule L Source2) :=
  Donor 88021 28892 (p.height nh) 3119999 276799 g w t (2*nh-h) τ (p.cost h) (p.cost h)
    (principal p.x.S 88021 28892 p.J 3119999 276799 h) U

variable {nh : ℕ}
theorem funded (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top)
    (u : p.Works g w t h τ nh U) :
    p.mass * denominator * (p.cost h * 88024) ≤
    100000000 * 6 * finrank L (Mixed.layer 88021 28892 (p.height nh) 3119999 276799 U (2*nh-h) 0) := by
  have he := earn ok lo hi
  rw [ok.data.1,ok.data.2.1] at he
  apply Int.ofNat_le.mp
  push_cast
  linarith only [he,u.rank]

def layers (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top)
    (u : p.Works g w t h τ nh U) : Iris71.Layers (p.mass/100000000 : ℚ) where
  n := p.height nh
  scale := (p.cost h * 88024 : ℕ)
  R := levelRank (p.height nh) U (2*nh-h)
  pos := by
    exact_mod_cast (show 0 < p.cost h*88024 by have := u.lo; omega)
  lower := fun i _ => by unfold levelRank; positivity
  upper := by
    intro i hi
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast drop_cap (U:=U) (h:=2*nh-h) hi
  total := by
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    unfold levelRank
    rw [← Finset.sum_div,← Finset.mul_sum,← Nat.cast_sum,Mixed.full_sum]
    apply (le_div_iff₀ hd).mpr
    have hq := (Nat.cast_le (α:=ℚ)).mpr (funded ok lo hi u)
    push_cast at hq ⊢
    linarith only [hq]
end Panel
end Atlas71.Physical.Mixed.Numeric.Flex
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric.Flex
open Koala73.Geometry Koala6971.Order2 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 Atlas71.Lift Iris71.Geo.Radial.Quintic

variable {r : I → K} {g f : Decoders} {t : Finset K} {w : K} {B V : Polynomial K}
variable {h a m : ℕ} {p : Panel}

def Panel.matches (p : Panel) (h m : ℕ) : Prop :=
  p.lo ≤ h ∧ h ≤ p.top ∧ p.simple ≤ m ∧ p.save+m ≤ h

def bill (h m : ℕ) := 47236+h-2*m

theorem Panel.obtain_layer (ok : p.Ready) (hh : p.matches h m) (hm : m ≤ h)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → HasMixedLift g w t h τ C) :
    ∃ nh U, p.Works g w t h (bill h m) nh U := by
  obtain ⟨hl,hu,_,hk⟩ := hh
  have fit := Panel.fits ok hl hu
  have stop := ok.data.2.2.2.2.1
  rw [ok.data.1,ok.data.2.1] at fit
  have hc : 2*h+m ≤ p.cost h := by unfold cost;omega
  have he' : p.cost h ≤ bill h m := by unfold cost bill;omega
  have hx := lif (p.cost h) (bill h m) hc he' (by unfold bill;omega)
  exact obtain_uniform 3119999 276799 ch agree he hx fit (by omega)

end Atlas71.Physical.Mixed.Numeric.Flex
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric.Flex
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
def weights (p : Panel) (h : ℕ) := loadWeights (p.cost h*p.slope) (p.cost h*1000)
structure View (p : Panel) (h m nh : ℕ) : Prop where
  ok : p.Ready
  place : p.matches h m
  cap : p.height nh ≤ 6*K1.p
namespace View
theorem dominates (s : View p h m nh) (j : Fin 5) :
    1000 * windowWeights (bill h m) (p.cost h) (p.cost h) j ≤ weights p h j := by
  have hc := Panel.covers s.ok s.place.1 s.place.2.2.1
  rw [mul_comm p.slope] at hc
  fin_cases j <;> simp [weights,windowWeights,loadWeights,bill] <;> first | exact hc | exact (mul_comm _ _).le
theorem le (s : View p h m nh) (j : Fin 5) : p.cost h*1000 ≤ weights p h j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := s.ok.data
  fin_cases j <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ hf
theorem low (s : View p h m nh) : 6 ≤ p.cost h := by
  have := s.place.1
  have := s.place.2.2.2
  have := s.ok.data.2.2.1
  unfold Panel.cost
  omega
theorem positive (s : View p h m nh) (j : Fin 5) : 0 < weights p h j := by
  have := s.low
  exact lt_of_lt_of_le (by omega) (s.le j)
def net (s : View p h m nh) (g : Decoders) (w : K) (t : Finset K) : Net Ω (Fin 5) :=
  filtration slots limits (marks5 g w t) (1000*p.height nh) s.positive
theorem valid (s : View p h m nh) : (s.net g w t).Valid p7000 := by
  intro j
  have hq : p.height nh ≤ p7000*p.cost h := by
    have := s.cap
    rw [mul_comm 6] at this
    exact this.trans (Nat.mul_le_mul_left K1.p s.low)
  refine le_trans ?_ (Nat.mul_le_mul_left p7000 (s.le j))
  change 1000*p.height nh ≤ _
  rw [mul_comm 1000,mul_assoc p7000 _ 1000 |>.symm]
  exact Nat.mul_le_mul_right 1000 hq
theorem sample (s : View p h m nh) (hz : z ∈ t) :
    (s.net g w t).top (RingHom.ker (aeval (R:=Ω) (point g w z))) = 0 :=
  sample_top slots limits (marks5 g w t) ⟨z,hz,rfl⟩ (1000*p.height nh) s.positive
theorem rank_at (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U)
    (hi : i < p.height nh) :
    Mixed.drop 88021 28892 (p.height nh) 3119999 276799 U (2*nh-h) i ≤
      finrank Ω ((r.net g w t).V (1000*(i+1))) := by
  obtain ⟨f,hf,li⟩ := Mixed.choose_layer (U:=U) (D₀:=88021) (W₀:=28892)
    (A₀:=3119999) (B₀:=276799) (h:=2*nh-h) hi
  refine sections_rank slots limits (marks5 g w t) MonomialOrder.lex _ (entry ∘ f)
    (entry_independent li) (fun j => Mixed.entry_box (hf j)) ?_
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨physicalPoint g w z,rfl,(Donor.level_order s hi (hf j) hz).raise 1000 r.dominates⟩
end View
end Atlas71.Physical.Mixed.Numeric.Flex
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric.Flex
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
abbrev full (r : View p h m nh) (g : Decoders) (w : K) (t : Finset K) (i : ℕ) :=
  sections slots limits (marks5 g w t) (weights p h) (1000*(i+1))
theorem bound_at (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh) :
    levelRank (p.height nh) U (2*nh-h) i ≤ 6 * (finrank Ω (full r g w t i):ℚ) /
      (92151602049024 * ∏ j, ((limits j:ℚ)+1)) := by
  have hx : (92151602049024 * ∏ j, ((limits j:ℚ)+1)) = (denominator:ℚ) := by
    norm_num [limits,Fin.prod_univ_two,denominator]
  rw [hx,levelRank]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.rank_at s hi)) (by norm_num)
theorem five (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh)
    (hr : 0 < levelRank (p.height nh) U (2*nh-h) i) :
    ∃ d, LayerData slots limits (full r g w t i) 5 (levelRank (p.height nh) U (2*nh-h) i) d := by
  have hv := r.bound_at s hi
  refine data_exists MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) ?_ hv
  intro hz
  rw [hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hv
  exact not_lt_of_ge hv hr
theorem three (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh)
    (hr : 0 < levelRank (p.height nh) U (2*nh-h) i) :
    ∃ d, LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (full r g w t i)) 3 (levelRank (p.height nh) U (2*nh-h) i) d :=
  alignBoth.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)
theorem fourS (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh)
    (hr : 0 < levelRank (p.height nh) U (2*nh-h) i) :
    ∃ d, LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (full r g w t i)) 4 (levelRank (p.height nh) U (2*nh-h) i) d :=
  alignS.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)
theorem fourT (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh)
    (hr : 0 < levelRank (p.height nh) U (2*nh-h) i) :
    ∃ d, LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (full r g w t i)) 4 (levelRank (p.height nh) U (2*nh-h) i) d :=
  alignT.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)

end View
end Atlas71.Physical.Mixed.Numeric.Flex
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric.Flex
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View

variable {μ : ℚ} {rows : Iris71.Layers μ}
structure Pattern (p : Panel) (U : Submodule L Source2) (h nh : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  num : rows.n = p.height nh
  weight : rows.scale = (p.cost h*88024:ℕ)
  rank : rows.R = levelRank (p.height nh) U (2*nh-h)

def rowsOf (r : View p h m nh) (u : p.Works g w t h (bill h m) nh U) :=
  Panel.layers r.ok r.place.1 r.place.2.1 u

theorem pattern (r : View p h m nh) (u : p.Works g w t h (bill h m) nh U) :
    Pattern p U h nh (r.rowsOf u) := ⟨rfl,rfl,rfl⟩

theorem factor_pos (r : View p h m nh) : 0 < factor (p.cost h*1000) := by
  have hh : 0 < p.cost h := by have := r.low;omega
  unfold factor; positivity
theorem level (r : View p h m nh) (link : Pattern p U h nh rows) (i : ℕ) :
    ((1000*(i+1):ℕ):ℚ)/factor (p.cost h*1000) = rows.level i := by
  rw [Iris71.Layers.level,link.weight,factor]
  have hh : 0 < p.cost h := by have := r.low;omega
  push_cast
  field_simp
  <;> ring
theorem box (r : View p h m nh) (g w t j) :
    (r.net g w t).V j ≤ boxSpace slots Ω 88021 28892 limits := sections_le _ _ _ _ _
variable {τ κ F : Type} [Fintype τ] [Fintype κ] [Field F] [Algebra Ω F]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {lim : κ → ℕ} {n : ℕ}
variable {π : R →ₐ[Ω] MvPolynomial τ F}
theorem focus (r : View p h m nh) (link : Pattern p U h nh rows)
    (hc : ∀ j, liftSystem F π ((r.net g w t).V j) ≤ boxSpace E F 88021 28892 lim)
    (hd : ∀ i < p.height nh, 0 < levelRank (p.height nh) U (2*nh-h) i →
      ∃ d, LayerData E lim (liftSystem F π (full r g w t i)) n (levelRank (p.height nh) U (2*nh-h) i) d) :
    Focus (r.net g w t) π E lim (factor (p.cost h*1000)) n rows := by
  refine ⟨⟨r.factor_pos,fun j _ => box_enlarge E (hc j) (by decide) (by decide) (fun _ => le_rfl)⟩,?_⟩
  intro i hi hr
  rw [link.num] at hi
  rw [link.rank] at hr ⊢
  obtain ⟨d,hd'⟩ := hd _ hi hr
  exact ⟨1000*(i+1),d,Nat.mul_le_mul_left 1000 hi,r.level link i,hd'⟩
theorem eyesS (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (link : Pattern p U h nh rows) :
    Focus (r.net g w t) (generic slotsS Ω) fourSlots (rest orderS limits) (factor (p.cost h*1000)) 4 rows :=
  r.focus link (fun j => alignS.box_le (r.box g w t j)) (fun _ hi => r.fourS s hi)
theorem eyesT (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (link : Pattern p U h nh rows) :
    Focus (r.net g w t) (generic slotsT Ω) fourSlots (rest orderT limits) (factor (p.cost h*1000)) 4 rows :=
  r.focus link (fun j => alignT.box_le (r.box g w t j)) (fun _ hi => r.fourT s hi)
theorem eyesBoth (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (link : Pattern p U h nh rows) :
    Focus (r.net g w t) (generic slots Ω) threeSlots (rest orderBoth limits) (factor (p.cost h*1000)) 3 rows :=
  r.focus link (fun j => alignBoth.box_le (r.box g w t j)) (fun _ hi => r.three s hi)
theorem eyesAll (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (link : Pattern p U h nh rows) :
    Focus (r.net g w t) (AlgHom.id Ω R) slots limits (factor (p.cost h*1000)) 5 rows :=
  r.focus link (fun j => by rw [sameSystem];exact r.box g w t j) (fun _ hi => by rw [sameSystem];exact r.five s hi)

end View
end Atlas71.Physical.Mixed.Numeric.Flex
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric.Flex
open Atlas71.Multi Koala73.Geometry
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71 Iris71.Geo Iris71.Certificate.Corridor
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
theorem weigh (r : View p h m nh) (g w t) : Weigh (r.net g w t) (p.cost h*p.slope) (p.cost h*1000) := by
  refine ⟨r.valid,?_,r.le,?_,rfl,rfl⟩
  · intro i
    change weights p h i ≤ _
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := r.ok.data
    fin_cases i <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ hf
  · intro i;fin_cases i <;> rfl
theorem read (r : View p h m nh) (u : p.Works g w t h (bill h m) nh U) :
    WindowSurvey (r.net g w t) (p.cost h*p.slope) (p.cost h*1000)
      (p.slope/1000) (M:=p.mass) (r.rowsOf u) := by
  have hh : 0 < p.cost h := by have := r.low;omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := r.ok.data
  have ha : 0 < p.slope := by omega
  refine ⟨r.weigh g w t,⟨by positivity,by positivity,?_⟩,r.box g w t,
    r.eyesAll u (r.pattern u),r.eyesBoth u (r.pattern u),
    r.eyesS u (r.pattern u),r.eyesT u (r.pattern u),?_⟩
  · push_cast;field_simp
  intro i hi
  exact ⟨1000*(i+1),r.level (r.pattern u) i,r.bound_at u hi⟩


end View
end Atlas71.Physical.Mixed.Numeric.Flex
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric.Flex
open Atlas71.Multi Koala73.Geometry
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71 Iris71.Geo Iris71.Certificate.Corridor
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
theorem meter (r : View p h m nh) (u : p.Works g w t h (bill h m) nh U) :
    MeterFlex (r.net g w t) (p.cost h) 1000 (M:=p.mass) (r.rowsOf u) := by
  have hh := r.low
  refine ⟨by omega,by decide,rfl,r.box g w t,fun i hi => Nat.mul_le_mul_left 1000 hi,?_⟩
  intro i hi
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (r.rank_at u hi)) (by norm_num)) (Nat.cast_nonneg _)

end View
end Atlas71.Physical.Mixed.Numeric.Flex
end
end
