-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.AsterPack02971

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterLimits71 -/
section
/-! A finite interval checker for all admissible degrees and indices, bounded by each test's list. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def check (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && check p n

theorem checked {p : ℕ → Bool} (h : check p n = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · exact h.1
    exact ih h.2 he

def limits (W : Trial) (p : ℕ → ℕ → Bool) :=
  check (fun i =>
    let u := i+3
    check (fun j => if u ≤ 3*(j+1) then p (j+1) u else true) (W.limit u)) 73

theorem limits_sound {p : ℕ → ℕ → Bool} (h : limits W p = true)
    (ha : possible W b u) : p b u = true := by
  obtain ⟨hu,hv,ht,hb⟩ := ha
  obtain ⟨i,rfl⟩ : ∃ i,u = i+3 := ⟨u-3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,b = j+1 := ⟨b-1,by omega⟩
  have hh := checked h (show i < 73 by omega)
  have he := checked hh (show j < W.limit (i+3) from hb)
  exact (ite_eq_left ht).symm.trans he

def checkProjection (W : Trial) :=
  check (fun i =>
    let u := i+1
    let s := 2*(W.width-1)
    let v := 2*u-1
    decide (v < s ∧ projectedI W.width u s v (W.price u))) (75-W.t)

theorem projection_sound (h : checkProjection W = true)
    (hu : 0 < u) (hv : u+W.t ≤ 75) :
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < 75-W.t by omega)
  dsimp only at hh
  exact ⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩

def pairI (W V : Trial) (b u n a v : ℕ) :=
  let burden := n+180+V.price (75-u-v)
  let m := target-burden-1
  V.r ≤ b+a ∧ V.t ≤ u+v ∧ Ahead b u (primary.price u) V.z ∧
    Ahead a v (W.price v) V.z ∧ burden < target ∧
    (graphI a v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

instance : Decidable (pairI W V b u n a v) := by
  unfold pairI
  dsimp only
  infer_instance

theorem pair_sound (h : pairI W V b u n a v) : Pair W V b u n a v := by
  obtain ⟨hb,ht,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hb,ht,h₁.sound,h₂.sound,target-(n+180+V.price (75-u-v))-1,by omega,?_⟩
  exact h₄.imp_left graph_sound

end Aster71.Tests
end
end

/- AsterAllocation71 -/
section
/-! Integer certificates for the two complementary tests and the terminal small-factor ranges. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def trial76 : Trial := ⟨76,17,8,4,[]⟩
def trial78 : Trial := ⟨78,13,5,2,[6]⟩
def trial80 : Trial := ⟨80,12,5,1,[7]⟩
def trial88 : Trial := ⟨88,12,8,4,[]⟩
def trial97 : Trial := ⟨97,6,9,6,[]⟩
def trial99 : Trial := ⟨99,8,5,1,[11,5]⟩
def trial107a : Trial := ⟨107,3,7,6,[4]⟩
def trial107b : Trial := ⟨107,3,8,8,[]⟩
def trial110 : Trial := ⟨110,2,6,6,[12,5]⟩
def trial135a : Trial := ⟨135,2,5,1,[17,11,3]⟩
def trial135b : Trial := ⟨135,4,8,4,[]⟩
def trial145a : Trial := ⟨145,7,7,4,[]⟩
def trial145b : Trial := ⟨145,12,6,4,[2]⟩
def trial160a : Trial := ⟨160,5,4,2,[18,14,8]⟩
def trial160b : Trial := ⟨160,11,3,2,[15,12,8,2]⟩

def trials := [primary,trial76,trial78,trial80,trial88,trial97,trial99,trial107a,
  trial107b,trial110,trial135a,trial135b,trial145a,trial145b,trial160a,trial160b]

def Complete := ∀ W ∈ trials,W.Checked

def cascadeI (W V : Trial) (b u n : ℕ) :=
  W ∈ trials ∧ V ∈ trials ∧ W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    n+180+W.price (75-u) < target ∧
    limits W (fun e v => decide (graphI e v (W.price v) true ∨ pairI W V b u n e v)) = true ∧
    limits V (fun e v => decide (graphI e v (V.price v) true)) = true

instance : Decidable (cascadeI W V b u n) := by unfold cascadeI;infer_instance

theorem cascade_sound (h : cascadeI W V b u n) (hc : Complete) :
    W.Checked ∧ V.Checked ∧ Cascade W V b u n := by
  obtain ⟨hw,hv,hb,hu,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hc W hw,hc V hv,hb,hu,h₁.sound,h₂,fun e v he => ?_,fun e v he => ?_⟩
  · exact (of_decide_eq_true (limits_sound h₃ he)).imp graph_sound pair_sound
  exact graph_sound (of_decide_eq_true (limits_sound h₄ he))

def reduced (u : ℕ) : ℕ := ([13,15,17,19,20,20] : List ℕ)[u-3]?.getD 0

def threshold (u : ℕ) : ℕ :=
  millionBillion (([129,110,113,114] : List ℕ)[u-5]?.getD 0)

def terminal (b u : ℕ) :=
  (u=5 ∧ 13 ≤ b ∧ b ≤ 17) ∨ (u=6 ∧ 2 ≤ b ∧ b ≤ 19) ∨
    (u=7 ∧ 3 ≤ b ∧ b ≤ 20) ∨ (u=8 ∧ 3 ≤ b ∧ b ≤ 20)

instance : Decidable (terminal b u) := by unfold terminal;infer_instance

def terminalI (b u n : ℕ) :=
  terminal b u ∧ n = threshold u ∧
  (u=5 → graphI b u n false) ∧ Below b u (180+b) (75+u) n

instance : Decidable (terminalI b u n) := by unfold terminalI;infer_instance

def allocation (b u : ℕ) : Trial × Trial × ℕ :=
  if u=3 then (trial160b,trial145b,millionBillion 40)
  else if u=4 then (trial160a,trial145a,millionBillion 45)
  else if u=5 then
    if b≤7 then (trial135a,trial135b,millionBillion 65)
    else if b≤11 then (trial99,trial88,millionBillion 116)
    else if b=12 then (trial80,trial76,threshold 5)
    else (trial78,trial76,threshold 5)
  else if u=6 then (trial110,trial97,threshold 6)
  else if u=7 then (trial107a,trial76,threshold 7)
  else (trial107b,trial76,threshold 8)

def doneI (b u : ℕ) :=
  let p := allocation b u
  let n := p.2.2
  graphI b u (primary.price u) true ∨
    (cascadeI p.1 p.2.1 b u n ∧ (graphI b u n true ∨ terminalI b u n))

instance : Decidable (doneI b u) := by unfold doneI;dsimp only;infer_instance

def finalI (b u : ℕ) : Bool :=
  if b ≤ reduced u then decide (doneI b u) else true

end Aster71.Tests
end
end

/- AsterCoastSpeed71 -/
section
/-! Choose the tile and exact rates for the four terminal indices. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests

def vertical (u : ℕ) := if u=5 then 3 else 2*u-5
def horizontal (b u : ℕ) :=
  if u=5 then b-1 else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def radius (u : ℕ) := if u=5 then 2 else 1
def hazard (u : ℕ) := if u=5 then 1 else 2
def rate (u : ℕ) := if u=5 then 116600 else 89000

theorem bounds (h : terminal b u₁) :
    2≤b ∧ b≤20 ∧ 5≤u₁ ∧ u₁≤8 ∧
    0<vertical u₁ ∧ vertical u₁<horizontal b u₁ ∧
    b-1≤horizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧ horizontal b u₁≤38 ∧
    (u₁≠5 → 2*(b-1)≤horizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁ ∧
      7≤vertical u₁ ∧ vertical u₁≤11) := by
  unfold terminal at h
  unfold horizontal vertical
  split <;> omega

structure Tile (B : Box Coord) (s t : ℕ) : Prop extends Room B where
  x : B.a=6*s
  y : B.b=6*t
  speed : Speeds B 6 s t

theorem tile (ht : 0<t) (hs : t<s) : ∃ B : Box Coord,Tile B s t := by
  have hh : 6*t≤6*s := Nat.mul_le_mul_left _ hs.le
  have h := standard ht hh
  exact ⟨scalarBox (6*s) t ht hh,⟨h,Nat.mul_lt_mul_of_pos_left hs (by decide),
    dvd_mul_right ..⟩,rfl,rfl,⟨h.first,h.second,by decide,ht.trans hs,ht,le_rfl,le_rfl⟩⟩

def price (b u a w : ℕ) : ℚ :=
  let s := horizontal b u
  let t := vertical u
  (rate u:ℚ)^2 * Census.mixed s t b u a w

theorem Tile.price_eq (hx : Tile B₁ (horizontal b u₁) (vertical u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ ((rate u₁:ℚ)^2) a w = price b u₁ a w := by
  unfold ticket Aster71.Layers.charge price
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

end Aster71.Coast
end
end

/- AsterCoastCosts71 -/
section
/-! Use integer prices rounded upwards in units of one million labels. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests

def gross (b u a w : ℕ) : ℕ :=
  let s := horizontal b u
  let t := vertical u
  rate u ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def bill (b u a w : ℕ) : ℕ := (gross b u a w + 35999999)/36000000

def billRate (b u : ℕ) := bill b u (horizontal b u) (vertical u)

def cash (b u : ℕ) := threshold u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 1

theorem gross_identity (ht : vertical u₁≤horizontal b u₁) (a w : ℕ) :
    (gross b u₁ a w:ℚ) = 36 * price b u₁ a w := by
  have he : 11*u₁*w*vertical u₁ ≤
      (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*horizontal b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold gross price
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring

theorem price_le (hp : terminal b u₁) (a w : ℕ) :
    price b u₁ a w ≤ 1000000*(bill b u₁ a w:ℚ) := by
  have he := gross_identity (bounds hp).2.2.2.2.2.1.le a w
  have hh : (gross b u₁ a w:ℚ) ≤ 36000000*(bill b u₁ a w:ℚ) := by
    exact_mod_cast (show gross b u₁ a w ≤ 36000000*bill b u₁ a w by unfold bill;omega)
  linarith only [he,hh]

theorem cash_le (hx : 100000000000≤cash b u₁) :
    1000000*((cash b u₁:ℚ)+1)+Layers.discard b u₁ ≤ threshold u₁ := by
  have h : 720*(1000000*(cash b u₁+1))+Tests.fee b u₁ b u₁≤720*threshold u₁ := by
    unfold cash at *
    omega
  have h' : 720*(1000000*((cash b u₁:ℚ)+1))+(Tests.fee b u₁ b u₁:ℚ)≤720*(threshold u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

end Aster71.Coast
end
end

/- AsterCoastRates71 -/
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem simple_surface (hm : Model B₁ H b 5) (g : Concrete k₀ family J)
    (hx : Tile B₁ s 3) (hb : b-1≤s)
    (ht : I₀⊆family.labels) (hh : ∀ z∈I₀,eval (J z) H=0)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 (116600/(6:ℚ)) ∧
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 2 (116600^2/(6:ℚ)^2) := by
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := simple_curve (g.jets.sub ht (le_refl 3)) hm.law hx.speed hb hh he g.rates
    (by omega) (by omega)
  have hy : (g.rate.c:ℚ)+1≤116600 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hy' : (g.rate.c:ℚ)≤116600 := by linarith
  constructor
  · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
  refine (hc.surface (by omega) hx.speed.pos).mono ?_
  rw [div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_two]
  exact mul_le_mul hy' hy (by positivity) (by positivity)

theorem tile_rates (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : terminal b u₁) (hx : Tile B₁ (horizontal b u₁) (vertical u₁))
    (ht : 100000000000000000≤I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) (((rate u₁:ℚ)^2)/(6:ℚ)^2) (116600/(6:ℚ)) := by
  obtain ⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩ := bounds hp
  have hm := h.model hx.toRoom
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  by_cases hu : u₁=5
  · subst u₁
    obtain ⟨ha,hb⟩ := simple_surface hm g hx hs h.inside h.vanishes he
    rw [rate,ite_eq_left rfl,Nat.cast_ofNat]
    exact ⟨h.prime,hx.toStandard,h₁,h₂,hb,ha,by positivity,by positivity⟩
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hg hu
  have hB : Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6 :=
    ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  rw [rate,ite_eq_right hu,Nat.cast_ofNat]
  exact hB.scene g.rates (by decide) hj h₁ h₂ (by positivity)
    (hB.pole g.rates g.properties hj ht hr h.vanishes he hb h₅ h₆ hv.le hw)

end Aster71.Coast
end
end

/- AsterCoastRegular71 -/
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem field (hp : Prime H) :
    ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra E Φ) (φ : MvPolynomial Coord E →ₐ[E] Φ),
      Banner.principal φ H ∧ Fractions φ.toRingHom := by
  obtain ⟨L,hL,ρ,he,hf⟩ := fraction_point (Ideal.span {H})
    (Ideal.isPrime_span_singleton_of_prime hp)
  let _ : Algebra E L := (ρ.comp MvPolynomial.C).toAlgebra
  let φ : MvPolynomial Coord E →ₐ[E] L := { ρ with commutes' := fun _ => rfl }
  refine ⟨L,hL,inferInstance,φ,fun P => ?_,hf⟩
  rw [←Ideal.mem_span_singleton,he,RingHom.mem_ker]
  rfl

def clearSet (H : MvPolynomial Coord E) (J : K → Coord → E) (I : Finset K) :=
  I.filter fun z => eval (J z) (pderiv 3 H)≠0

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : threshold u₁<I₀.card) (hx : 100000000000≤cash b u₁) :
    1000000*((cash b u₁:ℚ)+1) < (clearSet H J I₀).card ∧
    100000000000000000 ≤ (clearSet H J I₀).card := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((cash b u₁:ℚ)+1) < (clearSet H J I₀).card := by
    linarith only [hs,hc,cash_le hx,(Nat.cast_lt.mpr hn : (threshold u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  exact_mod_cast (show (100000000000000000:ℚ)≤(clearSet H J I₀).card by
    linarith only [ht,(show (100000000000:ℚ)≤cash b u₁ by exact_mod_cast hx)])

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : threshold u₁<I₀.card) (hx : 100000000000≤cash b u₁)
    (hp : terminal b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate u₁:ℚ)^2) (116600/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

end Aster71.Coast
end
end

/- AsterCoastSelect71 -/
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : threshold u₁<I₀.card) (hx : 100000000000≤cash b u₁)
    (hp : terminal b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<1000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+1) < toll l k μ τ (price b u₁ a w)
      (price b u₁ (horizontal b u₁) (vertical u₁)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,_,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.bound hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    hs ht h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

end Aster71.Coast
end
end

/- AsterCoastConvex71 -/
section
/-! A positive reciprocal product is convex on the positive quadrant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {α β x y x' y' z z' θ : ℚ}

def blend (θ x y : ℚ) := (1-θ)*x+θ*y

theorem blend.mono (h : 0≤θ) (h' : θ≤1) (hx : x≤x') (hy : y≤y') :
    blend θ x y≤blend θ x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h'))
    (mul_le_mul_of_nonneg_left hy h)

@[simp] theorem blend.self (θ x : ℚ) : blend θ x x=x := by unfold blend;ring

theorem blend.add (θ x y x' y' : ℚ) :
    blend θ x y + blend θ x' y' = blend θ (x+x') (y+y') := by unfold blend;ring

theorem blend.scale (z θ x y : ℚ) :
    z * blend θ x y = blend θ (z*x) (z*y) := by unfold blend;ring

theorem blend.lt (h : 0≤θ) (h' : θ≤1) (hx : x<z) (hy : y<z) :
    blend θ x y < z := by
  have hm := blend.mono h h' (le_max_left x y) (le_max_right x y)
  rw [blend.self] at hm
  exact hm.trans_lt (max_lt hx hy)

theorem blend.pos (h : 0≤θ) (h' : θ≤1) (hx : 0<x) (hy : 0<y) :
    0 < blend θ x y := by
  have hm := blend.mono h h' (min_le_left x y) (min_le_right x y)
  rw [blend.self] at hm
  exact (lt_min hx hy).trans_le hm

theorem plane_one (hx : 0<x) (hy : 0<y) : 3-x-y≤1/(x*y) := by
  rw [le_div_iff₀ (mul_pos hx hy)]
  rcases le_total 0 ((x-1)*(y-1)) with h|h
  · linarith only [h,mul_nonneg (sq_nonneg (x-1)) hy.le,mul_nonneg (sq_nonneg (y-1)) hx.le]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_pos hx hy).le h,sq_nonneg (1-x*y)]

def support (α β x y : ℚ) := (3-x/α-y/β)/(α*β)

theorem support.le (ha : 0<α) (hb : 0<β) (hx : 0<x) (hy : 0<y) :
    support α β x y≤1/(x*y) := by
  have he := div_le_div_of_nonneg_right (plane_one (div_pos hx ha) (div_pos hy hb))
    (mul_pos ha hb).le
  refine he.trans_eq ?_
  field_simp

theorem support.blend_eq (α β x y x' y' θ : ℚ) :
    support α β (blend θ x x') (blend θ y y') =
      blend θ (support α β x y) (support α β x' y') := by
  unfold support blend
  ring

theorem reciprocal (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') :
    1/(blend θ x x'*blend θ y y') ≤ blend θ (1/(x*y)) (1/(x'*y')) := by
  have ha := blend.pos h h' hx hx'
  have hb := blend.pos h h' hy hy'
  have hm := blend.mono h h' (support.le ha hb hx hy) (support.le ha hb hx' hy')
  rw [←support.blend_eq,support,div_self ha.ne',div_self hb.ne',
    show (3:ℚ)-1-1=1 by norm_num] at hm
  exact hm

theorem fraction (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0≤z) :
    z/(blend θ x x'*blend θ y y') ≤ blend θ (z/(x*y)) (z/(x'*y')) := by
  have he := mul_le_mul_of_nonneg_left (reciprocal h h' hx hx' hy hy') hz
  rw [blend.scale z,mul_one_div,mul_one_div,mul_one_div] at he
  exact he

end Aster71.Coast
end
end

/- AsterCoastCut71 -/
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def Cut (c m n t : ℕ) (x y z : ℚ) :=
  (m:ℚ)/(x*x)+n/x+t/(y*z)<c

variable {θ x y z x' y' z' : ℚ}

theorem Cut.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (h₀ : Cut c m n t x y z) (h₁ : Cut c m n t x' y' z') :
    Cut c m n t (blend θ x x') (blend θ y y') (blend θ z z') := by
  have hm := fraction h h' hx hx' hx hx' (Nat.cast_nonneg m)
  have hn := fraction h h' hx hx' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' hy hy' hz hz' (Nat.cast_nonneg t)
  have hs := add_le_add (add_le_add hm hn) ht
  rw [blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

def cutTest (c m n t x y z : ℕ) :=
  decide ((m+n*x)*(y*z)+t*(x*x)<c*(x*x)*(y*z))

theorem cut_sound (hi : 0< i) (hj : 0<j) (hk : 0<k)
    (h : cutTest c m n t i j k=true) : Cut c m n t i j k := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : ((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*i)<(c:ℚ)*(i*i)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ)< i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  unfold Cut
  field_simp
  linarith only [he]

def both (b u a w l : ℕ) := 2*l*bill b u a w
def drift (b u l : ℕ) := l*billRate b u

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 880*k<y
  cap : y≤880*l
  gain : Cut (cash b u) (both b u a w l) (drift b u l)
    (880*both b u a w l*47398) (k+1) (y-880*k) y
  bend : Cut (cash b u) (both b u a w l) (drift b u l)
    (880*both b u a w l*hazard u) (k+1) (y-880*k) e

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-880*x) (y'-880*x') = blend θ y y'-880*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' h₀.gain h₁.gain
    rwa [hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz h₀.bend h₁.bend
    rwa [hS,hD,blend.self] at hr

end Aster71.Coast
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (880*k<y ∧ y≤880*l) &&
    cutTest (cash b u) m n (880*m*47398) (k+1) (y-880*k) y &&
    cutTest (cash b u) m n (880*m*hazard u) (k+1) (y-880*k) e

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*(k+1))+n/(k+1:ℚ)+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (880*m*47398) (k+1:ℚ) (y-880*k) y)
    (hd : Cut c m n (880*m*t) (k+1:ℚ) (y-880*k) e) :
    Slash c m n k (880/max 47398 ((t:ℚ)*y/e)) (y/880) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/880-k=(y-880*k)/880 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-880*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-880*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47398≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 880=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (cash b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47398 ((hazard u:ℚ)*y/e)
  have hk : 47398≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,880/κ,y/880,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Aster71.Coast
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : terminal b u) (hl : l<1000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (cash b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.toll l k μ τ (price b u a w) (price b u (horizontal b u) (vertical u)) ≤
      1000000*((cash b u:ℚ)+1) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (horizontal b u) (vertical u) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (horizontal b u) (vertical u))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤1000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (sq_nonneg x))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/x^2 =
      1000000*((both b u a w l:ℚ)/(x*x)+(drift b u l:ℚ)/x) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*x)+(drift b u l:ℚ)/x+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Aster71.Coast
end
end

/- AsterCoastBill71 -/
section
/-! Integer radii between consecutive interpolation nodes and their total contribution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

structure Node where
  step : ℕ
  level : ℕ

def march (k i x : ℕ) : List Node → ℕ
  | [] => x
  | ⟨j,y⟩ :: xs =>
    if k≤j then x + (k-i)*(y-x)/(j-i) else march k j y xs

def bdr (u q i x : ℕ) (xs : List Node) (t : ℕ) := march (q*t/(6*radius u)) i x xs

def vol (a w t : ℕ) :=
  let r := t%2
  let m := (t+6-3*r)/6
  (w+1-t)*m*(2*a+1+r+m-w)/2

def count (a w b u q t : ℕ) :=
  vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)

def total (a w b u q i x : ℕ) (xs : List Node) :=
  Contact.loop (fun t => count a w b u q t*bdr u q i x xs t) (w+1)

end Aster71.Coast
end
end

/- AsterCoastMarch71 -/
section
/-! Round the ordinate down and allow any cutoff up to the first tested abscissa. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem rounded (a b : ℕ) (hb : 0<b) :
    (a:ℚ)/b<(a/b:ℕ)+1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hb : (0:ℚ)<b)]
  exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

def chain (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && nodeTest b u a w l e j y &&
      chain b u a w l e j y xs

theorem march_sound (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chain b u a w l e i x xs=true) (ho : Offer b u a w l e i x) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<(march k i x xs:ℚ)+1 ∧ Offer b u a w l e s z := by
  induction xs generalizing i x with
  | nil =>
    rw [chain,decide_eq_true_eq] at h
    exact ⟨i,x,hk.trans h,by rw [march];linarith,ho⟩
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    · rename_i hkj
      exact Offer.segment he hi hx hkj ho (node_sound he hj)
    · exact ih hh (node_sound he hj)

theorem bdr_sound (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chain b u a w l e i x xs=true) (ho : nodeTest b u a w l e i x=true) :
    Suitable b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_sound he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h (node_sound he ho)
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  refine ⟨s,z,?_,hz,hh⟩
  rw [Nat.mul_comm (6*radius u)]
  exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)

end Aster71.Coast
end
end

/- AsterCoastRows71 -/
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Contact Biv Koala73.Geometry.Halyard71

def tails (w t : ℕ) := (sheets w).filter (fun x => 2*x.2.1+3*x.2.2.1=t)

theorem slices (a w q t : ℕ) :
    (Banner.row a w q t).card =
      if q≤t then ∑ x ∈ tails w (t-q),(a+1-prefixDegree x) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if Banner.tail x+q=t then 1 else 0
    have he : (Banner.row a w q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      simp [f,Banner.row]
    rw [he,tails,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eq]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if 2*c+3*d+q=t then 1 else 0) =
      (if 2*c+3*d=t-q then a+1-(b+c+d) else 0)
    simp [show (2*c+3*d+q=t)=(2*c+3*d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

def num (t : ℕ) := (t+6-3*(t%2))/6
def third (t i : ℕ) := t%2+2*i
def second (t i : ℕ) := (t-3*third t i)/2
def chart (w t : ℕ) (p : ℕ×ℕ) : Cell :=
  (p.2,second t p.1,third t p.1,w-t-p.2)

theorem tails_mem : (b,c,d,s) ∈ tails w t ↔ b+2*c+3*d+s=w ∧ 2*c+3*d=t := by
  rw [tails,mem_filter,sheet_mem]

theorem parameters (hi : i<num t) : 2*second t i+3*third t i=t := by
  unfold second third
  unfold num at hi
  omega

theorem tail_sum (a w t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x) =
      ∑ i ∈ range (num t),∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i)) := by
  symm
  rw [←sum_product']
  refine sum_bij' (fun x _ => chart w t x) (fun y _ => (y.2.2.1/2,y.1))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ hij
    simp only [mem_product,mem_range] at hij
    rw [chart,tails_mem]
    have he := parameters hij.1
    exact ⟨by simp only;omega,he⟩
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [mem_product,mem_range,num]
    refine ⟨(Nat.le_div_iff_mul_le (by decide : 0<6)).mpr ?_,by omega⟩
    have hd : t%2=d%2 := by omega
    omega
  · rintro ⟨i,j⟩ _
    simp only [chart,third,Prod.mk.injEq,and_true]
    omega
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [chart,second,third,Prod.mk.injEq,true_and]
    omega

end Aster71.Coast
end
end

/- AsterCoastVolume71 -/
section
/-! Sum the affine lengths of the value-coordinate fibers in each slice. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

theorem descending {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he

theorem ascending (m k : ℕ) :
    ∑ i ∈ range m,(k+1+2*i)=m*(k+m) := by
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
    mul_comm 2 (∑ i ∈ range m,i),sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one];ring

theorem cross (ha : w≤a) (hi : i<num t) :
    2*(∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i))) =
      (w+1-t)*(2*a+1+t%2-w+1+2*i) := by
  refine descending fun j hj => ?_
  have h := parameters hi
  have hh : third t i=t%2+2*i := rfl
  omega

theorem volume (ha : w≤a) (t : ℕ) :
    ∑ x ∈ tails w t,(a+1-Biv.prefixDegree x)=vol a w t := by
  rw [tail_sum]
  have he :
      2*(∑ i ∈ range (num t),∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i))) =
        (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
    rw [mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),←mul_sum,ascending,
      mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
  change _=(w+1-t)*(num t)*(2*a+1+t%2+num t-w)/2
  rw [←he,Nat.mul_div_cancel_left _ (by decide)]

theorem count_eq (ha : w≤a) (ht : w-u≤a-b) (q t : ℕ) :
    Banner.increment a w b u q t=count a w b u q t := by
  rw [Banner.increment,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
    volume ht,count]

theorem total_eq (ha : w≤a) (ht : w-u≤a-b) (q i x : ℕ) (xs : List Node) :
    ∑ t ∈ range (w+1),Banner.increment a w b u q t*bdr u q i x xs t =
      total a w b u q i x xs := by
  rw [total,Contact.loop_eq]
  simp_rw [count_eq ha ht]

end Aster71.Coast
end
end

/- AsterCoastChart71 -/
section
/-! Test the pole dimension and all slanted-contact nodes for a fixed terminal pair. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def start (u : ℕ) := if u=5 then 5 else 3

structure Page (b u a w l e c : ℕ) : Prop where
  floor : 100000000000≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<1000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b
  supply : ∀ q,start u≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Suitable b u a w l e q t (r t)

def pageTest (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (100000000000≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<1000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && nodeTest b u a w l e i x && chain b u a w l e i x xs

theorem page {x : ℕ} {xs : List Node}
    (h : pageTest b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → total a w b u q i x xs≤c) :
    Page b u a w l e c := by
  simp only [pageTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩,hc⟩ := h
  refine ⟨hf,hb,hl,hh,he,ha,ht,fun q hi hq =>
    ⟨bdr u q i x xs,?_,fun t hw => bdr_sound he hq hw hc hn⟩⟩
  exact (total_eq ha ht q i x xs).le.trans (hs q hi hq)

end Aster71.Coast
end
end

/- AsterCoastReject71 -/
section
/-! A contact triangle at all regular samples contradicts the two pole budget inequalities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem reject (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : threshold u₁<I₀.card) (hp : terminal b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Page b u₁ a w l e c)
    (hs : Suitable b u₁ a w l e (Banner.width H) n r)
    (hd : d≤880) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47398*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho⟩ := hs
  obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
  refine (hcost.toll hp page.bound hμ hk).not_gt
    (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
      hμ hk hτ hu ?_)
  intro z hz i j hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
  have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
  have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47398:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆

end Aster71.Coast
end
end

/- AsterAllocationTable71 -/
section
/-! Closed integer checks for every projected test and the complete complementary allocation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

set_option maxHeartbeats 6000000 in
theorem allocation_table : limits primary finalI = true := by decide +kernel

theorem projection_table : trials.all checkProjection = true := by decide +kernel

theorem complete_projection (hw : W ∈ trials) :
    ∀ u : ℕ, 0 < u → u+W.t ≤ 75 →
      2*u-1 < 2*(W.width-1) ∧
      projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u :=
  fun _ hu hv => projection_sound (List.all_eq_true.mp projection_table W hw) hu hv

theorem allocation_done (ha : possible primary b u) (hb : b ≤ reduced u) :
    doneI b u := by
  have hh := limits_sound allocation_table ha
  rw [finalI,ite_eq_left hb] at hh
  exact of_decide_eq_true hh

end Aster71.Tests
end
end

/- AsterRouting71 -/
section
/-! Final reduction of an interpolated packet to one ordinary quotient or one of the fifty-nine terminal pairs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests

structure Terminal (f : Family) (y : K → Coord → E)
    (R H : MvPolynomial Coord (Polynomial k)) : Prop
    extends Rich f y R H (threshold (index H)) where
  pair : terminal H.totalDegree (index H)
  mixed : index H=5 → mixedLead E H
  high : slice H.totalDegree (index H) (180+H.totalDegree) (75+index H) <
    threshold (index H)

structure Ordinary (f : Family) (y : K → Coord → E)
    (R H : MvPolynomial Coord (Polynomial k)) : Prop extends Leader f y R H where
  wide : reduced (index H) < H.totalDegree

theorem Leader.reduce (h : Leader f y R H) (hr : Seed f y R) (g : Concrete k f y)
    (hc : Complete) (hs : H.totalDegree ≤ reduced (index H)) :
    Terminal f y R H := by
  have he := allocation_done h.cap hs
  rcases he with h₀|⟨h₁,h₂⟩
  · exact (h.toRich.reject g hr (graph_sound h₀)).elim
  obtain ⟨hw,hv,hh⟩ := cascade_sound h₁ hc
  have hm := h.accumulate hr g hw hv hh
  rcases h₂ with h₀ | ⟨hp,hn,hx,hl⟩
  · exact (hm.reject g hr (graph_sound h₀)).elim
  rw [hn] at hm hx hl
  exact ⟨hm,hp,fun hu => hm.force_mixed g hr (graph_sound (hx hu)),hl.sound⟩

theorem Seed.routing (h : Seed f y R) (g : Concrete k f y) (hc : Complete) :
    ∃ H,Ordinary f y R H ∨ Terminal f y R H := by
  obtain ⟨H,hh⟩ := h.select g (hc primary (by decide))
  refine ⟨H,?_⟩
  rcases lt_or_ge (reduced (index H)) H.totalDegree with hw|hw
  · exact Or.inl ⟨hh,hw⟩
  exact Or.inr (hh.reduce h g hc hw)

end Aster71.Raw
end
end

/- AsterRampSum71 -/
section
/-! Exact sum of a positive-part descending arithmetic progression, with no case omitted at a zero endpoint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot71
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def ramp (m s n : ℕ) :=
  let j := min n (m/s+1)
  (2*j*m-j*(j-1)*s)/2

theorem ramp_raw (m s n : ℕ) (h : ∀ i : ℕ,i<n → i*s ≤ m) :
    (2*n*m-n*(n-1)*s)/2 = ∑ i ∈ range n,(m-i*s) := by
  have he : (∑ i ∈ range n,(m-i*s))+(∑ i ∈ range n,i)*s=n*m := by
    rw [sum_mul,←sum_add_distrib]
    conv_rhs => rw [←card_range n,←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi)))
  have hf := congrArg (fun z => z*s) (sum_range_id_mul_two n)
  have hg : 2*n*m = 2*(∑ i ∈ range n,(m-i*s))+n*(n-1)*s := by
    linarith only [he,hf]
  rw [hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem ramp_eq (hs : 0 < s) (m n : ℕ) :
    ramp m s n = ∑ i ∈ range n,(m-i*s) := by
  let j := min n (m/s+1)
  have he (i : ℕ) : i < j ↔ i<n ∧ i*s ≤ m := by
    rw [show j=min n (m/s+1) from rfl,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs]
  refine (ramp_raw m s j (fun i hi => ((he i).mp hi).2)).trans ?_
  refine sum_subset (range_mono (min_le_left ..)) fun i hi hn => ?_
  rw [mem_range] at hi hn
  rw [he] at hn
  omega

theorem cut_range (f : ℕ → ℕ) (hl : l ≤ m) (hm : m ≤ n) :
    ∑ i ∈ range n,f i = ((∑ i ∈ range l,f i)+(∑ i ∈ range (m-l),f (l+i)))+
      ∑ i ∈ range (n-m),f (m+i) := by
  rw [←sum_range_add,Nat.add_sub_of_le hl,←sum_range_add,Nat.add_sub_of_le hm]

end Aster71.Contact
end
end

/- AsterFeeRamp71 -/
section
/-! The bounded contact fee splits into three arithmetic progressions with slopes four, three and one. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot71
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.Halyard71

def rowCharge (m n e u : ℕ) :=
  let l := min n (min e (u/3)+1)
  let h := min n (max l ((u-e)/2+1))
  ramp m 4 l + ramp (m-e-3*l) 3 (h-l) + ramp (m-u-h) 1 (n-h)

theorem rowCharge_eq (m n e u : ℕ) :
    rowCharge m n e u = ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+e)) u)) := by
  let l := min n (min e (u/3)+1)
  let h := min n (max l ((u-e)/2+1))
  have hl : l ≤ h := by unfold h l;omega
  have hh : h ≤ n := by unfold h;omega
  unfold rowCharge
  dsimp only
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold l at *
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold h l at *
    omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  unfold h l at *
  omega

def rowFee (a w l m b c d : ℕ) :=
  rowCharge m (a+1-(b+c+d)) (l-d) (Tickets.limit b c (w-(b+2*c+3*d)) (l-d))

def rowCols (a d n b c r : ℕ) :=
  ramp (n-(b+c+r)*d) d (a+1-(b+c+r))

theorem rows_fee (a w l m : ℕ) :
    rows w l (rowFee a w l m) = cost a w l m := by
  refine rows_eq fun b c d _ _ => ?_
  rw [rowFee,rowCharge_eq]
  rfl

theorem rows_cols (hd : 0 < d) (a w l n : ℕ) :
    rows w l (rowCols a d n) = columns a w l d n := by
  refine rows_eq fun b c r _ _ => ?_
  rw [rowCols,ramp_eq hd]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change n-((b+c+r)*d+i*d)=n-d*(i+b+c+r)
  rw [show (b+c+r)*d+i*d=d*(i+b+c+r) by ring]

end Aster71.Contact
end
end

/- AsterSmallRows71 -/
section
/-! Positive exact surplus for the bounded short interpolant through degree 131951. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot71
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shortRow (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 20 then
    loop (fun c => loop (fun b => g b c d) (75-3*d-2*c+1)) ((75-3*d)/2+1) else 0

def shortCols (d : ℕ) := shortRow (rowCols 180 131951 (134*178469)) d
def shortFees (d : ℕ) := shortRow (rowFee 180 75 20 134) d

set_option maxHeartbeats 3500000
theorem sr0 : shortCols 0 = 2058339466261 ∧ shortFees 0 = 6944575 := by decide +kernel
theorem sr1 : shortCols 1 = 1912736427366 ∧ shortFees 1 = 6566581 := by decide +kernel
theorem sr2 : shortCols 2 = 1770993715890 ∧ shortFees 2 = 6189834 := by decide +kernel
theorem sr3 : shortCols 3 = 1634584339575 ∧ shortFees 3 = 5819746 := by decide +kernel
theorem sr4 : shortCols 4 = 1502200113920 ∧ shortFees 4 = 5450512 := by decide +kernel
theorem sr5 : shortCols 5 = 1375337697611 ∧ shortFees 5 = 5088037 := by decide +kernel
theorem sr6 : shortCols 6 = 1252674095920 ∧ shortFees 6 = 4726601 := by decide +kernel
theorem sr7 : shortCols 7 = 1135729750428 ∧ shortFees 7 = 4372620 := by decide +kernel
theorem sr8 : shortCols 8 = 1023166724229 ∧ shortFees 8 = 4020441 := by decide +kernel
theorem sr9 : shortCols 9 = 916529373750 ∧ shortFees 9 = 3677009 := by decide +kernel
theorem sr10 : shortCols 10 = 814464687956 ∧ shortFees 10 = 3336720 := by decide +kernel
theorem sr11 : shortCols 11 = 718541070071 ∧ shortFees 11 = 3007066 := by decide +kernel
theorem sr12 : shortCols 12 = 627390302980 ∧ shortFees 12 = 2682474 := by decide +kernel
theorem sr13 : shortCols 13 = 542604968655 ∧ shortFees 13 = 2371001 := by decide +kernel
theorem sr14 : shortCols 14 = 462801511950 ∧ shortFees 14 = 2067087 := by decide +kernel
theorem sr15 : shortCols 15 = 389596825536 ∧ shortFees 15 = 1779372 := by decide +kernel
theorem sr16 : shortCols 16 = 321591884285 ∧ shortFees 16 = 1502291 := by decide +kernel
theorem sr17 : shortCols 17 = 260428023518 ∧ shortFees 17 = 1245085 := by decide +kernel
theorem sr18 : shortCols 18 = 204690616174 ∧ shortFees 18 = 1002170 := by decide +kernel
theorem sr19 : shortCols 19 = 156045572175 ∧ shortFees 19 = 783414 := by decide +kernel
theorem sr20 : shortCols 20 = 113062530576 ∧ shortFees 20 = 583200 := by decide +kernel
theorem sr21 : shortCols 21 = 0 ∧ shortFees 21 = 0 := by decide +kernel
theorem sr22 : shortCols 22 = 0 ∧ shortFees 22 = 0 := by decide +kernel
theorem sr23 : shortCols 23 = 0 ∧ shortFees 23 = 0 := by decide +kernel
theorem sr24 : shortCols 24 = 0 ∧ shortFees 24 = 0 := by decide +kernel
theorem sr25 : shortCols 25 = 0 ∧ shortFees 25 = 0 := by decide +kernel

end Aster71.Contact
end
end

end
