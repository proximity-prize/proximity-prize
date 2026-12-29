import ProximityPrize.SubmissionLower.JointDeck
import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.Arc117
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCoastSpeed71 -/
section
/-! Choose the tile and exact rates for the four terminal indices. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
  if u=5 then b-1 else if u=7 ∧ (b=7 ∨ b=8) then 2*(b-1) else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def radius (u : ℕ) := if u=5 then 2 else 1
def hazard (u : ℕ) := if u=5 then 1 else 2
def rate (b u : ℕ) := if u=5 then 117532 else freshRate b (horizontal b u)
def floorCash (u : ℕ) : ℕ := if u=6 then 60000000000 else 90000000000

theorem bounds (h : core b u₁) :
    2≤b ∧ b≤39 ∧ 5≤u₁ ∧ u₁≤12 ∧
    0<vertical u₁ ∧ vertical u₁<horizontal b u₁ ∧
    b-1≤horizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧ horizontal b u₁≤76 ∧
    (u₁≠5 → 2*(b-1)≤horizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁ ∧
      7≤vertical u₁) := by
  unfold core narrow at h
  unfold horizontal vertical
  split_ifs <;> omega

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
  (rate b u:ℚ)^2 * Census.mixed s t b u a w

theorem Tile.price_eq (hx : Tile B₁ (horizontal b u₁) (vertical u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w = price b u₁ a w := by
  unfold ticket Aster71.Layers.charge price
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

end Aster71.Swell
end
end

/- AsterCoastCosts71 -/
section
/-! Use integer prices rounded upwards in units of one million labels. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
  rate b u ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def bill (b u a w : ℕ) : ℕ := (gross b u a w + 35999999)/36000000

def billRate (b u : ℕ) := bill b u (b-1) (u-2)

def cash (b u : ℕ) := income b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 18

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

theorem price_le (hp : core b u₁) (a w : ℕ) :
    price b u₁ a w ≤ 1000000*(bill b u₁ a w:ℚ) := by
  have he := gross_identity (bounds hp).2.2.2.2.2.1.le a w
  have hh : (gross b u₁ a w:ℚ) ≤ 36000000*(bill b u₁ a w:ℚ) := by
    exact_mod_cast (show gross b u₁ a w ≤ 36000000*bill b u₁ a w by unfold bill;omega)
  linarith only [he,hh]

theorem cash_le (hx : floorCash u₁≤cash b u₁) :
    1000000*((cash b u₁:ℚ)+18)+Layers.discard b u₁ ≤ income b u₁ := by
  have h : 720*(1000000*(cash b u₁+18))+Tests.fee b u₁ b u₁≤720*income b u₁ := by
    unfold cash at *
    unfold floorCash at hx
    split at hx <;> omega
  have h' : 720*(1000000*((cash b u₁:ℚ)+18))+(Tests.fee b u₁ b u₁:ℚ)≤720*(income b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

end Aster71.Swell
end
end

/- AsterCoastRates71 -/
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 (117532/(6:ℚ)) ∧
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 2 (117532^2/(6:ℚ)^2) := by
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := Coast.simple_curve (g.jets.sub ht (le_refl 3)) hm.law hx.speed hb hh he g.rates
    (by omega) (by omega)
  have hy : (g.rate.c:ℚ)+1≤117532 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hy' : (g.rate.c:ℚ)≤117532 := by linarith
  constructor
  · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
  refine (hc.surface (by omega) hx.speed.pos).mono ?_
  rw [div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_two]
  exact mul_le_mul hy' hy (by positivity) (by positivity)

theorem tile_rates (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : core b u₁) (hx : Tile B₁ (horizontal b u₁) (vertical u₁))
    (ht₀ : 1 < I₀.card) (ht : 13700000000000*(vertical u₁)^2*b < I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117532/(6:ℚ)) := by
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
  obtain ⟨h₃,h₄,h₅⟩ := hg hu
  have hB : Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6 :=
    ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  rw [rate,ite_eq_right hu]
  exact hB.scene g.rates (by decide) hj h₁ h₂ (by positivity)
    (hB.poleFresh g.rates g.properties hj ht₀ ht hr h.vanishes he hb h₅ hv.le hw)

end Aster71.Swell
end
end

/- AsterCoastRegular71 -/
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁) :
    1000000*((cash b u₁:ℚ)+18) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ 90000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((cash b u₁:ℚ)+18) < (clearSet H J I₀).card := by
    linarith only [hs,hc,cash_le hx,(Nat.cast_lt.mpr hn : (income b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(cash b u₁+18) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  exact ⟨by omega,Or.inr (by omega)⟩

private theorem wideCore_clear (hp : core b u₁) :
    13700000000000*(vertical u₁)^2*b ≤ 1000000*(cash b u₁+18) := by
  have hb₁ := (bounds hp).1
  have hb₂ := (bounds hp).2.1
  have hu₁ := (bounds hp).2.2.1
  have hu₂ := (bounds hp).2.2.2.1
  unfold core narrow at hp
  interval_cases u₁ <;> interval_cases b <;> first | decide | omega

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117532/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht' : 1000000*(cash b u₁+18) < (clearSet H J I₀).card := by
    exact_mod_cast (clear_price h g hn hx).1
  have ht := (wideCore_clear hp).trans_lt ht'
  have ht₀ : 1 < (clearSet H J I₀).card := by
    have h₀ := (clear_price h g hn hx).2.1
    omega
  have hh := h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB ht₀ ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

end Aster71.Swell
end
end

/- AsterCoastSelect71 -/
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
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
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

end Aster71.Swell
end
end

/- AsterCoastConvex71 -/
section
/-! A positive reciprocal product is convex on the positive quadrant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

end Aster71.Swell
end
end

/- AsterCoastCut71 -/
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def Cut (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/(x*r)+n/r+t/(y*z)<c

variable {θ x y z x' y' z' R R' : ℚ}

theorem Cut.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Cut c m n t x y z R) (h₁ : Cut c m n t x' y' z' R') :
    Cut c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hm := fraction h h' hx hx' hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' hy hy' hz hz' (Nat.cast_nonneg t)
  have hs := add_le_add (add_le_add hm hn) ht
  rw [blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

def oldCutTest (c m n t x y z r : ℕ) :=
  decide (1007*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem oldCut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : oldCutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1007) := by
  simp only [oldCutTest,decide_eq_true_eq] at h
  have he : 1007*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

def cutTest (c m n t x y z r : ℕ) :=
  decide (1007*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1007) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1007*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

def both (b u a w l : ℕ) := 2*l*bill b u a w
def drift (b u l : ℕ) := l*billRate b u

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1007*k<y
  cap : y≤1007*l
  gain : Cut (cash b u) (1007*(both b u a w l+drift b u l)) (drift b u l)
    (1007*both b u a w l*47253) y (y-1007*k) y (y/1007)
  bend : Cut (cash b u) (1007*(both b u a w l+drift b u l)) (drift b u l)
    (1007*both b u a w l*hazard u) y (y-1007*k) e (y/1007)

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
  have hY : blend θ (y/1007) (y'/1007)=blend θ y y'/1007 := by unfold blend;ring
  have hD : blend θ (y-1007*x) (y'-1007*x') = blend θ y y'-1007*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hD] at hr
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr

end Aster71.Swell
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (1007*k<y ∧ y≤1007*l) &&
    cutTest (cash b u) (1007*(m+n)) n (1007*m*47253) y (y-1007*k) y y &&
    cutTest (cash b u) (1007*(m+n)) n (1007*m*hazard u) y (y-1007*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c (1007*(m+n)) n (1007*m*47253) y (y-1007*k) y (y/1007))
    (hd : Cut c (1007*(m+n)) n (1007*m*t) y (y-1007*k) e (y/1007)) :
    Slash c m n k (1007/max 47253 ((t:ℚ)*y/e)) (y/1007) := by
  unfold Cut at hc hd
  have hpay : (((1007*(m+n):ℕ):ℚ))/(y*(y/1007))=((m:ℚ)+n)/((y/1007)*(y/1007)) := by
    push_cast
    ring
  rw [hpay] at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1007-k=(y-1007*k)/1007 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1007*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1007*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem oldSlash (hp : 0<y) (he : 0<e)
    (hc : Cut c (1007*(m+n)) n (1007*m*47253) y (y-1007*k) y (y/1007))
    (hd : Cut c (1007*(m+n)) n (1007*m*t) y (y-1007*k) e (y/1007)) :
    Slash c m n k (1007/max 47253 ((t:ℚ)*y/e)) (y/1007) := by
  unfold Cut at hc hd
  have hpay : (((1007*(m+n):ℕ):ℚ))/(y*(y/1007))=((m:ℚ)+n)/((y/1007)*(y/1007)) := by
    push_cast
    ring
  rw [hpay] at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1007-k=(y-1007*k)/1007 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1007*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1007*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1007=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (cash b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1007/κ,y/1007,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Aster71.Swell
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<18000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (cash b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((cash b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*τ*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
      1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Aster71.Swell
end
end

/- AsterCoastBill71 -/
section
/-! Integer radii between consecutive interpolation nodes and their total contribution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

end Aster71.Swell
end
end

/- AsterCoastMarch71 -/
section
/-! Round the ordinate down and allow any cutoff up to the first tested abscissa. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

end Aster71.Swell
end
end

/- AsterCoastRows71 -/
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

end Aster71.Swell
end
end

/- AsterCoastVolume71 -/
section
/-! Sum the affine lengths of the value-coordinate fibers in each slice. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

end Aster71.Swell
end
end

/- AsterCoastChart71 -/
section
/-! Test the pole dimension and all slanted-contact nodes for a fixed terminal pair. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def start (u : ℕ) := if u=5 then 5 else 3

structure Page (b u a w l e c : ℕ) : Prop where
  floor : floorCash u≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<18000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b
  supply : ∀ q,start u≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Suitable b u a w l e q t (r t)

def pageTest (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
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

end Aster71.Swell
end
end

/- AsterCoastReject71 -/
section
/-! A contact triangle at all regular samples contradicts the two pole budget inequalities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Page b u₁ a w l e c)
    (hs : Suitable b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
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
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆

end Aster71.Swell
end
end
