import ProximityPrize.SubmissionLower.Arc117
import ProximityPrize.SubmissionLower.ArcU6Norm
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCoastSpeed71 -/
section
/-! Choose the tile and exact rates for the six terminal indices and u = 6 split modes. -/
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

inductive Mode where
  | std
  | u6LinMix
  | u6Mult2
  | u6Norm
deriving DecidableEq

def vertical (md : Mode) (u : ℕ) : ℕ :=
  match md with
  | .std => if u = 5 then 3 else 2 * u - 5
  | .u6LinMix => 4
  | .u6Mult2 => 7
  | .u6Norm => 1

def horizontal (md : Mode) (b u : ℕ) : ℕ :=
  match md with
  | .std => if u = 5 then b - 1 else max (2 * (b - 1)) ((33 * (2 * u - 5) + 19) / 20)
  | .u6LinMix => b - 1
  | .u6Mult2 => 2 * (b - 1)
  | .u6Norm => 3 * b - 5

def driftH (b : ℕ) : ℕ := b - 1
def driftV (u : ℕ) : ℕ := u - 2

def radius (md : Mode) (u : ℕ) : ℕ :=
  match md with
  | .std => if u = 5 then 2 else 1
  | .u6LinMix => 2
  | .u6Mult2 => 2
  | .u6Norm => 1

def hazard (md : Mode) (u : ℕ) : ℕ :=
  match md with
  | .std => if u = 5 then 1 else 2
  | .u6LinMix => 2
  | .u6Mult2 => 2
  | .u6Norm => 2

def rate (md : Mode) (u : ℕ) : ℕ :=
  match md with
  | .std => if u = 5 then 116800 else 88500
  | .u6LinMix => 116800
  | .u6Mult2 => 88500
  | .u6Norm => 117100

def start (md : Mode) (u : ℕ) : ℕ :=
  match md with
  | .std => if u = 5 then 5 else 3
  | .u6LinMix => 5
  | .u6Mult2 => 6
  | .u6Norm => 6

def pad (md : Mode) (b : ℕ) : ℕ :=
  match md with
  | .u6Norm => b - 2
  | _ => 0

theorem bounds (h : core b u₁) :
    2 ≤ b ∧ b ≤ 22 ∧ 5 ≤ u₁ ∧ u₁ ≤ 10 ∧
    0 < vertical .std u₁ ∧ vertical .std u₁ < horizontal .std b u₁ ∧
    b - 1 ≤ driftH b ∧ u₁ - 3 + 1 ≤ driftV u₁ ∧ horizontal .std b u₁ ≤ 42 ∧
    (u₁ ≠ 5 → 2 * (b - 1) ≤ horizontal .std b u₁ ∧ 2 * (u₁ - 3) + 1 ≤ vertical .std u₁ ∧
      7 ≤ vertical .std u₁ ∧ vertical .std u₁ ≤ 15 ∧
      vertical .std u₁ * vertical .std u₁ * b ≤ 3600) := by
  rcases h with ⟨hn, h5⟩
  unfold narrow at hn
  rcases hn with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ |
    ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ <;>
    (norm_num [horizontal, vertical, driftH, driftV]; omega)

theorem mode_le (md : Mode) (h : core b u₁) (h6 : md ≠ .std → u₁ = 6 ∧ 8 ≤ b ∧ b ≤ 14) :
    vertical md u₁ ≤ horizontal md b u₁ := by
  cases md with
  | std => exact (bounds h).2.2.2.2.2.1.le
  | u6LinMix =>
    obtain ⟨rfl, hb₁, _⟩ := h6 (by decide)
    dsimp only [horizontal, vertical]; omega
  | u6Mult2 =>
    obtain ⟨rfl, hb₁, _⟩ := h6 (by decide)
    dsimp only [horizontal, vertical]; omega
  | u6Norm =>
    obtain ⟨rfl, hb₁, _⟩ := h6 (by decide)
    dsimp only [horizontal, vertical]; omega

structure Tile (B : Box Coord) (s t : ℕ) : Prop extends Room B where
  x : B.a = 6 * s
  y : B.b = 6 * t
  speed : Speeds B 6 s t

theorem tile (ht : 0 < t) (hs : t < s) : ∃ B : Box Coord, Tile B s t := by
  have hh : 6 * t ≤ 6 * s := Nat.mul_le_mul_left _ hs.le
  have h := standard ht hh
  exact ⟨scalarBox (6 * s) t ht hh, ⟨h, Nat.mul_lt_mul_of_pos_left hs (by decide),
    dvd_mul_right ..⟩, rfl, rfl, ⟨h.first, h.second, by decide, ht.trans hs, ht, le_rfl, le_rfl⟩⟩

def price (md : Mode) (b u a w : ℕ) : ℚ :=
  let s := horizontal md b u
  let t := vertical md u
  (rate md u : ℚ) ^ 2 * Census.mixed s t b u a w

theorem Tile.price_eq {md : Mode} (hx : Tile B₁ (horizontal md b u₁) (vertical md u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ ((rate md u₁ : ℚ) ^ 2) a w = price md b u₁ a w := by
  unfold ticket Aster71.Layers.charge price
  rw [hx.x, hx.y]
  unfold Census.mixed
  push_cast
  ring

theorem norm_price_eq (hv : 0 < 200) (hs : 6 * 200 ≤ 1200 * (3 * b - 5)) (a w : ℕ) :
    ticket (scalarBox (1200 * (3 * b - 5)) 200 hv hs)
      1200 b 6 ((117100 : ℚ) ^ 2) a w = price .u6Norm b 6 a w := by
  have hx : (scalarBox (1200 * (3 * b - 5)) 200 hv hs).a = 1200 * (3 * b - 5) := rfl
  have hy : (scalarBox (1200 * (3 * b - 5)) 200 hv hs).b = 6 * 200 := rfl
  unfold ticket Aster71.Layers.charge price horizontal vertical rate
  rw [hx, hy]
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

def gross (md : Mode) (b u a w : ℕ) : ℕ :=
  let s := horizontal md b u
  let t := vertical md u
  rate md u ^ 2 * t * ((6 * u * a + 6 * w * b) * t + 12 * u * w * s - 11 * u * w * t)

def bill (md : Mode) (b u a w : ℕ) : ℕ := (gross md b u a w + 35999999) / 36000000

def billRate (md : Mode) (b u : ℕ) := bill md b u (driftH b) (driftV u)

def cash (b u : ℕ) := income b u / 1000000 - (Tests.fee b u b u + 719999999) / 720000000 - 10

theorem gross_identity {md : Mode} (ht : vertical md u₁ ≤ horizontal md b u₁) (a w : ℕ) :
    (gross md b u₁ a w : ℚ) = 36 * price md b u₁ a w := by
  have he : 11 * u₁ * w * vertical md u₁ ≤
      (6 * u₁ * a + 6 * w * b) * vertical md u₁ + 12 * u₁ * w * horizontal md b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold gross price
  dsimp only
  rw [Nat.cast_mul, Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring

theorem price_le {md : Mode} (hp : core b u₁)
    (h6 : md ≠ .std → u₁ = 6 ∧ 8 ≤ b ∧ b ≤ 14) (a w : ℕ) :
    price md b u₁ a w ≤ 1000000 * (bill md b u₁ a w : ℚ) := by
  have he := gross_identity (mode_le md hp h6) a w
  have hh : (gross md b u₁ a w : ℚ) ≤ 36000000 * (bill md b u₁ a w : ℚ) := by
    exact_mod_cast (show gross md b u₁ a w ≤ 36000000 * bill md b u₁ a w by unfold bill; omega)
  linarith only [he, hh]

theorem cash_le (hx : 100000000000 ≤ cash b u₁) :
    1000000 * ((cash b u₁ : ℚ) + 10) + Layers.discard b u₁ ≤ income b u₁ := by
  have h : 720 * (1000000 * (cash b u₁ + 10)) + Tests.fee b u₁ b u₁ ≤ 720 * income b u₁ := by
    unfold cash at *
    omega
  have h' : 720 * (1000000 * ((cash b u₁ : ℚ) + 10)) + (Tests.fee b u₁ b u₁ : ℚ) ≤
      720 * (income b u₁ : ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

end Aster71.Swell
end
end

/- AsterCoastRates71 -/
section
/-! The regular sample set carries the required section rates for every terminal pair and mode. -/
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
    (hx : Tile B₁ s 3) (hb : b - 1 ≤ s)
    (ht : I₀ ⊆ family.labels) (hh : ∀ z ∈ I₀, eval (J z) H = 0)
    (he : ∀ z ∈ I₀, eval (J z) (pderiv 3 H) ≠ 0) :
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 (116800 / (6 : ℚ)) ∧
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 2 (116800 ^ 2 / (6 : ℚ) ^ 2) := by
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := Coast.simple_curve (g.jets.sub ht (le_refl 3)) hm.law hx.speed hb hh he g.rates
    (by omega) (by omega)
  have hy : (g.rate.c : ℚ) + 1 ≤ 116800 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hy' : (g.rate.c : ℚ) ≤ 116800 := by linarith
  constructor
  · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
  refine (hc.surface (by omega) hx.speed.pos).mono ?_
  rw [div_mul_div_comm, Nat.cast_ofNat, ← pow_two (6 : ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_two]
  exact mul_le_mul hy' hy (by positivity) (by positivity)

theorem simple_surface_u6 (hm : Model B₁ H b 6) (g : Concrete k₀ family J)
    (hx : Tile B₁ s 4) (hb : b - 1 ≤ s)
    (hlin : pderiv 3 (pderiv 3 H) = 0)
    (ht : I₀ ⊆ family.labels) (hh : ∀ z ∈ I₀, eval (J z) H = 0)
    (he : ∀ z ∈ I₀, eval (J z) (pderiv 3 H) ≠ 0) :
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 (116800 / (6 : ℚ)) ∧
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 2 (116800 ^ 2 / (6 : ℚ) ^ 2) := by
  have hj := g.jets.sub ht (le_refl 3)
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hreg (z : K) (hz : z ∈ I₀) : (Coast.simple H g.d).Regular g.d (J z) :=
    Coast.simple_regular (hj.aligned z hz) (hh z hz) (he z hz) hlin
  have hs₁ : (Coast.simple H g.d).Small B₁.S s := by
    rw [hx.speed.first]
    exact Coast.simple_small (WeightCap.of_total hm.law.ordinary) (after_one 3) hb hx.speed.ordinary
  have hs₂ : (Coast.simple H g.d).Small B₁.T 4 := by
    rw [hx.speed.second]
    exact Coast.simple_small hm.law.index (after_index 3) (by decide) (by decide)
  have hc : RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 ((g.rate.c : ℚ) / (6 : ℕ)) :=
    ((Coast.simple H g.d).onCurve hreg hj.init hj.constant hj.unit hj.char hj.fresh
      hj.inside hj.inj hx.speed.pos hs₁ hs₂ hx.speed.horizontal hx.speed.vertical).all
      g.rates (by omega) (by omega) (by simpa only [Motion.flow, Coast.simple, eval_X] using hj.values)
  have hy : (g.rate.c : ℚ) + 1 ≤ 116800 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hy' : (g.rate.c : ℚ) ≤ 116800 := by linarith
  constructor
  · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
  refine (hc.surface (by omega) hx.speed.pos).mono ?_
  rw [div_mul_div_comm, Nat.cast_ofNat, ← pow_two (6 : ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_two]
  exact mul_le_mul hy' hy (by positivity) (by positivity)

theorem tile_rates (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : core b u₁) (hx : Tile B₁ (horizontal .std b u₁) (vertical .std u₁))
    (ht : 100000000000000000 ≤ I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z ∈ I₀, eval (J z) (pderiv 3 H) ≠ 0) :
    B₁.Scene H I₀ J (fun _ => 1) (((rate .std u₁ : ℚ) ^ 2) / (6 : ℚ) ^ 2) (116800 / (6 : ℚ)) := by
  obtain ⟨_, hb, _, _, _, hv, _, _, hw, hg⟩ := bounds hp
  have hm := h.model hx.toRoom
  have h₁ : ∀ z ∈ I₀, H ∈ thick (J z) 1 := fun z hz => by
    rw [thick_one, aeval_eq_eval]; exact h.vanishes z hz
  have h₂ : 0 < ∑ _z ∈ I₀, (1 : ℕ) := by simpa using card_pos.mpr h.nonempty
  by_cases hu : u₁ = 5
  · subst u₁
    have hs5 : b - 1 ≤ horizontal .std b 5 := by unfold horizontal; simp
    obtain ⟨ha, hb'⟩ := simple_surface hm g hx hs5 h.inside h.vanishes he
    rw [rate, ite_eq_left rfl, Nat.cast_ofNat]
    exact ⟨h.prime, hx.toStandard, h₁, h₂, hb', ha, by positivity, by positivity⟩
  obtain ⟨h₃, h₄, h₅, h₆, h₇⟩ := hg hu
  have hB : Band B₁ H b u₁ (horizontal .std b u₁) (vertical .std u₁) 6 :=
    ⟨hm, h.active, h.small, hx.speed, by decide, by decide, h₃, h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  rw [rate, ite_eq_right hu, Nat.cast_ofNat]
  exact hB.scene g.rates (by decide) hj h₁ h₂ (by positivity)
    (hB.poleFresh g.rates g.properties hj ht hr h.vanishes he hb h₅ h₆ hv.le hw h₇)

theorem tile_rates_u6LinMix (h : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hx : Tile B₁ (horizontal .u6LinMix b 6) (vertical .u6LinMix 6))
    (hlin : pderiv 3 (pderiv 3 H) = 0)
    (he : ∀ z ∈ I₀, eval (J z) (pderiv 3 H) ≠ 0) :
    B₁.Scene H I₀ J (fun _ => 1) (((rate .u6LinMix 6 : ℚ) ^ 2) / (6 : ℚ) ^ 2) (116800 / (6 : ℚ)) := by
  have hm := h.model hx.toRoom
  have h₁ : ∀ z ∈ I₀, H ∈ thick (J z) 1 := fun z hz => by
    rw [thick_one, aeval_eq_eval]; exact h.vanishes z hz
  have h₂ : 0 < ∑ _z ∈ I₀, (1 : ℕ) := by simpa using card_pos.mpr h.nonempty
  obtain ⟨ha, hb'⟩ := simple_surface_u6 hm g hx le_rfl hlin h.inside h.vanishes he
  rw [rate, Nat.cast_ofNat]
  exact ⟨h.prime, hx.toStandard, h₁, h₂, hb', ha, by positivity, by positivity⟩

theorem tile_rates_u6Mult2 (h : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hb₁ : 8 ≤ b) (hb₂ : b ≤ 14)
    (hx : Tile B₁ (horizontal .u6Mult2 b 6) (vertical .u6Mult2 6))
    (ht : 100000000000000000 ≤ I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z ∈ I₀, eval (J z) (pderiv 3 H) ≠ 0) :
    B₁.Scene H I₀ J (fun _ => 1) (((rate .u6Mult2 6 : ℚ) ^ 2) / (6 : ℚ) ^ 2) (116800 / (6 : ℚ)) := by
  have hm := h.model hx.toRoom
  have h₁ : ∀ z ∈ I₀, H ∈ thick (J z) 1 := fun z hz => by
    rw [thick_one, aeval_eq_eval]; exact h.vanishes z hz
  have h₂ : 0 < ∑ _z ∈ I₀, (1 : ℕ) := by simpa using card_pos.mpr h.nonempty
  have hB : Band B₁ H b 6 (horizontal .u6Mult2 b 6) (vertical .u6Mult2 6) 6 :=
    ⟨hm, h.active, h.small, hx.speed, by decide, by decide, le_rfl, by decide⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  rw [rate, Nat.cast_ofNat]
  exact hB.scene g.rates (by decide) hj h₁ h₂ (by positivity)
    (hB.poleFresh g.rates g.properties hj ht hr h.vanishes he
      (by omega) (by decide) (by decide) (by dsimp only [horizontal, vertical]; omega)
      (by dsimp only [horizontal]; omega) (by dsimp only [vertical]; omega))

end Aster71.Swell
end
end

/- AsterCoastRegular71 -/
section
/-! Discard the singular contacts, classify u = 6 cases, and choose coordinate tiles at regular samples. -/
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
  obtain ⟨L, hL, ρ, he, hf⟩ := fraction_point (Ideal.span {H})
    (Ideal.isPrime_span_singleton_of_prime hp)
  let _ : Algebra E L := (ρ.comp MvPolynomial.C).toAlgebra
  let φ : MvPolynomial Coord E →ₐ[E] L := { ρ with commutes' := fun _ => rfl }
  refine ⟨L, hL, inferInstance, φ, fun P => ?_, hf⟩
  rw [← Ideal.mem_span_singleton, he, RingHom.mem_ker]
  rfl

def clearSet (H : MvPolynomial Coord E) (J : K → Coord → E) (I : Finset K) :=
  I.filter fun z => eval (J z) (pderiv 3 H) ≠ 0

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁ < I₀.card) (hx : 100000000000 ≤ cash b u₁) :
    1000000 * ((cash b u₁ : ℚ) + 10) < (clearSet H J I₀).card ∧
    100000000000000000 ≤ (clearSet H J I₀).card := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H) = 0)).card : ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := I₀)
      (fun z => eval (J z) (pderiv 3 H) = 0)
  have ht : 1000000 * ((cash b u₁ : ℚ) + 10) < (clearSet H J I₀).card := by
    linarith only [hs, hc, cash_le hx, (Nat.cast_lt.mpr hn : (income b u₁ : ℚ) < I₀.card)]
  refine ⟨ht, ?_⟩
  exact_mod_cast (show (100000000000000000 : ℚ) ≤ (clearSet H J I₀).card by
    linarith only [ht, (show (100000000000 : ℚ) ≤ cash b u₁ by exact_mod_cast hx)])

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁ < I₀.card) (hx : 100000000000 ≤ cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ), Tile B₁ (horizontal .std b u₁) (vertical .std u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate .std u₁ : ℚ) ^ 2) (116800 / 6) := by
  have hs : clearSet H J I₀ ⊆ I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by omega))
  have he : ∀ z ∈ clearSet H J I₀, eval (J z) (pderiv 3 H) ≠ 0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_, _, _, _, hv, hs', _⟩ := bounds hp
  obtain ⟨B, hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB ht hr he
  obtain ⟨v, hv⟩ := has_setting (A₀ := ((rate .std u₁ : ℚ) ^ 2)) (l₀ := 6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B, v, hB, hv⟩

theorem slice3_two_eq_zero (hd : H.degreeOf 3 = 1) : U6Norm.slice3 H 2 = 0 := by
  ext μ
  rw [MvPolynomial.coeff_zero, U6Norm.slice3_coeff]
  split_ifs with hμ
  · by_contra hne
    have hle := U6Norm.mem_support_le_degreeOf 3 (mem_support_iff.mpr hne)
    simp [hμ, hd] at hle
  · rfl

theorem linear_decomp (hd : H.degreeOf 3 = 1) :
    H = U6Norm.slice3 H 1 * MvPolynomial.X 3 + U6Norm.slice3 H 0 ∧
    pderiv 3 H = U6Norm.slice3 H 1 := by
  have hdec := U6Norm.slice3_decomp (P := H) (by omega)
  rw [slice3_two_eq_zero hd, zero_mul, zero_add] at hdec
  refine ⟨hdec, ?_⟩
  have h1 := (U6Norm.slice3_active H 1).silent (by decide : (2 : Coord) < 3)
  have h0 := (U6Norm.slice3_active H 0).silent (by decide : (2 : Coord) < 3)
  conv_lhs => rw [hdec]
  simp [Derivation.leibniz, pderiv_X_self, h1, h0]

theorem mixed_multiplicity_u6 (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0) (hd : Follows φ H d₀ δ)
    (hdeg3 : H.degreeOf 3 = 1) (hm : pderiv 2 (pderiv 3 H) ≠ 0) :
    Plane.Multiplicity φ δ 2 := by
  obtain ⟨hH, hpd⟩ := linear_decomp hdeg3
  have h3_mem : Plane.axis φ 3 ∈ Plane.roofField φ := by
    have he := (hp H).mpr (dvd_refl _)
    rw [hH, map_add, map_mul, mul_comm, add_eq_zero_iff_eq_neg] at he
    rw [hpd] at hn
    rw [Plane.axis, (eq_div_iff hn).mpr he]
    exact div_mem (neg_mem (Plane.floor_le (Plane.floor_active φ (U6Norm.slice3_active H 0))))
      (Plane.floor_le (Plane.floor_active φ (U6Norm.slice3_active H 1)))
  have hall (z : Φ) : z ∈ Plane.roofField φ := by
    have hi (i : Coord) : Plane.axis φ i ∈ Plane.roofField φ := by
      by_cases h : i = 3
      · subst i; exact h3_mem
      exact Plane.floor_le (Plane.floor_axis φ (by omega))
    have hv (P : MvPolynomial Coord E) : φ P ∈ Plane.roofField φ := by
      induction P using MvPolynomial.induction_on with
      | C e => exact Plane.floor_le (Plane.floor_active φ (kept_iff.mp (WeightCap.const _)))
      | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
      | mul_X P i hP => rw [map_mul]; exact mul_mem hP (hi i)
    obtain ⟨P, Q, hq, he⟩ := hφ z
    exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
  obtain ⟨D, hD, hf'⟩ := Plane.has_flow hd hn
  have hx : Transcendental (Plane.base φ 2) (Plane.axis φ 2) :=
    Plane.axis_trans (Plane.independent hp hn) 2
  refine Plane.double (fun z hz ht h => ?_)
  have hh := Plane.polynomial_motion hx ht h (hall z) hD.polynomial (hf' z hz)
  rw [hD.next 2 (by decide)] at hh
  exact Plane.proper_pole hp hm hh

theorem quad_width (hd : H.degreeOf 3 = 2) : 6 ≤ Banner.width H := by
  have hne : H ≠ 0 := by intro h0; rw [h0, degreeOf_zero] at hd; omega
  have hsup := hd
  rw [degreeOf_eq_sup] at hsup
  obtain ⟨ν, hν, hνeq⟩ := Finset.exists_mem_eq_sup H.support (support_nonempty.mpr hne)
    (fun ν : Coord →₀ ℕ => ν 3)
  have h3 : ν 3 = 2 := hνeq.symm.trans hsup
  have ht : Banner.tail ν ≤ Banner.width H := Koala73.Loom.highest Banner.scale H ν hν
  rw [Banner.tail_eq] at ht
  omega

theorem u6_nonmixed_bound (hb₁ : 8 ≤ b) (hb₂ : b ≤ 14) :
    560000000000000 * firstCost (↑(b - 1 : ℕ)) (↑(4 : ℕ)) + Layers.discard b 6 ≤ income b 6 := by
  have hc : 560000000000000 * 180 * (6 * (b - 1) * 4 ^ 2) + Tests.fee b 6 b 6 ≤
      720 * income b 6 + 560000000000000 * 180 * (3 * 4 ^ 3) := by
    interval_cases b <;> decide +kernel
  have hq := Tests.graph_cleared hc
  unfold firstCost
  push_cast at hq ⊢
  linarith only [hq]

theorem u6_nonmixed_reject (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hn : income b 6 < I₀.card) (hb₁ : 8 ≤ b) (hb₂ : b ≤ 14)
    (hr : ShortEq k₀ H) (hdeg3 : H.degreeOf 3 = 1)
    (hm0 : pderiv 2 (pderiv 3 H) = 0) : False := by
  obtain ⟨hH, hpd⟩ := linear_decomp hdeg3
  have hA : active (U6Norm.slice3 H 1) 2 := U6Norm.slice3_active H 1
  have hQ : active (U6Norm.slice3 H 0) 2 := U6Norm.slice3_active H 0
  have hA0 : pderiv 2 (U6Norm.slice3 H 1) = 0 := by rw [← hpd]; exact hm0
  have hA' : active (pderiv 2 (U6Norm.slice3 H 1)) 0 := by
    rw [hA0]; intro i hi; simp at hi
  let G : Graph E := ⟨U6Norm.slice3 H 1, U6Norm.slice3 H 0, hA, hQ, hA'⟩
  have hlaw : G.law = H := hH.symm
  have hga : G.a = 0 := hA0
  have hBnd : G.Bounded (b - 1) 4 := by
    refine ⟨by decide, by omega, ?_, ?_, ?_, ?_⟩
    · exact (U6Norm.slice3_totalDegree H 1).trans (by rw [hh.degree])
    · exact (U6Norm.slice3_totalDegree H 0).trans (by rw [hh.degree]; omega)
    · exact (U6Norm.slice3_weightCap (Koala73.Loom.cap_equiv.mp hh.index.le) 1).mono (by decide)
    · exact (U6Norm.slice3_weightCap (Koala73.Loom.cap_equiv.mp hh.index.le) 0).mono (by decide)
  have hj := g.jets.sub ((filter_subset (fun z => eval (J z) (pderiv 3 H) ≠ 0) I₀).trans hh.inside) (le_refl 3)
  rw [g.base_eq] at hj
  have hreg := Graph.regular_count g.properties hj g.rates hBnd
    (by omega : b - 1 ≤ 17) (by decide : 4 ≤ 4)
    (fun z hz => by rw [hlaw]; exact hh.vanishes z (filter_subset (fun z => eval (J z) (pderiv 3 H) ≠ 0) I₀ hz))
    (fun z hz => by change eval (J z) (U6Norm.slice3 H 1) ≠ 0; rw [← hpd]; exact (mem_filter.mp hz).2)
    (hlaw.symm ▸ hr) (le_rfl : firstCost (↑(b - 1 : ℕ)) (↑(4 : ℕ)) ≤ firstCost (↑(b - 1 : ℕ)) (↑(4 : ℕ)))
    (fun hne _ => (hne hga).elim)
  have hsing := hh.singular g.toSetup
  have hsplit : ((I₀.filter (fun z => eval (J z) (pderiv 3 H) = 0)).card : ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := I₀)
      (fun z => eval (J z) (pderiv 3 H) = 0)
  have hbd := u6_nonmixed_bound hb₁ hb₂
  have hlt : (income b 6 : ℚ) < I₀.card := by exact_mod_cast hn
  unfold clearSet at hsplit
  linarith only [hreg, hsing, hsplit, hbd, hlt]

end Aster71.Swell
end
end

/- AsterCoastSelect71 -/
section
/-! Every interpolated polynomial must exhaust the regular sample budget across all four modes. -/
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
    (hn : income b u₁ < I₀.card) (hx : 100000000000 ≤ cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁ = 5 → pderiv 2 (pderiv 3 H) ≠ 0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K →+* k₀) (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (hsmall : b * a < 2130706433) (hl : l < 10000000)
    (hμ : 0 < μ) (hk : (k : ℚ) < τ) (hτ : τ ≤ l)
    (hu : Banner.width H * n < 6 * radius .std u₁ * (k + 1))
    (hslant : ∀ z ∈ clearSet H J I₀, slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000 * ((cash b u₁ : ℚ) + 10) < (pad .std b : ℚ) +
      toll l k μ τ (price .std b u₁ a w) (price .std b u₁ (driftH b) (driftV u₁)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H) ≠ 0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ, hd⟩ := has_shift hφ hf g.d
  obtain ⟨B, v, hB, hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius .std u₁) := by
    dsimp only [radius]
    split_ifs with h5
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree < 2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [← hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_, _, _, _, _, _, hs, ht, _⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z, g.d (ζ z) = 0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.bound hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    hs ht h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard hslant
  rw [hB.price_eq, hB.price_eq] at hsum
  simp only [pad, Nat.cast_zero, zero_add]
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem select_u6LinMix (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hn : income b 6 < I₀.card) (hx : 100000000000 ≤ cash b 6)
    (hb₁ : 8 ≤ b) (hb₂ : b ≤ 14)
    (hdeg3 : H.degreeOf 3 = 1) (hlin : pderiv 3 (pderiv 3 H) = 0)
    (hmix : pderiv 2 (pderiv 3 H) ≠ 0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hd : Follows φ H g.d δ)
    (ρ : K →+* k₀) (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (hsmall : b * a < 2130706433) (hl : l < 10000000)
    (hμ : 0 < μ) (hk : (k : ℚ) < τ) (hτ : τ ≤ l)
    (hu : Banner.width H * n < 6 * radius .u6LinMix 6 * (k + 1))
    (hslant : ∀ z ∈ clearSet H J I₀, slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000 * ((cash b 6 : ℚ) + 10) < (pad .u6LinMix b : ℚ) +
      toll l k μ τ (price .u6LinMix b 6 a w) (price .u6LinMix b 6 (driftH b) (driftV 6)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H) ≠ 0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hs_sub : clearSet H J I₀ ⊆ I₀ := filter_subset _ _
  have ht_card := (clear_price hh g hn hx).2
  have hh' := hh.restrict hs_sub (card_pos.mp (by omega))
  have he : ∀ z ∈ clearSet H J I₀, eval (J z) (pderiv 3 H) ≠ 0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B, hB⟩ := tile (t := vertical .u6LinMix 6) (s := horizontal .u6LinMix b 6)
    (by decide) (by dsimp only [horizontal, vertical]; omega)
  have hT := tile_rates_u6LinMix hh' g hB hlin he
  obtain ⟨v, hSet⟩ := has_setting (A₀ := ((rate .u6LinMix 6 : ℚ) ^ 2)) (l₀ := 6) hφ hf
    (hh'.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  have hv : Plane.Multiplicity φ δ (radius .u6LinMix 6) :=
    mixed_multiplicity_u6 hφ hf hsep hd hdeg3 hmix
  have hb : H.totalDegree < 2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [← hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z, g.d (ζ z) = 0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.bound hf hd ζ.injective hz
    (fun z he' => g.jets.aligned z (hh.inside (mem_filter.mp he').1))
    (le_rfl : b - 1 ≤ driftH b) (by decide : 6 - 3 + 1 ≤ driftV 6)
    h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard hslant
  rw [hB.price_eq, hB.price_eq] at hsum
  simp only [pad, Nat.cast_zero, zero_add]
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem select_u6Mult2 (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hn : income b 6 < I₀.card) (hx : 100000000000 ≤ cash b 6)
    (hb₁ : 8 ≤ b) (hb₂ : b ≤ 14) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hd : Follows φ H g.d δ) (hmult : Plane.Multiplicity φ δ 2)
    (ρ : K →+* k₀) (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (hsmall : b * a < 2130706433) (hl : l < 10000000)
    (hμ : 0 < μ) (hk : (k : ℚ) < τ) (hτ : τ ≤ l)
    (hu : Banner.width H * n < 6 * radius .u6Mult2 6 * (k + 1))
    (hslant : ∀ z ∈ clearSet H J I₀, slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000 * ((cash b 6 : ℚ) + 10) < (pad .u6Mult2 b : ℚ) +
      toll l k μ τ (price .u6Mult2 b 6 a w) (price .u6Mult2 b 6 (driftH b) (driftV 6)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H) ≠ 0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hs_sub : clearSet H J I₀ ⊆ I₀ := filter_subset _ _
  have ht_card := (clear_price hh g hn hx).2
  have hh' := hh.restrict hs_sub (card_pos.mp (by omega))
  have he : ∀ z ∈ clearSet H J I₀, eval (J z) (pderiv 3 H) ≠ 0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B, hB⟩ := tile (t := vertical .u6Mult2 6) (s := horizontal .u6Mult2 b 6)
    (by decide) (by dsimp only [horizontal, vertical]; omega)
  have hT := tile_rates_u6Mult2 hh' g hb₁ hb₂ hB ht_card hr he
  obtain ⟨v, hSet⟩ := has_setting (A₀ := ((rate .u6Mult2 6 : ℚ) ^ 2)) (l₀ := 6) hφ hf
    (hh'.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  have hb : H.totalDegree < 2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [← hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hmult hu h₀ hroof
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z, g.d (ζ z) = 0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.bound hf hd ζ.injective hz
    (fun z he' => g.jets.aligned z (hh.inside (mem_filter.mp he').1))
    (le_rfl : b - 1 ≤ driftH b) (by decide : 6 - 3 + 1 ≤ driftV 6)
    h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard hslant
  rw [hB.price_eq, hB.price_eq] at hsum
  simp only [pad, Nat.cast_zero, zero_add]
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem select_u6Norm (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hn : income b 6 < I₀.card) (hx : 100000000000 ≤ cash b 6)
    (hb₁ : 8 ≤ b) (hb₂ : b ≤ 14) (hdeg3 : H.degreeOf 3 = 2)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hd : Follows φ H g.d δ) (hbad : ¬ Plane.Multiplicity φ δ 2)
    (ρ : K →+* k₀) (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (hsmall : b * a < 2130706433) (hl : l + pad .u6Norm b < 10000000)
    (hμ : 0 < μ) (hk : (k : ℚ) < τ) (hτ : τ ≤ l)
    (hu : Banner.width H * n < 6 * radius .u6Norm 6 * (k + 1))
    (hslant : ∀ z ∈ clearSet H J I₀, slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000 * ((cash b 6 : ℚ) + 10) < (pad .u6Norm b : ℚ) +
      toll l k μ τ (price .u6Norm b 6 a w) (price .u6Norm b 6 (driftH b) (driftV 6)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H) ≠ 0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hs_sub : clearSet H J I₀ ⊆ I₀ := filter_subset _ _
  have ht_card := (clear_price hh g hn hx).2
  have hh' := hh.restrict hs_sub (card_pos.mp (by omega))
  have he : ∀ z ∈ clearSet H J I₀, eval (J z) (pderiv 3 H) ≠ 0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨nd⟩ := U6Norm.quadratic_normalize hφ hf hsep hd hh.degree hb₁ hb₂ hh.index hdeg3 hbad
  obtain ⟨hcard_le, hScene, hMod⟩ :=
    U6Norm.normalized_scene nd (by omega) hh' g.toSetup rfl he (by omega)
  let I_norm := (clearSet H J I₀).filter (fun z => eval (J z) nd.c ≠ 0)
  have hnorm_sub : I_norm ⊆ clearSet H J I₀ := filter_subset _ _
  obtain ⟨v, hSet⟩ := has_setting (A₀ := ((117100 : ℚ) ^ 2)) (l₀ := 1200) hφ hf
    hMod (by decide) (by simpa only [Nat.cast_ofNat] using hScene)
    (fun z hz => he z (hnorm_sub hz))
  have hb : H.totalDegree < 2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [← hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall (Plane.single φ δ) hu h₀ hroof
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z, g.d (ζ z) = 0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.bound hf hd ζ.injective hz
    (fun z he' => g.jets.aligned z (hh.inside (mem_filter.mp (hnorm_sub he')).1))
    (le_rfl : b - 1 ≤ driftH b) (by decide : 6 - 3 + 1 ≤ driftV 6)
    h₀ hroof (by omega) hμ hk hτ hguard (fun z hz' => hslant z (hnorm_sub hz'))
  rw [norm_price_eq, norm_price_eq] at hsum
  have hcard_q : ((clearSet H J I₀).card : ℚ) ≤ (I_norm.card : ℚ) + (pad .u6Norm b : ℚ) := by
    exact_mod_cast hcard_le
  have hcp := (clear_price hh g hn hx).1
  unfold driftH at *
  linarith only [hcp, hcard_q, hsum]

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

def blend (θ x y : ℚ) := (1 - θ) * x + θ * y

theorem blend.mono (h : 0 ≤ θ) (h' : θ ≤ 1) (hx : x ≤ x') (hy : y ≤ y') :
    blend θ x y ≤ blend θ x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h'))
    (mul_le_mul_of_nonneg_left hy h)

@[simp] theorem blend.self (θ x : ℚ) : blend θ x x = x := by unfold blend; ring

theorem blend.add (θ x y x' y' : ℚ) :
    blend θ x y + blend θ x' y' = blend θ (x + x') (y + y') := by unfold blend; ring

theorem blend.scale (z θ x y : ℚ) :
    z * blend θ x y = blend θ (z * x) (z * y) := by unfold blend; ring

theorem blend.lt (h : 0 ≤ θ) (h' : θ ≤ 1) (hx : x < z) (hy : y < z) :
    blend θ x y < z := by
  have hm := blend.mono h h' (le_max_left x y) (le_max_right x y)
  rw [blend.self] at hm
  exact hm.trans_lt (max_lt hx hy)

theorem blend.pos (h : 0 ≤ θ) (h' : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < blend θ x y := by
  have hm := blend.mono h h' (min_le_left x y) (min_le_right x y)
  rw [blend.self] at hm
  exact (lt_min hx hy).trans_le hm

theorem plane_one (hx : 0 < x) (hy : 0 < y) : 3 - x - y ≤ 1 / (x * y) := by
  rw [le_div_iff₀ (mul_pos hx hy)]
  rcases le_total 0 ((x - 1) * (y - 1)) with h | h
  · linarith only [h, mul_nonneg (sq_nonneg (x - 1)) hy.le, mul_nonneg (sq_nonneg (y - 1)) hx.le]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_pos hx hy).le h, sq_nonneg (1 - x * y)]

def support (α β x y : ℚ) := (3 - x / α - y / β) / (α * β)

theorem support.le (ha : 0 < α) (hb : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    support α β x y ≤ 1 / (x * y) := by
  have he := div_le_div_of_nonneg_right (plane_one (div_pos hx ha) (div_pos hy hb))
    (mul_pos ha hb).le
  refine he.trans_eq ?_
  field_simp

theorem support.blend_eq (α β x y x' y' θ : ℚ) :
    support α β (blend θ x x') (blend θ y y') =
      blend θ (support α β x y) (support α β x' y') := by
  unfold support blend
  ring

theorem reciprocal (h : 0 ≤ θ) (h' : θ ≤ 1)
    (hx : 0 < x) (hx' : 0 < x') (hy : 0 < y) (hy' : 0 < y') :
    1 / (blend θ x x' * blend θ y y') ≤ blend θ (1 / (x * y)) (1 / (x' * y')) := by
  have ha := blend.pos h h' hx hx'
  have hb := blend.pos h h' hy hy'
  have hm := blend.mono h h' (support.le ha hb hx hy) (support.le ha hb hx' hy')
  rw [← support.blend_eq, support, div_self ha.ne', div_self hb.ne',
    show (3 : ℚ) - 1 - 1 = 1 by norm_num] at hm
  exact hm

theorem fraction (h : 0 ≤ θ) (h' : θ ≤ 1)
    (hx : 0 < x) (hx' : 0 < x') (hy : 0 < y) (hy' : 0 < y') (hz : 0 ≤ z) :
    z / (blend θ x x' * blend θ y y') ≤ blend θ (z / (x * y)) (z / (x' * y')) := by
  have he := mul_le_mul_of_nonneg_left (reciprocal h h' hx hx' hy hy') hz
  rw [blend.scale z, mul_one_div, mul_one_div, mul_one_div] at he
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

def Cut (c m n t : ℕ) (x y z : ℚ) :=
  (m : ℚ) / (x * x) + n / x + t / (y * z) < c

variable {θ x y z x' y' z' : ℚ}

theorem Cut.interpolate (h : 0 ≤ θ) (h' : θ ≤ 1)
    (hx : 0 < x) (hx' : 0 < x') (hy : 0 < y) (hy' : 0 < y') (hz : 0 < z) (hz' : 0 < z')
    (h₀ : Cut c m n t x y z) (h₁ : Cut c m n t x' y' z') :
    Cut c m n t (blend θ x x') (blend θ y y') (blend θ z z') := by
  have hm := fraction h h' hx hx' hx hx' (Nat.cast_nonneg m)
  have hn := fraction h h' hx hx' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self, mul_one, mul_one, mul_one] at hn
  have ht := fraction h h' hy hy' hz hz' (Nat.cast_nonneg t)
  have hs := add_le_add (add_le_add hm hn) ht
  rw [blend.add, blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

def cutTest (c m n t x y z : ℕ) :=
  decide ((m + n * x) * (y * z) + t * (x * x) < c * (x * x) * (y * z))

theorem cut_sound (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (h : cutTest c m n t i j k = true) : Cut c m n t i j k := by
  simp only [cutTest, decide_eq_true_eq] at h
  have he : ((m : ℚ) + n * i) * (j * k) + (t : ℚ) * (i * i) < (c : ℚ) * (i * i) * (j * k) := by
    exact_mod_cast h
  have h₁ : (0 : ℚ) < i := by exact_mod_cast hi
  have h₂ : (0 : ℚ) < j := by exact_mod_cast hj
  have h₃ : (0 : ℚ) < k := by exact_mod_cast hk
  unfold Cut
  field_simp
  linarith only [he]

def both (md : Mode) (b u a w l : ℕ) := 2 * l * bill md b u a w
def drift (md : Mode) (b u l : ℕ) := l * billRate md b u

structure Offer (md : Mode) (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0 ≤ k
  above : 925 * k < y
  cap : y ≤ 925 * l
  gain : Cut (cash b u) (both md b u a w l) (drift md b u l)
    (925 * both md b u a w l * 47360) (k + 1) (y - 925 * k) y
  bend : Cut (cash b u) (both md b u a w l) (drift md b u l)
    (925 * both md b u a w l * hazard md u) (k + 1) (y - 925 * k) e

theorem Offer.interpolate {md : Mode} (h : 0 ≤ θ) (h' : θ ≤ 1) (he : 0 < e)
    (h₀ : Offer md b u a w l e x y) (h₁ : Offer md b u a w l e x' y') :
    Offer md b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0 < y := by linarith only [hx, hy]
  have hp' : 0 < y' := by linarith only [hx', hy']
  have ht : 0 < x + 1 := by linarith only [hx]
  have ht' : 0 < x' + 1 := by linarith only [hx']
  have hz : (0 : ℚ) < e := by exact_mod_cast he
  have hS : blend θ (x + 1) (x' + 1) = blend θ x x' + 1 := by unfold blend; ring
  have hD : blend θ (y - 925 * x) (y' - 925 * x') = blend θ y y' - 925 * blend θ x x' := by
    unfold blend; ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' h₀.gain h₁.gain
    rwa [hS, hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz h₀.bend h₁.bend
    rwa [hS, hD, blend.self] at hr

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

def nodeTest (md : Mode) (b u a w l e k y : ℕ) :=
  let m := both md b u a w l
  let n := drift md b u l
  decide (925 * k < y ∧ y ≤ 925 * l) &&
    cutTest (cash b u) m n (925 * m * 47360) (k + 1) (y - 925 * k) y &&
    cutTest (cash b u) m n (925 * m * hazard md u) (k + 1) (y - 925 * k) e

theorem node_sound {md : Mode} (he : 0 < e) (h : nodeTest md b u a w l e k j = true) :
    Offer md b u a w l e k j := by
  simp only [nodeTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, h₀⟩, h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he h₁
  rw [Nat.cast_succ, Nat.cast_sub ha.le, Nat.cast_mul, Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast ha, by exact_mod_cast hb, hx, hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m : ℚ) / ((k + 1 : ℚ) * (k + 1)) + n / (k + 1 : ℚ) + m / (μ * τ * (τ - k)) < c

theorem slash (hp : 0 < y) (he : 0 < e)
    (hc : Cut c m n (925 * m * 47360) (k + 1 : ℚ) (y - 925 * k) y)
    (hd : Cut c m n (925 * m * t) (k + 1 : ℚ) (y - 925 * k) e) :
    Slash c m n k (925 / max 47360 ((t : ℚ) * y / e)) (y / 925) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  have hR : y / 925 - k = (y - 925 * k) / 925 := by ring
  rw [hR, max_def]
  split
  · rename_i h
    have hq : 0 < (t : ℚ) * y / e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t : ℚ) ≠ 0 := by
      intro h'
      rw [h', zero_mul, zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (· + ·) rfl ?_) hd
    by_cases hz : y - 925 * k = 0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (· + ·) rfl ?_) hc
    by_cases hz : y - 925 * k = 0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope {md : Mode} (he : 0 < e) (h : Offer md b u a w l e k y) :
    ∃ κ μ τ : ℚ, 47360 ≤ κ ∧ 0 < μ ∧ k < τ ∧ τ ≤ l ∧ 925 = κ * μ ∧
      κ * (μ * τ) = y ∧ hazard md u * (μ * τ) ≤ e ∧
      Slash (cash b u) (both md b u a w l) (drift md b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0 < y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47360 ((hazard md u : ℚ) * y / e)
  have hk : 47360 ≤ κ := le_max_left ..
  have hk' : 0 < κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ, 925 / κ, y / 925, hk, by positivity, by linarith only [h₀], by linarith only [h₁],
    ?_, ?_, ?_, slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0 : ℚ) < e := by exact_mod_cast he
    have hz : (hazard md u : ℚ) * y ≤ κ * e := (div_le_iff₀ he').mp (le_max_right ..)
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

theorem Slash.toll {md : Mode} (hp : core b u)
    (h6 : md ≠ .std → u = 6 ∧ 8 ≤ b ∧ b ≤ 14)
    (hl : l + pad md b < 10000000) (hμ : 0 < μ) (hk : k < τ)
    (hh : Slash (cash b u) (both md b u a w l) (drift md b u l) k μ τ) :
    (pad md b : ℚ) + Deck.toll l k μ τ (price md b u a w) (price md b u (driftH b) (driftV u)) ≤
      1000000 * ((cash b u : ℚ) + 10) := by
  let x := (k : ℚ) + 1
  let D := μ * τ * (τ - k)
  have hx : 0 < x := by unfold x; positivity
  have hD : 0 < D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2 * (l : ℚ) * price md b u a w ≤ 1000000 * (both md b u a w l : ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp h6 a w)
      (show (0 : ℚ) ≤ 2 * l by positivity)]
  have h₁ : x * l * price md b u (driftH b) (driftV u) ≤ 1000000 * x * (drift md b u l : ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp h6 (driftH b) (driftV u))
      (show (0 : ℚ) ≤ x * l by positivity)]
  have h₂ : (pad md b : ℚ) + (l : ℚ) ≤ 10000000 := by
    have : ((l + pad md b : ℕ) : ℚ) ≤ 10000000 := by exact_mod_cast hl.le
    push_cast at this
    linarith only [this]
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (sq_nonneg x))
  have he : (1000000 * (both md b u a w l : ℚ) + 1000000 * x * (drift md b u l : ℚ)) / x ^ 2 =
      1000000 * ((both md b u a w l : ℚ) / (x * x) + (drift md b u l : ℚ) / x) := by
    field_simp
  rw [he, mul_div_assoc] at h₃
  change (both md b u a w l : ℚ) / (x * x) + (drift md b u l : ℚ) / x +
    (both md b u a w l : ℚ) / D < _ at hh
  unfold Deck.toll
  dsimp only [x, D] at h₃ hh
  have hd_eq : 2 * (l : ℚ) * (price md b u a w / (μ * τ * (τ - ↑k))) =
      2 * (l : ℚ) * price md b u a w / (μ * τ * (τ - ↑k)) := by ring
  rw [hd_eq] at h₃
  have hh' := mul_lt_mul_of_pos_left hh (by norm_num : (0 : ℚ) < 1000000)
  have he2 : 1000000 * ((both md b u a w l : ℚ) / (μ * τ * (τ - ↑k))) =
      1000000 * (both md b u a w l : ℚ) / (μ * τ * (τ - ↑k)) := by ring
  linarith only [h₃, hh', he2]

def Suitable (md : Mode) (b u a w l e q t r : ℕ) := ∃ (k : ℕ) (y : ℚ),
  q * t < 6 * radius md u * (k + 1) ∧ y < r + 1 ∧ Offer md b u a w l e k y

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
  | ⟨j, y⟩ :: xs =>
    if k ≤ j then x + (k - i) * (y - x) / (j - i) else march k j y xs

def bdr (md : Mode) (u q i x : ℕ) (xs : List Node) (t : ℕ) :=
  march (q * t / (6 * radius md u)) i x xs

def vol (a w t : ℕ) :=
  let r := t % 2
  let m := (t + 6 - 3 * r) / 6
  (w + 1 - t) * m * (2 * a + 1 + r + m - w) / 2

def count (a w b u q t : ℕ) :=
  vol a w t - (if q ≤ t then vol (a - b) (w - u) (t - q) else 0)

def total (md : Mode) (a w b u q i x : ℕ) (xs : List Node) :=
  Contact.loop (fun t => count a w b u q t * bdr md u q i x xs t) (w + 1)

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

theorem rounded (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / b < (a / b : ℕ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hb : (0 : ℚ) < b)]
  exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)

theorem Offer.segment {md : Mode} (he : 0 < e) (hi : i < j) (hx : x ≤ y) (hk : k ≤ j)
    (h₀ : Offer md b u a w l e i x) (h₁ : Offer md b u a w l e j y) :
    ∃ (s : ℕ) (z : ℚ), k ≤ s ∧ z < ((x + (k - i) * (y - x) / (j - i) : ℕ) : ℚ) + 1 ∧
      Offer md b u a w l e s z := by
  by_cases h : k ≤ i
  · refine ⟨i, x, h, ?_, h₀⟩
    rw [Nat.sub_eq_zero_of_le h, zero_mul, Nat.zero_div, Nat.add_zero]
    linarith
  have hp : 0 < j - i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k - i : ℕ) / (j - i : ℕ)
  have hD : (0 : ℚ) < (j - i : ℕ) := by exact_mod_cast hp
  have ht : 0 ≤ θ := by unfold θ; positivity
  have ht' : θ ≤ 1 := by
    rw [show θ = ((k - i : ℕ) : ℚ) / (j - i : ℕ) from rfl, div_le_iff₀ hD, one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0 : ℚ) < (j : ℚ) - i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i ≤ k), Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x : ℚ) + ((k - i) * (y - x) : ℕ) / (j - i : ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul, Nat.cast_sub hx]
    ring
  refine ⟨k, blend θ x y, le_rfl, ?_, hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY, Nat.cast_add, add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

def chain (md : Mode) (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u * w / (6 * radius md u) ≤ i)
  | ⟨j, y⟩ :: xs => decide (i < j ∧ x ≤ y) && nodeTest md b u a w l e j y &&
      chain md b u a w l e j y xs

theorem march_sound {md : Mode} (he : 0 < e) (hk : k ≤ u * w / (6 * radius md u))
    (h : chain md b u a w l e i x xs = true) (ho : Offer md b u a w l e i x) :
    ∃ (s : ℕ) (z : ℚ), k ≤ s ∧ z < (march k i x xs : ℚ) + 1 ∧ Offer md b u a w l e s z := by
  induction xs generalizing i x with
  | nil =>
    rw [chain, decide_eq_true_eq] at h
    exact ⟨i, x, hk.trans h, by rw [march]; linarith, ho⟩
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    rw [chain, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, hx⟩, hj⟩, hh⟩ := h
    rw [march]
    split
    · rename_i hkj
      exact Offer.segment he hi hx hkj ho (node_sound he hj)
    · exact ih hh (node_sound he hj)

theorem radius_pos (md : Mode) (u : ℕ) : 0 < 6 * radius md u := by
  cases md <;> unfold radius <;> split_ifs <;> decide

theorem bdr_sound {md : Mode} (he : 0 < e) (hq : q ≤ u) (ht : t ≤ w)
    (h : chain md b u a w l e i x xs = true) (ho : nodeTest md b u a w l e i x = true) :
    Suitable md b u a w l e q t (bdr md u q i x xs t) := by
  obtain ⟨s, z, hs, hz, hh⟩ := march_sound he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h (node_sound he ho)
  have hr := radius_pos md u
  refine ⟨s, z, ?_, hz, hh⟩
  rw [Nat.mul_comm (6 * radius md u)]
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

def tails (w t : ℕ) := (sheets w).filter (fun x => 2 * x.2.1 + 3 * x.2.2.1 = t)

theorem slices (a w q t : ℕ) :
    (Banner.row a w q t).card =
      if q ≤ t then ∑ x ∈ tails w (t - q), (a + 1 - prefixDegree x) else 0 := by
  by_cases hq : q ≤ t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if Banner.tail x + q = t then 1 else 0
    have he : (Banner.row a w q t).card = ∑ x ∈ Contact.entries a w w, f x := by
      simp [f, Banner.row]
    rw [he, tails, sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f, Banner.tail_eq]
    change ∑ _ ∈ range (a + 1 - (b + c + d)), (if 2 * c + 3 * d + q = t then 1 else 0) =
      (if 2 * c + 3 * d = t - q then a + 1 - (b + c + d) else 0)
    simp [show (2 * c + 3 * d + q = t) = (2 * c + 3 * d = t - q) from propext (by omega)]
  · rw [ite_eq_right hq, card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [← (mem_filter.mp hx).2]; exact Nat.le_add_left ..)

def num (t : ℕ) := (t + 6 - 3 * (t % 2)) / 6
def third (t i : ℕ) := t % 2 + 2 * i
def second (t i : ℕ) := (t - 3 * third t i) / 2
def chart (w t : ℕ) (p : ℕ × ℕ) : Cell :=
  (p.2, second t p.1, third t p.1, w - t - p.2)

theorem tails_mem : (b, c, d, s) ∈ tails w t ↔ b + 2 * c + 3 * d + s = w ∧ 2 * c + 3 * d = t := by
  rw [tails, mem_filter, sheet_mem]

theorem parameters (hi : i < num t) : 2 * second t i + 3 * third t i = t := by
  unfold second third
  unfold num at hi
  omega

theorem tail_sum (a w t : ℕ) :
    ∑ x ∈ tails w t, (a + 1 - prefixDegree x) =
      ∑ i ∈ range (num t), ∑ j ∈ range (w + 1 - t), (a + 1 - (j + second t i + third t i)) := by
  symm
  rw [← sum_product']
  refine sum_bij' (fun x _ => chart w t x) (fun y _ => (y.2.2.1 / 2, y.1))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ hij
    simp only [mem_product, mem_range] at hij
    rw [chart, tails_mem]
    have he := parameters hij.1
    exact ⟨by simp only; omega, he⟩
  · rintro ⟨b, c, d, s⟩ h
    rw [tails_mem] at h
    simp only [mem_product, mem_range, num]
    refine ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr ?_, by omega⟩
    have hd : t % 2 = d % 2 := by omega
    omega
  · rintro ⟨i, j⟩ _
    simp only [chart, third, Prod.mk.injEq, and_true]
    omega
  · rintro ⟨b, c, d, s⟩ h
    rw [tails_mem] at h
    simp only [chart, second, third, Prod.mk.injEq, true_and]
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

theorem descending {f : ℕ → ℕ} (h : ∀ j < n, 2 * f j + 2 * j = k + (n - 1)) :
    2 * ∑ j ∈ range n, f j = n * k := by
  have he : ∑ j ∈ range n, (2 * f j + 2 * j) = ∑ _ ∈ range n, (k + (n - 1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_comm 2 (∑ j ∈ range n, j),
    sum_range_id_mul_two, sum_const, card_range, smul_eq_mul, mul_add] at he
  exact Nat.add_right_cancel he

theorem ascending (m k : ℕ) :
    ∑ i ∈ range m, (k + 1 + 2 * i) = m * (k + m) := by
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum,
    mul_comm 2 (∑ i ∈ range m, i), sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one]; ring

theorem cross (ha : w ≤ a) (hi : i < num t) :
    2 * (∑ j ∈ range (w + 1 - t), (a + 1 - (j + second t i + third t i))) =
      (w + 1 - t) * (2 * a + 1 + t % 2 - w + 1 + 2 * i) := by
  refine descending fun j hj => ?_
  have h := parameters hi
  have hh : third t i = t % 2 + 2 * i := rfl
  omega

theorem volume (ha : w ≤ a) (t : ℕ) :
    ∑ x ∈ tails w t, (a + 1 - Biv.prefixDegree x) = vol a w t := by
  rw [tail_sum]
  have he :
      2 * (∑ i ∈ range (num t), ∑ j ∈ range (w + 1 - t), (a + 1 - (j + second t i + third t i))) =
        (w + 1 - t) * (num t) * (2 * a + 1 + t % 2 + num t - w) := by
    rw [mul_sum, sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)), ← mul_sum, ascending,
      mul_assoc, show 2 * a + 1 + t % 2 - w + num t = 2 * a + 1 + t % 2 + num t - w by omega]
  change _ = (w + 1 - t) * (num t) * (2 * a + 1 + t % 2 + num t - w) / 2
  rw [← he, Nat.mul_div_cancel_left _ (by decide)]

theorem count_eq (ha : w ≤ a) (ht : w - u ≤ a - b) (q t : ℕ) :
    Banner.increment a w b u q t = count a w b u q t := by
  rw [Banner.increment, slices, slices, ite_eq_left (Nat.zero_le _), Nat.sub_zero, volume ha,
    volume ht, count]

theorem total_eq {md : Mode} (ha : w ≤ a) (ht : w - u ≤ a - b) (q i x : ℕ) (xs : List Node) :
    ∑ t ∈ range (w + 1), Banner.increment a w b u q t * bdr md u q i x xs t =
      total md a w b u q i x xs := by
  rw [total, Contact.loop_eq]
  simp_rw [count_eq ha ht]

end Aster71.Swell
end
end

/- AsterCoastChart71 -/
section
/-! Test the pole dimension and all slanted-contact nodes for a fixed terminal pair and mode. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

structure Page (md : Mode) (b u a w l e c : ℕ) : Prop where
  floor : 100000000000 ≤ cash b u
  small : b * a < 2130706433
  labels : a ≤ l
  bound : l + pad md b < 10000000
  positive : 0 < e
  large : w ≤ a
  residual : w - u ≤ a - b
  supply : ∀ q, start md u ≤ q → q ≤ u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w + 1), Banner.increment a w b u q t * r t) ≤ c ∧
      ∀ t ≤ w, Suitable md b u a w l e q t (r t)

def pageTest (md : Mode) (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (100000000000 ≤ cash b u ∧ b * a < 2130706433 ∧ a ≤ l ∧ l + pad md b < 10000000 ∧
    0 < e ∧ w ≤ a ∧ w - u ≤ a - b) && nodeTest md b u a w l e i x && chain md b u a w l e i x xs

theorem page {md : Mode} {x : ℕ} {xs : List Node}
    (h : pageTest md b u a w l e i x xs = true)
    (hs : ∀ q, start md u ≤ q → q ≤ u → total md a w b u q i x xs ≤ c) :
    Page md b u a w l e c := by
  simp only [pageTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf, hb, hl, hh, he, ha, ht⟩, hn⟩, hc⟩ := h
  refine ⟨hf, hb, hl, hh, he, ha, ht, fun q hi hq =>
    ⟨bdr md u q i x xs, ?_, fun t hw => bdr_sound he hq hw hc hn⟩⟩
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
    (hn : income b u₁ < I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁ = 5 → pderiv 2 (pderiv 3 H) ≠ 0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K →+* k₀) (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (page : Page .std b u₁ a w l e c)
    (hs : Suitable .std b u₁ a w l e (Banner.width H) n r)
    (hd : d ≤ 925) (he : e ≤ m)
    (ht : ∀ z ∈ clearSet H J I₀, ∀ i j : ℕ, 47360 * j + d * i ≤ r → hazard .std u₁ * j ≤ m →
      h ∈ Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j + 1)) :
    False := by
  obtain ⟨k, y, hu, hy, ho⟩ := hs
  obtain ⟨κ, μ, τ, hκ, hμ, hk, hτ, ha, hb, hc, hcost⟩ := ho.slope page.positive
  have hlb : l < 10000000 := by have := page.bound; simp [pad] at this; exact this
  refine (hcost.toll hp (fun hne => (hne rfl).elim) page.bound hμ hk).not_gt
    (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small hlb
      hμ hk hτ hu ?_)
  intro z hz i j hij
  have h₁ : 0 < κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d : ℚ) ≤ κ * μ := by rw [← ha]; exact_mod_cast hd
  have h₃ : κ * (μ * τ) < r + 1 := hb.trans_lt hy
  have h₄ : hazard .std u₁ * (μ * τ) ≤ m := hc.trans (Nat.cast_le.mpr he)
  obtain ⟨h₅, h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47360 : ℕ) ≤ κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆

theorem reject_u6LinMix (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hn : income b 6 < I₀.card) (hp : core b 6)
    (hb₁ : 8 ≤ b) (hb₂ : b ≤ 14)
    (hdeg3 : H.degreeOf 3 = 1) (hlin : pderiv 3 (pderiv 3 H) = 0)
    (hmix : pderiv 2 (pderiv 3 H) ≠ 0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hδ : Follows φ H g.d δ)
    (ρ : K →+* k₀) (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (page : Page .u6LinMix b 6 a w l e c)
    (hs : Suitable .u6LinMix b 6 a w l e (Banner.width H) n r)
    (hd : d ≤ 925) (he : e ≤ m)
    (ht : ∀ z ∈ clearSet H J I₀, ∀ i j : ℕ, 47360 * j + d * i ≤ r → hazard .u6LinMix 6 * j ≤ m →
      h ∈ Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j + 1)) :
    False := by
  obtain ⟨k, y, hu, hy, ho⟩ := hs
  obtain ⟨κ, μ, τ, hκ, hμ, hk, hτ, ha, hb, hc, hcost⟩ := ho.slope page.positive
  have hlb : l < 10000000 := by have := page.bound; simp [pad] at this; exact this
  refine (hcost.toll hp (fun _ => ⟨rfl, hb₁, hb₂⟩) page.bound hμ hk).not_gt
    (select_u6LinMix hh g hn page.floor hb₁ hb₂ hdeg3 hlin hmix hφ hf hδ ρ h₀ hroof
      page.small hlb hμ hk hτ hu ?_)
  intro z hz i j hij
  have h₁ : 0 < κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d : ℚ) ≤ κ * μ := by rw [← ha]; exact_mod_cast hd
  have h₃ : κ * (μ * τ) < r + 1 := hb.trans_lt hy
  have h₄ : hazard .u6LinMix 6 * (μ * τ) ≤ m := hc.trans (Nat.cast_le.mpr he)
  obtain ⟨h₅, h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47360 : ℕ) ≤ κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆

theorem reject_u6Mult2 (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hn : income b 6 < I₀.card) (hp : core b 6)
    (hb₁ : 8 ≤ b) (hb₂ : b ≤ 14) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hδ : Follows φ H g.d δ) (hmult : Plane.Multiplicity φ δ 2)
    (ρ : K →+* k₀) (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (page : Page .u6Mult2 b 6 a w l e c)
    (hs : Suitable .u6Mult2 b 6 a w l e (Banner.width H) n r)
    (hd : d ≤ 925) (he : e ≤ m)
    (ht : ∀ z ∈ clearSet H J I₀, ∀ i j : ℕ, 47360 * j + d * i ≤ r → hazard .u6Mult2 6 * j ≤ m →
      h ∈ Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j + 1)) :
    False := by
  obtain ⟨k, y, hu, hy, ho⟩ := hs
  obtain ⟨κ, μ, τ, hκ, hμ, hk, hτ, ha, hb, hc, hcost⟩ := ho.slope page.positive
  have hlb : l < 10000000 := by have := page.bound; simp [pad] at this; exact this
  refine (hcost.toll hp (fun _ => ⟨rfl, hb₁, hb₂⟩) page.bound hμ hk).not_gt
    (select_u6Mult2 hh g hn page.floor hb₁ hb₂ hr hφ hf hδ hmult ρ h₀ hroof
      page.small hlb hμ hk hτ hu ?_)
  intro z hz i j hij
  have h₁ : 0 < κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d : ℚ) ≤ κ * μ := by rw [← ha]; exact_mod_cast hd
  have h₃ : κ * (μ * τ) < r + 1 := hb.trans_lt hy
  have h₄ : hazard .u6Mult2 6 * (μ * τ) ≤ m := hc.trans (Nat.cast_le.mpr he)
  obtain ⟨h₅, h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47360 : ℕ) ≤ κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆

theorem reject_u6Norm (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hn : income b 6 < I₀.card) (hp : core b 6)
    (hb₁ : 8 ≤ b) (hb₂ : b ≤ 14) (hdeg3 : H.degreeOf 3 = 2)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hδ : Follows φ H g.d δ) (hbad : ¬ Plane.Multiplicity φ δ 2)
    (ρ : K →+* k₀) (h₀ : h ≠ 0) (hroof : h ∈ Banner.roof φ l a w (n + 1))
    (page : Page .u6Norm b 6 a w l e c)
    (hs : Suitable .u6Norm b 6 a w l e (Banner.width H) n r)
    (hd : d ≤ 925) (he : e ≤ m)
    (ht : ∀ z ∈ clearSet H J I₀, ∀ i j : ℕ, 47360 * j + d * i ≤ r → hazard .u6Norm 6 * j ≤ m →
      h ∈ Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j + 1)) :
    False := by
  obtain ⟨k, y, hu, hy, ho⟩ := hs
  obtain ⟨κ, μ, τ, hκ, hμ, hk, hτ, ha, hb, hc, hcost⟩ := ho.slope page.positive
  refine (hcost.toll hp (fun _ => ⟨rfl, hb₁, hb₂⟩) page.bound hμ hk).not_gt
    (select_u6Norm hh g hn page.floor hb₁ hb₂ hdeg3 hφ hf hδ hbad ρ h₀ hroof
      page.small page.bound hμ hk hτ hu ?_)
  intro z hz i j hij
  have h₁ : 0 < κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d : ℚ) ≤ κ * μ := by rw [← ha]; exact_mod_cast hd
  have h₃ : κ * (μ * τ) < r + 1 := hb.trans_lt hy
  have h₄ : hazard .u6Norm 6 * (μ * τ) ≤ m := hc.trans (Nat.cast_le.mpr he)
  obtain ⟨h₅, h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47360 : ℕ) ≤ κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆

end Aster71.Swell
end
end
