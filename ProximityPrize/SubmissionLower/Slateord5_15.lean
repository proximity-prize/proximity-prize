import ProximityPrize.SubmissionLower.LinearFresh
-- SixLinearCost
import ProximityPrize.SubmissionLower.Slateord5_17
import ProximityPrize.SubmissionLower.FacetToll
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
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


def linearSize (b : ℕ) := max 5 (b-1)

def linearGross (b u a w : ℕ) : ℕ :=
  (rate b u)^2*4*((6*u*a+6*w*b)*4+12*u*w*linearSize b-11*u*w*4)

def LinearPermit (b u a w z : ℕ) :=
  u=6 ∧ linearGross b u a w ≤ gross b u z 0 ∧
    linearGross b u (b-1) (u-2) ≤ gross b u (b-1) (u-2)

instance {z : ℕ} : Decidable (LinearPermit b u₁ a w z) := by unfold LinearPermit;infer_instance

theorem linearPrice {s t : ℕ} (hp : core b u₁) (hx : Tile B₁ (linearSize b) 4)
    (hg : linearGross b u₁ a w ≤ gross b u₁ s t) :
    ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w ≤ price b u₁ s t := by
  have h : 11*u₁*w*4 ≤ (6*u₁*a+6*w*b)*4+12*u₁*w*linearSize b := by
    have hv : 4≤linearSize b := by unfold linearSize;omega
    refine (Nat.mul_le_mul_left _ hv).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hx' : (linearGross b u₁ a w:ℚ) = 36*ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w := by
    unfold linearGross
    rw [Nat.cast_mul,Nat.cast_sub h]
    unfold ticket Aster71.Layers.charge
    rw [hx.x,hx.y]
    unfold Census.mixed
    push_cast
    ring
  have hy := gross_identity (bounds hp).2.2.2.2.2.1.le s t
  have hh : (linearGross b u₁ a w:ℚ) ≤ gross b u₁ s t := by exact_mod_cast hg
  linarith only [hx',hy,hh]

theorem linearRegular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hR : ShortEq k₀ H)
    (hu : u₁=6) (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (linearSize b) 4 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117532/6) := by
  subst u₁
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩ := tile (by decide : 0 < 4) (show 4 < linearSize b by unfold linearSize;omega)
  have hb : b ≤ 28 := by unfold core narrow at hp; omega
  have hn : linearSize b ≤ 54 := by unfold linearSize;omega
  have hv : 4 ≤ linearSize b := by unfold linearSize;omega
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have hz := hj.simple_surface g.properties g.rates ht.1 hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb (le_max_right ..) hv hn
  have hrate : freshRate b (linearSize b) ≤ rate b 6 := by
    have hb₀ := (bounds hp).1
    interval_cases b <;> decide
  have hcost : ((freshRate b (linearSize b):ℚ)^2/(6:ℚ)^2) ≤ (rate b 6:ℚ)^2/(6:ℚ)^2 := by
    gcongr
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((rate b 6:ℚ)^2/(6:ℚ)^2)
      (117532/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearSixSurface (hh.model hB.toRoom) htop g hB (le_max_right ..) hh.inside hh.vanishes he).1,
      by have : 0<rate b 6 := by
           unfold rate
           rw [if_neg (by decide : 6 ≠ 5)]
           exact (by decide : 0 < 87840).trans_le (freshRate_floor _ _)
         positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b 6:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

end Aster71.Swell
end
end
