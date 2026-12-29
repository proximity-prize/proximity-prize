import ProximityPrize.SubmissionLower.Price107
import ProximityPrize.SubmissionLower.SmoothFive107
import ProximityPrize.SubmissionLower.SmoothSeven107
set_option Elab.async false
set_option linter.all false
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


open Aster71.Step14
def steadyRate (b u : ℕ) := if u=5 then 88520 else rate b u
theorem steadyPrice {s t : ℕ} (hp : core b u₁) (hv : u₁-2≤b-1) (hx : Tile B₁ (b-1) (u₁-2))
    (hg : simpleGross b u₁ a w ≤ gross b u₁ s t) :
    ticket B₁ 6 b u₁ ((steadyRate b u₁:ℚ)^2) a w ≤ price b u₁ s t := by
  have h : 11*u₁*w*(u₁-2) ≤ (6*u₁*a+6*w*b)*(u₁-2)+12*u₁*w*(b-1) := by
    refine (Nat.mul_le_mul_left _ hv).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hx' : (simpleGross b u₁ a w:ℚ) = 36*ticket B₁ 6 b u₁ ((steadyRate b u₁:ℚ)^2) a w := by
    unfold simpleGross steadyRate
    dsimp only
    rw [Nat.cast_mul,Nat.cast_sub h]
    unfold ticket Aster71.Layers.charge
    rw [hx.x,hx.y]
    unfold Census.mixed
    push_cast
    ring
  have hy := gross_identity (bounds hp).2.2.2.2.2.1.le s t
  have hh : (simpleGross b u₁ a w:ℚ) ≤ gross b u₁ s t := by exact_mod_cast hg
  linarith only [hx',hy,hh]
theorem regularFive (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hR : ShortEq k₀ H)
    (hu : u₁=5) (hb₀ : b=15) (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ ((b-1)) 3 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117485/6) := by
  subst u₁
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩ := tile (by decide : 0 < 3) (show 3 < (b-1) by omega)
  have hb : b ≤ 28 := by unfold core narrow at hp; omega
  have hN : (b-1) ≤ 54 := by omega
  have hv : 3 ≤ (b-1) := by omega
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have high : 90000000000000000 ≤ (clearSet H J I₀).card := by
    have hc := (clear_price h g hn hx).1
    have hi : 1000000*(cash b 5+18) < (clearSet H J I₀).card := by exact_mod_cast hc
    change 90000000000 ≤ cash b 5 at hx
    omega
  have hz := hj.steadyFive g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb hb₀ (by omega) le_rfl hv hN
  have hrate : freshRate 25 48 ≤ steadyRate b 5 := by
    exact le_rfl
  have hcost : ((freshRate 25 48:ℚ)^2/(6:ℚ)^2) ≤ (steadyRate b 5:ℚ)^2/(6:ℚ)^2 := by
    gcongr
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((steadyRate b 5:ℚ)^2/(6:ℚ)^2)
      (117485/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearFiveSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have : 0<steadyRate b 5 := by exact (by decide : 0 < 88520)
         positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((steadyRate b 5:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem regularSeven (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hR : ShortEq k₀ H)
    (hu : u₁=7) (hb₀ : 14≤b) (hb₁ : b≤17) (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ ((b-1)) 5 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117485/6) := by
  subst u₁
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩ := tile (by decide : 0 < 5) (show 5 < (b-1) by omega)
  have hb : b ≤ 28 := by unfold core narrow at hp; omega
  have hN : (b-1) ≤ 54 := by omega
  have hv : 5 ≤ (b-1) := by omega
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have high : 90000000000000000 ≤ (clearSet H J I₀).card := by
    have hc := (clear_price h g hn hx).1
    have hi : 1000000*(cash b 7+18) < (clearSet H J I₀).card := by exact_mod_cast hc
    change 90000000000 ≤ cash b 7 at hx
    omega
  have hz := hj.steadySeven g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb le_rfl hv hN
  have hrate : freshRate b ((b-1)) ≤ steadyRate b 7 := by
    interval_cases b <;> decide
  have hcost : ((freshRate b ((b-1)):ℚ)^2/(6:ℚ)^2) ≤ (steadyRate b 7:ℚ)^2/(6:ℚ)^2 := by
    gcongr
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((steadyRate b 7:ℚ)^2/(6:ℚ)^2)
      (117485/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearSevenSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have : 0<steadyRate b 7 := by interval_cases b <;> decide
         positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((steadyRate b 7:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩


theorem steadyRegular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hR : ShortEq k₀ H)
    (hu : (u₁=5 ∧ b=15) ∨ (u₁=7 ∧ 14≤b ∧ b≤17)) (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (b-1) (u₁-2) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117485/6) := by
  rcases hu with ⟨rfl,hb⟩|⟨rfl,hb,hb'⟩
  · exact regularFive h g hn hx hp hR rfl hb htop hφ hf
  exact regularSeven h g hn hx hp hR rfl hb hb' htop hφ hf
end Aster71.Swell
end
end
