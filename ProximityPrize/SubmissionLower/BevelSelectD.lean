import ProximityPrize.SubmissionLower.MixedTotal
import ProximityPrize.SubmissionLower.Arc037

set_option linter.all false
set_option Elab.async false

section UnitBevelSelectD
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

theorem selectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    rw [h₆]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*radius u₁*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectDF {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    rw [h₆]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*radius u₁*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (page : CardD b u₁ a w z₀ p₀ r₂ l e c)
    (hs : Mixed b u₁ a w l e u₁ n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectD hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDF hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
end UnitBevelSelectD

section UnitBevelSelectB
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

theorem selectBF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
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
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
end UnitBevelSelectB

section UnitOrdinaryGrid
set_option autoImplicit false

section OrdinaryGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Contact Biv Koala73.Geometry.Halyard71
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

/-- Clear the denominator in the ordinary volume before summing its row progression. -/
def plainEval (a w q t : ℕ) : ℤ :=
  if q ≤ t then
    let z := t-q
    ↑(3*((w+1-z)*num z*(2*a+1+z%2+num z-w)))
  else 0

theorem plainEval_eq (ha : w≤a) (q t : ℕ) :
    plainEval a w q t = 6*((Banner.row a w q t).card:ℤ) := by
  rw [slices,plainEval]
  split
  · rw [tail_sum]
    have he (t : ℕ) :
        2*(∑ i ∈ range (num t),∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i))) =
          (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
      rw [mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),←mul_sum,ascending,
        mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
    dsimp only
    rw [←he]
    push_cast
    ring
  simp

def ordinarySlice (w q i j : ℕ) := decide (j ≤ q ∨ q + w < i ∨ (q ≤ i ∧ j ≤ q+w+1))

theorem ordinary_eval_series (ha : w≤a) (hc : ordinarySlice w q i j=true) :
    Series (plainEval a w q) 6 i j := by
  intro r hr
  have reach (k : ℕ) (hk : k < many (j-i) 6 r) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [ordinarySlice,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨hi,hj⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [plainEval,show ¬ q ≤ i+r+6*k by omega]
  · refine Cubic.zero fun k hk => ?_
    simp [plainEval,show q ≤ i+r+6*k by omega,show w+1-(i+r+6*k-q)=0 by omega]
  let z := i+r-q
  let A : ℤ := ↑(w+1-z)
  let B : ℤ := ↑(num z)
  let C : ℤ := ↑(2*a+1+z%2+num z-w)
  refine ⟨3*A*B*C,3*(A*(B+C)-6*B*C),3*(A-6*(B+C)),-18,?_⟩
  intro k hk
  have ht := reach k hk
  have hz : i+r+6*k-q=z+6*k := by unfold z;omega
  have hm : num (z+6*k)=num z+k := by unfold num;omega
  have hw : (↑(w+1-(z+6*k)):ℤ)=A-6*k := by unfold A z;omega
  have ht' : (↑(2*a+1+(z+6*k)%2+num (z+6*k)-w):ℤ)=C+k := by
    rw [hm]
    unfold C
    omega
  simp only [plainEval,ite_eq_left (by omega : q ≤ i+r+6*k),hz,Nat.cast_mul,hw,ht']
  rw [hm,Nat.cast_add]
  unfold B
  ring

theorem shift_order (hb : b ≤ a) (hu : u ≤ w) (hq : q ≤ u)
    (h : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b) (t : ℕ) :
    (Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card := by
  obtain ⟨c,d,he,hd⟩ := h
  let y : Shape := Finsupp.single 2 c + Finsupp.single 3 d
  refine card_le_card_of_injOn (fun x => x+y) ?_ (fun x _ x' _ he => add_right_cancel he)
  intro x hx
  change x ∈ Banner.row (a-b) (w-u) q t at hx
  rw [Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq] at hx
  change x+y ∈ Banner.row a w 0 t
  rw [Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq]
  simp only [y,Finsupp.add_apply,Finsupp.single_apply]
  norm_num at *
  omega

def ordinaryPlan (a w b u q : ℕ) : RowPlan where
  eval := fun t => plainEval a w 0 t - plainEval (a-b) (w-u) q t
  stride := 6
  valid := fun i j => ordinarySlice w 0 i j && ordinarySlice (w-u) q i j
  breaks := [q,w-u+q+1]

theorem ordinaryPlan_sound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : q ≤ u) (h : ∃ c d : ℕ,2*c+3*d=q ∧ c+d ≤ b) :
    (ordinaryPlan a w b u q).Sound (Banner.increment a w b u q) := by
  refine ⟨by exact Nat.succ_pos 5,?_,?_⟩
  · intro t
    simp only [ordinaryPlan,plainEval_eq ha,plainEval_eq ht,Banner.increment,
      Nat.cast_sub (shift_order hb hu hq h t),mul_sub]
  intro i j hh
  simp only [ordinaryPlan,Bool.and_eq_true] at hh ⊢
  exact (ordinary_eval_series ha hh.1).sub (ordinary_eval_series ht hh.2)

end Aster71.Swell
end
end OrdinaryGrid

section ScaledMarch
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
namespace RowPlan
variable {P : RowPlan} {g : ℕ → ℕ} {xs : List Node}

def ramp (P : RowPlan) (s t q d i x j y : ℕ) :=
  let a := min t (max s ((i*d+q-1)/q))
  let den := (j-i)*d
  let b := y-x
  add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)

theorem threshold (hq : 0<q) (hd : 0<d) :
    (i*d+q-1)/q ≤ k ↔ i ≤ q*k/d := by
  rw [Nat.le_div_iff_mul_le hd,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,
    Nat.succ_mul,Nat.mul_comm k q]
  omega

theorem ramp_sound (h : P.Sound g) (hs : s≤t) (hi : i<j) (hq : 0<q) (hd : 0<d)
    (hh : P.ramp s t q d i x j y=some c) :
    (∑ k ∈ Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i))) ≤ c := by
  let a := min t (max s ((i*d+q-1)/q))
  obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
  have ha : s≤a := le_min hs (le_max_left ..)
  have ht : a≤t := min_le_left ..
  rw [←sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (split_sound h (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) hn ?_)
  · refine le_trans (le_of_eq ?_) (constant_sound h hm)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hh : ¬i≤q*k/d := by
      rw [←threshold hq hd]
      try dsimp only [a] at hk
      omega
    simp [show q*k/d-i=0 by omega]
  intro k hk
  rw [mem_Ico] at hk
  have hi' : i≤q*k/d := by rw [←threshold hq hd];dsimp only [a] at hk;omega
  have hb : (↑((q*k/d-i)*(y-x)/(j-i)):ℤ)*↑(j-i) ≤ (↑(q*k/d-i):ℤ)*↑(y-x) := by
    exact_mod_cast Nat.div_mul_le_self ((q*k/d-i)*(y-x)) (j-i)
  have hc : (↑(q*k/d):ℤ)*d ≤ ↑q*k := by exact_mod_cast Nat.div_mul_le_self (q*k) d
  rw [Nat.cast_sub hi'] at hb
  rw [Nat.cast_add,Nat.cast_mul]
  have h₁ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℤ) d)
  have h₂ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) (y-x))
  linear_combination h₁ + h₂

def scaled (P : RowPlan) (w u q s i x : ℕ) : List Node → Option ℕ
  | [] => P.constantSum s (w+1) x
  | ⟨j,y⟩::xs =>
    let r := max s (stop w u q j)
    if i<j then add (P.ramp s r q (6*radius u) i x j y) (P.scaled w u q r j y xs) else none

theorem scaled_sound (h : P.Sound g) (hs : s≤w+1) (hq : 0<q)
    (hh : P.scaled w u q s i x xs=some c) :
    (∑ k ∈ Ico s (w+1),g k*bdr u q i x xs k) ≤ c := by
  induction xs generalizing c s i x with
  | nil =>
    simp only [bdr,march]
    exact constant_sound h hh
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [scaled] at hh
    split at hh
    · rename_i hi
      let r := max s (stop w u q j)
      obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
      have ha : s≤r := le_max_left ..
      have ht : r≤w+1 := max_le hs (min_le_left ..)
      have hd : 0<6*radius u := by unfold radius;split <;> decide
      rw [←sum_Ico_consecutive _ ha ht]
      refine add_le_add (le_trans (le_of_eq ?_) (ramp_sound h ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        have ht' := (stop_iff (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only [r] at hk; omega)
        rw [bdr,march,ite_eq_left ht']
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      have ht' := mt (stop_iff (j:=j) (u:=u) hq hk.2).mpr (by dsimp only [r] at hk; omega)
      rw [bdr,march,ite_eq_right ht',bdr]
    contradiction

end RowPlan
end Aster71.Swell
end
end ScaledMarch

section OrdinaryBank
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

-- [ag1 esp_rowplan_nat: plainCheckFast]
private theorem pl_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem pl_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem pl_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem pl_div (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem pl_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
private theorem pl_ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hle
    have := Nat.ble_eq.mpr (Nat.le_of_not_lt hle)
    rw [this] at h
    exact Bool.false_ne_true h.symm
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · have := Nat.ble_eq.mp hb; omega

private def plainEvalC (w1 aw21 q t : ℕ) : ℕ :=
  match Nat.ble q t with
  | false => 0
  | true =>
    let z := Nat.sub t q
    let numz := Nat.add (Nat.div z 6) (match Nat.beq (Nat.mod z 6) 1 with | true => 0 | false => 1)
    Nat.mul (Nat.mul (Nat.sub w1 z) numz) (Nat.add (Nat.add aw21 (Nat.mod z 2)) numz)

private theorem plainEvalC_eq {a w : ℕ} (ha : w ≤ a) (q t : ℕ) :
    3 * (plainEvalC (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w) q t : ℤ) =
    plainEval a w q t := by
  unfold plainEvalC plainEval
  by_cases hq : q ≤ t
  · rw [Nat.ble_eq.mpr hq, if_pos hq]
    dsimp only
    simp only [pl_add, pl_mul, pl_sub, pl_div, pl_mod]
    have hnum : (t - q) / 6 + (match Nat.beq ((t - q) % 6) 1 with | true => 0 | false => 1) = num (t - q) := by
      unfold num
      cases hb : Nat.beq ((t - q) % 6) 1
      · have hne : (t - q) % 6 ≠ 1 := fun h => by rw [Nat.beq_eq.mpr h] at hb; exact Bool.false_ne_true hb.symm
        dsimp only; omega
      · have heq : (t - q) % 6 = 1 := Nat.beq_eq.mp hb
        dsimp only; omega
    rw [hnum]
    have haw : 2 * a + 1 - w + (t - q) % 2 + num (t - q) = 2 * a + 1 + (t - q) % 2 + num (t - q) - w := by omega
    rw [haw]
    push_cast; ring
  · have hb : Nat.ble q t = false := by
      cases h : Nat.ble q t
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hq
    rw [hb, if_neg hq]; simp

private def evalOrdPt (w1 aw21 w1' aw21' q A0 Aneg B t : ℕ) : ℕ :=
  Nat.mul (Nat.sub (plainEvalC w1 aw21 0 t) (plainEvalC w1' aw21' q t))
          (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)

private def gridSumOrd6 (w1 aw21 w1' aw21' q i j A0 Aneg B : ℕ) : ℕ :=
  let len := Nat.sub j i
  let g (r : ℕ) : ℕ :=
    let n := Nat.div (Nat.sub (Nat.add len 5) r) 6
    let ir := Nat.add i r
    quadNat6 (fun k => evalOrdPt w1 aw21 w1' aw21' q A0 Aneg B (Nat.add ir (Nat.mul 6 k))) n
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (g 0) (g 1)) (g 2)) (g 3)) (g 4)) (g 5)

private def ordValidF (w1 w'q1 q i j : ℕ) : Bool :=
  (Nat.ble j 0 || Nat.ble w1 i || Nat.ble j w1) &&
  (Nat.ble j q || Nat.ble w'q1 i || (Nat.ble q i && Nat.ble j w'q1))

private theorem ordValidF_eq (w w' q i j : ℕ) :
    ordValidF (Nat.add w 1) (Nat.add (Nat.add q w') 1) q i j =
    (ordinarySlice w 0 i j && ordinarySlice w' q i j) := by
  unfold ordValidF ordinarySlice
  simp only [pl_add]
  congr 1
  · cases h : (Nat.ble j 0 || Nat.ble (w + 1) i || Nat.ble j (w + 1))
    · symm; rw [decide_eq_false_iff_not]; simp only [Bool.or_eq_false_iff, pl_ble_false] at h; omega
    · symm; rw [decide_eq_true_eq]; simp only [Bool.or_eq_true, Nat.ble_eq] at h; omega
  · cases h : (Nat.ble j q || Nat.ble (q + w' + 1) i || (Nat.ble q i && Nat.ble j (q + w' + 1)))
    · symm; rw [decide_eq_false_iff_not]; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, pl_ble_false] at h; omega
    · symm; rw [decide_eq_true_eq]; simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h; omega

private def splitOrdFast (w1 aw21 w1' aw21' w'q1 q j A0 Aneg B d : ℕ) : ℕ → List ℕ → Option ℕ
  | i, [] =>
    match Nat.beq i j with
    | true => some 0
    | false =>
      match ordValidF w1 w'q1 q i j with
      | true => some (Nat.div (gridSumOrd6 w1 aw21 w1' aw21' q i j A0 Aneg B) (Nat.mul 240 d))
      | false => none
  | i, k :: ks =>
    match Nat.beq i j with
    | true => some 0
    | false =>
      match ordValidF w1 w'q1 q i j with
      | true => some (Nat.div (gridSumOrd6 w1 aw21 w1' aw21' q i j A0 Aneg B) (Nat.mul 240 d))
      | false =>
        match Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j with
        | true =>
          match ordValidF w1 w'q1 q i k with
          | true =>
            match splitOrdFast w1 aw21 w1' aw21' w'q1 q j A0 Aneg B d k ks with
            | some v => some (Nat.add (Nat.div (gridSumOrd6 w1 aw21 w1' aw21' q i k A0 Aneg B) (Nat.mul 240 d)) v)
            | none => none
          | false => none
        | false => splitOrdFast w1 aw21 w1' aw21' w'q1 q j A0 Aneg B d i ks

private theorem splitOrdFast_eq {a w b u q : ℕ}
    (ha : w ≤ a) (ht : w - u ≤ a - b) (hb : b ≤ a) (hu : u ≤ w)
    (hq' : q ≤ u) (he : ∃ c d : ℕ, 2 * c + 3 * d = q ∧ c + d ≤ b)
    {j A0 Aneg B d i : ℕ} (ks : List ℕ)
    (hlin : ∀ t ∈ Ico i j, (Aneg : ℤ) ≤ (A0 : ℤ) + (B : ℤ) * (t : ℤ)) :
    splitOrdFast (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w)
      (Nat.add (Nat.sub w u) 1) (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub a b)) 1) (Nat.sub w u))
      (Nat.add (Nat.add q (Nat.sub w u)) 1) q j A0 Aneg B d i ks =
    (ordinaryPlan a w b u q).splitSum j ((A0 : ℤ) - Aneg) B d i ks := by
  have hps := ordinaryPlan_sound ha ht hb hu hq' he
  have hfN : ∀ t, (ordinaryPlan a w b u q).eval t =
      3 * ((Nat.sub
        (plainEvalC (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w) 0 t)
        (plainEvalC (Nat.add (Nat.sub w u) 1) (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub a b)) 1) (Nat.sub w u)) q t) : ℕ) : ℤ) := by
    intro t
    have h1 := plainEvalC_eq ha 0 t
    have h2 := plainEvalC_eq ht q t
    have hord := hps.clear t
    dsimp only [ordinaryPlan] at hord ⊢
    simp only [pl_add, pl_mul, pl_sub] at h1 h2 hord ⊢
    rw [← h1, ← h2] at hord ⊢
    have hle : plainEvalC (w - u + 1) (2 * (a - b) + 1 - (w - u)) q t ≤
        plainEvalC (w + 1) (2 * a + 1 - w) 0 t := by omega
    rw [Nat.cast_sub hle]; ring
  have hval : ∀ s t, ordValidF (Nat.add w 1) (Nat.add (Nat.add q (Nat.sub w u)) 1) q s t =
      (ordinaryPlan a w b u q).valid s t := by
    intro s t
    simpa only [ordinaryPlan, pl_sub] using ordValidF_eq w (w - u) q s t
  have hleaf : ∀ s t, (ordinaryPlan a w b u q).valid s t = true →
      (∀ z ∈ Ico s t, (Aneg : ℤ) ≤ (A0 : ℤ) + (B : ℤ) * (z : ℤ)) →
      Nat.div (gridSumOrd6 (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w)
        (Nat.add (Nat.sub w u) 1) (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub a b)) 1) (Nat.sub w u))
        q s t A0 Aneg B) (Nat.mul 240 d) =
      (ordinaryPlan a w b u q).leaf s t ((A0 : ℤ) - Aneg) B d := by
    intro s t hv hls
    have hser : Series (ordinaryPlan a w b u q).eval 6 s t := hps.series s t hv
    have heq := gridSumNat6_div_eq (d := d) hser (fun z _ => hfN z) hls
    unfold RowPlan.leaf
    have hst : (ordinaryPlan a w b u q).stride = 6 := rfl
    rw [hst, heq]
    rfl
  induction ks generalizing i with
  | nil =>
    unfold splitOrdFast RowPlan.splitSum
    by_cases hij : i = j
    · rw [Nat.beq_eq.mpr hij, if_pos hij]
    · have hne : Nat.beq i j = false := by
        cases hq0 : Nat.beq i j
        · rfl
        · exact absurd (Nat.beq_eq.mp hq0) hij
      rw [hne, if_neg hij, hval]
      cases hv : (ordinaryPlan a w b u q).valid i j
      · rw [if_neg Bool.false_ne_true]
      · rw [if_pos rfl, hleaf i j hv hlin]
  | cons k ks ih =>
    unfold splitOrdFast RowPlan.splitSum
    by_cases hij : i = j
    · rw [Nat.beq_eq.mpr hij, if_pos hij]
    · have hne : Nat.beq i j = false := by
        cases hq0 : Nat.beq i j
        · rfl
        · exact absurd (Nat.beq_eq.mp hq0) hij
      rw [hne, if_neg hij, hval]
      cases hv : (ordinaryPlan a w b u q).valid i j
      · rw [if_neg Bool.false_ne_true]
        by_cases hk : i < k ∧ k < j
        · have hkb : (Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j) = true := by
            rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hk
          rw [hkb, if_pos hk, hval]
          cases hvk : (ordinaryPlan a w b u q).valid i k
          · rw [if_neg Bool.false_ne_true]
          · rw [if_pos rfl, ih (fun t ht => hlin t (mem_Ico.mpr ⟨by have := (mem_Ico.mp ht).1; omega, (mem_Ico.mp ht).2⟩))]
            rw [hleaf i k hvk (fun t ht => hlin t (mem_Ico.mpr ⟨(mem_Ico.mp ht).1, by have := (mem_Ico.mp ht).2; omega⟩))]
            cases (ordinaryPlan a w b u q).splitSum j ((A0 : ℤ) - Aneg) B d k ks <;> rfl
        · have hkb : (Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j) = false := by
            cases hq0 : (Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j)
            · rfl
            · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hq0; exact absurd hq0 hk
          rw [hkb, if_neg hk]
          exact ih hlin
      · rw [if_pos rfl, hleaf i j hv hlin]

private def scaledOrdFast (w1 aw21 w1' aw21' w'q1 q rad6 : ℕ) (br : List ℕ) (s i x : ℕ) :
    List Node → Option ℕ
  | [] => splitOrdFast w1 aw21 w1' aw21' w'q1 q w1 x 0 0 1 s br
  | ⟨j, y⟩ :: xs =>
    let stp := Nat.add (Nat.div (Nat.sub (Nat.mul (Nat.add j 1) rad6) 1) q) 1
    let stp' := match Nat.ble w1 stp with | true => w1 | false => stp
    let r := match Nat.ble s stp' with | true => stp' | false => s
    match Nat.ble (Nat.add i 1) j with
    | true =>
      let thr := Nat.div (Nat.sub (Nat.add (Nat.mul i rad6) q) 1) q
      let s1 := match Nat.ble s thr with | true => thr | false => s
      let mid := match Nat.ble r s1 with | true => r | false => s1
      let den := Nat.mul (Nat.sub j i) rad6
      let b := Nat.sub y x
      match splitOrdFast w1 aw21 w1' aw21' w'q1 q mid x 0 0 1 s br,
            splitOrdFast w1 aw21 w1' aw21' w'q1 q r (Nat.mul x den) (Nat.mul (Nat.mul i rad6) b) (Nat.mul q b) den mid br,
            scaledOrdFast w1 aw21 w1' aw21' w'q1 q rad6 br r j y xs with
      | some v1, some v2, some v3 => some (Nat.add (Nat.add v1 v2) v3)
      | _, _, _ => none
    | false => none

def plainCheck (a w b u q i x c : ℕ) (xs : List Node) : Bool :=
  let a' := Nat.sub a b
  let w' := Nat.sub w u
  let w1 := Nat.add w 1
  let aw21 := Nat.sub (Nat.add (Nat.mul 2 a) 1) w
  let w1' := Nat.add w' 1
  let aw21' := Nat.sub (Nat.add (Nat.mul 2 a') 1) w'
  let w'q1 := Nat.add (Nat.add q w') 1
  let rad6 := Nat.mul 6 (radius u)
  match scaledOrdFast w1 aw21 w1' aw21' w'q1 q rad6 [q, Nat.add (Nat.add w' q) 1] 0 i x xs with
  | none => false
  | some v => Nat.ble v c

theorem plain_bound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : 0<q) (hq' : q ≤ u) (he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b)
    (hok : plainCheck a w b u q i x c xs=true) :
    rowSeries (count a w b u q) w u q 0 i x xs ≤ c := by
  have hmin : ∀ a b : ℕ, (match Nat.ble a b with | true => a | false => b) = min a b := fun a b => by
    cases h : Nat.ble a b
    · exact (Nat.min_eq_right (Nat.le_of_not_ge (fun hl => by rw [Nat.ble_eq.mpr hl] at h; exact Bool.false_ne_true h.symm))).symm
    · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm
  have hmax : ∀ a b : ℕ, (match Nat.ble a b with | true => b | false => a) = max a b := fun a b => by
    cases h : Nat.ble a b
    · exact (Nat.max_eq_left (Nat.le_of_not_ge (fun hl => by rw [Nat.ble_eq.mpr hl] at h; exact Bool.false_ne_true h.symm))).symm
    · exact (Nat.max_eq_right (Nat.ble_eq.mp h)).symm
  have hadd3 : ∀ (o1 o2 o3 : Option ℕ),
      (match o1, o2, o3 with | some v1, some v2, some v3 => some (v1 + v2 + v3) | _, _, _ => none) =
      RowPlan.add (RowPlan.add o1 o2) o3 := fun o1 o2 o3 => by
    cases o1 <;> cases o2 <;> cases o3 <;> rfl
  have hsc : ∀ (xs : List Node) (s i x : ℕ),
      scaledOrdFast (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w)
        (Nat.add (Nat.sub w u) 1) (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub a b)) 1) (Nat.sub w u))
        (Nat.add (Nat.add q (Nat.sub w u)) 1) q (Nat.mul 6 (radius u))
        [q, Nat.add (Nat.add (Nat.sub w u) q) 1] s i x xs =
      (ordinaryPlan a w b u q).scaled w u q s i x xs := by
    intro xs
    induction xs with
    | nil =>
      intro s i x
      unfold scaledOrdFast RowPlan.scaled RowPlan.constantSum
      have hsp := splitOrdFast_eq ha ht hb hu hq' he
        (j := w + 1) (A0 := x) (Aneg := 0) (B := 0) (d := 1) (i := s) [q, w - u + q + 1]
        (fun _ _ => by omega)
      simpa only [ordinaryPlan, Nat.cast_zero, sub_zero, pl_add, pl_sub] using hsp
    | cons nd xs ih =>
      rcases nd with ⟨j, y⟩
      intro s i x
      unfold scaledOrdFast RowPlan.scaled RowPlan.ramp RowPlan.constantSum
      dsimp only
      simp only [hmin, hmax]
      have hstp : min (Nat.add w 1) (Nat.add (Nat.div (Nat.sub (Nat.mul (Nat.add j 1) (Nat.mul 6 (radius u))) 1) q) 1) =
          stop w u q j := by
        unfold stop; simp only [pl_add, pl_mul, pl_sub, pl_div]
      rw [hstp]
      by_cases hij : i < j
      · have hble : Nat.ble (Nat.add i 1) j = true := Nat.ble_eq.mpr hij
        rw [hble, if_pos hij]
        have h1 := splitOrdFast_eq ha ht hb hu hq' he
          (j := min (max s (stop w u q j)) (max s ((i * (6 * radius u) + q - 1) / q)))
          (A0 := x) (Aneg := 0) (B := 0) (d := 1) (i := s) [q, w - u + q + 1]
          (fun _ _ => by omega)
        have h2 := splitOrdFast_eq ha ht hb hu hq' he
          (j := max s (stop w u q j))
          (A0 := x * ((j - i) * (6 * radius u))) (Aneg := i * (6 * radius u) * (y - x))
          (B := q * (y - x)) (d := (j - i) * (6 * radius u))
          (i := min (max s (stop w u q j)) (max s ((i * (6 * radius u) + q - 1) / q)))
          [q, w - u + q + 1]
          (fun t ht' => by
            have hthr : (i * (6 * radius u) + q - 1) / q ≤ t := by
              have := (mem_Ico.mp ht').1
              have := (mem_Ico.mp ht').2
              omega
            have hhd : 0 < 6 * radius u := by unfold radius; split <;> decide
            have hqt : i * (6 * radius u) ≤ q * t := by
              have := (RowPlan.threshold hq hhd).mp hthr
              exact (Nat.le_div_iff_mul_le hhd).mp this
            have hmul : i * (6 * radius u) * (y - x) ≤ q * (y - x) * t := by
              have := Nat.mul_le_mul_right (y - x) hqt
              linarith
            have : ((i * (6 * radius u) * (y - x) : ℕ) : ℤ) ≤
                ((x * ((j - i) * (6 * radius u)) + q * (y - x) * t : ℕ) : ℤ) :=
              Int.ofNat_le.mpr (hmul.trans (Nat.le_add_left ..))
            simpa only [Nat.cast_add, Nat.cast_mul] using this)
        simp only [ordinaryPlan, pl_add, pl_mul, pl_sub, pl_div, Nat.cast_zero, sub_zero, Nat.cast_mul] at h1 h2 ih ⊢
        rw [h1, h2, ih, hadd3]
      · have hnb : Nat.ble (Nat.add i 1) j = false := by
          cases hq0 : Nat.ble (Nat.add i 1) j
          · rfl
          · exact absurd (Nat.ble_eq.mp hq0) hij
        rw [hnb, if_neg hij]
  unfold plainCheck at hok
  dsimp only at hok
  rw [hsc] at hok
  cases hz : (ordinaryPlan a w b u q).scaled w u q 0 i x xs
  · rw [hz] at hok; exact absurd hok Bool.false_ne_true
  · rw [hz] at hok
    have hle : _ ≤ c := Nat.ble_eq.mp hok
    rw [rowSeries_eq _ hq (Nat.zero_le _)]
    have hs := RowPlan.scaled_sound (ordinaryPlan_sound ha ht hb hu hq' he) (Nat.zero_le _) hq hz
    simp_rw [count_eq ha ht] at hs
    exact hs.trans hle

theorem plainCard (hp : pageMix b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → plainCheck a w b u q i x c xs=true) :
    Card b u a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine card hp ?_
  intro q hq hk
  refine plain_bound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

end Aster71.Swell
end
end OrdinaryBank
end UnitOrdinaryGrid
