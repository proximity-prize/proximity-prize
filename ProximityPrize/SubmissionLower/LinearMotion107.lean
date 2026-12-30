import ProximityPrize.SubmissionLower.Slateord7_14
import ProximityPrize.SubmissionLower.Slateord6_19
import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.RillLane

set_option linter.all false
set_option Elab.async false

section UnitLinearMotion107
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim
open Contact Bevel Banner MvPolynomial Finset Module Swell
open Layers Raw Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b w z p q r i j t l y g s L₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial (Fin 4) E →ₐ[E] L} {H : MvPolynomial (Fin 4) E}

theorem widen_tag :
    roof φ l ⟨a,w,w,w,L₀⟩ DoubleCut.tag (t+1) ≤ DoubleCut.roofC φ l a w w w 2 (2*t+1) := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  obtain ⟨ha,hw,hz,hp,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  apply DoubleCut.strip_memC.mpr
  refine ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,(DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
  rw [DoubleCut.tag_eq] at ht
  rw [DoubleCut.mark_eq,if_pos rfl]
  omega

theorem tag_ord (x : Shape) : Finsupp.weight DoubleCut.tag x≤ord x := by
  rw [DoubleCut.tag_eq,ord_eq]
  omega

namespace Bare
open Swell.PairCalc
def zone (a w z p : ℕ) := w≤a ∧ w≤2*min p (w/2)+min z (w/3)
instance : Decidable (zone a w z p) := by unfold zone;infer_instance

theorem raw (ha : w≤a) (hL : a+w≤L₀) (z p q t : ℕ) :
    whole a w (min z (w/3)) (min p (w/2)) q t =
      12*((row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t).card:ℤ) := by
  have he : row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t =
      bareRow a w (min z (w/3)) (min p (w/2)) Banner.scaleLin q t := by
    ext x
    simp only [row,FrameBounds.cells,Bevel.tiles,bareRow,mem_filter,Hinge.inside,Bevel.slope_eq,ord_eq]
    constructor
    · rintro ⟨⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩,h₆⟩
      exact ⟨⟨h₁,h₂,by omega,by omega⟩,h₆⟩
    · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₆⟩
      exact ⟨⟨⟨h₁,h₂,by omega,by omega⟩,by omega⟩,h₆⟩
  rw [he,paired_bare ha]
  rfl

def plan (a w z p b r : ℕ) : RowPlan :=
  let Z₁ := min z (w/3)
  let P₁ := min p (w/2)
  let Z₂ := min (z-1) ((w-6)/3)
  let P₂ := min (p-r) ((w-6)/2)
  { eval := fun t => whole a w Z₁ P₁ 0 t - whole (a-b) (w-6) Z₂ P₂ 3 t
    stride := 2
    valid := fun i j => gate w Z₁ P₁ 0 i j && gate (w-6) Z₂ P₂ 3 i j
    breaks := sorted (edges w Z₁ P₁ 0 ++ edges (w-6) Z₂ P₂ 3) }

theorem sound (ha : zone a w z p) (hb : zone (a-b) (w-6) (z-1) (p-r))
    (hs : a-b+(w-6)≤L₀)
    (h : ∀ t,(row ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t).card ≤
      (row ⟨a,w,z,p,a+w⟩ Banner.scaleLin 0 t).card) :
    (plan a w z p b r).Sound
      (fun t => 2*increment ⟨a,w,z,p,a+w⟩ ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t) := by
  refine ⟨by change 0<2;decide,?_,?_⟩
  · intro t
    dsimp only [plan]
    rw [raw ha.1 le_rfl,raw hb.1 hs,increment,Nat.cast_mul,Nat.cast_sub (h t)]
    norm_num
    ring
  intro i j hj
  dsimp only [plan] at hj
  rw [Bool.and_eq_true] at hj
  exact (phase ha.1 (by omega) (by omega) ha.2 hj.1).sub (phase hb.1 (by omega) (by omega) hb.2 hj.2)

theorem direct (ha : zone a w z p) (hb : zone (a-b) (w-6) (z-1) (p-r))
    (hw : 6≤w) (hd : b≤a) (hg : g≤6) (hp : principal φ H) (hh : H≠0)
    (hf : FrameBounds.allows ⟨a,w,z,p,a+w⟩ H)
    (hdg : H.totalDegree=b) (hind : idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H=r) (hS : Bevel.topSlope H=b+g) (hT : Banner.widthLin H=3) :
    (plan a w z p b r).Sound (fun t => 2*increment ⟨a,w,z,p,a+w⟩
      (FrameBounds.residual ⟨a,w,z,p,a+w⟩ H) Banner.scaleLin (Banner.widthLin H) t) := by
  have hm := row_order (ω:=Banner.scaleLin) hp hh hf
  change ∀ t,(row _ _ (Banner.widthLin H) t).card ≤ _ at hm
  simp only [FrameBounds.residual,hdg,hind,hZ,hP,hS,hT] at hm ⊢
  exact sound ha hb (by omega) hm

end Bare

namespace PairOrder
theorem direct (ha : w≤a) (hy : y≤a-w) (hY : 2*y≤w)
    (ha' : w-6≤a-b) (hy' : y+g-6≤a-b-(w-6)) (hY' : 2*(y+g-6)≤w-6)
    (hw : 6≤w) (hd : b≤a) (hg : 6≤y+g) (hp : principal φ H) (hh : H≠0)
    (hf : FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
    (hdg : H.totalDegree=b) (hind : idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H=2) (hS : Bevel.topSlope H=b+g) :
    (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
      (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) DoubleCut.tag (Bevel.topPair H)) := by
  have hm := row_order (ω:=DoubleCut.tag) hp hh hf
  change ∀ t,(row _ _ (Bevel.topPair H) t).card ≤ _ at hm
  have hs : a+w-y-(b+g)=a-b+(w-6)-(y+g-6) := by omega
  simp only [FrameBounds.residual,hdg,hind,hZ,hP,hS,hs] at hm ⊢
  exact sound ha hy hY le_rfl le_rfl ha' hy' hY' (by omega) (by omega) hm

end PairOrder
end Aster71.SlopeTrim
end
end UnitLinearMotion107

section UnitGuard107
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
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

variable {χ : ℕ}


def Affine.MixedPair (χ b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), t<k+1 ∧ y<r+1 ∧
    (Affine.Offer (Affine.lane χ) b u a w l e k y ∨ Affine.OfferF (Affine.lane χ) b u a w l e k y)

theorem selectPairExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hW : DoubleCut.spanIndex 2 H=4) (hu : n<k+1)
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < shared l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*(2*n)<6*2*(k+1) := by omega
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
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
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  unfold shared
  gcongr


theorem selectPairFExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hW : DoubleCut.spanIndex 2 H=4) (hu : n<k+1)
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*(2*n)<6*2*(k+1) := by omega
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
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
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  have hW : (0:ℚ)<2*k := by positivity
  unfold sharpened
  gcongr


theorem rejectPairExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0) (hW : DoubleCut.spanIndex 2 H=4)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.MixedPair χ b u₁ z₀ 0 l e n r)
    (hd : d≤1032) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho|ho⟩ := hs
  · obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectPairExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hW hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectPairFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hW hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
noncomputable section
namespace Aster71.Swell.Affine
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


variable {σ : Scheme}
open Plane
theorem rejectWide {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (page : Basics σ b u₁ a w l e) (hRule : r₂=2 ∨ r₂=3)
    (hs : Mixed σ b u₁ a w l e u₁ n r)
    (hd : d≤1032) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectD hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell.Affine
end
end UnitGuard107

section UnitPrice107
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical
variable {a b w z p r u i j t l y g d c q v χ : ℕ}

structure Nodes where
  origin : ℕ
  rest : List Node

def Nodes.cost (n : Nodes) (v q t : ℕ) := bdr v q 0 n.origin n.rest t

def Nodes.test (n : Nodes) (P : RowPlan) (w v q c : ℕ) :=
  match P.scaled w v q 0 0 n.origin n.rest with
  | some x => decide (x ≤ c)
  | none => false

theorem Nodes.bound {n : Nodes} {P : RowPlan} {f : ℕ → ℕ}
    (h : P.Sound f) (hq : 0<q) (hc : n.test P w v q c=true) :
    ∑ t ∈ range (w+1),f t*n.cost v q t ≤ c := by
  unfold test at hc
  split at hc
  · rename_i x hx
    rw [decide_eq_true_eq] at hc
    rw [range_eq_Ico]
    exact (RowPlan.scaled_sound h (Nat.zero_le _) hq hx).trans hc
  contradiction

theorem Nodes.double_bound {n : Nodes} {P : RowPlan} {f : ℕ → ℕ}
    (h : P.Sound (fun t => 2*f t)) (hq : 0<q) (hc : n.test P w v q (2*c)=true) :
    ∑ t ∈ range (w+1),f t*n.cost v q t ≤ c := by
  have hh := bound h hq hc
  simp_rw [mul_assoc,←mul_sum] at hh
  omega

structure Info where
  b : ℕ
  u : ℕ
  r : ℕ
  family : ℕ
  gap : ℕ
  parity : ℕ

def Info.lane (k : Info) := if k.gap=2 then 30 else 31
def Info.quick (k : Info) := decide (k.u=6 ∧ 8≤k.b ∧ k.b≤16)
def Info.prefix (k : Info) (rapid m : Bool) : Affine.Scheme :=
  ((10,k.r,if rapid=true ∧ k.r=2 then m else false),rapid)

structure Sheet where
  a : ℕ
  w : ℕ
  z : ℕ
  p : ℕ
  R : ℕ
  l : ℕ
  d : ℕ
  c : ℕ
  alt : ℕ
  cut : ℕ
  fast : Nodes
  slow : Nodes

variable {k : Info} {s : Sheet} {n : Nodes} {σ : Affine.Scheme}

def Sheet.quadPage (s : Sheet) (k : Info) (σ : Affine.Scheme) (n : Nodes) :=
  Affine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.quadPrice (s : Sheet) (k : Info) (n : Nodes) (v q : ℕ) :=
  n.test (FourthMotion.plan s.a s.w s.z s.p s.R k.b k.u k.r q) s.w v q s.c

instance {a w z p R : ℕ} : Decidable (FourthMotion.zone a w z p R) := by unfold FourthMotion.zone;infer_instance

def Sheet.quad (s : Sheet) (k : Info) :=
  let a := s.a
  let w := s.w
  let z := s.z
  let p := s.p
  let R := s.R
  decide (FourthMotion.zone a w z p R ∧ FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
  s.quadPrice k s.fast 6 6 &&
  (if k.u=7 ∧ k.r=3 then s.quadPrice k s.fast 6 7 else true) &&
  (if k.quick then
    s.quadPage k (k.prefix true false) s.fast && s.quadPage k (k.prefix true true) s.fast &&
    s.quadPage k (k.prefix false false) s.slow && s.quadPrice k s.slow 5 6
   else s.quadPage k (Affine.lane k.lane) s.fast)

def Sheet.linearPage (s : Sheet) (k : Info) :=
  Affine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.paired (s : Sheet) (k : Info) (g : ℕ) :=
  let a := s.a
  let w := s.w
  let b := k.b
  let y := s.cut
  decide (k.r=2 ∧ s.z=w ∧ s.p=w ∧ y≤a-w ∧ 2*y≤w ∧
    y+g-6≤a-b-(w-6) ∧ 2*(y+g-6)≤w-6 ∧ 6≤y+g) &&
  s.fast.test (SlopeTrim.PairOrder.plan a w b y g) w 6 6 s.c

def Sheet.bare (s : Sheet) (k : Info) :=
  decide (SlopeTrim.Bare.zone s.a s.w s.z s.p ∧
    SlopeTrim.Bare.zone (s.a-k.b) (s.w-6) (s.z-1) (s.p-k.r)) &&
  s.fast.test (SlopeTrim.Bare.plan s.a s.w s.z s.p k.b k.r) s.w 5 9 (2*s.c)

def Sheet.line (s : Sheet) (k : Info) (g : ℕ) :=
  decide (k.u=6 ∧ k.b≤s.a ∧ 6≤s.w ∧ g≤6) && s.linearPage k &&
    if s.cut=0 then s.bare k else s.paired k g

def simpleGross (b u a w : ℕ) :=
  let v := u-2
  let h := if u=5 then 88520 else rate b u
  h^2*v*((6*u*a+6*w*b)*v+12*u*w*(b-1)-11*u*w*v)

def simplePermit (b u a w z : ℕ) :=
  simpleGross b u a w ≤ gross b u z 0 ∧ simpleGross b u (b-1) (u-2) ≤ gross b u (b-1) (u-2)
instance : Decidable (simplePermit b u a w z) := by unfold simplePermit;infer_instance

def Sheet.simple (s : Sheet) (k : Info) :=
  decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
    k.b*s.a<2130706433 ∧ s.a≤s.l ∧ s.l<18000000 ∧ 0<s.d ∧ s.w≤s.a ∧
    s.w-k.u≤s.a-k.b ∧ k.b≤s.a ∧ k.u≤s.w ∧ s.z=s.w ∧ s.p=s.w ∧
    simplePermit k.b k.u s.a s.w s.alt) &&
  Affine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
  (if k.u=5 ∨ k.b≤14 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w k.u 5 s.c else true) &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w k.u 6 s.c else true)

def Sheet.test (s : Sheet) (k : Info) (g : ℕ) :=
  if k.family=2 then s.quad k else if k.family=1 then s.line k g else s.simple k

end Aster71.Step14
end
end UnitPrice107

section UnitBand107
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Aster71.Step14
open Bevel Swell
variable {a b w z p r u i j t l y g d c q v χ L h M : ℕ}
variable {k : Info} {s : Sheet} {x : Window}

def Info.common (k : Info) (M : ℕ) :=
  if k.gap=1 then M*178315 else 0
def Info.double (k : Info) (M : ℕ) :=
  if k.u=6 ∧ k.b≤9 ∧ M=7 then 1284933 else
  if k.u=6 ∧ k.b≤10 ∧ M=8 then 1441783 else 0
def Info.linear (k : Info) (M : ℕ) :=
  if k.b≤10 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0
def Info.summit (k : Info) (M : ℕ) :=
  if k.parity=1 then (if M=8 then 1572852 else if M=10 then 1834996 else 0) else
  if k.parity=2 then (if M=9 then 1703923 else if M=10 then 1757234 else 0) else 0
def Info.slope (k : Info) (g M : ℕ) :=
  if 7≤k.b ∧ k.b≤13 ∧ 4≤g ∧ k.b-3=M then 262144+(k.b-1)*131071 else 0
def Info.depth (k : Info) (M : ℕ) :=
  if k.family=1 ∧ k.parity=2 ∧ M=10 then 6 else 0
def Info.fund (k : Info) (g : ℕ) : Stipend :=
  ⟨fun M => max (k.common M) (if k.family=2 then k.double M else if k.family=1 then
      max (k.linear M) (max (k.summit M) (k.slope g M)) else 0), k.depth⟩

def Sheet.tip (s : Sheet) (k : Info) := if s.z=s.w then k.u else 1
def Sheet.edge (s : Sheet) (k : Info) := if s.z=s.w then k.u else k.r
def Sheet.check (s : Sheet) (k : Info) (g : ℕ) (x : Window) :=
  s.test k g && decide (s.cut≤x.trim ∧ (s.z=s.w → s.p=s.w)) &&
    (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
     else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def Covered (k : Info) (g i j : ℕ) : Prop :=
  ∀ L, i≤L → L<j → ∃ s : Sheet,∃ x : Window, x.lower≤L ∧ L≤x.upper ∧ s.check k g x=true

def scan (k : Info) (g i j : ℕ) : List (Sheet × Window) → Bool
  | [] => decide (j≤ i)
  | (s,x)::rest =>
    decide (x.lower≤ i) && s.check k g x && scan k g (x.upper+1) j rest

theorem scanned {xs : List (Sheet × Window)} (hx : scan k g i j xs=true) :
    Covered k g i j := by
  intro L hl hr
  induction xs generalizing i with
  | nil =>
    simp only [scan,decide_eq_true_eq] at hx
    omega
  | cons x xs ih =>
    obtain ⟨s,x⟩ := x
    rw [scan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
    by_cases hu : L≤x.upper
    · exact ⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
    exact ih hx.2 (by omega)

theorem Covered.join (ha : Covered k g i j) (hb : Covered k g j l) : Covered k g i l := by
  intro L hl hr
  by_cases hx : L<j
  · exact ha L hl hx
  exact hb L (by omega) hr

theorem Sheet.terms (hc : s.check k g x=true) :
    s.test k g=true ∧ s.cut≤x.trim ∧ (s.z=s.w → s.p=s.w) ∧
    (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
      else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Aster71.Step14
end UnitBand107

section UnitHemlockPage
section Hemlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


namespace Hemlock

variable {g y₀ : ℕ} {x : Bevel.Window}
def empty : Stipend := ⟨fun _ => 0, fun _ => 0⟩
def test (a w z p b u f q i x c : ℕ) (xs : List Node) :=
  match (FourthMotion.plan a w z p (2*z) b u f q).scaled w u q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

def clearAt (a w z p b u f q : ℕ) :=
  ∀ t,(FourthMotion.row ⟨a-b,w-u,z-2,p-f,2*z-4⟩ Banner.scale q t).card ≤
    (FourthMotion.row ⟨a,w,z,p,2*z⟩ Banner.scale 0 t).card
structure Page (b u f v a w z p l d c : ℕ) : Prop extends Basics b u a w l d where
  supply : ∀ q, 6≤q → q≤v → clearAt a w z p b u f q →
    ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ Banner.scale q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l d q t (r t)

theorem page {xs : List Node} (h : pageMix b u a w l d i j xs=true)
    (ok : FourthMotion.zone a w z₀ p (2*z₀) ∧ FourthMotion.zone (a-b) (w-u) (z₀-2) (p-f) (2*z₀-4) ∧
      v≤u ∧ v≤7)
    (hc : test a w z₀ p b u f 6 i j c xs && (if v=7 then test a w z₀ p b u f 7 i j c xs else true) = true) :
    Page b u f v a w z₀ p l d c := by
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',?_⟩
  intro q hq hv hn
  refine ⟨bdr u q i j xs,?_,fun t ht => bdr_mix ha'.positive (hv.trans ok.2.2.1) ht hc'⟩
  have he : test a w z₀ p b u f q i j c xs = true := by
    rw [Bool.and_eq_true] at hc
    rcases (show q=6 ∨ q=7 ∧ v=7 by have := ok.2.2.2;omega) with rfl|⟨rfl,rfl⟩
    · exact hc.1
    simpa using hc.2
  unfold test at he
  split at he
  · contradiction
  rename_i a ha
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (FourthMotion.sound ok.1 ok.2.1 hn) (Nat.zero_le _) (by omega) ha).trans
    (of_decide_eq_true he)

def agreementPay : Stipend := ⟨fun M => M*178315, fun _ => 0⟩

def steps (fund : Stipend) (mask : Bool) (b u a w z p f l d c g i j : ℕ) : List Bevel.Window → Bool
  | [] => decide (j≤ i)
  | y :: ys => decide (y.lower≤ i ∧ i≤y.upper ∧ (mask=true → y.trim=0)) && y.quad fund b u g a w z p (2*z) f l d c &&
    steps fund mask b u a w z p f l d c g (y.upper+1) j ys
def Reach (fund : Stipend) (mask : Bool) (b u a w z p f l d c g i j : ℕ) :=
  ∀ L, i≤L → L<j → ∃ x : Bevel.Window, x.quad fund b u g a w z p (2*z) f l d c=true ∧ x.lower≤L ∧ L≤x.upper ∧ (mask=true → x.trim=0)
variable {fund : Stipend}
theorem reach {mask : Bool} {xs : List Bevel.Window} (h : steps fund mask b u a w z₀ p f l d c g i j xs=true) :
    Reach fund mask b u a w z₀ p f l d c g i j := by
  intro L hl hr
  induction xs generalizing i with
  | nil => simp only [steps,decide_eq_true_eq] at h;omega
  | cons y ys ih =>
    simp only [steps,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hm : L≤y.upper
    · exact ⟨y,h.1.2,h.1.1.1.trans hl,hm,h.1.1.2.2⟩
    exact ih h.2 (by omega)

def Block (fund : Stipend) (b u a w z p f l d c i j : ℕ) :=
  ∀ L g, i≤L → L<j → g≤u → ∃ (t : ℕ) (x : Bevel.Window), x.quad fund b u t a w z p (2*z) f l d c=true ∧
    x.lower≤L ∧ L≤x.upper ∧ g≤t ∧ (t=g ∨ t=u ∧ x.trim=0)

theorem wide (h : Reach fund true b u a w z₀ p f l d c u i j) :
    Block fund b u a w z₀ p f l d c i j := by
  intro L g hl hr hg
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := h L hl hr
  exact ⟨u,x,hx,h₁,h₂,hg,.inr ⟨rfl,h₃ rfl⟩⟩
theorem narrow (h : ∀ g≤u,Reach fund false b u a w z₀ p f l d c g i j) :
    Block fund b u a w z₀ p f l d c i j := by
  intro L g hl hr hg
  obtain ⟨x,hx,h₁,h₂,_⟩ := h g hg L hl hr
  exact ⟨g,x,hx,h₁,h₂,le_rfl,.inl rfl⟩
theorem glue (ha : Block fund b u a w z₀ p f l d c i j) (hb : Block fund b u a w z₀ p f l d c j i') :
    Block fund b u a w z₀ p f l d c i i' := by
  intro L g hl hr hg
  rcases lt_or_ge L j with he|he
  · exact ha L g hl he hg
  exact hb L g he hr hg
end Hemlock
end Aster71.Swell
end
end Hemlock
end UnitHemlockPage

section UnitHemlockLane
section Hemlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}



open Bevel.Tilt Bevel.Tilt.Four
theorem hemlockTag (he : Clipped.endWeight H=2) (hi : Raw.index H≤7) : topTag H=4 := by
  have hu : topTag H ≤ 4 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Contact.ord x ≤ Raw.index H := le_sup (f:=Finsupp.weight Fin.val) hx
    rw [tag4_eq]
    rw [Contact.ord_eq] at ht
    omega
  have hl : Clipped.endWeight H ≤ topTag H / 2 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight tag4 x ≤ topTag H := le_sup (f:=Finsupp.weight tag4) hx
    rw [Clipped.tag_eq]
    rw [tag4_eq] at ht
    omega
  omega


theorem widthSix (P : MvPolynomial Coord E) (hh : P≠0) :
    3*Clipped.endWeight P≤Banner.width P := by
  obtain ⟨x,hx,he⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hh)
    (fun x => Finsupp.weight Clipped.tag x)
  have he' : endWeight P = Finsupp.weight Clipped.tag x := he
  have hw : Finsupp.weight Banner.scale x ≤ Banner.width P := Finset.le_sup hx
  rw [he',Clipped.tag_eq]
  change Banner.tail x ≤ Banner.width P at hw
  rw [Banner.tail_eq] at hw
  omega

def HemlockLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1032 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w z₀ p l d c v t, ∃ x : Bevel.Window,
    r=2 ∧ u≤7 ∧ 6≤q ∧ q≤v ∧ Hemlock.Page b u f v a w z₀ p l d c ∧
    x.quad Hemlock.empty b u t a w z₀ p (2*z₀) f l d c=true ∧
    x.lower≤L ∧ L≤x.upper ∧ g≤t ∧ (t=g ∨ t=u ∧ x.trim=0)) ∨
  (  (∃ a w z₀ l d c, (StreamCard b u r q a w z₀ l d c ∨
     (b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u) ∧ r≤1 ∧ Timber.StreamCard b u r q a w z₀ l d c) ∧
     FundsBF b u a w z₀ w r u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h)

def HemlockPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f → 3*r≤q →
    HemlockLane b u r f q (131071*b) ((b+u)*178324+1)

theorem HemlockLane.lift (t : ShoreLane b u r f q i j) : HemlockLane b u r f q i j :=
  fun h L g hh hd hl hr hg => .inr (t h L g hh hd hl hr hg)

theorem HemlockLane.card (hc : Hemlock.Page b u f v a w z₀ p l d c)
    (hx : Hemlock.Block Hemlock.empty b u a w z₀ p f l d c i j) (h : r=2 ∧ u≤7 ∧ 6≤q ∧ q≤v) :
    HemlockLane b u r f q i j := by
  intro h₀ L g hh hd hl hr hg
  obtain ⟨t,x,hm⟩ := hx L g hl hr hg
  exact .inl ⟨a,w,z₀,p,l,d,c,v,t,x,h.1,h.2.1,h.2.2.1,h.2.2.2,hc,hm⟩
theorem HemlockLane.join (p : HemlockLane b u r f q i j) (h : HemlockLane b u r f q j i') :
    HemlockLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltHemlock (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : HemlockPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132104 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hsix := widthSix _ hh.full.prime.ne_zero
  rw [base_top] at hsix
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 hsix D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (Nat.le_trans hL (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,p,l,d₀,c,v,t,x,hz,hu₇,h₆,hv,page,hwin,hlo,hhi,hg,he⟩|hchoose
  · have hpair : Bevel.topPair H = DoubleCut.topPair H := rfl
    have ht₄ := hemlockTag hz hu₇
    obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.quad_sound hwin τ.short hlo hhi hd'
    have hpay := Bevel.Window.licensed hguard hhi (h:=D.natDegree) (μ:=μ) (fun _ => Nat.zero_le _)
    let A : FourthMotion.FrameBounds := ⟨a,w,z₀,p,2*z₀⟩
    have hA : A.allows (toE H) := by
      unfold FourthMotion.FrameBounds.allows
      dsimp only [A]
      rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
      exact ⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
    have ho := FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
    change ∀ t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card ≤ _ at ho
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄] at ho
    obtain ⟨r,hc,hval⟩ := page.supply _ h₆ hv ho
    have charge : ∑ t ∈ range (w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
        (Banner.width (toE H)) t*r t ≤ c := by
      simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
        SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
      exact hc
    have hs' : topSlope H≤H.totalDegree+t := by omega
    have hs₁ : topSlope H = H.totalDegree+t ∨
        a-H.totalDegree+(w-Raw.index H)≤a+w-x.trim-(H.totalDegree+t) := by
      rcases he with he|⟨he,hz'⟩
      · exact .inl (by omega)
      have := plan.meter.size
      have := plan.meter.width
      exact .inr (by omega)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Tilt.Four.interpolateSliding hh.toAtom τ.positive
      hz hpair ht₄ hs' hs₁ (bdr:=r) (π:=S.swap l)
      (fun P hv => Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
    have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
      funext i
      simp [payAt,Sprig.supplement]
    rw [hoff] at hy
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (FourthMotion.ordinary hroof) page.toBasics (hval n hn) τ.short hstep
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoose with ⟨a,w,z₀,l,d₀,c,p|⟨hx',htop,p⟩,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have htop' : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans htop
    exact Timber.rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hx' htop' hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [Bevel.FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [Bevel.FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end
end Hemlock
end UnitHemlockLane

section UnitDuoTrace
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Bevel.Tilt Bevel.Tilt.Four
open FourthMotion in
theorem into_duo {R₀ L₀ : ℕ} {P : Labels k} (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hP : P ∈ Four.shelf k l a w z₀ p R₀ L₀) :
    Banner.project k φ P∈FourthMotion.roof φ l ⟨a,w,z₀,p,R₀⟩ (DoubleCut.rate 2) (w+1) := by
  obtain ⟨hd,hf⟩ := Four.in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply FourthMotion.mem_box.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨hv,hR,_⟩ := mem_filter.mp (Four.member.mp (hf i) _ hx)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR⟩,?_⟩
  have hw := (Hinge.inside.mp hv).2.1
  change DoubleCut.mark 2 x<w+1
  rw [DoubleCut.mark_eq,if_pos rfl]
  rw [ord_eq] at hw
  omega


theorem Trace.aspen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hw : endWeight H=2)
    (hu : 6≤wt ∧ wt≤7) (hb : sz≤17)
    (hplus : Affine.extraIncome sz wt < (hits fam jets H).card)
    (hfast : m≠0 → 8≤sz ∧ (wt=7 → bw=7 ∨ tp=3 ∧ Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1))
    (hwt : tp=2 → bw=6)
    (payment : award T sz alt (131071+D.natDegree) μ)
    (firm : Affine.Firm m sz wt tp bw a w z₀ p l d c)
    (walk : Grove T sz wt a w z₀ p 2 tp l d c i j) (hi : i≤alt) (hj : alt<j) :
    False := by
  obtain ⟨hs,ht⟩ := slope_range H
  obtain ⟨t,⟨x,α⟩,hlo,hhi,he,hwin⟩ := walk (topSlope H-sz) (by omega) _ hi hj
  simp only [Slip.test,if_neg (by decide : ¬(2:ℕ)=1)] at hwin
  dsimp only at hlo hhi he
  have hd := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.swing_sound hwin τ.short hlo hhi hd
  have hpay := Bevel.Window.grantedStream hguard hhi τ.short hd payment
  obtain ⟨L,hL,hAL,φ,hφ,hf⟩ := field hh.full.prime
  obtain ⟨table⟩ := g.table
  obtain ⟨σ,B,δ',hmode,hB,hcard,hpath⟩ := Affine.onStage g hh table hw hu hb hplus hfast hφ hf
  have page := firm σ hmode
  have ht₄ := hemlockTag hw hu.2
  let A : FourthMotion.FrameBounds := ⟨a,w,z₀,p,2*z₀⟩
  have hA : A.allows (toE H) := by
    unfold FourthMotion.FrameBounds.allows
    dsimp only [A]
    rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hw,ht₄]
    exact ⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
  have hdeg : weightedTotalDegree (Affine.scaleV tp) (toE H)=Affine.shiftV tp bw := by
    unfold Affine.scaleV Affine.shiftV
    by_cases h : tp=2
    · rw [if_pos h,if_pos h,SlopeTrim.span_two,SlopeTrim.base_pair,h]
    rw [if_neg h,if_neg h]
    rfl
  have ho : Affine.orderV sz wt tp bw a w z₀ p := by
    have hr := FourthMotion.row_order (ω:=Affine.scaleV tp) hφ (base_ne hh.prime.ne_zero) hA
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hw,ht₄,hdeg] at hr
    exact hr
  obtain ⟨r,hc,hval⟩ := page.supply ho
  have charge : ∑ t ∈ range (w+1),FourthMotion.increment A (A.residual (toE H)) (Affine.scaleV tp)
      (weightedTotalDegree (Affine.scaleV tp) (toE H)) t*r t ≤ c := by
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hw,ht₄,hdeg]
    exact hc
  have hs' : topSlope H≤sz+t := by omega
  have hs₁ : topSlope H = sz+t ∨ a-sz+(w-wt)≤a+w-x.trim-(sz+t) := by
    rcases he with he|⟨he,hz'⟩
    · exact .inl (by omega)
    have := plan.meter.size
    have := plan.meter.width
    exact .inr (by omega)
  have home : ∀ P∈Four.shelf k l a w z₀ p (2*z₀) (a+w-x.trim),
      Banner.project k φ P∈FourthMotion.roof φ l A (Affine.scaleV tp) (w+1) := by
    intro P hP
    unfold Affine.scaleV
    split
    · exact into_duo φ hP
    exact FourthMotion.into_roof φ hP
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Tilt.Four.interpolateFlight hh.toAtom τ.positive
    hw rfl ht₄ hs' hs₁ (bdr:=r) (π:=S.swap l)
    (fun P hv => Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan home charge
  have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  have hW : tp=2 → DoubleCut.spanIndex 2 (toE H)=4 ∧ bw=6 := by
    intro h
    refine ⟨?_,hwt h⟩
    rw [DoubleCut.spanIndex,SlopeTrim.span_two,SlopeTrim.base_pair,h]
  have sub := hh.full.restrict hB (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
  apply Affine.rejectDuo sub table hcard hh.band (hh.toAtom.short g.seed) hpath hφ hf
    ρ h₀ hroof hW page.toBasics (hval n hn) τ.short hstep
  intro z hz i j h₁ h₂
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  exact τ.further hh (by omega) hμ hφ hallow hy (mem_filter.mpr ⟨hB hz',hr⟩) h₁ h₂

end Aster71.Swell
end
end
end UnitDuoTrace

section UnitCedarPage
section Hemlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


namespace Cedar
open Hemlock
structure Page (b u f v a w z p l d c : ℕ) : Prop extends Basics b u a w l d where
  supply : ∀ q, 6≤q → q≤v → clearAt a w z p b u f q →
    ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ Banner.scale q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l d q t (r t)

theorem page {xs : List Node} (h : pageMix b u a w l d i j xs=true)
    (ok : FourthMotion.zone a w z₀ p (2*z₀) ∧ FourthMotion.zone (a-b) (w-u) (z₀-2) (p-f) (2*z₀-4) ∧
      v≤u ∧ v≤7)
    (hc : test a w z₀ p b u f 6 i j c xs && (if v=7 then test a w z₀ p b u f 7 i j c xs else true) = true) :
    Page b u f v a w z₀ p l d c := by
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',?_⟩
  intro q hq hv hn
  refine ⟨bdr u q i j xs,?_,fun t ht => bdr_mix ha'.positive (hv.trans ok.2.2.1) ht hc'⟩
  have he : test a w z₀ p b u f q i j c xs = true := by
    rw [Bool.and_eq_true] at hc
    rcases (show q=6 ∨ q=7 ∧ v=7 by have := ok.2.2.2;omega) with rfl|⟨rfl,rfl⟩
    · exact hc.1
    simpa using hc.2
  unfold test at he
  split at he
  · contradiction
  rename_i a ha
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (FourthMotion.sound ok.1 ok.2.1 hn) (Nat.zero_le _) (by omega) ha).trans
    (of_decide_eq_true he)

end Cedar
end Aster71.Swell
end
end Hemlock
end UnitCedarPage
