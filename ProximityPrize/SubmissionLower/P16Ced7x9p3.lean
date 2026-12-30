import ProximityPrize.SubmissionLower.P16GapRoll
import ProximityPrize.SubmissionLower.P16RillLane
set_option Elab.async false
set_option linter.all false

section
section UnitLinearMotion107
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.SlopeTrim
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
end Pine71.SlopeTrim
end
end UnitLinearMotion107

section UnitGuard107
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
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
    (hd : d≤1030) (he : e≤m)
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


end Pine71.Swell
end
noncomputable section
namespace Pine71.Swell.Affine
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
    (hd : d≤1030) (he : e≤m)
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


end Pine71.Swell.Affine
end
end UnitGuard107

section UnitPrice107
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pine71.Step14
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

end Pine71.Step14
end
end UnitPrice107

section UnitBand107
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Pine71.Step14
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
end Pine71.Step14
end UnitBand107

section UnitHemlockPage
section Hemlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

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

def steps (mask : Bool) (b u a w z p f l d c g i j : ℕ) : List Bevel.Window → Bool
  | [] => decide (j≤ i)
  | y :: ys => decide (y.lower≤ i ∧ i≤y.upper ∧ (mask=true → y.trim=0)) && y.quad empty b u g a w z p (2*z) f l d c &&
    steps mask b u a w z p f l d c g (y.upper+1) j ys
def Reach (mask : Bool) (b u a w z p f l d c g i j : ℕ) :=
  ∀ L, i≤L → L<j → ∃ x : Bevel.Window, x.quad empty b u g a w z p (2*z) f l d c=true ∧ x.lower≤L ∧ L≤x.upper ∧ (mask=true → x.trim=0)
theorem reach {mask : Bool} {xs : List Bevel.Window} (h : steps mask b u a w z₀ p f l d c g i j xs=true) :
    Reach mask b u a w z₀ p f l d c g i j := by
  intro L hl hr
  induction xs generalizing i with
  | nil => simp only [steps,decide_eq_true_eq] at h;omega
  | cons y ys ih =>
    simp only [steps,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hm : L≤y.upper
    · exact ⟨y,h.1.2,h.1.1.1.trans hl,hm,h.1.1.2.2⟩
    exact ih h.2 (by omega)

def Block (b u a w z p f l d c i j : ℕ) :=
  ∀ L g, i≤L → L<j → g≤u → ∃ (t : ℕ) (x : Bevel.Window), x.quad empty b u t a w z p (2*z) f l d c=true ∧
    x.lower≤L ∧ L≤x.upper ∧ g≤t ∧ (t=g ∨ t=u ∧ x.trim=0)

theorem wide (h : Reach true b u a w z₀ p f l d c u i j) :
    Block b u a w z₀ p f l d c i j := by
  intro L g hl hr hg
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := h L hl hr
  exact ⟨u,x,hx,h₁,h₂,hg,.inr ⟨rfl,h₃ rfl⟩⟩
theorem narrow (h : ∀ g≤u,Reach false b u a w z₀ p f l d c g i j) :
    Block b u a w z₀ p f l d c i j := by
  intro L g hl hr hg
  obtain ⟨x,hx,h₁,h₂,_⟩ := h g hg L hl hr
  exact ⟨g,x,hx,h₁,h₂,le_rfl,.inl rfl⟩
theorem glue (ha : Block b u a w z₀ p f l d c i j) (hb : Block b u a w z₀ p f l d c j i') :
    Block b u a w z₀ p f l d c i i' := by
  intro L g hl hr hg
  rcases lt_or_ge L j with he|he
  · exact ha L g hl he hg
  exact hb L g he hr hg
end Hemlock
end Pine71.Swell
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
namespace Pine71.Swell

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
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
    (hx : Hemlock.Block b u a w z₀ p f l d c i j) (h : r=2 ∧ u≤7 ∧ 6≤q ∧ q≤v) :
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
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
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

end Pine71.Swell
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
namespace Pine71.Swell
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

end Pine71.Swell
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
namespace Pine71.Swell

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
end Pine71.Swell
end
end Hemlock
end UnitCedarPage
end

section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 96000
namespace Pine71.Swell.Hemlock
open Tests
theorem sheetCed7x9p3k0 : Cedar.Page 9 7 3 7 365000 133334 32527 59115 2450708 5363 208504849578967759268382 :=
  Cedar.page (i:=3609) (j:=28913965) (xs:=[⟨6126,29527732⟩,⟨9484,31124230⟩,⟨12841,33045205⟩,⟨17319,35890305⟩,⟨17472,35992320⟩,⟨20427,36379856⟩,⟨24573,38011230⟩,⟨28718,40413108⟩,⟨34245,44328464⟩,⟨38390,47605306⟩,⟨43917,52270033⟩,⟨49444,57167439⟩,⟨56815,63942234⟩,⟨67178,73773146⟩,⟨73100,79499281⟩,⟨80996,87219702⟩,⟨94814,100896718⟩,⟨102710,108779615⟩,⟨113238,119344619⟩,⟨119283,125433201⟩,⟨155556,162754330⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k0_0 : Reach false 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 0 1179639 1250080 :=
  reach (xs:=[⟨1179639,1191700,44005,307329,5618,281275889713989950827,0,0,0,0⟩,⟨1191701,1242781,33334,308186,5514,285009700168909250713,0,0,0,0⟩,⟨1242782,1250079,33334,307961,5452,285485131605090005227,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k0_1 : Reach false 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 1 1179639 1250080 :=
  reach (xs:=[⟨1179639,1198610,44005,307526,5615,281794678179738535473,0,0,0,0⟩,⟨1198611,1243645,33334,308177,5509,285085236968513711966,0,0,0,0⟩,⟨1243646,1250079,33334,307947,5450,285501688198780431467,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k0_2 : Reach false 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 2 1179639 1250080 :=
  reach (xs:=[⟨1179639,1223391,44005,307651,5523,283561079512441230321,0,0,0,0⟩,⟨1223392,1250079,44505,307983,5455,285386948043808879551,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k0_3 : Reach false 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 3 1179639 1250080 :=
  reach (xs:=[⟨1179639,1250079,44505,308383,5510,285451408173799894079,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k0_4 : Reach false 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 4 1179639 1250080 :=
  reach (xs:=[⟨1179639,1250079,44505,308296,5498,285474960172548170021,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k0_5 : Reach false 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 5 1179639 1250080 :=
  reach (xs:=[⟨1179639,1250079,44505,308208,5486,285496228148939409645,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k0_6 : Reach false 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 6 1179639 1250080 :=
  reach (xs:=[⟨1179639,1250079,44505,308121,5474,285519762706735091872,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k0_7 : Reach false 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 7 1179639 1250080 :=
  reach (xs:=[⟨1179639,1250079,44505,308034,5462,285543291471793242207,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k0 : Block 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 1179639 1250080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k0_0
  · exact rCed7x9p3k0_1
  · exact rCed7x9p3k0_2
  · exact rCed7x9p3k0_3
  · exact rCed7x9p3k0_4
  · exact rCed7x9p3k0_5
  · exact rCed7x9p3k0_6
  · exact rCed7x9p3k0_7
theorem passCed7x9p3k0 : Block 9 7 365000 133334 32527 59115 3 2450708 5363 208504849578967759268382 1179639 1250080 := bCed7x9p3k0
theorem sheetCed7x9p3k1 : Cedar.Page 9 7 3 7 365000 134414 33105 58610 2438869 5425 213484370682900918488315 :=
  Cedar.page (i:=3608) (j:=28904679) (xs:=[⟨6125,29518636⟩,⟨9481,31114288⟩,⟨12837,33034717⟩,⟨17313,35878563⟩,⟨17467,35982020⟩,⟨20450,36376068⟩,⟨24633,38033319⟩,⟨28816,40469591⟩,⟨34395,44437068⟩,⟨38578,47753970⟩,⟨44156,52473208⟩,⟨49733,57424534⟩,⟨57171,64271449⟩,⟨67629,74204064⟩,⟨73605,79987775⟩,⟨81573,87784678⟩,⟨95517,101594870⟩,⟨103485,109553556⟩,⟨114111,120221342⟩,⟨120211,126367544⟩,⟨156816,164020819⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k1_0 : Reach false 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 0 1250080 1311080 :=
  reach (xs:=[⟨1250080,1280579,43156,309408,5521,292303755342844274528,0,0,0,0⟩,⟨1280580,1307266,42856,310257,5524,294229717882207139114,0,0,0,0⟩,⟨1307267,1311079,43356,310383,5525,294496934647156513155,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k1_1 : Reach false 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 1 1250080 1311080 :=
  reach (xs:=[⟨1250080,1288204,43156,309629,5519,292879880960072307278,0,0,0,0⟩,⟨1288205,1311079,43356,310352,5521,294523930948317385020,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k1_2 : Reach false 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 2 1250080 1311080 :=
  reach (xs:=[⟨1250080,1295829,43356,309842,5516,293452459306809836850,0,0,0,0⟩,⟨1295830,1311079,43356,310329,5518,294551594448897733781,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k1_3 : Reach false 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 3 1250080 1311080 :=
  reach (xs:=[⟨1250080,1311079,42356,310306,5515,294593958057122815044,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k1_4 : Reach false 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 4 1250080 1311080 :=
  reach (xs:=[⟨1250080,1311079,43356,310276,5511,294609159928389656856,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k1_5 : Reach false 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 5 1250080 1311080 :=
  reach (xs:=[⟨1250080,1311079,43356,310253,5508,294637036205484963762,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k1_6 : Reach false 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 6 1250080 1311080 :=
  reach (xs:=[⟨1250080,1311079,43356,310230,5505,294665506405973771301,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k1_7 : Reach false 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 7 1250080 1311080 :=
  reach (xs:=[⟨1250080,1311079,43356,310200,5501,294694432640603910073,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k1 : Block 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 1250080 1311080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k1_0
  · exact rCed7x9p3k1_1
  · exact rCed7x9p3k1_2
  · exact rCed7x9p3k1_3
  · exact rCed7x9p3k1_4
  · exact rCed7x9p3k1_5
  · exact rCed7x9p3k1_6
  · exact rCed7x9p3k1_7
theorem passCed7x9p3k1 : Block 9 7 365000 134414 33105 58610 3 2438869 5425 213484370682900918488315 1250080 1311080 := bCed7x9p3k1
theorem sheetCed7x9p3k2 : Cedar.Page 9 7 3 7 365000 135494 32913 60268 2438869 5440 217494120808464760674722 :=
  Cedar.page (i:=3616) (j:=28965433) (xs:=[⟨6138,29580733⟩,⟨9502,31180272⟩,⟨12865,33104788⟩,⟨17350,35954414⟩,⟨17503,36056180⟩,⟨20514,36458153⟩,⟨24734,38138224⟩,⟨28954,40604982⟩,⟨34581,44617448⟩,⟨38800,47969912⟩,⟨44427,52738616⟩,⟨50054,57741074⟩,⟨57557,64655236⟩,⟨68106,74682406⟩,⟨74134,80520199⟩,⟨82173,88390843⟩,⟨96240,102328799⟩,⟨104278,110360150⟩,⟨114996,121123410⟩,⟨121150,127325579⟩,⟨158076,165321961⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k2_0 : Reach false 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 0 1311080 1372080 :=
  reach (xs:=[⟨1311080,1345391,40406,311532,5536,300602174148649874514,0,0,0,0⟩,⟨1345392,1362071,40906,312066,5538,301824537528389284722,0,0,0,0⟩,⟨1362072,1370828,40406,312346,5539,302480924081257970651,0,0,0,0⟩,⟨1370829,1372079,40906,312384,5539,302562443829165387357,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k2_1 : Reach false 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 1 1311080 1372080 :=
  reach (xs:=[⟨1311080,1345391,40906,311508,5533,300618466953436818646,0,0,0,0⟩,⟨1345392,1362071,40906,312042,5535,301850095253558316162,0,0,0,0⟩,⟨1362072,1372079,38906,312361,5536,302624564587236392777,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k2_2 : Reach false 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 2 1311080 1372080 :=
  reach (xs:=[⟨1311080,1349204,40406,311603,5530,300933227682632160822,0,0,0,0⟩,⟨1349205,1366360,40406,312151,5532,302199746124461785823,0,0,0,0⟩,⟨1366361,1372079,40906,312329,5532,302616750493889871951,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k2_3 : Reach false 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 3 1311080 1372080 :=
  reach (xs:=[⟨1311080,1349204,40906,311580,5527,300953654191555166076,0,0,0,0⟩,⟨1349205,1366360,40906,312127,5529,302218233863349252828,0,0,0,0⟩,⟨1366361,1372079,40906,312305,5529,302642713564531251207,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k2_4 : Reach false 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 4 1311080 1372080 :=
  reach (xs:=[⟨1311080,1349204,40906,311556,5524,300979058848430560445,0,0,0,0⟩,⟨1349205,1359212,40906,311882,5526,301719508565060278956,0,0,0,0⟩,⟨1359213,1369219,40906,312192,5526,302456268056892244191,0,0,0,0⟩,⟨1369220,1372079,40906,312281,5526,302668679248992286295,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k2_5 : Reach false 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 5 1311080 1372080 :=
  reach (xs:=[⟨1311080,1356829,41906,311769,5521,301557958275106831387,0,0,0,0⟩,⟨1356830,1372079,41906,312257,5523,302683988246869107383,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k2_6 : Reach false 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 6 1311080 1372080 :=
  reach (xs:=[⟨1311080,1356829,40906,311745,5518,301593784234930302762,0,0,0,0⟩,⟨1356830,1372079,40906,312225,5519,302720613231931371081,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k2_7 : Reach false 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 7 1311080 1372080 :=
  reach (xs:=[⟨1311080,1364454,41406,311965,5516,302179398437723901140,0,0,0,0⟩,⟨1364455,1372079,40906,312201,5516,302746581530409420779,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k2 : Block 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 1311080 1372080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k2_0
  · exact rCed7x9p3k2_1
  · exact rCed7x9p3k2_2
  · exact rCed7x9p3k2_3
  · exact rCed7x9p3k2_4
  · exact rCed7x9p3k2_5
  · exact rCed7x9p3k2_6
  · exact rCed7x9p3k2_7
theorem passCed7x9p3k2 : Block 9 7 365000 135494 32913 60268 3 2438869 5440 217494120808464760674722 1311080 1372080 := bCed7x9p3k2
theorem sheetCed7x9p3k3 : Cedar.Page 9 7 3 7 365000 136574 32927 60666 2438869 5307 221321344150492701616728 :=
  Cedar.page (i:=3625) (j:=29026058) (xs:=[⟨6152,29643102⟩,⟨9522,31245607⟩,⟨12892,33174144⟩,⟨17386,36029493⟩,⟨17540,36132400⟩,⟨20578,36540134⟩,⟨24835,38243120⟩,⟨29091,40739783⟩,⟨34767,44797947⟩,⟨39023,48186822⟩,⟨44699,53005064⟩,⟨50375,58057795⟩,⟨57943,65039208⟩,⟨68584,75161894⟩,⟨74665,81054749⟩,⟨82773,88997180⟩,⟨96962,103061892⟩,⟨105070,111165896⟩,⟨115881,122025624⟩,⟨122088,128342953⟩,⟨159336,166694097⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def compact : Bevel.Stipend := ⟨fun M => M*178315,fun _ => 0⟩
def book (T : Bevel.Stipend) (c g : ℕ) : ℕ → List Bevel.Window → Bool
  | i, [] => decide (1433080 ≤ i)
  | i, y::ys => decide (y.lower ≤ i ∧ i ≤ y.upper) &&
      y.quad T 9 7 g 365000 136574 32927 60666 (2*32927) 3 2438869 5307 c &&
      book T c g (y.upper+1) ys

def Found (T : Bevel.Stipend) (c g : ℕ) :=
  ∀ L, 1372080≤L → L<1433080 → ∃ x : Bevel.Window,
    x.quad T 9 7 g 365000 136574 32927 60666 (2*32927) 3 2438869 5307 c=true ∧ x.lower≤L ∧ L≤x.upper

theorem booked {T : Bevel.Stipend} {c g : ℕ} {xs : List Bevel.Window}
    (h : book T c g 1372080 xs=true) : Found T c g := by
  intro L hl hr
  generalize (1372080 : ℕ)=i at h hl
  induction xs generalizing i with
  | nil => simp only [book,decide_eq_true_eq] at h;omega
  | cons y ys ih =>
    simp only [book,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hm : L≤y.upper
    · exact ⟨y,h.1.2,h.1.1.1.trans hl,hm⟩
    apply ih (y.upper+1) <;> first | exact h.2 | omega

private theorem fixedPath : Affine.pageMix ((30,0,false),false) 9 7 365000 136574 2438869 5307 3625 26727556 [⟨6152,27482704⟩,⟨9522,29171211⟩,⟨12892,31161266⟩,⟨16144,33256640⟩,⟨17386,33322051⟩,⟨20578,34170997⟩,⟨24835,36289402⟩,⟨29091,39078915⟩,⟨34767,43414640⟩,⟨39023,46957810⟩,⟨44699,51935308⟩,⟨50375,57110783⟩,⟨57943,64217838⟩,⟨68584,74469613⟩,⟨74665,80419498⟩,⟨82773,88424781⟩,⟨96962,102573942⟩,⟨105070,110715873⟩,⟨115881,121617851⟩,⟨122088,127939936⟩,⟨159336,166295165⟩]=true := by decide +kernel

theorem fixedVoucher (q : ℕ) (hl : 6≤q) (hr : q≤7) :
    Affine.Voucher ((30,0,false),false) 9 7 3 q 365000 136574 32927 60666 2438869 5307 217000300481704595156553 := by
  interval_cases q
  · apply Affine.voucher (v:=7) fixedPath
    · unfold FourthMotion.zone; decide +kernel
    decide +kernel
  · apply Affine.voucher (v:=7) fixedPath
    · unfold FourthMotion.zone; decide +kernel
    decide +kernel

private theorem foundMarked0 : Found empty 217000300481704595156553 0 :=
  booked (xs:=[⟨1372080,1387329,38000,312544,5500,307423221314153708828,0,0,0,0⟩,⟨1387330,1402579,37000,312137,5392,308554498785136595122,0,0,0,0⟩,⟨1402580,1417829,38000,312582,5390,309667903790978829294,0,0,0,0⟩,⟨1417830,1433079,38000,313043,5390,310792514520790667196,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMarked1 : Found empty 217000300481704595156553 1 :=
  booked (xs:=[⟨1372080,1387329,37000,312544,5500,307461917507151644121,0,0,0,0⟩,⟨1387330,1402579,37000,312137,5392,308572165506223728292,0,0,0,0⟩,⟨1402580,1417829,38000,312582,5390,309687046047420246494,0,0,0,0⟩,⟨1417830,1433079,39500,313043,5390,310790839855924444846,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMarked2 : Found empty 217000300481704595156553 2 :=
  booked (xs:=[⟨1372080,1387329,38000,312906,5545,307476325920957617779,0,0,0,0⟩,⟨1387330,1402579,38000,312137,5392,308578291852904256058,0,0,0,0⟩,⟨1402580,1417829,38000,312582,5390,309706190383580976379,0,0,0,0⟩,⟨1417830,1433079,39500,313043,5390,310812105228003412996,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMarked3 : Found empty 217000300481704595156553 3 :=
  booked (xs:=[⟨1372080,1379704,39500,311909,5450,306908178428263526157,0,0,0,0⟩,⟨1379705,1387329,41000,311659,5390,307444309657202106682,0,0,0,0⟩,⟨1387330,1394954,41000,311890,5390,308003479188161243593,0,0,0,0⟩,⟨1394955,1402579,41000,312121,5390,308565559435292651051,0,0,0,0⟩,⟨1402580,1417829,39500,312582,5390,309707640245861268764,0,0,0,0⟩,⟨1417830,1433079,41000,313043,5390,310814242105488057846,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMarked4 : Found empty 217000300481704595156553 4 :=
  booked (xs:=[⟨1372080,1379704,41000,312309,5500,306915942190570039549,0,0,0,0⟩,⟨1379705,1387329,41000,311659,5390,307472486022604739410,0,0,0,0⟩,⟨1387330,1394954,41000,311890,5390,308031974476561047933,0,0,0,0⟩,⟨1394955,1402579,41000,312121,5390,308591993002710320139,0,0,0,0⟩,⟨1402580,1417829,41000,312582,5390,309711316086657263554,0,0,0,0⟩,⟨1417830,1433079,41000,313043,5390,310837248513957477446,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMarked5 : Found empty 217000300481704595156553 5 :=
  booked (xs:=[⟨1372080,1387329,44500,312906,5545,307476101394970865304,0,0,0,0⟩,⟨1387330,1394954,41000,311890,5390,308060474604658050173,0,0,0,0⟩,⟨1394955,1402579,41000,312121,5390,308620816848708246987,0,0,0,0⟩,⟨1402580,1417829,41000,312582,5390,309740659333078858708,0,0,0,0⟩,⟨1417830,1433079,41000,313043,5390,310862585246383923854,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMarked6 : Found empty 217000300481704595156553 6 :=
  booked (xs:=[⟨1372080,1387329,46500,312142,5450,307476903474720369259,0,0,0,0⟩,⟨1387330,1402579,44500,312121,5390,308612713915388232023,0,0,0,0⟩,⟨1402580,1417829,41000,312582,5390,309770141728293952958,0,0,0,0⟩,⟨1417830,1433079,41000,313043,5390,310892731030598128604,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMarked7 : Found empty 217000300481704595156553 7 :=
  booked (xs:=[⟨1372080,1387329,46500,311659,5390,307506275860603314454,0,0,0,0⟩,⟨1387330,1402579,43000,312121,5390,308660871072362526059,0,0,0,0⟩,⟨1402580,1417829,41000,312582,5390,309799626998789672958,0,0,0,0⟩,⟨1417830,1433079,41000,313043,5390,310922876866505604854,0,0,0,0⟩]) (by decide +kernel)
theorem foundMarked (g : ℕ) (hg : g≤7) : Found empty 217000300481704595156553 g := by
  interval_cases g
  · exact foundMarked0
  · exact foundMarked1
  · exact foundMarked2
  · exact foundMarked3
  · exact foundMarked4
  · exact foundMarked5
  · exact foundMarked6
  · exact foundMarked7
private theorem foundMiss0 : Found compact 221321344150492701616728 0 :=
  booked (xs:=[⟨1372080,1387329,41000,311659,5390,307312613202134455624,8,435598929540826130,65122824278390948,0⟩,⟨1387330,1402579,39500,312121,5390,308483206077853436514,8,438606688562365457,40056925700651517,0⟩,⟨1402580,1417829,37000,312582,5390,309667672672602137788,8,437322732165636502,14498794041639506,0⟩,⟨1417830,1425454,39500,312812,5390,310204157615490222972,8,453578927693809614,1844463870703128,0⟩,⟨1425455,1433079,39500,313043,5390,310769574483845476696,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMiss1 : Found compact 221321344150492701616728 1 :=
  booked (xs:=[⟨1372080,1387329,41000,311659,5390,307336176232484340270,8,421105203072102341,62955986074824382,0⟩,⟨1387330,1402579,41000,312121,5390,308482345887837588660,8,431028363324120573,39364814935084421,0⟩,⟨1402580,1417829,38000,312582,5390,309672805591203083123,8,429530566631236323,14240456217163371,0⟩,⟨1417830,1433079,37000,313059,5392,310820755900228139636,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMiss2 : Found compact 221321344150492701616728 2 :=
  booked (xs:=[⟨1372080,1387329,41000,311659,5390,307359739333564898057,8,406611003494206048,60789077140584675,0⟩,⟨1387330,1402579,41000,312121,5390,308505605260583362166,8,416397991784356096,38028657231556965,0⟩,⟨1402580,1417829,38000,312582,5390,309692354393053680759,8,417330790563500528,13835990527295620,0⟩,⟨1417830,1433079,37000,313059,5392,310839342801652881511,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMiss3 : Found compact 221321344150492701616728 3 :=
  booked (xs:=[⟨1372080,1387329,41000,311659,5390,307385331419041466767,8,394498514056359624,58978238160639915,0⟩,⟨1387330,1402579,41000,312121,5390,308528867035339774605,8,401766529938049507,36692399952876446,0⟩,⟨1402580,1417829,39500,312582,5390,309694109483505258697,8,408124285704050519,13530762356010067,0⟩,⟨1417830,1433079,37000,313059,5392,310857931737378820911,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMiss4 : Found compact 221321344150492701616728 4 :=
  booked (xs:=[⟨1372080,1387329,41000,311659,5390,307414661615971595787,8,386780670369186852,57824406633143623,0⟩,⟨1387330,1402579,41000,312121,5390,308556225197976819277,8,391642596552309845,35767804733500862,0⟩,⟨1402580,1417829,41000,312582,5390,309698164990345097713,8,396672533846093934,13151096312165841,0⟩,⟨1417830,1425454,41000,312812,5390,310271166052594873927,8,401448133468305397,1632475701435903,0⟩,⟨1425455,1433079,41000,313043,5390,310837248513957477446,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMiss5 : Found compact 221321344150492701616728 5 :=
  booked (xs:=[⟨1372080,1387329,41000,311659,5390,307443992312905490487,8,379059482215500080,56670075101881651,0⟩,⟨1387330,1402579,41000,312121,5390,308585755650502392663,8,383905548743806693,35061198205854324,0⟩,⟨1402580,1417829,41000,312582,5390,309727769424157380244,8,388794417709360338,12889908921478464,0⟩,⟨1417830,1425454,41000,312812,5390,310298556574683681236,8,391245570127728014,1590987311386711,0⟩,⟨1425455,1433079,41000,313043,5390,310862585246383923854,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMiss6 : Found compact 221321344150492701616728 6 :=
  booked (xs:=[⟨1372080,1387329,41000,311659,5390,307473325444237462297,8,371340600494476363,55516088386455624,0⟩,⟨1387330,1402579,41000,312121,5390,308615288719452868076,8,376170806380926229,34354802229178447,0⟩,⟨1402580,1417829,41000,312582,5390,309757508507589033658,8,381052008798799338,12633220704919300,0⟩,⟨1417830,1433079,43000,313043,5390,310871536469807465108,0,0,0,0⟩]) (by decide +kernel)
private theorem foundMiss7 : Found compact 221321344150492701616728 7 :=
  booked (xs:=[⟨1372080,1402579,46500,312121,5390,308593550938139418771,8,364969134445874629,33331779662203538,0⟩,⟨1402580,1417829,43000,312582,5390,309769436281521913846,8,370862661632413174,12295407837857448,0⟩,⟨1417830,1433079,43000,313043,5390,310904720782277471858,0,0,0,0⟩]) (by decide +kernel)
theorem foundMiss (g : ℕ) (hg : g≤7) : Found compact 221321344150492701616728 g := by
  interval_cases g
  · exact foundMiss0
  · exact foundMiss1
  · exact foundMiss2
  · exact foundMiss3
  · exact foundMiss4
  · exact foundMiss5
  · exact foundMiss6
  · exact foundMiss7

theorem sheetCed7x9p3k4 : Cedar.Page 9 7 3 7 365000 137774 33610 61166 2450708 5376 228441288955370282000905 :=
  Cedar.page (i:=3642) (j:=29164045) (xs:=[⟨6181,29783923⟩,⟨9567,31393999⟩,⟨12953,33331674⟩,⟨17469,36201001⟩,⟨17623,36303380⟩,⟨20691,36717912⟩,⟨24987,38442232⟩,⟨29283,40968529⟩,⟨35011,45071348⟩,⟨39307,48496916⟩,⟨45035,53364816⟩,⟨50763,58468429⟩,⟨58402,65520372⟩,⟨69142,75742773⟩,⟨75279,81692453⟩,⟨83463,89712235⟩,⟨97783,103910831⟩,⟨105966,112091658⟩,⟨116878,123054949⟩,⟨123143,129420049⟩,⟨160736,168126750⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k4_0 : Reach false 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 0 1433080 1494080 :=
  reach (xs:=[⟨1433080,1455954,38952,314392,5468,318988524481394346143,0,0,0,0⟩,⟨1455955,1479782,38952,315148,5471,320810930272903501467,0,0,0,0⟩,⟨1479783,1494079,38952,315604,5473,321908707329908607960,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k4_1 : Reach false 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 1 1433080 1494080 :=
  reach (xs:=[⟨1433080,1455954,37952,314366,5465,319029991424474726365,0,0,0,0⟩,⟨1455955,1479782,38452,315123,5468,320847424945109313690,0,0,0,0⟩,⟨1479783,1494079,38952,315578,5470,321935393927446737117,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k4_2 : Reach false 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 2 1433080 1494080 :=
  reach (xs:=[⟨1433080,1454047,38752,314283,5462,318898927833098784857,0,0,0,0⟩,⟨1454048,1476565,38752,314998,5465,320620525492268211381,0,0,0,0⟩,⟨1476566,1494079,38952,315561,5468,321962677239906168106,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k4_3 : Reach false 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 3 1433080 1494080 :=
  reach (xs:=[⟨1433080,1452141,38952,314199,5459,318776322450596754789,0,0,0,0⟩,⟨1452142,1473110,38952,314867,5462,320380490048157252837,0,0,0,0⟩,⟨1473111,1494079,38452,315535,5465,321995730832486428233,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k4_4 : Reach false 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 4 1433080 1494080 :=
  reach (xs:=[⟨1433080,1442610,38952,313891,5457,318078701535813950973,0,0,0,0⟩,⟨1442611,1452141,38952,314182,5457,318802660223009983960,0,0,0,0⟩,⟨1452142,1462626,38952,314520,5459,319604715604656131050,0,0,0,0⟩,⟨1462627,1473110,38952,314841,5459,320406397486725818518,0,0,0,0⟩,⟨1473111,1491458,38952,315429,5462,321814432517272607500,0,0,0,0⟩,⟨1491459,1494079,38952,315509,5462,322015478495703278830,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k4_5 : Reach false 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 5 1433080 1494080 :=
  reach (xs:=[⟨1433080,1450235,41952,314099,5454,318650328398714159728,0,0,0,0⟩,⟨1450236,1459826,38952,314409,5456,319417529375281020083,0,0,0,0⟩,⟨1459827,1469416,38952,314703,5456,320151448516013938860,0,0,0,0⟩,⟨1469417,1487913,39452,315294,5459,321561970168508716353,0,0,0,0⟩,⟨1487914,1494079,38952,315492,5460,322042910657475800150,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k4_6 : Reach false 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 6 1433080 1494080 :=
  reach (xs:=[⟨1433080,1448329,39952,314015,5451,318555555014138537053,0,0,0,0⟩,⟨1448330,1465485,39952,314557,5453,319866900763543854099,0,0,0,0⟩,⟨1465486,1483356,40952,315121,5455,321226347645592578367,0,0,0,0⟩,⟨1483357,1494079,38952,315466,5457,322068886394395343282,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k4_7 : Reach false 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 7 1433080 1494080 :=
  reach (xs:=[⟨1433080,1446422,39952,313932,5448,318439383136005987518,0,0,0,0⟩,⟨1446423,1461315,39452,314404,5450,319580310838854888388,0,0,0,0⟩,⟨1461316,1477697,39952,314922,5452,320830480881878634405,0,0,0,0⟩,⟨1477698,1494079,40952,315440,5454,322078763221122495738,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k4 : Block 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 1433080 1494080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k4_0
  · exact rCed7x9p3k4_1
  · exact rCed7x9p3k4_2
  · exact rCed7x9p3k4_3
  · exact rCed7x9p3k4_4
  · exact rCed7x9p3k4_5
  · exact rCed7x9p3k4_6
  · exact rCed7x9p3k4_7
theorem passCed7x9p3k4 : Block 9 7 365000 137774 33610 61166 3 2450708 5376 228441288955370282000905 1433080 1494080 := bCed7x9p3k4
theorem sheetCed7x9p3k5 : Cedar.Page 9 7 3 7 365000 139175 33680 61771 2450708 5415 233856172977410260744199 :=
  Cedar.page (i:=3651) (j:=29242510) (xs:=[⟨6197,29863814⟩,⟨9593,31478620⟩,⟨12988,33421471⟩,⟨17516,36298443⟩,⟨17671,36402260⟩,⟨20773,36823870⟩,⟨25117,38577867⟩,⟨29460,41143155⟩,⟨35252,45305634⟩,⟨39595,48777653⟩,⟨45387,53710173⟩,⟨51179,58879386⟩,⟨58902,66018260⟩,⟨69761,76364201⟩,⟨75966,82384553⟩,⟨84240,90497905⟩,⟨98719,104861620⟩,⟨106993,113136868⟩,⟨118026,124225636⟩,⟨124360,130668142⟩,⟨162370,169804536⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k5_0 : Reach false 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 0 1494080 1555080 :=
  reach (xs:=[⟨1494080,1516954,38413,316596,5506,328984434684595346192,0,0,0,0⟩,⟨1516955,1538399,38213,317285,5509,330683037335886955841,0,0,0,0⟩,⟨1538400,1555079,38413,317818,5511,332000838278820260452,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k5_1 : Reach false 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 1 1494080 1555080 :=
  reach (xs:=[⟨1494080,1516954,38413,316570,5503,329012973190445642997,0,0,0,0⟩,⟨1516955,1536017,38413,317185,5506,330518863896544163522,0,0,0,0⟩,⟨1536018,1544357,38413,317460,5508,331179162918275007942,0,0,0,0⟩,⟨1544358,1552696,38413,317718,5508,331840634809321344050,0,0,0,0⟩,⟨1552697,1555079,38413,317800,5509,332028208059463961482,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k5_2 : Reach false 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 2 1494080 1555080 :=
  reach (xs:=[⟨1494080,1505517,38413,316199,5501,328140130345809979315,0,0,0,0⟩,⟨1505518,1516954,38413,316552,5501,329038955042145484147,0,0,0,0⟩,⟨1516955,1526486,38413,316864,5503,329793162746189019736,0,0,0,0⟩,⟨1526487,1536017,38413,317158,5503,330545539896200312562,0,0,0,0⟩,⟨1536018,1543165,38413,317610,5506,331637042131605100012,0,0,0,0⟩,⟨1543166,1550313,38413,317626,5506,331677962215322006996,0,0,0,0⟩,⟨1550314,1555079,38413,317773,5506,332055578207076418412,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k5_3 : Reach false 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 3 1494080 1555080 :=
  reach (xs:=[⟨1494080,1504563,38413,316144,5498,328093302333198458391,0,0,0,0⟩,⟨1504564,1515047,38413,316467,5498,328916449732775090944,0,0,0,0⟩,⟨1515048,1523804,38413,316755,5500,329609154981797628154,0,0,0,0⟩,⟨1523805,1532561,38413,317025,5500,330300242814044466139,0,0,0,0⟩,⟨1532562,1539598,38413,317260,5502,330857587983680027124,0,0,0,0⟩,⟨1539599,1546634,38413,317477,5502,331414514676078205957,0,0,0,0⟩,⟨1546635,1555079,38413,317755,5504,332082951082816413857,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k5_4 : Reach false 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 4 1494080 1555080 :=
  reach (xs:=[⟨1494080,1503610,38413,316088,5495,328043867029358122050,0,0,0,0⟩,⟨1503611,1513141,38413,316382,5495,328793841399846571066,0,0,0,0⟩,⟨1513142,1521005,38413,316642,5497,329414815318555268048,0,0,0,0⟩,⟨1521006,1528868,38413,316884,5497,330034285122177364277,0,0,0,0⟩,⟨1528869,1535421,38413,317104,5499,330553505622150050886,0,0,0,0⟩,⟨1535422,1541974,38413,317306,5499,331071490133444003929,0,0,0,0⟩,⟨1541975,1546889,38413,317476,5501,331463830890261556050,0,0,0,0⟩,⟨1546890,1551803,38413,317627,5501,331850463174418601356,0,0,0,0⟩,⟨1551804,1555079,38413,317729,5501,332112897716480375756,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k5_5 : Reach false 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 5 1494080 1555080 :=
  reach (xs:=[⟨1494080,1502657,38413,316033,5492,327996915857941711715,0,0,0,0⟩,⟨1502658,1511235,38413,316297,5492,328671132395857980779,0,0,0,0⟩,⟨1511236,1524936,39413,316737,5494,329741265940691151785,0,0,0,0⟩,⟨1524937,1536240,41413,317103,5496,330609225673231923113,0,0,0,0⟩,⟨1536241,1540950,38413,317257,5497,331018852211268319947,0,0,0,0⟩,⟨1540951,1545660,38413,317402,5497,331391495159939835994,0,0,0,0⟩,⟨1545661,1549192,38413,317520,5498,331671865810263112860,0,0,0,0⟩,⟨1549193,1552724,38413,317629,5498,331952357318223851633,0,0,0,0⟩,⟨1552725,1555079,38413,317702,5498,332140273687577528126,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k5_6 : Reach false 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 6 1494080 1555080 :=
  reach (xs:=[⟨1494080,1507422,38413,316153,5489,328397198781169882366,0,0,0,0⟩,⟨1507423,1520826,41413,316584,5491,329424624168207755338,0,0,0,0⟩,⟨1520827,1531530,43413,316931,5493,330246836961575835782,0,0,0,0⟩,⟨1531531,1535946,38413,317076,5494,330650509063387397388,0,0,0,0⟩,⟨1535947,1540361,38413,317212,5494,330999286113073045345,0,0,0,0⟩,⟨1540362,1543581,38413,317320,5495,331254428251332141876,0,0,0,0⟩,⟨1543582,1546800,38413,317419,5495,331508585103824691860,0,0,0,0⟩,⟨1546801,1551457,41413,317563,5495,331846693426361412381,0,0,0,0⟩,⟨1551458,1553268,38413,317628,5496,332023425583292493535,0,0,0,0⟩,⟨1553269,1555079,38413,317684,5496,332167652387228399156,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k5_7 : Reach false 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 7 1494080 1555080 :=
  reach (xs:=[⟨1494080,1505516,38413,316069,5486,328276812349598946397,0,0,0,0⟩,⟨1505517,1516358,39413,316420,5488,329122281548438203142,0,0,0,0⟩,⟨1516359,1526039,40413,316727,5489,329878109217659937714,0,0,0,0⟩,⟨1526040,1533299,39413,316959,5490,330459556728955952165,0,0,0,0⟩,⟨1533300,1539424,40413,317156,5491,330934552649541611928,0,0,0,0⟩,⟨1539425,1544316,43413,317316,5492,331296140424187408782,0,0,0,0⟩,⟨1544317,1548015,41413,317430,5492,331607306052408732788,0,0,0,0⟩,⟨1548016,1550664,43413,317521,5493,331800953580959013167,0,0,0,0⟩,⟨1550665,1552596,43413,317580,5493,331952216040146338062,0,0,0,0⟩,⟨1552597,1553993,43413,317623,5493,332062479873372970368,0,0,0,0⟩,⟨1553994,1555079,43413,317657,5493,332149678181843748955,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k5 : Block 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 1494080 1555080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k5_0
  · exact rCed7x9p3k5_1
  · exact rCed7x9p3k5_2
  · exact rCed7x9p3k5_3
  · exact rCed7x9p3k5_4
  · exact rCed7x9p3k5_5
  · exact rCed7x9p3k5_6
  · exact rCed7x9p3k5_7
theorem passCed7x9p3k5 : Block 9 7 365000 139175 33680 61771 3 2450708 5415 233856172977410260744199 1494080 1555080 := bCed7x9p3k5
theorem sheetCed7x9p3k6 : Cedar.Page 9 7 3 7 365000 140536 34010 62257 2450708 5299 240186937528995699187359 :=
  Cedar.page (i:=3660) (j:=29318533) (xs:=[⟨6213,29941413⟩,⟨9617,31559969⟩,⟨13021,33507924⟩,⟨17561,36392495⟩,⟨17717,36497020⟩,⟨20853,36926730⟩,⟨22734,37559333⟩,⟨25243,38709460⟩,⟨29632,41312917⟩,⟨35486,45533320⟩,⟨39875,49050780⟩,⟨45729,54045968⟩,⟨51582,59277862⟩,⟨59388,66502469⟩,⟨67619,74326255⟩,⟨78594,84973067⟩,⟨89569,95782033⟩,⟨104203,110357800⟩,⟨116397,122599203⟩,⟨121275,127563846⟩,⟨163958,171510624⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k6_0 : Reach false 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 0 1555080 1616080 :=
  reach (xs:=[⟨1555080,1562704,37577,318478,5558,338805194748131444057,0,0,0,0⟩,⟨1562705,1570329,37577,318716,5558,339426560829020827052,0,0,0,0⟩,⟨1570330,1587485,37577,317711,5390,340756399437584126817,0,0,0,0⟩,⟨1587486,1608930,37577,318387,5393,342462480942095333336,0,0,0,0⟩,⟨1608931,1616079,37577,318613,5394,343034294227770311548,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k6_1 : Reach false 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 1 1555080 1616080 :=
  reach (xs:=[⟨1555080,1561751,37577,318422,5555,338755777895560550048,0,0,0,0⟩,⟨1561752,1568422,37577,318629,5555,339297400909779085736,0,0,0,0⟩,⟨1568423,1583315,37577,317557,5387,340451572267997511701,0,0,0,0⟩,⟨1583316,1601744,37577,318142,5390,341918081004997808671,0,0,0,0⟩,⟨1601745,1616079,37577,318594,5392,343060866986960554177,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k6_2 : Reach false 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 2 1555080 1616080 :=
  reach (xs:=[⟨1555080,1564610,37577,318484,5552,339016121603383878604,0,0,0,0⟩,⟨1564611,1575869,37577,317296,5383,339889410488245215992,0,0,0,0⟩,⟨1575870,1590948,37577,317779,5386,341087082296608998415,0,0,0,0⟩,⟨1590949,1609796,37577,318376,5389,342587119975485000019,0,0,0,0⟩,⟨1609797,1616079,37577,318575,5390,343087859262100285040,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k6_3 : Reach false 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 3 1555080 1616080 :=
  reach (xs:=[⟨1555080,1559368,37577,318302,5550,338615045493301342299,0,0,0,0⟩,⟨1559369,1563657,37577,318436,5550,338965387394607464856,0,0,0,0⟩,⟨1563658,1568572,37577,317057,5381,339337757647521947404,0,0,0,0⟩,⟨1568573,1573486,37577,317206,5381,339728702238095634661,0,0,0,0⟩,⟨1573487,1580142,37577,317425,5383,340256441832724519427,0,0,0,0⟩,⟨1580143,1586797,37577,317626,5383,340784587094849905392,0,0,0,0⟩,⟨1586798,1595033,37577,318135,5386,342052747232781997414,0,0,0,0⟩,⟨1595034,1603268,37577,318151,5386,342094883973949272436,0,0,0,0⟩,⟨1603269,1616079,37577,318557,5388,343117488675791020668,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k6_4 : Reach false 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 4 1555080 1616080 :=
  reach (xs:=[⟨1555080,1557939,37577,318304,5547,338717944283023829512,0,0,0,0⟩,⟨1557940,1560798,37577,318320,5547,338759891989690684766,0,0,0,0⟩,⟨1560799,1563822,37577,316953,5377,339187381833798120870,0,0,0,0⟩,⟨1563823,1566845,37577,316969,5377,339229358510093793580,0,0,0,0⟩,⟨1566846,1571076,37577,317115,5379,339565265093241314460,0,0,0,0⟩,⟨1571077,1575307,37577,317243,5379,339901337259434824716,0,0,0,0⟩,⟨1575308,1581041,37577,317434,5381,340355822787001322354,0,0,0,0⟩,⟨1581042,1586774,37577,317607,5381,340810610438955672172,0,0,0,0⟩,⟨1586775,1594101,37577,317846,5383,341392021119131450732,0,0,0,0⟩,⟨1594102,1601427,37577,318068,5383,341976558244308208967,0,0,0,0⟩,⟨1601428,1616079,37577,318529,5385,343144889013980505368,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k6_5 : Reach false 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 5 1555080 1616080 :=
  reach (xs:=[⟨1555080,1556986,37577,318174,5544,338475626790416709688,0,0,0,0⟩,⟨1556987,1558892,37577,318233,5544,338630324407177697388,0,0,0,0⟩,⟨1558893,1560456,37577,316749,5374,338750961411950591027,0,0,0,0⟩,⟨1560457,1562020,37577,316797,5374,338876866331680051265,0,0,0,0⟩,⟨1562021,1564343,37577,316876,5375,339060519454591180481,0,0,0,0⟩,⟨1564344,1566665,37577,316946,5375,339244222137395718040,0,0,0,0⟩,⟨1566666,1569754,37577,317048,5376,339488362016505639171,0,0,0,0⟩,⟨1569755,1572842,37577,317141,5376,339732587108231382433,0,0,0,0⟩,⟨1572843,1576896,37577,317379,5377,340334334870255119842,0,0,0,0⟩,⟨1576897,1580949,37577,317394,5377,340373967309418079298,0,0,0,0⟩,⟨1580950,1586438,37577,317578,5379,340810324731867300477,0,0,0,0⟩,⟨1586439,1591927,37577,317744,5379,341247159494433360793,0,0,0,0⟩,⟨1591928,1598720,37577,318157,5381,342287909157124271789,0,0,0,0⟩,⟨1598721,1605512,37577,318172,5381,342327673822340196306,0,0,0,0⟩,⟨1605513,1616079,37577,318510,5383,343171474585741894637,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k6_6 : Reach false 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 6 1555080 1616080 :=
  reach (xs:=[⟨1555080,1555794,39577,318119,5542,338387276543610491732,0,0,0,0⟩,⟨1555795,1556509,42577,318141,5542,338411720683539832217,0,0,0,0⟩,⟨1556510,1556829,38577,318151,5542,338480475531147869102,0,0,0,0⟩,⟨1556830,1557149,39577,318161,5542,338496891270387147882,0,0,0,0⟩,⟨1557150,1557469,39577,318171,5542,338522992627806955867,0,0,0,0⟩,⟨1557470,1557788,40577,318181,5542,338538771551475221747,0,0,0,0⟩,⟨1557789,1558016,39577,318188,5542,338567368532909946627,0,0,0,0⟩,⟨1558017,1558244,40577,318195,5542,338575315141145543813,0,0,0,0⟩,⟨1558245,1558472,42577,318202,5542,338570924633753087756,0,0,0,0⟩,⟨1558473,1558586,40577,318206,5542,338604030735105642795,0,0,0,0⟩,⟨1558587,1558699,40577,318209,5542,338611860699956167162,0,0,0,0⟩,⟨1558700,1559820,44269,317325,5440,338652616092592090927,0,0,0,0⟩,⟨1559821,1560941,44269,317359,5440,338741799507379168704,0,0,0,0⟩,⟨1560942,1562665,44269,316798,5372,338875597337213787550,0,0,0,0⟩,⟨1562666,1564388,44269,316850,5372,339012246314639653502,0,0,0,0⟩,⟨1564389,1566609,44269,316926,5373,339187898233011629814,0,0,0,0⟩,⟨1566610,1568830,44269,316993,5373,339363796778663130945,0,0,0,0⟩,⟨1568831,1571784,44269,317091,5374,339597525763431510847,0,0,0,0⟩,⟨1571785,1574737,44269,317180,5374,339831336554248381734,0,0,0,0⟩,⟨1574738,1578613,44269,317306,5375,340138827556731523739,0,0,0,0⟩,⟨1578614,1582489,44269,317423,5375,340446456784832845992,0,0,0,0⟩,⟨1582490,1587738,44269,317599,5377,340862106967588486647,0,0,0,0⟩,⟨1587739,1592986,44269,317758,5377,341280642050789679694,0,0,0,0⟩,⟨1592987,1599481,44269,317963,5378,341796922778171061601,0,0,0,0⟩,⟨1599482,1605976,44269,318159,5378,342313994413644131036,0,0,0,0⟩,⟨1605977,1616079,44269,318482,5380,343118357544701390842,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k6_7 : Reach false 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 7 1555080 1616080 :=
  reach (xs:=[⟨1555080,1557462,50593,318108,5535,338415279535452370884,0,0,0,0⟩,⟨1557463,1559845,50593,318182,5535,338609262807580519157,0,0,0,0⟩,⟨1559846,1562042,50593,316770,5371,338777078378615391349,0,0,0,0⟩,⟨1562043,1564238,50593,316836,5371,338950183118064347201,0,0,0,0⟩,⟨1564239,1567074,50593,316922,5371,339175812289859567537,0,0,0,0⟩,⟨1567075,1569909,50593,317007,5371,339399119453902621490,0,0,0,0⟩,⟨1569910,1573877,50593,317145,5373,339713963838984365505,0,0,0,0⟩,⟨1573878,1577844,50593,317264,5373,340026552575620926647,0,0,0,0⟩,⟨1577845,1582624,50593,317546,5374,340744235406366343461,0,0,0,0⟩,⟨1582625,1587403,50593,317562,5374,340786321471865886821,0,0,0,0⟩,⟨1587404,1593676,50593,317769,5376,341283663586054841284,0,0,0,0⟩,⟨1593677,1599948,50593,317958,5376,341781384012975020756,0,0,0,0⟩,⟨1599949,1607005,50593,318180,5377,342342750072836160477,0,0,0,0⟩,⟨1607006,1614062,50593,318393,5377,342905339931505360256,0,0,0,0⟩,⟨1614063,1616079,50593,318463,5378,343065583708179713000,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k6 : Block 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 1555080 1616080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k6_0
  · exact rCed7x9p3k6_1
  · exact rCed7x9p3k6_2
  · exact rCed7x9p3k6_3
  · exact rCed7x9p3k6_4
  · exact rCed7x9p3k6_5
  · exact rCed7x9p3k6_6
  · exact rCed7x9p3k6_7
theorem passCed7x9p3k6 : Block 9 7 365000 140536 34010 62257 3 2450708 5299 240186937528995699187359 1555080 1616080 := bCed7x9p3k6
theorem sheetCed7x9p3k7 : Cedar.Page 9 7 3 7 365000 143724 34781 63790 2450708 5413 255775467161120072686754 :=
  Cedar.page (i:=3683) (j:=29495839) (xs:=[⟨6251,30122663⟩,⟨9676,31751317⟩,⟨13101,33711388⟩,⟨17668,36613209⟩,⟨17824,36717440⟩,⟨21041,37167211⟩,⟨22969,37825332⟩,⟨25540,39018591⟩,⟨30038,41712961⟩,⟨36036,46068794⟩,⟨40534,49693985⟩,⟨46532,54835163⟩,⟨52530,60215918⟩,⟨60528,67639219⟩,⟨68962,75673731⟩,⟨80208,86602137⟩,⟨91454,97692645⟩,⟨106449,112643152⟩,⟨118944,125196694⟩,⟨123943,130285793⟩,⟨167678,175316767⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k7_0 : Reach false 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 0 1616080 1761080 :=
  reach (xs:=[⟨1616080,1643266,36543,320393,5495,360487551662857845500,0,0,0,0⟩,⟨1643267,1672720,36543,321349,5500,363003168711070646981,0,0,0,0⟩,⟨1672721,1703093,36543,322345,5506,365611507288666949818,0,0,0,0⟩,⟨1703094,1717590,36543,323274,5511,368068670488491424336,0,0,0,0⟩,⟨1717591,1732086,36543,323290,5511,368113313618855585837,0,0,0,0⟩,⟨1732087,1744771,36543,324088,5514,370267090757046674221,0,0,0,0⟩,⟨1744772,1757455,36543,324104,5514,370312025986668601213,0,0,0,0⟩,⟨1757456,1761079,36543,323192,5413,370587311967130342018,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k7_1 : Reach false 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 1 1616080 1761080 :=
  reach (xs:=[⟨1616080,1638735,36543,320225,5492,360131307602453513375,0,0,0,0⟩,⟨1638736,1665497,36543,321097,5497,362412974185299667829,0,0,0,0⟩,⟨1665498,1680432,36543,321606,5502,363696267599979060987,0,0,0,0⟩,⟨1680433,1695366,36543,322067,5502,364975046305528269659,0,0,0,0⟩,⟨1695367,1720009,36543,322867,5506,367098194389131063449,0,0,0,0⟩,⟨1720010,1732843,36543,323313,5511,368211981020664758843,0,0,0,0⟩,⟨1732844,1745677,36543,323710,5511,369319926193283950122,0,0,0,0⟩,⟨1745678,1761079,36543,323192,5413,370617303489499596163,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k7_2 : Reach false 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 2 1616080 1761080 :=
  reach (xs:=[⟨1616080,1638735,36543,320206,5490,360160256101857432686,0,0,0,0⟩,⟨1638736,1652116,36543,321062,5495,362398270776570742300,0,0,0,0⟩,⟨1652117,1665497,36543,321078,5495,362442766745423926076,0,0,0,0⟩,⟨1665498,1692379,36543,321955,5500,364746558407242178311,0,0,0,0⟩,⟨1692380,1718141,36543,322790,5504,366967410992626726110,0,0,0,0⟩,⟨1718142,1730217,36543,323202,5508,368012667691802952579,0,0,0,0⟩,⟨1730218,1742293,36543,323575,5508,369054792779473669506,0,0,0,0⟩,⟨1742294,1761079,36543,323192,5413,370647297982574315518,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k7_3 : Reach false 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 3 1616080 1761080 :=
  reach (xs:=[⟨1616080,1636469,36543,320117,5488,359995377346453718778,0,0,0,0⟩,⟨1636470,1659834,36543,320875,5492,361988633544889348801,0,0,0,0⟩,⟨1659835,1672490,36543,321677,5496,364110248941769171988,0,0,0,0⟩,⟨1672491,1685146,36543,321693,5496,364154862315077916464,0,0,0,0⟩,⟨1685147,1708875,36543,322474,5501,366196406436685538258,0,0,0,0⟩,⟨1708876,1720295,36543,323193,5504,368124915875862964389,0,0,0,0⟩,⟨1720296,1731714,36543,323209,5504,368169768241598397121,0,0,0,0⟩,⟨1731715,1741808,36543,323560,5508,369045614230517710857,0,0,0,0⟩,⟨1741809,1751902,36543,323872,5508,369918269099502683930,0,0,0,0⟩,⟨1751903,1761079,36543,323192,5413,370677293413607083873,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k7_4 : Reach false 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 4 1616080 1761080 :=
  reach (xs:=[⟨1616080,1634204,36543,320029,5486,359834052033437993356,0,0,0,0⟩,⟨1634205,1645107,36543,320392,5489,360760989581309504518,0,0,0,0⟩,⟨1645108,1656010,36543,320728,5489,361690132688932531319,0,0,0,0⟩,⟨1656011,1667502,36543,321459,5493,363613664488944723851,0,0,0,0⟩,⟨1667503,1678994,36543,321475,5493,363658262725921636835,0,0,0,0⟩,⟨1678995,1690538,36543,322209,5497,365595281558802091062,0,0,0,0⟩,⟨1690539,1702081,36543,322225,5497,365639998248540827726,0,0,0,0⟩,⟨1702082,1720518,36543,322833,5501,367229381561716251623,0,0,0,0⟩,⟨1720519,1738264,36543,323411,5504,368765552547537572552,0,0,0,0⟩,⟨1738265,1746820,36543,323003,5413,370175702560822793319,0,0,0,0⟩,⟨1746821,1755375,36543,323019,5413,370220690440755138751,0,0,0,0⟩,⟨1755376,1761079,36543,323192,5413,370707291815614900423,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k7_5 : Reach false 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 5 1616080 1761080 :=
  reach (xs:=[⟨1616080,1631938,36543,319931,5483,359670034811731340701,0,0,0,0⟩,⟨1631939,1650098,36543,320518,5486,361216427022970558163,0,0,0,0⟩,⟨1650099,1660503,36543,320876,5490,362105837798423443084,0,0,0,0⟩,⟨1660504,1670907,36543,321196,5490,362991694132578517476,0,0,0,0⟩,⟨1670908,1690632,36543,321833,5493,364684652546924214430,0,0,0,0⟩,⟨1690633,1710445,36543,322483,5497,366389848342486467487,0,0,0,0⟩,⟨1710446,1719939,36543,322805,5500,367210789854545856174,0,0,0,0⟩,⟨1719940,1729433,36543,323098,5500,368028793917530335123,0,0,0,0⟩,⟨1729434,1745256,35543,323617,5503,369413094664751738870,0,0,0,0⟩,⟨1745257,1753168,36543,323176,5413,370692258415553976487,0,0,0,0⟩,⟨1753169,1761079,36543,323192,5413,370737291155683446183,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k7_6 : Reach false 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 6 1616080 1761080 :=
  reach (xs:=[⟨1616080,1622876,36543,319826,5481,359461497958729813485,0,0,0,0⟩,⟨1622877,1629673,36543,319842,5481,359505617460550529687,0,0,0,0⟩,⟨1629674,1637886,36543,320123,5484,360206371289197992682,0,0,0,0⟩,⟨1637887,1646099,36543,320376,5484,360905032997560862247,0,0,0,0⟩,⟨1646100,1655082,36543,320680,5487,361670733200888302385,0,0,0,0⟩,⟨1655083,1664065,36543,320957,5487,362437229307313418620,0,0,0,0⟩,⟨1664066,1682255,36543,321546,5490,363994941007959966535,0,0,0,0⟩,⟨1682256,1699497,36543,322106,5493,365475403368449042116,0,0,0,0⟩,⟨1699498,1708157,36543,322654,5496,366925172618921351223,0,0,0,0⟩,⟨1708158,1716817,36543,322670,5496,366969997556740488503,0,0,0,0⟩,⟨1716818,1730649,36543,323116,5498,368164439062151591556,0,0,0,0⟩,⟨1730650,1743962,36543,323547,5500,369318605410753653648,0,0,0,0⟩,⟨1743963,1756800,36543,323062,5413,370401346815325282204,0,0,0,0⟩,⟨1756801,1761079,36543,323192,5413,370767293466996628743,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k7_7 : Reach false 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 7 1616080 1761080 :=
  reach (xs:=[⟨1616080,1621743,36543,319570,5478,358861561148493699833,0,0,0,0⟩,⟨1621744,1627407,36543,319744,5478,359341855034717744540,0,0,0,0⟩,⟨1627408,1639939,37043,320148,5480,360403677800925101384,0,0,0,0⟩,⟨1639940,1647511,36543,320409,5483,361053119550870842860,0,0,0,0⟩,⟨1647512,1655082,36543,320642,5483,361697946336140697484,0,0,0,0⟩,⟨1655083,1663363,36543,320926,5486,362408860338308704976,0,0,0,0⟩,⟨1663364,1671644,36543,321181,5486,363115776435023163875,0,0,0,0⟩,⟨1671645,1680029,36543,321468,5489,363836451943536383330,0,0,0,0⟩,⟨1680030,1688413,36543,321726,5489,364553075898490215308,0,0,0,0⟩,⟨1688414,1696361,36543,322229,5492,365875855633926278781,0,0,0,0⟩,⟨1696362,1704309,36543,322245,5492,365920373201317026279,0,0,0,0⟩,⟨1704310,1718502,36543,322702,5494,367144378414114741459,0,0,0,0⟩,⟨1718503,1725155,36543,323116,5496,368249644456266036948,0,0,0,0⟩,⟨1725156,1731808,36543,323132,5496,368294562385270404164,0,0,0,0⟩,⟨1731809,1742785,36543,323490,5498,369244073609445947063,0,0,0,0⟩,⟨1742786,1754218,31543,322984,5413,370244715264601379975,0,0,0,0⟩,⟨1754219,1761079,36543,323192,5413,370797296716139360359,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k7 : Block 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 1616080 1761080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k7_0
  · exact rCed7x9p3k7_1
  · exact rCed7x9p3k7_2
  · exact rCed7x9p3k7_3
  · exact rCed7x9p3k7_4
  · exact rCed7x9p3k7_5
  · exact rCed7x9p3k7_6
  · exact rCed7x9p3k7_7
theorem passCed7x9p3k7 : Block 9 7 365000 143724 34781 63790 3 2450708 5413 255775467161120072686754 1616080 1761080 := bCed7x9p3k7
theorem sheetCed7x9p3k8 : Cedar.Page 9 7 3 7 365000 148219 36235 65608 2473009 5413 280577908895311621517687 :=
  Cedar.page (i:=3730) (j:=29879522) (xs:=[⟨6331,30513989⟩,⟨9801,32163896⟩,⟨13270,34149089⟩,⟨17897,37088986⟩,⟨18056,37195360⟩,⟨21383,37669879⟩,⟨23375,38360631⟩,⟨26032,39610114⟩,⟨30680,42423378⟩,⟨36879,46960104⟩,⟨41527,50728653⟩,⟨47726,56067553⟩,⟨53924,61648871⟩,⟨62189,69342997⟩,⟨70905,77665609⟩,⟨82527,88979842⟩,⟨94149,100457139⟩,⟨109646,115924716⟩,⟨118685,125006423⟩,⟨126433,132919540⟩,⟨172922,180786149⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k8_0 : Reach false 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 0 1761080 1806080 :=
  reach (xs:=[⟨1761080,1789204,35794,324870,5493,397481531988393600411,0,0,0,0⟩,⟨1789205,1806079,35794,325421,5496,399044077885072624174,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k8_1 : Reach false 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 1 1761080 1806080 :=
  reach (xs:=[⟨1761080,1789204,35794,324850,5491,397515205822358304386,0,0,0,0⟩,⟨1789205,1806079,35794,325411,5495,399077570481516739926,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k8_2 : Reach false 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 2 1761080 1806080 :=
  reach (xs:=[⟨1761080,1786391,35794,324742,5489,397285195664979054426,0,0,0,0⟩,⟨1786392,1806079,35794,325390,5493,399108742696845301866,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k8_3 : Reach false 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 3 1761080 1806080 :=
  reach (xs:=[⟨1761080,1773735,35794,324332,5487,396150811957918438161,0,0,0,0⟩,⟨1773736,1786391,35794,324722,5487,397318790131042484406,0,0,0,0⟩,⟨1786392,1806079,35794,325369,5491,399139923673204580832,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k8_4 : Reach false 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 4 1761080 1806080 :=
  reach (xs:=[⟨1761080,1772329,35794,324599,5485,397043662541644655858,0,0,0,0⟩,⟨1772330,1783579,35794,324615,5485,397091612199951759650,0,0,0,0⟩,⟨1783580,1806079,35794,325349,5489,399174904859380254661,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k8_5 : Reach false 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 5 1761080 1806080 :=
  reach (xs:=[⟨1761080,1780766,35794,324497,5482,396861621833558879561,0,0,0,0⟩,⟨1780767,1793423,35794,324949,5488,398036989102027919762,0,0,0,0⟩,⟨1793424,1806079,35794,325338,5488,399205265730584885875,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k8_6 : Reach false 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 6 1761080 1806080 :=
  reach (xs:=[⟨1761080,1777954,35794,324390,5480,396634015276529450770,0,0,0,0⟩,⟨1777955,1799048,35794,325080,5484,398585160962802965571,0,0,0,0⟩,⟨1799049,1806079,35794,325317,5486,399236439883632797239,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k8_7 : Reach false 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 7 1761080 1806080 :=
  reach (xs:=[⟨1761080,1768813,35794,324089,5478,395825383046819190423,0,0,0,0⟩,⟨1768814,1776547,35794,324327,5478,396538468523915223394,0,0,0,0⟩,⟨1776548,1795004,35794,324935,5482,398242763747991787362,0,0,0,0⟩,⟨1795005,1806079,35794,325297,5484,399270799016096414712,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k8_8 : Reach true 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 7 1806080 1906080 :=
  reach (xs:=[⟨1806080,1831079,0,326150,5492,401667674183095398604,0,0,0,0⟩,⟨1831080,1859204,0,327080,5498,404295461532926801224,0,0,0,0⟩,⟨1859205,1888501,0,328049,5504,407050500897727340717,0,0,0,0⟩,⟨1888502,1906079,0,328635,5508,408708356919051369248,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k8 : Block 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 1761080 1806080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k8_0
  · exact rCed7x9p3k8_1
  · exact rCed7x9p3k8_2
  · exact rCed7x9p3k8_3
  · exact rCed7x9p3k8_4
  · exact rCed7x9p3k8_5
  · exact rCed7x9p3k8_6
  · exact rCed7x9p3k8_7
theorem passCed7x9p3k8 : Block 9 7 365000 148219 36235 65608 3 2473009 5413 280577908895311621517687 1761080 1906080 := glue bCed7x9p3k8 (wide rCed7x9p3k8_8)
theorem sheetCed7x9p3k9 : Cedar.Page 9 7 3 7 365000 154495 38191 67236 2450708 5450 315700182913019895953088 :=
  Cedar.page (i:=3756) (j:=30087133) (xs:=[⟨6376,30726434⟩,⟨9870,32387963⟩,⟨13363,34387022⟩,⟨18022,37347385⟩,⟨18182,37454920⟩,⟨21670,37971719⟩,⟨23754,38716637⟩,⟨26534,40057273⟩,⟨31398,43059986⟩,⟨34178,45036403⟩,⟨37885,47877324⟩,⟨42749,51865580⟩,⟨49236,57502722⟩,⟨55722,63384916⟩,⟨64371,71481559⟩,⟨73491,80227869⟩,⟨85653,92107527⟩,⟨97814,104148081⟩,⟨114030,120365273⟩,⟨123489,129908489⟩,⟨180244,188345400⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k9_0 : Reach false 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 0 1906080 1930080 :=
  reach (xs:=[⟨1906080,1930079,36975,331739,5721,446884594561818901353,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k9_1 : Reach false 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 1 1906080 1930080 :=
  reach (xs:=[⟨1906080,1930079,36975,331728,5720,446926505805530495493,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k9_2 : Reach false 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 2 1906080 1930080 :=
  reach (xs:=[⟨1906080,1930079,36975,331717,5719,446968420976671663233,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k9_3 : Reach false 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 3 1906080 1930080 :=
  reach (xs:=[⟨1906080,1930079,36975,331695,5717,447010337969587167849,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k9_4 : Reach false 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 4 1906080 1930080 :=
  reach (xs:=[⟨1906080,1930079,36975,331672,5715,447048936812343540550,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k9_5 : Reach false 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 5 1906080 1930080 :=
  reach (xs:=[⟨1906080,1930079,36975,331650,5713,447090859555028031778,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k9_6 : Reach false 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 6 1906080 1930080 :=
  reach (xs:=[⟨1906080,1930079,36975,331617,5710,447132784119440729486,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k9_7 : Reach false 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 7 1906080 1930080 :=
  reach (xs:=[⟨1906080,1927079,36975,331510,5709,446855542788124759486,0,0,0,0⟩,⟨1927080,1930079,36975,329421,5512,447114860279683245297,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k9_8 : Reach true 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 7 1930080 2080080 :=
  reach (xs:=[⟨1930080,1958204,0,330403,5522,450106236260602269865,0,0,0,0⟩,⟨1958205,1992481,0,331568,5531,453667688240408244033,0,0,0,0⟩,⟨1992482,2014381,0,332375,5542,455966346325183735576,0,0,0,0⟩,⟨2014382,2036280,0,333055,5542,458250143944567118077,0,0,0,0⟩,⟨2036281,2080079,0,334548,5553,462875254088497303195,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k9 : Block 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 1906080 1930080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k9_0
  · exact rCed7x9p3k9_1
  · exact rCed7x9p3k9_2
  · exact rCed7x9p3k9_3
  · exact rCed7x9p3k9_4
  · exact rCed7x9p3k9_5
  · exact rCed7x9p3k9_6
  · exact rCed7x9p3k9_7
theorem passCed7x9p3k9 : Block 9 7 365000 154495 38191 67236 3 2450708 5450 315700182913019895953088 1906080 2080080 := glue bCed7x9p3k9 (wide rCed7x9p3k9_8)
theorem sheetCed7x9p3k10 : Cedar.Page 9 7 3 7 365000 164361 40801 71451 2450708 5544 376604348923648231732068 :=
  Cedar.page (i:=3824) (j:=30618694) (xs:=[⟨6490,31269849⟩,⟨10045,32960615⟩,⟨13600,34995289⟩,⟨18340,38007235⟩,⟨18503,38116180⟩,⟨22240,38698772⟩,⟨24468,39526024⟩,⟨27440,41005104⟩,⟨32640,44295116⟩,⟨35611,46449548⟩,⟨39574,49538061⟩,⟨44773,53860136⟩,⟨51707,59951801⟩,⟨58640,66293693⟩,⟨67886,75007785⟩,⟨77636,84407396⟩,⟨90637,97157795⟩,⟨103637,110068820⟩,⟨120972,127446050⟩,⟨131083,137776876⟩,⟨191754,200247764⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k10_0 : Reach false 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 0 2080080 2104080 :=
  reach (xs:=[⟨2080080,2104079,38832,338637,5830,527023655730238197278,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k10_1 : Reach false 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 1 2080080 2104080 :=
  reach (xs:=[⟨2080080,2104079,38832,338601,5827,527082944426832293822,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k10_2 : Reach false 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 2 2080080 2104080 :=
  reach (xs:=[⟨2080080,2104079,38832,338589,5826,527142235875198084562,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k10_3 : Reach false 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 3 2080080 2104080 :=
  reach (xs:=[⟨2080080,2104079,38832,338565,5824,527201532514544814622,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k10_4 : Reach false 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 4 2080080 2104080 :=
  reach (xs:=[⟨2080080,2104079,38832,338541,5822,527260831905569787182,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k10_5 : Reach false 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 5 2080080 2104080 :=
  reach (xs:=[⟨2080080,2104079,38832,338529,5821,527320136488047638882,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k10_6 : Reach false 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 6 2080080 2104080 :=
  reach (xs:=[⟨2080080,2104079,38832,338505,5819,527379443822487199382,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k10_7 : Reach false 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 7 2080080 2104080 :=
  reach (xs:=[⟨2080080,2104079,38832,338481,5817,527438756348851593442,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k10_8 : Reach true 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 7 2104080 2254080 :=
  reach (xs:=[⟨2104080,2150954,0,337594,5621,533198939770065195417,0,0,0,0⟩,⟨2150955,2208962,0,339663,5640,540325248018113874277,0,0,0,0⟩,⟨2208963,2254079,0,341245,5652,545928995727623453389,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k10 : Block 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 2080080 2104080 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k10_0
  · exact rCed7x9p3k10_1
  · exact rCed7x9p3k10_2
  · exact rCed7x9p3k10_3
  · exact rCed7x9p3k10_4
  · exact rCed7x9p3k10_5
  · exact rCed7x9p3k10_6
  · exact rCed7x9p3k10_7
theorem passCed7x9p3k10 : Block 9 7 365000 164361 40801 71451 3 2450708 5544 376604348923648231732068 2080080 2254080 := glue bCed7x9p3k10 (wide rCed7x9p3k10_8)
theorem sheetCed7x9p3k11 : Cedar.Page 9 7 3 7 365000 168320 41937 72748 2473009 5469 403474810012231367476469 :=
  Cedar.page (i:=3866) (j:=30969828) (xs:=[⟨6563,31627892⟩,⟨10159,33337976⟩,⟨13755,35396053⟩,⟨18551,38443584⟩,⟨18715,38552900⟩,⟨22550,39159442⟩,⟨24835,40016864⟩,⟨27882,41546482⟩,⟨33214,44942715⟩,⟨36261,47164183⟩,⟨40325,50345877⟩,⟨45657,54795099⟩,⟨52767,61059821⟩,⟨59877,67578706⟩,⟨69357,76529525⟩,⟨79355,86181731⟩,⟨92686,99269803⟩,⟨110460,116962530⟩,⟨119982,126516222⟩,⟨123792,130376030⟩,⟨196373,205107497⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k11_0 : Reach false 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 0 2254080 2259580 :=
  reach (xs:=[⟨2254080,2259579,37207,343713,5764,577001325118968029460,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k11_1 : Reach false 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 1 2254080 2259580 :=
  reach (xs:=[⟨2254080,2259579,37207,343683,5762,577041903765024782106,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k11_2 : Reach false 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 2 2254080 2259580 :=
  reach (xs:=[⟨2254080,2259579,37207,343653,5760,577082760787862733762,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k11_3 : Reach false 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 3 2254080 2259580 :=
  reach (xs:=[⟨2254080,2259579,37207,343636,5759,577123612441084596773,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k11_4 : Reach false 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 4 2254080 2259580 :=
  reach (xs:=[⟨2254080,2259579,37207,343605,5757,577160677012029800474,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k11_5 : Reach false 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 5 2254080 2259580 :=
  reach (xs:=[⟨2254080,2259579,37207,343588,5756,577201171083774277334,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k11_6 : Reach false 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 6 2254080 2259580 :=
  reach (xs:=[⟨2254080,2259579,37207,343558,5754,577242008817291721496,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k11_7 : Reach false 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 7 2254080 2259580 :=
  reach (xs:=[⟨2254080,2259579,37207,343541,5753,577282843323705922787,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k11_8 : Reach true 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 7 2259580 2359580 :=
  reach (xs:=[⟨2259580,2322079,0,344903,5765,582393194998163941787,0,0,0,0⟩,⟨2322080,2359579,0,343429,5566,587030642597630582025,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k11 : Block 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 2254080 2259580 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k11_0
  · exact rCed7x9p3k11_1
  · exact rCed7x9p3k11_2
  · exact rCed7x9p3k11_3
  · exact rCed7x9p3k11_4
  · exact rCed7x9p3k11_5
  · exact rCed7x9p3k11_6
  · exact rCed7x9p3k11_7
theorem passCed7x9p3k11 : Block 9 7 365000 168320 41937 72748 3 2473009 5469 403474810012231367476469 2254080 2359580 := glue bCed7x9p3k11 (wide rCed7x9p3k11_8)
theorem sheetCed7x9p3k12 : Cedar.Page 9 7 3 7 365000 171121 42635 74862 2461063 5368 423796195302972335480901 :=
  Cedar.page (i:=3877) (j:=31043218) (xs:=[⟨6580,31703422⟩,⟨10184,33417520⟩,⟨13788,35480255⟩,⟨18595,38534831⟩,⟨18760,38645600⟩,⟨22666,39271795⟩,⟨24992,40154898⟩,⟨28095,41727816⟩,⟨33524,45212045⟩,⟨36626,47487333⟩,⟨40763,50742744⟩,⟨46192,55291826⟩,⟨53431,61691210⟩,⟨60670,68345523⟩,⟨70322,77477132⟩,⟨83894,90635055⟩,⟨91649,98263373⟩,⟨101991,108521943⟩,⟨115564,122092884⟩,⟨125744,132454955⟩,⟨199641,208541108⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k12_0 : Reach false 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 0 2359580 2370580 :=
  reach (xs:=[⟨2359580,2370579,36563,346814,5655,616739978002448723021,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k12_1 : Reach false 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 1 2359580 2370580 :=
  reach (xs:=[⟨2359580,2370579,36563,346798,5654,616787703870033553110,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k12_2 : Reach false 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 2 2359580 2370580 :=
  reach (xs:=[⟨2359580,2370579,36563,346781,5653,616832170151812191091,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k12_3 : Reach false 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 3 2359580 2370580 :=
  reach (xs:=[⟨2359580,2370579,36563,346751,5651,616878779493614220078,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k12_4 : Reach false 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 4 2359580 2370580 :=
  reach (xs:=[⟨2359580,2370579,36563,346734,5650,616922127273131379372,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k12_5 : Reach false 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 5 2359580 2370580 :=
  reach (xs:=[⟨2359580,2370579,36563,346717,5649,616967054600346548275,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k12_6 : Reach false 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 6 2359580 2370580 :=
  reach (xs:=[⟨2359580,2370579,36563,346687,5647,617013197591181682010,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k12_7 : Reach false 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 7 2359580 2370580 :=
  reach (xs:=[⟨2359580,2370579,36563,346671,5646,617061020787347696732,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k12_8 : Reach true 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 7 2370580 2570580 :=
  reach (xs:=[⟨2370580,2458079,0,347797,5658,621373667646878729076,0,0,0,0⟩,⟨2458080,2556516,0,348307,5479,634691448876372613948,0,0,0,0⟩,⟨2556517,2570579,0,348798,5483,636622154906047074453,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k12 : Block 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 2359580 2370580 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k12_0
  · exact rCed7x9p3k12_1
  · exact rCed7x9p3k12_2
  · exact rCed7x9p3k12_3
  · exact rCed7x9p3k12_4
  · exact rCed7x9p3k12_5
  · exact rCed7x9p3k12_6
  · exact rCed7x9p3k12_7
theorem passCed7x9p3k12 : Block 9 7 365000 171121 42635 74862 3 2461063 5368 423796195302972335480901 2359580 2570580 := glue bCed7x9p3k12 (wide rCed7x9p3k12_8)
theorem sheetCed7x9p3k13 : Cedar.Page 9 7 3 7 365000 175740 43919 78675 2450708 5320 459883994621870631768568 :=
  Cedar.page (i:=3897) (j:=31220501) (xs:=[⟨6615,31883484⟩,⟨10241,33607804⟩,⟨13866,35682538⟩,⟨18701,38754932⟩,⟨18867,38866020⟩,⟨22891,39526394⟩,⟨25285,40451229⟩,⟨28478,42093006⟩,⟨34065,45718286⟩,⟨41516,51456572⟩,⟨47103,56166455⟩,⟨54553,62783768⟩,⟨62003,69657608⟩,⟨71937,79083364⟩,⟨78921,85832543⟩,⟨88233,94941635⟩,⟨97545,104143366⟩,⟨109963,116517524⟩,⟨117723,124294932⟩,⟨123544,130252462⟩,⟨205030,214151481⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k13_0 : Reach false 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 0 2570580 2581580 :=
  reach (xs:=[⟨2570580,2581579,34956,353269,5615,686068466587305932044,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k13_1 : Reach false 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 1 2570580 2581580 :=
  reach (xs:=[⟨2570580,2581579,34956,353253,5614,686119081890450441694,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k13_2 : Reach false 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 2 2570580 2581580 :=
  reach (xs:=[⟨2570580,2581579,34956,353237,5613,686169700203721588400,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k13_3 : Reach false 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 3 2570580 2581580 :=
  reach (xs:=[⟨2570580,2581579,34956,353221,5612,686220323306562732544,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k13_4 : Reach false 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 4 2570580 2581580 :=
  reach (xs:=[⟨2570580,2581579,34956,353205,5611,686270949419875010512,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k13_5 : Reach false 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 5 2570580 2581580 :=
  reach (xs:=[⟨2570580,2581579,34956,353189,5610,686321580323254506568,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k13_6 : Reach false 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 6 2570580 2581580 :=
  reach (xs:=[⟨2570580,2581579,34956,353173,5609,686372231514670783284,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k13_7 : Reach false 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 7 2570580 2581580 :=
  reach (xs:=[⟨2570580,2581579,34956,353157,5608,686422893167600951648,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k13_8 : Reach true 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 7 2581580 2781580 :=
  reach (xs:=[⟨2581580,2694079,0,354810,5627,693067545699387064457,0,0,0,0⟩,⟨2694080,2781579,0,354605,5440,705566254746405005932,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k13 : Block 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 2570580 2581580 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k13_0
  · exact rCed7x9p3k13_1
  · exact rCed7x9p3k13_2
  · exact rCed7x9p3k13_3
  · exact rCed7x9p3k13_4
  · exact rCed7x9p3k13_5
  · exact rCed7x9p3k13_6
  · exact rCed7x9p3k13_7
theorem passCed7x9p3k13 : Block 9 7 365000 175740 43919 78675 3 2450708 5320 459883994621870631768568 2570580 2781580 := glue bCed7x9p3k13 (wide rCed7x9p3k13_8)
theorem sheetCed7x9p3k14 : Cedar.Page 9 7 3 7 365000 178522 44614 80114 1345798 980 497210428389416529431783 :=
  Cedar.page (i:=2899) (j:=23281519) (xs:=[⟨4672,23982135⟩,⟨7038,25816035⟩,⟨11473,29945254⟩,⟨17388,35819280⟩,⟨18614,35943844⟩,⟨20250,36486739⟩,⟨21885,37312958⟩,⟨24066,38700319⟩,⟨27882,41600109⟩,⟨32970,45973939⟩,⟨40125,52602973⟩,⟨49665,61847107⟩,⟨59205,71312771⟩,⟨71927,84106104⟩,⟨82659,94981848⟩,⟨96970,109552360⟩,⟨111280,124169495⟩,⟨130361,143704958⟩,⟨163752,177961396⟩,⟨208275,223709539⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rCed7x9p3k14_0 : Reach false 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 0 2781580 2803185 :=
  reach (xs:=[⟨2781580,2803184,34778,356287,5504,731891238145539520246,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k14_1 : Reach false 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 1 2781580 2803185 :=
  reach (xs:=[⟨2781580,2803184,34778,356271,5503,731947605881809636362,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k14_2 : Reach false 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 2 2781580 2803185 :=
  reach (xs:=[⟨2781580,2803184,34778,356255,5502,732003978919248014610,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k14_3 : Reach false 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 3 2781580 2803185 :=
  reach (xs:=[⟨2781580,2803184,34778,356239,5501,732060355505983724298,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k14_4 : Reach false 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 4 2781580 2803185 :=
  reach (xs:=[⟨2781580,2803184,34778,356223,5500,732116737394447117196,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k14_5 : Reach false 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 5 2781580 2803185 :=
  reach (xs:=[⟨2781580,2803184,34778,356207,5499,732173122832313751842,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k14_6 : Reach false 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 6 2781580 2803185 :=
  reach (xs:=[⟨2781580,2803184,34778,356191,5498,732229513572467496867,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k14_7 : Reach false 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 7 2781580 2803185 :=
  reach (xs:=[⟨2781580,2803184,34778,356175,5497,732285907862432742582,0,0,0,0⟩]) (by decide +kernel)
private theorem rCed7x9p3k14_8 : Reach true 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 7 2803185 2853185 :=
  reach (xs:=[⟨2803185,2853184,0,284245,980,734119932510057152134,0,0,0,0⟩]) (by decide +kernel)
private theorem bCed7x9p3k14 : Block 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 2781580 2803185 := by
  apply narrow
  intro g hg
  interval_cases g
  · exact rCed7x9p3k14_0
  · exact rCed7x9p3k14_1
  · exact rCed7x9p3k14_2
  · exact rCed7x9p3k14_3
  · exact rCed7x9p3k14_4
  · exact rCed7x9p3k14_5
  · exact rCed7x9p3k14_6
  · exact rCed7x9p3k14_7
theorem passCed7x9p3k14 : Block 9 7 365000 178522 44614 80114 3 1345798 980 497210428389416529431783 2781580 2853185 := glue bCed7x9p3k14 (wide rCed7x9p3k14_8)
end Pine71.Swell.Hemlock
end
