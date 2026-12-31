import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.JetSelect
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
section
theorem mid_selectMExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roofLin φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.widthLin H*n<2*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
end
section
open Aster71.Step14
theorem mid_selectSExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
end
section
theorem mid_selectPairExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hW:DoubleCut.spanIndex 2 H=4)(hu:n<k+1)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*(2*n)<6*2*(k+1):=by omega
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
end
section
theorem mid_auctionSelectMFExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roofLin φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.widthLin H*n<2*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr

theorem mid_auctionSelectPairFExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hW:DoubleCut.spanIndex 2 H=4)(hu:n<k+1)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*(2*n)<6*2*(k+1):=by omega
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr
open Aster71.Step14

theorem mid_auctionSelectSFExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr
end
end Aster71.Swell
end
