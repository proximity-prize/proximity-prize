import ProximityPrize.SubmissionLower.SquareReady
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.SquareAffine
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell.Affine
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
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:MidRate}{basis:family.MidBasis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{σ:Scheme}
open Plane
theorem squareFuel_le(hx:floorCash u₁≤squareFuel σ b u₁):
  1000000*((squareFuel σ b u₁:ℚ)+18)+Layers.discard b u₁≤σ.1.2.1:=by
 have h:720*(1000000*(squareFuel σ b u₁+18))+Tests.fee b u₁ b u₁≤720*σ.1.2.1:=by
  unfold squareFuel at *
  unfold floorCash at hx
  split at hx<;>omega
 have h':720*(1000000*((squareFuel σ b u₁:ℚ)+18))+(Tests.fee b u₁ b u₁:ℚ)≤720*(σ.1.2.1:ℚ):=by
  exact_mod_cast h
 rw[fee_eq] at h'
 unfold Layers.discard
 linarith only[h']


theorem square_clear_price(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (σ.1.2.1)<I₀.card)(hx:floorCash u₁≤squareFuel σ b u₁):
  1000000*((squareFuel σ b u₁:ℚ)+18)<1000/1003*((clearSet H J I₀).card:ℚ) ∧
  60000000000000000≤(clearSet H J I₀).card ∧
   (vertical u₁≤7∨90000000000000000≤(clearSet H J I₀).card):=by
 have hs:=h.mid_singular g.toMidSetup
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (clearSet H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have ht:1000000*((squareFuel σ b u₁:ℚ)+18)<1000/1003*((clearSet H J I₀).card:ℚ):=by
  have hm:=mid_discard_dom h.low h.small
  linarith only[hs,hc,hm,squareFuel_le hx,mid_budget_lt hn]
 refine⟨ht,?_⟩
 have h₁:1000000*(squareFuel σ b u₁+18)<(clearSet H J I₀).card:=by exact_mod_cast mid_restore ht
 unfold floorCash at hx
 split at hx
 next he=>exact⟨by omega,Or.inl (by rw[he];decide)⟩
 exact⟨by omega,Or.inr (by omega)⟩
end Aster71.Swell.Affine
end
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
theorem square_select(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (χ)<I₀.card)(hx:floorCash u₁≤Affine.squareFuel (Affine.squareLane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:SquareReach φ H a w l n h)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:n≤k)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.squareFuel (Affine.squareLane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_regular hh g hn hgate hp hr hφ hf
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 obtain⟨⟨s₀,hs₀⟩,hG⟩:=hroof
 have hguard:Guarded E δ h k:=fun f hf' he hgt=>
  hG g.d δ hφ hf hsep hd hb hsmall f hf' he (hu.trans_lt hgt)
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hs₀ (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (Affine.square_clear_price (σ:=Affine.squareLane χ) hh g hinc hx).1 hsum

theorem square_auction(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (χ)<I₀.card)(hx:floorCash u₁≤Affine.squareFuel (Affine.squareLane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:SquareReach φ H a w l n h)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:n≤k)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.squareFuel (Affine.squareLane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_regular hh g hn hgate hp hr hφ hf
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 obtain⟨⟨s₀,hs₀⟩,hG⟩:=hroof
 have hguard:Guarded E δ h k:=fun f hf' he hgt=>
  hG g.d δ hφ hf hsep hd hb hsmall f hf' he (hu.trans_lt hgt)
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hs₀ (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (Affine.square_clear_price (σ:=Affine.squareLane χ) hh g hinc hx).1 hsum

theorem square_reject(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost χ<I₀.card)(hx:floorCash u₁≤Affine.squareFuel (Affine.squareLane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)(ρ:K→+*k₀)
  (h₀:h≠0)(hroof:SquareReach φ H a w l k h)
  (hsmall:b*a<2130706433)(hl:l<18000000)(hpos:0<e)
  {xs:Step14.Nodes}(hk₀:k≤u₁*w/(6*radius u₁))
  (chain:SquareAffine.lineChain χ b u₁ a w l e 0 xs.origin xs.rest=true)
  (hd:d≤1042)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤march k 0 xs.origin xs.rest→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨s,y,hu,hy,ho|ho⟩:=SquareAffine.line_march hpos hk₀ chain
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope hpos
   refine(hcost.squareToll hp hl hμ hk).not_gt
    (square_select hh g hn hgate hinc hx hp hr hφ hf ρ h₀ hroof hsmall hl hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<(march k 0 xs.origin xs.rest:ℚ)+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope hpos
   have hs:0<s:=by exact_mod_cast ho.step
   refine(hcost.squareToll hp hl hμ hs hk).not_gt
    (square_auction hh g hn hgate hinc hx hp hr hφ hf ρ h₀ hroof hsmall hl hμ hs hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<(march k 0 xs.origin xs.rest:ℚ)+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end Aster71.Swell
end
