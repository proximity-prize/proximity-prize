import ProximityPrize.SubmissionLower.EntrySelect
import ProximityPrize.SubmissionLower.JetSelect
import ProximityPrize.SubmissionLower.SingleAffine
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.Guard107
import ProximityPrize.SubmissionLower.TailGuard
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.SingleBand
import ProximityPrize.SubmissionLower.JetGrant
import ProximityPrize.SubmissionLower.Plain107
import ProximityPrize.SubmissionLower.JetVanish
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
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
open Aster71.Step14
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
def SingleAffine.MixedPair(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),t<k+1∧y<r+1 ∧
  (SingleAffine.Offer (Affine.lane χ) b u a w l e k y∨SingleAffine.OfferF (Affine.lane χ) b u a w l e k y)

def SingleAffine.SimpleOffer(χ b u a l e q t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),q*t<6*radius (simpleIndex χ b u)*(k+1)∧y<r+1 ∧
  (SingleAffine.Offer (Affine.lane χ) b u a 0 l e k y∨SingleAffine.OfferF (Affine.lane χ) b u a 0 l e k y)

theorem SingleAffine.simpleOffer{u:ℕ}{xs:List Node}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:SingleAffine.lineChain χ b u a w l e 0 i xs=true):
  SingleAffine.SimpleOffer χ b u a l e q t (bdr (simpleIndex χ b u) q 0 i xs t):=by
 have hd:q*t/(6*radius (simpleIndex χ b u))≤u*w/(6*radius u):=by
  refine le_trans (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) ?_
  unfold simpleIndex radius
  split_ifs<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=SingleAffine.line_march he hd h
 have hr:0<6*radius (simpleIndex χ b u):=by unfold radius;split_ifs<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius (simpleIndex χ b u))]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)





theorem rejectSSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:SingleAffine.SimpleOffer χ b u₁ z₀ l e (Banner.width H) n r)
  (hd:d≤1059)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (mid_selectSExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (mid_auctionSelectSFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆




end Aster71.Swell
end
noncomputable section
namespace Aster71.Swell.SingleAffine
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
variable{σ:Affine.Scheme}
open Plane
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem rejectWide{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:Affine.budget σ b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Affine.Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (page:Affine.Basics σ b u₁ a w l e)(hRule:r₂=2∨r₂=3)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤1059)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (Affine.selectD hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (Affine.auctionSelectDF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


theorem rejectSeven(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:Affine.budget σ b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Affine.Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hW:Banner.width H=u₁)(h₇:u₁=7)
  (page:Affine.Basics σ b u₁ a w l e)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤1059)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (Affine.selectSeven hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (Affine.auctionSelectSevenF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end Aster71.Swell.SingleAffine
end
noncomputable section
namespace Aster71.Swell
section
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
open Aster71.Step14
variable{tailZ tailP tailL:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem selectSTailSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈SlopeTrim.roof φ l
   ⟨a,w,tailZ,tailP,tailL⟩ SlopeTrim.TailOrder.scale (n+1))
  (htail:weightedTotalDegree SlopeTrim.TailOrder.scale H=3)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:6*n<6*radius (simpleIndex χ b u₁)*(k+1))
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
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded_tail (A:=⟨a,w,tailZ,tailP,tailL⟩) hφ hf hsep hd hb hsmall hv hu htail h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (SlopeTrim.TailOrder.widen_plain hroof) (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr


theorem selectSFTailSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈SlopeTrim.roof φ l
   ⟨a,w,tailZ,tailP,tailL⟩ SlopeTrim.TailOrder.scale (n+1))
  (htail:weightedTotalDegree SlopeTrim.TailOrder.scale H=3)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:6*n<6*radius (simpleIndex χ b u₁)*(k+1))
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
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded_tail (A:=⟨a,w,tailZ,tailP,tailL⟩) hφ hf hsep hd hb hsmall hv hu htail h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (SlopeTrim.TailOrder.widen_plain hroof) (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr


theorem rejectSTailSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈SlopeTrim.roof φ l
   ⟨a,w,tailZ,tailP,tailL⟩ SlopeTrim.TailOrder.scale (n+1))
  (htail:weightedTotalDegree SlopeTrim.TailOrder.scale H=3)
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:SingleAffine.SimpleOffer χ b u₁ z₀ l e 6 n r)
  (hd:d≤1059)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectSTailSingle hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof htail page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectSFTailSingle hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof htail page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end
section
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
section
set_option maxHeartbeats 5200000
set_option maxRecDepth 22000
theorem JetTrace.sevenFurther(τ:JetTrace ρ fam D S)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈towerSpace φ (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈clearSet (toE H) jets (hits fam jets H))
  (h₁:47234*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy
 rw[hazard,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.triangle_four hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
  (τ.cost_eq ha hc a) h₁ h₂ hy

end
section
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
set_option maxHeartbeats 5200000
set_option maxRecDepth 22000
theorem n4Ty(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:14≤H.totalDegree)(ht:H.totalDegree≤15)
  (hsize:mid_cost 250219999999999998<(hits fam jets H).card)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.mid_graph_countC_five table (hh.short)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hsize.not_ge
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using mid_priceSpare14 hb ht))

theorem JetTraceCore.n4Ts{gap p:ℕ}(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hnomix:Raw.index H=7→pderiv 2 (pderiv 3 (toE H))=0)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+j)
  (hm:MidMeans ρ fam E H (data14 H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
  (hc:sheet.singleCheck (data14 H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.singleTerms hc
 let f:=data14 H r 0 gap p
 change sheet.singleSimple f j=true at htest
 rw[Aster71.Step14.Sheet.singleSimple,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,hrest⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hwin':x.sevenBasic Aster71.Contact.Triple.Seven.allowed (f.jetFund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.sevenBasic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 have hpay:=Bevel.Window.sevenLicensed hguard hr hdue (by
  intro h7 hb7 hal
  have hmix':=hnomix h7
  rw[pderiv_map,pderiv_map] at hmix'
  have hm₀:pderiv 2 (pderiv 3 H)=0:=by
   by_contra hne
   exact(base_ne (E:=E) hne) hmix'
  exact Aster71.Contact.Triple.Seven.allow_sound τ.oddSamples τ.tight h7 ht hm₀ rfl hs hμ hb7 hal)
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hmix:simpleIndex f.lane H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  intro heq
  by_cases hi:Raw.index H=5
  · exact hh.mixed hi
  unfold simpleIndex at heq
  split at heq
  next hχ=>
   have hc:mid_cost 250219999999999998<(hits fam jets H).card:=by
    have h:mid_cost (Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H))<(hits fam jets H).card:=hm.money
    rw[hχ.1] at h
    exact h
   intro hz
   have hr:=hcase.resolve_left (fun h=>hi h.1)
   exact n4Ty g hh hr.1 hr.2.1 hχ.2 hc ht hz
  exact(hi heq).elim
 by_cases hcut5:f.u=5∧0<sheet.cut
 · rw[if_pos hcut5,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=5:=hcut5.1
   have hwidth:Banner.width (toE H)=5:=
    le_antisymm (hq.trans hi.le) (Plane.mixed_width (hh.mixed hi))
   have hZ:Clipped.endWeight (toE H)≤5:=
    (Clipped.base_top _).le.trans ((Bevel.index_caps H).1.trans hi.le)
   have hP:Bevel.topPair (toE H)≤5:=
    (SlopeTrim.base_pair _).le.trans ((Bevel.index_caps H).2.trans hi.le)
   have hS:Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
   have hI:idx (toE H)=5:=(base_index _).trans hi
   let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
   have hA:A.allows (toE H):=by
    unfold SlopeTrim.FrameBounds.allows A
    dsimp only
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact⟨plan.meter.size,plan.meter.width,(Bevel.index_caps H).1.trans plan.meter.cap,
     (Bevel.index_caps H).2.trans plan.meter.joint,
     plan.meter.sloped.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw5:5≤ sheet.w:=hi.ge.trans hu
   have hw5':sheet.w-5≤ sheet.a-H.totalDegree:=by
    change sheet.w-Raw.index H≤ sheet.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=SlopeTrim.FiveOrder.direct hw₁ hy₂ hY₂ hw5' hy₃ hY₃ hw5 hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hI hZ hP hS hwidth
   have charge:=Nodes.bound hand (by decide:0<5) hnodes
   have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H))
     Banner.scale (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree
      (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
    unfold A
    rw[hz,hp,hwidth]
    exact charge
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.seven_weighted_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 (Or.inr (by rw[hz])) (Bevel.index_caps H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.plain_ord
    (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)))
    (π:=S.swap sheet.l) (fun P hv=>Bevel.stable_axis S P hv)
    hμ IRSProfile.card_index hpay hφ plan charge'
   simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
   have hwide:y∈Banner.roof φ sheet.l sheet.a sheet.w (n+1):=
    SlopeTrim.widen_plain (φ:=φ) (l:=sheet.l) (A:=A) (t:=n+1) hroof
   exact rejectSSingle (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
    hpermit ht' hmix hcase hφ hff ρ h₀ hwide page (SingleAffine.simpleOffer he hq hn hchain)
    τ.tight hstep (fun z hz i j h₁ h₂=>τ.toTrace.sevenFurther hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hcut5] at hrest
 by_cases hcut7:f.u=7∧0<sheet.cut
 · rw[if_pos hcut7,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=7:=hcut7.1
   have htail:weightedTotalDegree SlopeTrim.TailOrder.scale (toE H)=3:=
    SlopeTrim.TailOrder.width ((base_index _).trans hi) hh.full.derivative (hnomix hi) ht'
   have hZ:Clipped.endWeight (toE H)≤7:=
    (Clipped.base_top _).le.trans ((Bevel.index_caps H).1.trans hi.le)
   have hP:Bevel.topPair (toE H)≤7:=
    (SlopeTrim.base_pair _).le.trans ((Bevel.index_caps H).2.trans hi.le)
   have hS:Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
   have hI:idx (toE H)=7:=(base_index _).trans hi
   let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
   have hA:A.allows (toE H):=by
    unfold SlopeTrim.FrameBounds.allows A
    dsimp only
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact⟨plan.meter.size,plan.meter.width,(Bevel.index_caps H).1.trans plan.meter.cap,
     (Bevel.index_caps H).2.trans plan.meter.joint,
     plan.meter.sloped.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw7:7≤ sheet.w:=hi.ge.trans hu
   have hw7':sheet.w-7≤ sheet.a-H.totalDegree:=by
    change sheet.w-Raw.index H≤ sheet.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=SlopeTrim.TailOrder.direct hw₁ hy₂ hY₂ hw7' hy₃ hY₃ hw7 hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hI hZ hP hS htail
   have charge:=Nodes.bound hand (by decide:0<6) hnodes
   have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H))
     SlopeTrim.TailOrder.scale (weightedTotalDegree SlopeTrim.TailOrder.scale (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree
      (Raw.index H)) 6 t≤ sheet.c:=by
    unfold A
    rw[hz,hp,htail]
    exact charge
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.seven_weighted_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 (Or.inr (by rw[hz])) (Bevel.index_caps H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.TailOrder.ord_bound
    (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) 6)
    (π:=S.swap sheet.l) (fun P hv=>Bevel.stable_axis S P hv)
    hμ IRSProfile.card_index hpay hφ plan charge'
   simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
   have hqu:6≤Raw.index H:=by omega
   exact rejectSTailSingle (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
    hpermit ht' hmix hcase hφ hff ρ h₀ hroof htail page (SingleAffine.simpleOffer he hqu hn hchain)
    τ.tight hstep (fun z hz i j h₁ h₂=>τ.toTrace.sevenFurther hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hcut7] at hrest
 simp only[Bool.and_eq_true] at hrest
 obtain⟨⟨⟨h3,h4⟩,h5⟩,h6⟩:=hrest
 have charge: ∑t∈range (sheet.w+1),Banner.increment sheet.a sheet.w H.totalDegree
   (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
  have hw':Banner.width (toE H)=3∨Banner.width (toE H)=4 ∨
    Banner.width (toE H)=5∨Banner.width (toE H)=6:=by
   clear * - hw
   omega
  have ha':∃c d:ℕ,2*c+3*d=Banner.width (toE H)∧c+d≤H.totalDegree:=by
   have hbmin:3≤H.totalDegree:=by
    clear * - hcase
    omega
   clear * - hw' hbmin
   rcases hw' with h|h|h|h
   · exact⟨0,1,by omega,by omega⟩
   · exact⟨2,0,by omega,by omega⟩
   · exact⟨1,1,by omega,by omega⟩
   exact⟨0,2,by omega,by omega⟩
  have hplan:=ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<Banner.width (toE H):=by clear * - hw;omega
  refine Nodes.bound hplan hpos ?_
  rcases hw' with hw'|hw'|hw'|hw'
  · rw[hw']
    exact h3
  · rw[hw']
    exact h4
  · rw[hw']
    exact h5
  have hu7:f.u=7:=by
   change Raw.index H=7
   clear * - hcase hq hw'
   omega
  rw[hw']
  rw[if_pos hu7] at h6
  exact h6
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.seven_full_vault hh.toAtom τ.positive
  (Bevel.index_caps H).1 (by rw[hz]) (Bevel.index_caps H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
 exact rejectSSingle (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
  hpermit ht' hmix hcase hφ hff ρ h₀ hroof page (SingleAffine.simpleOffer he hq hn hchain)
  τ.tight hstep (fun z hz i j h₁ h₂=>τ.toTrace.sevenFurther hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
end
end
end Aster71.Swell
end
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
inductive PlainSingleReady14(b u g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.SingleCovered ⟨b,u,3,0,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.SingleCovered ⟨b,u,3,0,1,0⟩ g i j)
   (h₂:Aster71.Step14.SingleCovered ⟨b,u,3,0,2,0⟩ g i j)
 | spare (hu:u=7) (hl:14≤b) (hr:b≤15)
   (h₁:Aster71.Step14.SingleCovered ⟨b,u,3,0,1,0⟩ g i j)
 | crest (h:∀d,b+g≤d+u→d≤b→ Aster71.Step14.SingleCovered ⟨b,u,3,0,0,d⟩ g i j)

theorem JetTraceCore.n4Oj(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hnomix:Raw.index H=7→pderiv 2 (pderiv 3 (toE H))=0)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:PlainSingleReady14 H.totalDegree (Raw.index H) v i j):False:=by
 have finish (gap p:ℕ) (hm:MidMeans ρ fam E H (data14 H 3 0 gap p))
   (hp:p=0∨3≤p)
   (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
   (cv:Aster71.Step14.SingleCovered (data14 H 3 0 gap p) v i j):False:=by
  obtain⟨sheet,x,h₁,h₂,hc⟩:=cv _ hl hr
  exact τ.n4Ts g hh hd hgate hcase ht hnomix hw hs hm hp hcre hc h₁ h₂
 cases hc with
 | fixed cv=>exact finish 0 0 (MidMeans.standard hh rfl) (Or.inl rfl) (by omega) cv
 | spare hu hb ht₀ h₁=>
  by_cases hg:twoSpare14 ρ fam E H
  · refine finish 1 0 ⟨?_,fun _=>hg⟩ (Or.inl rfl) (by omega) h₁
    simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  exact n4Ty g hh hu hb ht₀ hv ht (hnomix hu)
 | pair h₁ h₂=>
  by_cases hg:twoSpare14 ρ fam E H
  · refine finish 1 0 ⟨?_,fun _=>hg⟩ (Or.inl rfl) (by omega) h₁
    simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  refine finish 2 0 ⟨?_,fun h=>by cases h⟩ (Or.inl rfl) (by omega) h₂
  simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv
 | crest cv=>
  obtain⟨y,hy,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
   (fun z=>Finsupp.weight slope z)
  have ht':Finsupp.weight slope y=topSlope H:=he.symm
  have hd':y.degree≤H.totalDegree:=le_totalDegree hy
  have hw':Contact.ord y≤Raw.index H:=Finset.le_sup (f:=fun z:Shape=>Contact.ord z) hy
  have hmin:H.totalDegree+v≤y.degree+Raw.index H:=by
   clear * - ht' hw' hs
   rw[slope_eq] at ht'
   rw[Contact.ord_eq] at hw'
   omega
  have hn:3≤y.degree:=by clear * - hmin hcase;omega
  exact finish 0 y.degree (MidMeans.standard hh rfl) (Or.inr hn) (fun _=>⟨y,hy,ht',rfl⟩)
   (cv y.degree hmin hd')
end Aster71.Swell
end
