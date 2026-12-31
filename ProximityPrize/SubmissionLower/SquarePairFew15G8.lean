import ProximityPrize.SubmissionLower.SquarePairCut
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.SquareAffine
import ProximityPrize.SubmissionLower.SquareWindow
import ProximityPrize.SubmissionLower.PairShift
import ProximityPrize.SubmissionLower.BevelCouple
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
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
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

theorem JetTrace.square_further(τ:JetTrace ρ fam D S)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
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


open Step14
variable{N Hmax χ gap Z₀:ℕ}{x:Bevel.Window}{xs:Nodes}

theorem square_few_money(hgrand:264940000000000000≤fam.labels.card)
  (hs:¬ SufficientOutside ρ fam E H):
  mid_cost (264939999998000000*1000/1003)<(hits fam jets H).card:=by
 have he:(hits fam jets H).card +
   (fam.labels.filter fun z=>eval (jets z) (toE H)≠0).card=fam.labels.card:=
  card_filter_add_card_filter_not (s:=fam.labels) (fun z=>eval (jets z) (toE H)=0)
 unfold SufficientOutside at hs
 have h:mid_cost (264939999998000000*1000/1003)≤264939999998000000:=by decide
 exact h.trans_lt (by omega)

theorem JetTrace.square_finish(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)
  (hn:N≤D.natDegree)(ht:D.natDegree≤Hmax)(hmax:Hmax≤1042)
  (hu:Raw.index H≤12)
  (hs:Bevel.topSlope H≤H.totalDegree+gap)
  (hsl:Bevel.topSlope H=H.totalDegree+gap∨a-H.totalDegree+(w-Raw.index H)≤a+w-x.trim-(H.totalDegree+gap))
  (hZ:Clipped.endWeight H≤t)
  (hz₀:Clipped.endWeight H=t∨w-Raw.index H≤Z₀-t)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hinc:mid_cost χ<(hits fam jets H).card)
  (hx:floorCash (Raw.index H)≤Affine.squareFuel (Affine.squareLane χ) H.totalDegree (Raw.index H))
  (hsmall:H.totalDegree*a<2130706433)(hl:l<18000000)(hpos:0<e)
  (chain:SquareAffine.lineChain χ H.totalDegree (Raw.index H) a w l e 0 xs.origin xs.rest=true)
  (hwin:x.square N Hmax H.totalDegree (Raw.index H) gap a w Z₀ w t (Raw.index H) l e c=true)
  (hlo:x.lower≤altitude (131071+D.natDegree) H)
  (hhi:altitude (131071+D.natDegree) H≤x.upper)
  (hout:x.rebate=0∨SufficientOutside ρ fam E H)
  (hready:∀(L:Type)[Field L][Algebra E L](ψ:MvPolynomial Coord E →ₐ[E] L),
   Banner.principal ψ (toE H) →
   SlopeTrim.FrameBounds.allows ⟨a,w,Z₀,w,a+w-x.trim⟩ (toE H) →
   SquareReady ψ (toE H) ⟨a,w,Z₀,w,a+w-x.trim⟩ l c xs):
  False:=by
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.square_sound hwin (hmax.trans (by decide))
  hn ht hlo hhi (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,ψ,hψ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hpay:=Bevel.Window.squareLicensed (μ:=μ) hguard hhi
  (hout.imp_right fun he=>τ.square_floor x.order he hμ)
 have hA:SlopeTrim.FrameBounds.allows ⟨a,w,Z₀,w,a+w-x.trim⟩ (toE H):=by
  unfold SlopeTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope]
  exact⟨plan.meter.size,plan.meter.width,hZ.trans plan.meter.cap,
   (Bevel.index_caps H).2.trans plan.meter.joint,hs.trans plan.meter.sloped⟩
 obtain⟨ω,M,K₀,hω,hK,charge,access⟩:=hready L ψ hψ hA
 obtain⟨n,hn',P,hP,hroof,h₀⟩:=SlopeTrim.weighted_square hh.toAtom τ.positive
  hZ hz₀ (Bevel.index_caps H).2 (Or.inr le_rfl) hs hsl le_rfl
  (ω:=ω) (spanMax:=M) (Lmax:=a+w-x.trim) hω
  (bdr:=fun i=>march (K₀ i) 0 xs.origin xs.rest)
  (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv)
  hμ IRSProfile.card_index hpay hψ plan charge
 simp only[Bevel.payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hP
 have hk:=hK n hn'
 rw[base_index] at hk
 obtain⟨table⟩:=g.table
 exact square_reject (a:=a) (w:=w) (l:=l) (xs:=xs) hh.full table hh.raised hgate hinc hx
  hh.band hh.short hψ hff ρ h₀ (access n hn' P h₀ hroof)
  hsmall hl hpos hk chain (ht.trans hmax) hstep
  (fun z hz i j h₁ h₂=>τ.square_further hh.toPrimeCase hu hμ hψ hallow hP hz h₁ h₂)

end Aster71.Swell
end
end
end
section
set_option Elab.async false
set_option autoImplicit false
namespace Aster71.Hinge
section
open Finset
variable{a w k p b m j δ P R v:ℕ}
private theorem tail_shift_four(hv:m+P+R≤a+v)(hp:4≤P)
  (hb:b≤a)(hj:j≤ m):
  tail a m P R≤tail (a-b) (m-j) (P-4) R+triangle (R+1)*(v*(j+4-b)):=by
 unfold tail tailLoss
 refine tail_mono _ fun d t _ _=> ?_
 refine(loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by omega)

/-- Decreasing width by eight and the pair cutoff by four preserves every row length. -/
def budgetPairEight(a w p m b j:ℕ):ℕ:=
 rows w p*(peak a w p m*(j+4-b))

theorem pair_correction_eight(hp:4≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤ m):
  correction a w p m≤correction (a-b) (w-8) (p-4) (m-j)+budgetPairEight a w p m b j:=by
 rw[budgetPairEight,rows_eq hw,correction,correction,tower,
   show(w-8)/2-(p-4)=w/2-p by omega,sum_mul, ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-8-2*(p-4+1+i)=w-2*(p+1+i) by omega,
   show p-4+1+i=p+1+i-4 by omega]
 exact tail_shift_four (by unfold peak;omega) (by omega) hb hj

def pairApprovedEight(a w k p b m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-8) (k-2) (p-4) (m-j) &&
  decide (b≤a∧j≤ m∧w-8-3*(k-2+1)≤w-3*(k+1)∧4≤p ∧
   value a w k p m+12*(pairFee a w k m b 8 2 j+budgetPairEight a w p m b j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-8) (k-2) (p-4) (m-j))

theorem pairApprovedEight_le(h:pairApprovedEight a w k p b m δ j=true):
  bill a w k p m≤δ+bill (a-b) (w-8) (k-2) (p-4) (m-j):=by
 simp only[pairApprovedEight,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hg⟩:=h
 have hs:=allowed_scope h₁
 have x:=bill_value hs
 have y:=bill_value (allowed_scope h₂)
 have he:=pair_correction_eight hp hs.cut hb hj
 have hf:Trim.errorFix (a-b) (w-8) (k-2) (m-j) ≤
   Trim.errorFix a w k m+pairFee a w k m b 8 2 j:=by
  unfold Trim.errorFix pairFee
  exact Trim.change_bound hk (Nat.sub_le k 2)
 omega

end
section
variable{a w k p b m j δ:ℕ}
def pairApprovedNEight(a w k p b m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-8) (k-2) (p-4) (m-j) &&
  decide (b≤a∧j≤ m∧w-8-3*(k-2+1)≤w-3*(k+1)∧4≤p) &&
  paySide a w k p m (a-b) (w-8) (k-2) (p-4) (m-j)
   (pairFee a w k m b 8 2 j+budgetPairEight a w p m b j) δ

theorem pairApprovedNEight_sound(h:pairApprovedNEight a w k p b m δ j=true):
  pairApprovedEight a w k p b m δ j=true:=by
 simp only[pairApprovedNEight,Bool.and_eq_true,decide_eq_true_eq] at h
 simp only[pairApprovedEight,Bool.and_eq_true,decide_eq_true_eq]
 obtain⟨⟨ha,hb,hj,hk,hp⟩,hf⟩:=h
 exact⟨ha,hb,hj,hk,hp,paySide_sound hf⟩

end
end Aster71.Hinge
namespace Aster71.Bevel
variable{b u a w z p t₀ r₀ m j δ:ℕ}
def bulkTestEight(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 decide (u=8∧t₀=2∧r₀=4∧3*z≤w∧3*(z-2)≤w-8) &&
  Hinge.pairApprovedNEight a w z p b m δ j

theorem bulkTestEight_sound(h:bulkTestEight b u a w z p t₀ r₀ m j δ=true):
  bulk a w z p m≤δ+bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j):=by
 simp only[bulkTestEight,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨rfl,rfl,rfl,hz,hk⟩,hh⟩:=h
 rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
 exact Hinge.pairApprovedEight_le (Hinge.pairApprovedNEight_sound hh)

end Aster71.Bevel
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Contact Swell Biv
variable{a b c d e g h j l m p r t u w y z L N Hmax G M B C δ L₀ L₁ t₀ r₀ Y₀ Y₁:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def square_pair_anchor(u w θ j:ℕ):ℕ:=
 max θ (max ((3*w+1)/2) ((3*(w-u)+1)/2+j))

def rebatePairTest(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=fastLine (a-b) (w-u) Y₁ (m-j)+shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let income:=fastLine a w Y₀ m+δ
 decide (out≤ income) && bulkTestEight b u a w z p t₀ r₀ m j (income-out)

theorem rebatePair_sound(hc:Y₁≤Y₀)(h:Fits a w z p Y₀ m)
  (h':Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
  (he:rebatePairTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true):
  bill a w z p (a+w-Y₀) m ≤
  δ+bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[rebatePairTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
 have hb:=bulkTestEight_sound he.2
 rw[add_comm δ]
 refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
 unfold bulk at hb
 unfold shock at he hb
 omega

def adjustedPairTest(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 let trim:=adjust b u a w z p t₀ r₀ L₁ (a+w-L₀) t j
 let U:=a+w-trim
 let v:=a-b+(w-u)-(U-L₁)
 decide (L₀≤U∧U-L₁≤a-b+(w-u)∧v≤trim) &&
  checksFit a w z p trim t && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v (t-j) &&
  rebatePairTest b u a w z p t₀ r₀ trim v t j c

theorem adjustedPair_sound(ht:adjustedPairTest b u a w z p t₀ r₀ L₀ L₁ m j c=true):
  ∃U,L₀≤U∧bill a w z p U m ≤
   c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold adjustedPairTest at ht
 simp only[Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨⟨hu,hv,hy⟩,h₁⟩,h₂⟩,h⟩:=ht
 refine⟨_,hu,?_⟩
 have hm:=rebatePair_sound hy (fit_sound h₁) (fit_sound h₂) h
 rwa[Nat.sub_sub_self hv] at hm

def feeAtPair(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if a+w≤L₀ then
  decide (a-b+(w-u)≤L₀-L₁) && bulkTestEight b u a w z p t₀ r₀ t j c
 else adjustedPairTest b u a w z p t₀ r₀ L₀ L₁ t j c

theorem feeAtPair_sound
  (hf:feeAtPair b u a w z p t₀ r₀ L₀ L₁ m j c=true):
  ∃U,L₀≤U∧bill a w z p U m ≤
   c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold feeAtPair at hf
 split at hf
 next hz=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hf
  refine⟨L₀,le_rfl,?_⟩
  rw[bill_full hz,bill_full hf.1]
  exact bulkTestEight_sound hf.2
 exact adjustedPair_sound hf


namespace EightRapid
open Contact Swell Biv
section
variable (lineCost : ℕ → ℕ → ℕ → ℕ → ℕ)
local infixl:65 " +ₕ " => Nat.add
local infixl:65 " -ₕ " => Nat.sub
local infixl:70 " *ₕ " => Nat.mul
local infixl:70 " /ₕ " => Nat.div
local infixl:70 " %ₕ " => Nat.mod
private def valN {A : Sort _} (x:ℕ) (f:ℕ→A) : A := Nat.casesOn (Nat.add x 1) (f 0) f
private theorem valN_eq {A : Sort _} (x:ℕ) (f:ℕ→A) : valN x f = f x := rfl


private def qextra(Y₀ X₀ d:ℕ):=
 ((X₀ /ₕ 2 +ₕ 1) *ₕ (X₀ /ₕ 2 +ₕ 2) /ₕ 2) *ₕ ((X₀ +ₕ 1) *ₕ (Y₀ /ₕ 2 +ₕ 1)) *ₕ ((d +ₕ 2) /ₕ 3 +ₕ 1)

private def qshock(a w z Y₀ m a' w' z' Y₁ m':ℕ):=
 qextra Y₀ (m' +ₕ w' +ₕ Y₁ -ₕ (a' +ₕ 4 *ₕ z')) (m' +ₕ w' +ₕ a +ₕ 4 *ₕ z -ₕ (m +ₕ w +ₕ a' +ₕ 4 *ₕ z'))

private def qlocalTrim(a w z p R y m b:ℕ):=
 valN (min y (min (a -ₕ m -ₕ b) ((a +ₕ 4 *ₕ p -ₕ m -ₕ w) /ₕ 3))) fun t=>
 if R=0 then t else min t (min ((a +ₕ 3 *ₕ R -ₕ m -ₕ w) /ₕ 2) ((2 *ₕ a +ₕ 6 *ₕ R -ₕ 2 *ₕ m -ₕ 2 *ₕ w -ₕ 2 *ₕ z) /ₕ 3))

private def qtrimAt(b u a w z p R t r s g y m j:ℕ):=
 if z=w∧p=w then y else
 min (qlocalTrim a w z p R y m b)
  (qlocalTrim (a -ₕ b) (w -ₕ u) (z -ₕ t) (p -ₕ r) (R -ₕ s) (y +ₕ g -ₕ u) (m -ₕ j) 0 +ₕ u -ₕ g)

private def qrebatePairTest(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=lineCost (a -ₕ b) (w -ₕ u) Y₁ (m -ₕ j) +ₕ qshock a w z Y₀ m (a -ₕ b) (w -ₕ u) (z -ₕ t₀) Y₁ (m -ₕ j)
 let income:=lineCost a w Y₀ m +ₕ δ
 decide (out≤ income) && bulkTestEight b u a w z p t₀ r₀ m j (income -ₕ out)

private def qadjustedPairTest(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 let trim:=adjust b u a w z p t₀ r₀ L₁ (a +ₕ w -ₕ L₀) t j
 let U:=a +ₕ w -ₕ trim
 let v:=a -ₕ b +ₕ (w -ₕ u) -ₕ (U -ₕ L₁)
 decide (L₀≤U∧U -ₕ L₁≤a -ₕ b +ₕ (w -ₕ u)∧v≤trim) &&
  checksFit a w z p trim t && checksFit (a -ₕ b) (w -ₕ u) (z -ₕ t₀) (p -ₕ r₀) v (t -ₕ j) &&
  qrebatePairTest lineCost b u a w z p t₀ r₀ trim v t j c

private def qfeeAtPair(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if a +ₕ w≤L₀ then
  decide (a -ₕ b +ₕ (w -ₕ u)≤L₀ -ₕ L₁) && bulkTestEight b u a w z p t₀ r₀ t j c
 else qadjustedPairTest lineCost b u a w z p t₀ r₀ L₀ L₁ t j c


def test(b u a w z p t r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧t≤z∧r≤p∧b +ₕ g≤a +ₕ w -ₕ y) &&
 hotTest (a -ₕ b) (w -ₕ u) (z -ₕ t) (p -ₕ r) m &&
 Tests.check (fun j=>
  valN (square_pair_anchor u w (payAt m e 0 j) j) fun θ=>
  valN (a +ₕ w -ₕ qtrimAt b u a w z p 0 t r 0 g y θ j) fun U=>
  decide (payAt m e 0 j≤θ∧θ≤m∧a +ₕ w -ₕ y≤U∧B *ₕ Vault.deficit M j≤δ +ₕ C) &&
  qfeeAtPair lineCost b u a w z p t r U (b +ₕ g) θ j (δ +ₕ C -ₕ B *ₕ Vault.deficit M j)) (b +ₕ u +ₕ 1)
end
end EightRapid

private def squarePairCheckSpec(b u a w z p t r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧t≤z∧r≤p∧b+g≤a+w-y) &&
 hotTest (a-b) (w-u) (z-t) (p-r) m &&
 Tests.check (fun j=>
  let θ:=square_pair_anchor u w (payAt m e 0 j) j
  let U:=a+w-trimAt b u a w z p 0 t r 0 g y θ j
  decide (payAt m e 0 j≤θ∧θ≤m∧a+w-y≤U∧B*Vault.deficit M j≤δ+C) &&
  feeAtPair b u a w z p t r U (b+g) θ j (δ+C-B*Vault.deficit M j)) (b+u+1)

def squarePairCheck := EightRapid.test Rapid.line

private theorem squarePairCheck_eq : squarePairCheck = squarePairCheckSpec := by
  unfold squarePairCheck
  rw [Aster71.Step14.FastWindows.lineCost_eq]
  rfl

theorem squarePairCheck_sound(h₀:squarePairCheck b u a w z p t r G y m e δ M B C=true)
  (L h:ℕ):
  SquareSlide ⟨M,B,C⟩ 0 b u a w z p (a+w-y) t r (b+G) m e δ L h:=by
 simp only[squarePairCheck_eq,squarePairCheckSpec,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hθ,hm,hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAtPair_sound hf
 refine⟨U,_,hU.trans hu,hθ,hm,?_⟩
 dsimp only
 omega

def Window.squarePair(x:Window)(N Hmax:ℕ)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.squareGuard N Hmax b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge x.charge c (max x.lower ((131071+N)*b)) N && edge x.charge c (max x.lower ((131071+Hmax)*b)) Hmax &&
 edge x.charge c x.upper N && edge x.charge c x.upper Hmax &&
 squarePairCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.squarePair_sound{x:Window}
  (hx:x.squarePair N Hmax b u g a w z p t r l d c=true)
  (hMax:Hmax≤1091)(hn:N≤h)(hh:h≤Hmax)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.squareGuard N Hmax b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  SquarePlan x.squareFund 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride x.charge c:=by
 simp only[squarePair,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[squareGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+N) x.upper x.level x.stride:=⟨by omega,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+N) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+N)*b∨(131071+Hmax)*b≤x.lower:=hi
 have hleft:=corner_soundB hM hN hF hG h₀
 exact⟨he,Tilt.squareDown ha hn hr (hh.trans hMax),squarePairCheck_sound hm _ _,hL,hL₀,hL₁,hw,
  Tilt.square_from hMax hn ha hi' hj hleft
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end Aster71.Bevel
end
set_option linter.all false
set_option linter.unusedSectionVars false
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

open Step14
variable{N Hmax χ gap Z₀:ℕ}{x:Bevel.Window}{xs:Nodes}

theorem JetTrace.square_pair_finish(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)
  (hn:N≤D.natDegree)(ht:D.natDegree≤Hmax)(hmax:Hmax≤1042)
  (hu:Raw.index H≤12)
  (hs:Bevel.topSlope H≤H.totalDegree+gap)
  (hsl:Bevel.topSlope H=H.totalDegree+gap∨a-H.totalDegree+(w-Raw.index H)≤a+w-x.trim-(H.totalDegree+gap))
  (hZ:Clipped.endWeight H≤t)
  (hz₀:Clipped.endWeight H=t∨w-Raw.index H≤Z₀-t)
  (hr:Bevel.topPair H=4)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hinc:mid_cost χ<(hits fam jets H).card)
  (hx:floorCash (Raw.index H)≤Affine.squareFuel (Affine.squareLane χ) H.totalDegree (Raw.index H))
  (hsmall:H.totalDegree*a<2130706433)(hl:l<18000000)(hpos:0<e)
  (chain:SquareAffine.lineChain χ H.totalDegree (Raw.index H) a w l e 0 xs.origin xs.rest=true)
  (hwin:x.squarePair N Hmax H.totalDegree (Raw.index H) gap a w Z₀ p t 4 l e c=true)
  (hlo:x.lower≤altitude (131071+D.natDegree) H)
  (hhi:altitude (131071+D.natDegree) H≤x.upper)
  (hout:x.rebate=0∨SufficientOutside ρ fam E H)
  (hready:∀(L:Type)[Field L][Algebra E L](ψ:MvPolynomial Coord E →ₐ[E] L),
   Banner.principal ψ (toE H) →
   SlopeTrim.FrameBounds.allows ⟨a,w,Z₀,p,a+w-x.trim⟩ (toE H) →
   SquareReady ψ (toE H) ⟨a,w,Z₀,p,a+w-x.trim⟩ l c xs):
  False:=by
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.squarePair_sound hwin (hmax.trans (by decide))
  hn ht hlo hhi (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,ψ,hψ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hpay:=Bevel.Window.squareLicensed (μ:=μ) hguard hhi
  (hout.imp_right fun he=>τ.square_floor x.order he hμ)
 have hA:SlopeTrim.FrameBounds.allows ⟨a,w,Z₀,p,a+w-x.trim⟩ (toE H):=by
  unfold SlopeTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope]
  exact⟨plan.meter.size,plan.meter.width,hZ.trans plan.meter.cap,
   hr.le.trans plan.meter.joint,hs.trans plan.meter.sloped⟩
 obtain⟨ω,M,K₀,hω,hK,charge,access⟩:=hready L ψ hψ hA
 obtain⟨n,hn',P,hP,hroof,h₀⟩:=SlopeTrim.weighted_square hh.toAtom τ.positive
  hZ hz₀ hr.le (Or.inl hr) hs hsl le_rfl
  (ω:=ω) (spanMax:=M) (Lmax:=a+w-x.trim) hω
  (bdr:=fun i=>march (K₀ i) 0 xs.origin xs.rest)
  (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv)
  hμ IRSProfile.card_index hpay hψ plan charge
 simp only[Bevel.payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hP
 have hk:=hK n hn'
 rw[base_index] at hk
 obtain⟨table⟩:=g.table
 exact square_reject (a:=a) (w:=w) (l:=l) (xs:=xs) hh.full table hh.raised hgate hinc hx
  hh.band hh.short hψ hff ρ h₀ (access n hn' P h₀ hroof)
  hsmall hl hpos hk chain (ht.trans hmax) hstep
  (fun z hz i j h₁ h₂=>τ.square_further hh.toPrimeCase hu hμ hψ hallow hP hz h₁ h₂)

end Aster71.Swell
end
end
end
section
set_option Elab.async false
noncomputable section
namespace Aster71.Swell
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests Bevel Step14
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
def squarePairFewMoney:ℕ:=264939999998000000*1000/1003

structure SquarePairFewCard where
 a:ℕ
 w:ℕ
 z:ℕ
 p:ℕ
 l:ℕ
 e:ℕ
 c:ℕ
 y:ℕ
 xs:Nodes

def SquarePairFewCard.good(s:SquarePairFewCard)(b G:ℕ):Bool:=
 decide (floorCash 8≤cash b 8 ∧
  floorCash 8≤Affine.squareFuel (Affine.squareLane squarePairFewMoney) b 8 ∧
  b*s.a<2130706433∧s.l<18000000∧0<s.e) &&
 SquareAffine.lineChain squarePairFewMoney b 8 s.a s.w s.l s.e 0 s.xs.origin s.xs.rest &&
 pairCheck s.a s.w s.z s.p b 8 2 4 s.y G s.c s.xs

def SquarePairFewCard.valid(s:SquarePairFewCard)(b G:ℕ)(x:Bevel.Window):Bool:=
 decide (x.trim=s.y∧x.rebate=0) &&
 x.squarePair 981 1042 b 8 G s.a s.w s.z s.p 2 4 s.l s.e s.c

def SquarePairFewCard.lines(s:SquarePairFewCard)(b G j:ℕ):ℕ→ List Bevel.Window→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>decide (x.lower≤ i) && s.valid b G x && s.lines b G j (x.upper+1) xs

def SquarePairFewCover(b G i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃(s:SquarePairFewCard) (x:Bevel.Window),
  s.good b G=true∧s.valid b G x=true∧x.lower≤L∧L≤x.upper

theorem SquarePairFewCard.cover{s:SquarePairFewCard}{b G i j:ℕ}
  {xs:List Bevel.Window}(hs:s.good b G=true)(hx:s.lines b G j i xs=true):
  SquarePairFewCover b G i j:=by
 induction xs generalizing i with
 | nil=>
  rw[lines,decide_eq_true_eq] at hx
  intro L hl hr
  omega
 | cons x xs ih=>
  rw[lines,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  intro L hl hr
  by_cases ht:L≤x.upper
  · exact⟨s,x,hs,hx.1.2,hx.1.1.trans hl,ht⟩
  exact ih hx.2 L (by omega) hr

theorem SquarePairFewCover.join{b G i j k:ℕ}(h₁:SquarePairFewCover b G i j)
  (h₂:SquarePairFewCover b G j k):SquarePairFewCover b G i k:=by
 intro L hi hk
 rcases lt_or_ge L j with hl | hl
 · exact h₁ L hi hl
 · exact h₂ L hl hk

variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}
 {R H:Form k}{D:Polynomial k}{S:Axis k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]

local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

private theorem halfPair(F:Form k):Bevel.topPair F≤Raw.index F/2:=by
 refine Finset.sup_le fun x hx=> ?_
 rw[DoubleCut.tag_eq]
 have hx':Contact.ord x≤Raw.index F:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
 rw[Contact.ord_eq] at hx'
 omega

theorem JetTrace.square_pair_few(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hu:Raw.index H=8)(ht:Clipped.endWeight H=2)(hr:4≤Bevel.topPair H)
  (hj:altitude (131071+D.natDegree) H<132113*H.totalDegree+65000)
  (hgrand:264940000000000000≤fam.labels.card)(hfew:¬SufficientOutside ρ fam E H)
  (cards:∀G≤8,SquarePairFewCover H.totalDegree G (132052*H.totalDegree)
   (132113*H.totalDegree+65000)):False:=by
 have hpair:Bevel.topPair H=4:=by
  have hh:=halfPair H
  omega
 let G:=Bevel.topSlope H-H.totalDegree
 have hS:=Bevel.slope_range H
 have hG:G≤8:=by dsimp[G];omega
 have hs:Bevel.topSlope H=H.totalDegree+G:=by dsimp[G];omega
 have hi:132052*H.totalDegree≤altitude (131071+D.natDegree) H:=
  (Nat.mul_le_mul_right _ (show 132052≤131071+D.natDegree by omega)).trans
   (altitude_degree _ hh.prime.ne_zero)
 obtain⟨s,x,hgood,hvalid,hlo,hhi⟩:=cards G hG _ hi hj
 rw[SquarePairFewCard.good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hgood
 rw[SquarePairFewCard.valid,Bool.and_eq_true,decide_eq_true_eq] at hvalid
 obtain⟨⟨⟨hgate,hfuel,hsmall,hl,he⟩,hchain⟩,hready⟩:=hgood
 obtain⟨⟨htrim,hrefund⟩,hwin⟩:=hvalid
 have hfee:=square_few_money hgrand hfew
 rw[←hu] at hgate hfuel hchain hwin
 refine τ.square_pair_finish g hh hn₀ hn₁ le_rfl (by omega) hs.le (Or.inl hs) ht.le (Or.inl ht)
  hpair hgate hfee hfuel hsmall hl he hchain hwin hlo hhi (Or.inl hrefund) ?_
 intro F _ _ ψ hψ hframe
 rw[htrim] at hframe ⊢
 exact pairReady hready hψ (base_ne hh.prime.ne_zero) hframe (base_degree H)
  ((base_index H).trans hu) ((SlopeTrim.base_pair H).trans hpair).le
  ((SlopeTrim.base_slope H).trans hs) hh.full.derivative (Plane.partial_width hh.full.derivative)
  ((Banner.width_bound _).trans ((base_index H).trans hu).le) ((Clipped.base_top H).trans ht)

theorem JetTrace.square_pair_eight_of(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=16∨H.totalDegree=17)
  (hu:Raw.index H=8)(ht:Clipped.endWeight H=2)(hr:4≤Bevel.topPair H)
  (hj:altitude (131071+D.natDegree) H<132113*H.totalDegree+65000)
  (hgrand:264940000000000000≤fam.labels.card)(hfew:¬SufficientOutside ρ fam E H)
  (h16:∀G≤8,SquarePairFewCover 16 G 2112832 2178808)
  (h17:∀G≤8,SquarePairFewCover 17 G 2244884 2310921):False:=by
 refine τ.square_pair_few g hh hn₀ hn₁ hu ht hr hj hgrand hfew ?_
 rcases hb with hb | hb
 · rw[hb]
   exact h16
 · rw[hb]
   exact h17

end Aster71.Swell
end
namespace Aster71.Swell
open Step14 Bevel
set_option maxHeartbeats 36000000
set_option maxRecDepth 50000
section
private def wZZDA:SquarePairFewCard:=⟨310687,123735,31923,49494,1861306,4120,226330599031878971917694,33153,⟨29182728,[⟨1,29183234⟩,⟨15993,38501710⟩,⟨43694,53923596⟩,⟨78659,86867121⟩,⟨119375,128702436⟩,⟨164980,176196359⟩]⟩⟩
private theorem wZZDB:SquarePairFewCover 15 1 1980780 2110000:=
 SquarePairFewCard.cover (s:=wZZDA) (xs:=[⟨1980780,2109999,33153,278209,4120,242083355540388780617,0,0,0,0⟩])
  Kq Kq

theorem n4ZD:SquarePairFewCover 15 1 1980780 2110000:=
 wZZDB

end
section
private def wZZDC:SquarePairFewCard:=⟨291723,117565,28803,47026,1753443,3895,179936870511600284315353,34006,⟨27555469,[⟨1,27555975⟩,⟨15195,36416519⟩,⟨41515,51142732⟩,⟨74737,82479595⟩,⟨113422,122253377⟩,⟨156753,167379498⟩]⟩⟩
private theorem wZZDD:SquarePairFewCover 15 2 1980780 2110000:=
 SquarePairFewCard.cover (s:=wZZDC) (xs:=[⟨1980780,2109999,34006,261548,3895,191396621172701909743,0,0,0,0⟩])
  Kq Kq

theorem n4ZE:SquarePairFewCover 15 2 1980780 2110000:=
 wZZDD

end
section
private def wZZDE:SquarePairFewCard:=⟨276773,110655,26114,44262,1661253,3663,141165719791734639521982,32739,⟨26055404,[⟨1,26055910⟩,⟨14302,34390757⟩,⟨39075,48200560⟩,⟨70344,77670540⟩,⟨106756,115107602⟩,⟨147540,157580749⟩]⟩⟩
private theorem wZZDF:SquarePairFewCover 15 3 1980780 2110000:=
 SquarePairFewCard.cover (s:=wZZDE) (xs:=[⟨1980780,2109999,32739,247752,3663,151901341024114090989,0,0,0,0⟩])
  Kq Kq

theorem n4ZF:SquarePairFewCover 15 3 1980780 2110000:=
 wZZDF

end
section
private def wZZDG:SquarePairFewCard:=⟨355226,141355,35621,56542,2141817,4700,384319564317065885224425,45073,⟨33464773,[⟨1,33465280⟩,⟨18270,44105236⟩,⟨49916,61669865⟩,⟨89860,99278348⟩,⟨136373,147073807⟩,⟨188473,201331214⟩]⟩⟩
private theorem wZZDH:SquarePairFewCover 15 4 1980780 2110000:=
 SquarePairFewCard.cover (s:=wZZDG) (xs:=[⟨1980780,2109999,45073,317963,4700,411910390602450175384,0,0,0,0⟩])
  Kq Kq

theorem n4ZG:SquarePairFewCover 15 4 1980780 2110000:=
 wZZDH

end
section
private def wZZDI:SquarePairFewCard:=⟨312109,125200,31550,50080,1878217,4152,234441423544956062881959,45508,⟨29453206,[⟨1,29453712⟩,⟨16182,38885335⟩,⟨44211,54521628⟩,⟨79591,87871696⟩,⟨120788,130221119⟩,⟨166933,178277481⟩]⟩⟩
private theorem wZZDJ:SquarePairFewCover 15 5 1980780 2110000:=
 SquarePairFewCard.cover (s:=wZZDI) (xs:=[⟨1980780,2109999,45508,279641,4152,249334099159720609888,0,0,0,0⟩])
  Kq Kq

theorem n4ZH:SquarePairFewCover 15 5 1980780 2110000:=
 wZZDJ

end
section
private def wZZDK:SquarePairFewCard:=⟨332816,134625,34733,53850,1988760,4444,312578090843749582821562,53693,⟨31383505,[⟨1,31384011⟩,⟨17400,41537636⟩,⟨47539,58473373⟩,⟨85582,94392797⟩,⟨129881,139960021⟩,⟨179500,191635062⟩]⟩⟩
private theorem wZZDL:SquarePairFewCover 15 6 1980780 2110000:=
 SquarePairFewCard.cover (s:=wZZDK) (xs:=[⟨1980780,2109999,53693,298394,4444,328549072258445232772,0,0,0,0⟩])
  Kq Kq

theorem n4ZI:SquarePairFewCover 15 6 1980780 2110000:=
 wZZDL

end
section
private def wZZDM:SquarePairFewCard:=⟨293200,117385,28759,46954,1737643,3863,180946181742582683731321,46949,⟨27438575,[⟨1,27439081⟩,⟨15172,36289511⟩,⟨41451,51024506⟩,⟨74622,82328599⟩,⟨113248,122071290⟩,⟨156513,167128656⟩]⟩⟩
private theorem wZZDN:SquarePairFewCover 15 7 1980780 2110000:=
 SquarePairFewCard.cover (s:=wZZDM) (xs:=[⟨1980780,2109999,46949,262246,3863,192781715298764357911,0,0,0,0⟩])
  Kq Kq

theorem n4ZJ:SquarePairFewCover 15 7 1980780 2110000:=
 wZZDN

end
end Aster71.Swell
set_option maxHeartbeats 36000000
set_option maxRecDepth 50000

namespace Aster71.Swell
open Step14 Bevel
private def wZZDO:SquarePairFewCard:=⟨345769,137795,33759,55806,2040065,4536,346747794019591632053252,55798,⟨32235888,[⟨1,32236394⟩,⟨17810,42624713⟩,⟨48658,59910235⟩,⟨87597,96652227⟩,⟨132939,143303053⟩,⟨183726,196193963⟩]⟩⟩
private theorem wZZDP:SquarePairFewCover 15 8 1980780 2110000:=
 SquarePairFewCard.cover (s:=wZZDO) (xs:=[⟨1980780,2109999,55798,309028,4536,369998519374180286760,0,0,0,0⟩])
  Kq Kq

theorem n4ZK:SquarePairFewCover 15 8 1980780 2110000:=
 wZZDP

end Aster71.Swell
end
