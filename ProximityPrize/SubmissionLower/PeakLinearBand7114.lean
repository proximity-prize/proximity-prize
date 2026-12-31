import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.SmoothSeven107
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Swell
open Finset
variable{a b c d e i l q u w x:ℕ}{xs:List Node}

/-- A nonzero mixed derivative assures multiplicity two for the linear case. -/
def NarrowOffer(b u a w l e q t r:ℕ):=
 (∃(k:ℕ)(y:ℚ),q*t<12*(k+1)∧y<r+1∧Offer b u a w l e k y) ∨
 (∃(k:ℕ)(y:ℚ),q*t<12*(k+1)∧y<r+1∧OfferF b u a w l e k y)

theorem narrow_mix{t:ℕ}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:chainMix b u a w l e i x xs=true):
  NarrowOffer b u a w l e q t (bdr 5 q i x xs t):=by
 have hm:q*t/12≤u*w/(6*radius u):=by
  have hmul:=Nat.mul_le_mul hq ht
  unfold radius
  split<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=march_mix he hm h
 have hx:q*t<12*(s+1):=by omega
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)

/-- Use the measured width and multiplicity two when bounding sample costs. -/
structure NarrowFour(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∀q,5≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),Banner.increment a w b u q t*r t)≤c ∧
   ∀t≤w,NarrowOffer b u a w l e q t (r t)

def narrowFourCheck(a w b u q i x c:ℕ)(xs:List Node):=
 match (ordinaryPlan a w b u q).quickList (paidRows a w b u q) w 5 q 0 i x xs with
 | none=>false
 | some v=>decide (v≤c)

theorem narrowFourCard (hp:pageMix b u a w l e i x xs=true)
  (hb:b≤a) (hu:u≤w) (hd:u≤3*b)
  (hc : ∀ q,5≤q→ q≤u→narrowFourCheck a w b u q i x c xs=true) :
  NarrowFour b u a w l e c:=by
 obtain ⟨ha,hc'⟩:=page_basic hp
 refine ⟨ha,fun q hq hk => ⟨bdr 5 q i x xs,?_,fun t ht =>
  narrow_mix ha.positive hk ht hc'⟩⟩
 have he : ∃ c d:ℕ,2*c+3*d=q∧c+d≤b:=by
  rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩
 have hh:=hc q hq hk
 unfold narrowFourCheck at hh
 split at hh
 · contradiction
 rename_i v hv
 rw [decide_eq_true_eq] at hh
 rw [range_eq_Ico]
 exact (RowPlan.quickList_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he) (paidRows_clear ha.large ha.residual hb hu hk he)
  (Nat.zero_le _) (by omega:0<q) hv).trans hh


def LinearBand(b u j:ℕ):=
 ∃a w l d c,NarrowFour b u a w l d c ∧
  Bevel.Coverage b u a w w w u u l d c (131071*b) j 0 u
end Aster71.Swell
set_option linter.all false
set_option Elab.async false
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

theorem selectRegularFour(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hmix
 have hv':=hu
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectFacetFour(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hmix
 have hv':=hu
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectNarrowFour(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:NarrowOffer b u₁ a w l e (Banner.width H) n r)
  (hd:d≤980)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectRegularFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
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
    (selectFacetFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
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
end
set_option linter.all false
set_option Elab.async false
section SeventhHalt
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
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


open Clipped Bevel

theorem Trace.haltFlexibleNarrowFour(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (h₇:Raw.index H=6∨Raw.index H=7)
  (htop:Clipped.endWeight (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (h1007:D.natDegree≤980)
  (hp:LinearBand H.totalDegree (Raw.index H) j)
  (hj:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 have hm:=altitude_degree d hh.prime.ne_zero
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hm
   ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(Banner.width_bound (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.supply _ (Plane.mixed_width hmix) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact rejectNarrowFour hh.full table hh.large hh.band (hh.toAtom.short g.seed) h₇ htop hmix hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) (h1007.trans Dp) he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end SeventhHalt
end
section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def n2Xz:List Node:=unpackNodes 1 0 10 19 64 1 9643731 0x7d8ea913e8b1c8ac6a40e79560aaefb57f91310daba06261874f38f922f8c8f914bdef8e57f0c9d1ed17722c649556d77f89d3ceda644e474b220031f003866848bbb602445777a73c15fd5775805c8b4f655d029b503a6603a9131b87c8a4de047399ed4e8dcfc1911b138ab88d98ce8ab40922d135d910fa4b9d07a104e83b304739ce6c3a0e06e1d06c424e73490674195ad3a0c2611ce5db10e82cd4a74154a939ca2999d04cf50e8241b07390ff63a07eb61d03a634e71aeb4740c3c73a057971ce26f48e80c0f0740000039c00001d000000e80000073800003a0dddb1d06c9e4e6 (unpackNodes 115 104220 11 21 42 20941 22635570 0x9a602d029a4145019a4105019a40b5019a405d019a400d019a3fad019a3f45019a5d75029a3e5d019a3ddd019a3d55019a3cc5019a3c15019a3b6d019a3aa5019a586d029a38e501978d5d0196129d0195cae501957bdd019524950194c3b5019457fd0193fd05029358a50192c0c5019214f5019151d5019072fd018f731d01410d824833cc61d30000000026d8b1603352e1d3197318e90cc7f87632c891d3326049d2 ([]))
private theorem n0ql:NarrowFour 17 6 153000 69806 681254 1879 7405346629414479331687:=by
 have hp:pageMix 17 6 153000 69806 681254 1879 0 9643253 n2Xz=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1UM:Coverage 17 6 153000 69806 69806 69806 6 6 681254 1879 7405346629414479331687 2228207 2390000 0 6:=
 agree (xs:=[⟨148748,2654,2389999,17801250628879486261,0⟩]) Kq
theorem n2Gm:LinearBand 17 6 2390000:=
 ⟨_,_,_,_,_,n0ql,n1UM⟩
private def n2XI:List Node:=unpackNodes 1 0 10 19 64 1 11391557 0x70add89d65339b70c5cd4bdd7a513d7b476e0afb48ddb217a27d698113953a51b6a60cb73a24e6277bfb4a5291363732b91c4f8e1be26005ba0061d6389efea044e96660db7023ea5db59989e3995b7046a306eac5c313d34e789c80bd8d900875ba99d8913ac50b524e89c9bb167c22782fa3131915f370c3151b85eac4dc2ddea6e1616336cab619b852904dc27af66e12f1d36c91a09b8456f0dc20da46d8012a0007c731b63af68dc1bad66e0cec83705ff89b82c090db143886e09263370416c9b81cab8db0a1266e0000037000001b800000db000006e00000370d1791b866c14da (unpackNodes 110 95879 11 21 42 19870 22509372 0x92c26cbf92c1f4bf92c164bf92a234be92c03cbf92bf94bf92bedcbf929f7cbe92bd4cbf92bc6cbf929cdcbe92ba74bf92b95cbf92b81cbf929834be8e437cbf8db9e4bf8d4e8cbe8d1764bf8cbaacbf8c550cbf8bc80cbe8b6a3cbf8ae21cbf8a2e34be89a344bf88e7bcbf88159cbf870cecbe861e6cbf84ef9cbf83969cbf3b52e2282f3531ba000000002333394c2e94e9ba171558dd0b73b06f2de011ba2d7ce1ba ([]))
private theorem n0qu:NarrowFour 9 7 153000 56774 951963 1979 4591488846991807748652:=by
 have hp:pageMix 9 7 153000 56774 951963 1979 0 11391079 n2XI=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1UX:Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4591488846991807748652 1179639 1762938 0 7:=
 agree (xs:=ticketRows 152991 1979 64 0 0 10 0x972a3319eef88fe41c46b99e65a2e21d7dd488fe8919a9df695e71a27158ef0f52466955d255093611b9432684911a0cf193fc820f4c4d020c24465efb249fd1bba38b12a408e18d29290ef622e904adda42326079de3e82ce2f62924680ae9788b98d3a0de01c72b8572b459e14a2c369720f3a4cda4ce957b45) Kq
private theorem n1UY:Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4591488846991807748652 1762938 1930000 0 7:=
 agree (xs:=ticketRows 152991 1979 64 0 0 9 0x2739326ccd8100538761d730f9c40ff1cbe6a95481d874aa366e6c73cb62de5604749ce20a9af7bea7b70f5aa01d2726622694e7228180d5ff0739c510599b137e80a73fd681ce70220e6439c8a317d7cd18729bc000986cb44493621e581ca6dddfa5f2a597d95511358711b2efb) Kq
theorem n2Gv:LinearBand 9 7 1930000:=
 ⟨_,_,_,_,_,n0qu,(n1UX.join n1UY)⟩
private def n2XA:List Node:=unpackNodes 111 0 9 19 64 1 10100811 0xebd6dbaeadd7bbe95d9bb5ca6c6e8b1b8dee6095bbb635f4b2df9c01e1cafbae0105bb2c9f400b12354cdb46bbb8222add567586fd5b27bbd22fdbacf2d9bbcb811bb5016a6e776f0dec3341bb98bd74c25c7400b91b1bab3ee7bb23590008a9ab4ca7793bb6109add3f6c26f98e13bb9072fba378ec6f361ac6f346006e331446f3147e6e2fe306f2e04c6e2c86a6f2a9726e28ff86f26ff06e254e86f233e06e217506f1f5586e1d7506f1b6666f1932e6e173206f14f3a6e12df06f109826e0a0566f000006e000006f000006e000006f000006e34b926f33a8e6d (unpackNodes 110 98186 11 21 40 21045 22921276 0x93170cc492f81cc392f7bcc392f75cc393158cc492f674c392f604c392f57cc393138cc492f454c392f3acc392f2fcc39310d4c492f164c392f07cc392ef7cc392dcf4c48ebe8cc38e7accc38e30acc38dfcd4c48d858cc38d2294c38cb4fcc38c3b2cc38bd08cc48b1b34c38a705cc389af84c388f18cc487dbdcc386bee4c33cf7522b308709bc000000002449b94e3000d9bc17d3e0de0be6f870 ([]))
private theorem n0qm:NarrowFour 10 7 153000 56968 921777 1871 4482550568110995405460:=by
 have hp:pageMix 10 7 153000 56968 921777 1871 0 10100333 n2XA=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1UN:Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 4482550568110995405460 1310710 1838125 0 7:=
 agree (xs:=ticketRows 152990 1871 64 0 0 10 0x9ac2b50dfdc66fc92ae7030b267f2fb942dd4b1e4aa9bb4c59938af4b94e71e462aa6d757a60b7a5fc43028fb0ca1ae3aa96bce2bb2dea98d2326690b5a56c5dfdc086acaccc899cdc3946f487f1a80e0d631e64ff6e4c67bbd79f63acd0c698a87c91e678f478ee0b403a260730a386081f560d5d4c4f8966c5a) Kq
private theorem n1UO:Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 4482550568110995405460 1838125 1950000 0 7:=
 agree (xs:=ticketRows 152990 1871 64 0 0 5 0x27aa8694c2f035ee0af1dc12f9de24440381c6b6d2bc75a72274611ccde3c23850ad9d12619c50ccc02baec1372b672ebea6e246fe39904ed08ab9c6393) Kq
theorem n2Gn:LinearBand 10 7 1950000:=
 ⟨_,_,_,_,_,n0qm,(n1UN.join n1UO)⟩
private def n2XB:List Node:=unpackNodes 113 0 9 19 64 1 11341698 0xec53fc5eab39c5e9601c65c824718a994e3e5205c5b5dc7542d25000e1215c6de4c1c52c12e00af9cd54d8e23c580d98e35565e72d2a13c5cf25dc5cbc19c6c75b9c54e68071749b2e3be54dc594b835424e5001b3dadc5ae03bc5220100085bb354a144bc65cfbce23cc247291fefc589b7fc534c9472331bc7131d9272301d0712ec48722cf9c712b8bc7229b2a71282f072264827124af47222bb671210dc721f0de711d4c8721b41871196d6721758e7115730721356c711160c720f3e6710a06c720000071000007200000710000072000007135cbc7234c6070 (unpackNodes 113 99108 11 21 40 21517 23892010 0x9689c4df966a7cde9669ccde96690cde966844de966764de96667cde96657cde966474de96634cde966214de9660bcde965f4cde965dbcde965bfcde965a24de96581cde9655d4de96535cde96509cde964d94de9448ccde8f510cde8ecc9cde8e39a4de8db2f4df8cdf1cde8c121cde8b2b54de8a266cde88fe24de87ac2cde3d2dea3630c899c60000000024479154300fa1c517e118e30bda3072 ([]))
private theorem n0qn:NarrowFour 11 7 153000 58245 925562 1665 5107797344371303681796:=by
 have hp:pageMix 11 7 153000 58245 925562 1665 0 11341220 n2XB=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1UP:Coverage 11 7 153000 58245 58245 58245 7 7 925562 1665 5107797344371303681796 1441781 1990000 0 7:=
 agree (xs:=ticketRows 152989 1665 64 0 0 10 0xa739b6efb113a5474207975be9865473e0964b6c9081de457a4fce1fae7e7589f49e75acfe8e4150980f6d1325269cd548a27604ed7d08e56849671829685498f8813669de5249be776a01c998167c31fd148e6d98ca7c99ecbfc1b20a61451afae29d53dc0914059faa51068ef0269f8691b478ff2d55f990693) Kq
theorem n2Go:LinearBand 11 7 1990000:=
 ⟨_,_,_,_,_,n0qn,n1UP⟩
private def n2XC:List Node:=unpackNodes 115 0 9 19 64 1 11881190 0xedc0bcbec711ccea321cb5d4ca738af0ae5e68cbccb6707582d79e00e1eb5ccdef83cb2c59400b044159d94b9cb80bb8e5556aa73d3237cccf24bcbcb9a1ccc70fbcb4e854737461ce6bdbb1cb9401158248a200b347dccacfc7cb21e6a0084f5d599fb37cb5c7cce63c21e7390833cb882abcb341a67332a547331278732fa12732ddfa722c7c2732adc0732933473275747225cae732409a732240673204c6721e992731cb9a731ad327318e5e7316da27214fb67312fc67310f86730edfe720a7ce730000073000007300000720000073000007336760733573071 (unpackNodes 115 100191 11 21 40 21828 24414644 0x98ad0cf098ac54f0988cfcef98aaccf098a9fcf0988a74ef98a81cf098a714f098875cef98a4c4f098a374f0988374ef98a08cf0988044ef989d14f0989b14f0987a54ef989694f09893ecf0987274ef92a254f09185acf090e7e4ef9076e4f08fbc44ef8f29d4f08e65e4f08d6de4ef8c9394f08b7cb4f08a2484ef88d83cf03da9ea3e311bf1cc0000000024748158307469cc17e7c0e50bdb3073 ([]))
private theorem n0qo:NarrowFour 12 7 153000 59085 925158 1781 5534722533211200482061:=by
 have hp:pageMix 12 7 153000 59085 925158 1781 0 11880712 n2XC=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1UQ:Coverage 12 7 153000 59085 59085 59085 7 7 925158 1781 5534722533211200482061 1572852 2085000 0 7:=
 agree (xs:=ticketRows 152988 1781 64 0 0 10 0xafb59db4979d0f053747f421eb9718c93ad01033cdb9f47cfad06cb269ef153f536e7afc5eaec4b5b4584a3d04d81e365faa30e1cc46890f6f362766b82a52e3f1a91a28d3cf91d3d94a811372ce5bc595f3e07304ba9593b5f897cf0608f71baf81a3fdf8a9690eee744626c68ea813d40fdd4b262c11899a40f) Kq
private theorem n1UR:Coverage 12 7 153000 59085 59085 59085 7 7 925158 1781 5534722533211200482061 2085000 2120000 0 7:=
 agree (xs:=[⟨139493,2223,2119999,12758579606619785460,0⟩]) Kq
theorem n2Gp:LinearBand 12 7 2120000:=
 ⟨_,_,_,_,_,n0qo,(n1UQ.join n1UR)⟩
private def n2XD:List Node:=unpackNodes 1 0 10 19 64 1 12212694 0x7774191bb40cc8cbc550e88cd3aaef46b391ae1d93a25c25874e41332370b8a918b21b0e764325d2db9b52340f6f57159c51d3a9ce646d0d3522802d800334bfc8d91cca464eaf273bace757afd6c48d2a515d124e503a5a2ec91ab91248c43d1c7385d3ee95060391972c42b87932ce99155d234452a914d1ca1d265810e8314047417dbd3a0b8991d059194e82b18a74949f23a09e2e9d04ba20e8240e474112213a082539d23d2e0e81cb70740d67f3a0638a9d02dde0e8150ba74897a63a043c39d01dd10e80ab3674000003a000001d200000e80000074000003a0dc981d06cbe4e7 (unpackNodes 116 100785 11 21 41 21569 24354945 0x9b1add049afb75039afa9d039af9ad039af8b5039af7a5039af685039af555039b129d049af29d039af11d039aef75039aedad039aebc5039ae9a5039ae75d039b0365049ae215039adf05039adba5039ad7e50398881503930a0d039276950391d315039139ed0490520d038f6e9d038e6eed038d4e3d038c06fd038a925d033e93f24831b921d3000000002517a95f310c29d3185a38ea0c05d875304921d3 ([]))
private theorem n0qp:NarrowFour 13 7 153000 59963 922174 1721 5951535870015449785417:=by
 have hp:pageMix 13 7 153000 59963 922174 1721 0 12212217 n2XD=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1US:Coverage 13 7 153000 59963 59963 59963 7 7 922174 1721 5951535870015449785417 1703923 2160000 0 7:=
 agree (xs:=ticketRows 152987 1721 64 0 0 9 0x2dfc3680850f68df0e5a0f57fb6d70a4954a13f2239682207ed70888bf948920e106201abfb34728ae7792233a4107ca406c6d0f3231c555221041e8d9ab0317941d774469349277c8ceb8ff260ae91b9475249d352cac4e4683b7edecd748871e092a58f2f271e0670bd329b54ed) Kq
theorem n2Gq:LinearBand 13 7 2160000:=
 ⟨_,_,_,_,_,n0qp,n1US⟩
private def n2XE:List Node:=unpackNodes 1 0 10 19 64 1 13425778 0x77d42953b62c4a8bb5f0ec8d37ab374740952df893b65c2ec77e3a632a70608950b0428eb62779ddda60b2a4075f59157c09dfa581a53cec1129802bf0032b3e4a98bcea534daf476b9d5059aef434a724a99dc243b23bd84f0952a8044a6424dc7682666eece31695167a52c875404ee8cbc72a4200f94cc9cb1dc61f5cee2f4947696fb03b8b19d9dc55490ed293627713c8c3b896f99da486a8ee2258076905f03b87bde1dc3a198ed1b5a8770cc113b85e309da2b870ee13dba7708eea3b440039dc1bfd0ed0c11e77000003b800001da00000ee0000077000003b4e1eb1dc6efc4ec (unpackNodes 118 100842 11 21 42 21479 24902655 0x9ee97d229ee885229ee77d229ee665229ee53d229ee3f5229ee29d229ee12d229edf9d229edded229edc25229eda25229ed805229ed5b5229ed32d229ed06d229ecd6d229eca15229ec66d229b1d8d2296c655229639cd22959f152294f4552294373d2293654d22927b55229175d522905065228f05f5228d9065228be875223f365257323049df0000000025821169315281de186910ef0c4a307a3091a9df2fe639dd ([]))
private theorem n0qq:NarrowFour 14 7 153000 61371 988884 1896 6761187715191242708224:=by
 have hp:pageMix 14 7 153000 61371 988884 1896 0 13425301 n2XE=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1UT:Coverage 14 7 153000 61371 61371 61371 7 7 988884 1896 6761187715191242708224 1834994 2280000 0 7:=
 agree (xs:=ticketRows 152986 1896 64 0 0 7 0x31774641c14f80618a4a2ca3fc33185f5813084cd29287509f0218e724e3847a709ea0de0fbf878e7b27191e5730681f16af4e130d28e0a417cc19fa8aabae8f41b8a9118d82f67b53e6dd54b3d2bf17cbacda9d8541) Kq
theorem n2Gr:LinearBand 14 7 2280000:=
 ⟨_,_,_,_,_,n0qq,n1UT⟩
private def n2XF:List Node:=unpackNodes 1 0 10 19 64 1 13224565 0x301253c2421dad7dbdc25bbcdd8f1977a61e3a4984b9cc9725c2d52a3bdaf657937e7ccb7097ad6a57c5878ec64797351cc4b600b2800d087b2e65d0796d40f41e2edafd6ac1d9d2e4b61878895f90f36c8ca5caf9992d913011e21ad13c743a1e5c5d284b49e7723ca47864b911ee25b3455878996a83c4c5309e25f76cf12e226789629b3c000b900055b18f1292827893b7f3c496241e047d50f1221c278902363c479aa1e2390f8f11a9ec788c57e3c45a909e0002e00014c12788957a3c043029e21d71cf10bce678800003c400001e200000f10000078800003c4e4d91e270684ef (unpackNodes 121 104118 11 21 43 21167 24537689 0xa0e9a533a0e8cd33a0c93d32a0e6d533a0c73532a0e4a533a0c4cd32a0e21d33a0c21532a0df2d33a0beed32a0dbbd33a0bb3532a0d7ad33a0b6d532a0d2e533a0b18d32a0cd2533a0ab3d329cca0d3398f9cd32988f7d3397dd353297555d339681f53295d3cd3394f16d3393d7dd3292d7dd33917b6d32902c85338e74cd324040d25d330d61e40000000025fb316b324ee1e418cde0f10c63587a315e61e3310399e43086f9e4 ([]))
private theorem n0qr:NarrowFour 15 7 153000 62208 947067 1921 7099609559994086542994:=by
 have hp:pageMix 15 7 153000 62208 947067 1921 0 13224087 n2XF=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1UU:Coverage 15 7 153000 62208 62208 62208 7 7 947067 1921 7099609559994086542994 1966065 2320000 0 7:=
 agree (xs:=ticketRows 152985 1921 64 0 0 3 0x334bdea8b96b06d109f23667fc96b6e3cc7c9c7d427c8869df1afca7f5f5b82d14bea12296) Kq
theorem n2Gs:LinearBand 15 7 2320000:=
 ⟨_,_,_,_,_,n0qr,n1UU⟩
private def n2XG:List Node:=unpackNodes 1 0 10 19 64 1 13468417 0x316263da536c2ebe9ad66bc20c4f7985171f3bfd7cd9d95866b2e9763d5dadc7c799074d710f01735a9b87c6fa2d9b369ffcd400b3000d6d853668eb89ad4a3d1eef53e574c7d3f364d9937b89a5e0f977f4a6cb523d3591b3f1ee2c26be14df8e6c60010b91f6563e25a7ccd91ae926b362f47c1a3603dccb639ee627a4f72fc987c16de53d800ba000586d4f72a79e7b946f23e09b9b1ee4a250f72336a7b90ba83e07d9e1ee3aed0f71b7f07b8cc0a3dc5df69ee002e800157247b89b1e3dc45421ee1e8ecf80bdd67b800003dc00001ee00000f8000007b800003dcea881ee73ae0f6 (unpackNodes 1 834 11 21 44 21720 25124329 0xb20e6dd1b1eeddd0b20c65d1b1ecadd0b20a15d1b1ea2dd0b2076dd1b1e755d0b2045dd1b1e405d0b200c5d1b1e02dd0b1fc9dd1b1dba5d0b1f7add1b1d63dd0b1f1c5d1b1cfcdd0b1eaa5d1b1c7f5d0b1e1fdd1aeb7add0a9068dd1a842a5d0a7a695d1a6bc3dd0a5f39dd1a4d68dd0a3d2a5d1a27195d0a11d7dd19f5f9dd04f1c8ae941755a6c0cd7387a342619f140991a6b266b297219c500f93fbfc26b3f48ea6b000000003ee43a6c ([]))
private theorem n0qs:NarrowFour 16 7 153000 63836 836970 1841 7828347985606998346692:=by
 have hp:pageMix 16 7 153000 63836 836970 1841 0 13467939 n2XG=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1UV:Coverage 16 7 153000 63836 63836 63836 7 7 836970 1841 7828347985606998346692 2097136 2380000 0 7:=
 agree (xs:=ticketRows 152984 1841 64 0 0 2 0xdb35554590032b3f37291437f609250edf1a14d98dca356df) Kq
theorem n2Gt:LinearBand 16 7 2380000:=
 ⟨_,_,_,_,_,n0qs,n1UV⟩
private def n2XH:List Node:=unpackNodes 1 0 10 19 64 1 14420523 0x319883ee53512f7ebafa78c22cefc184611fbc0c64f1da2ca782e6ee3e5d7cd7eb98fecf1102457a5a68e7eef0e59df6755cee00aec00d59833c683099dd46a09f6f3ae17cc59f93bccfd57e4981d8fd735f678b2ae33b916461f6241f3f548702785e410bc9ed603f64ea4cf114e9277350327e99a0e3f0c6bb9f860284fc2e71e7e164dc3ec00b2000562d4fc295dc7e13cee3f0975a9f848110fc221207d8010d00081611f83ced0fc1c8ea7e0d5083f062b71f82d6a8fc14b7c7e095ae3f042bd1f81d4a0fc0c9747e0037f3f000001f800000fc000007e000003f0ef009f875f28fb (unpackNodes 1 822 11 21 44 22141 25983432 0xb579d5eeb559adedb576a5eeb55645edb55465edb570fdeeb5503dedb54df5edb56a05eeb548c5edb545ddedb5614deeb53f55edb53badedb55635eeb5333dedb52e75edb547bdeeb52365edb51cfdedb53475eeb50dfdedb50535edb519e5eeb4f03dedb14e25eda80715eea6cf9deda59245eda448a5eea29925eda0cf4ded4fb672f741f612780d00987d347561fa4109027726bf617a19d798fd4036fa783f827a76000000003f2d0278 ([]))
private theorem n0qt:NarrowFour 17 7 153000 65072 831650 1645 8696687090911891607697:=by
 have hp:pageMix 17 7 153000 65072 831650 1645 0 14420046 n2XH=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1UW:Coverage 17 7 153000 65072 65072 65072 7 7 831650 1645 8696687090911891607697 2228207 2480000 0 7:=
 agree (xs:=[⟨145071,2300,2479999,16795508807341449422,0⟩]) Kq
theorem n2Gu:LinearBand 17 7 2480000:=
 ⟨_,_,_,_,_,n0qt,n1UW⟩
end Aster71.Bevel
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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


end Aster71.Swell
end
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK


open Aster71.Swell Aster71.Bevel

def excludedSlope(_b _u _g:ℕ):Prop:=False

theorem slope_bound{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H)(hi:Inside H D.natDegree):
  ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree):=by
 exact fun he=>he

def newFloor(b u:ℕ):ℕ:=widthFloor b u

theorem width_union{b u h:ℕ}(_hp:Pending b u h):
  newFloor b u=widthFloor b u∨RegionPlan b u (newFloor b u) (131071*b) (altEnd b u):=
 .inl rfl

def linearCase(b u:ℕ):Prop:=
 (u=6∧b=17)∨(u=7∧9≤b∧b≤17)

theorem linear_plan{b u:ℕ}(h:linearCase b u):
  LinearBand b u (altEnd b u):=by
 rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩
 · exact n2Gm
 interval_cases b
 · exact n2Gv
 · exact n2Gn
 · exact n2Go
 · exact n2Gp
 · exact n2Gq
 · exact n2Gr
 · exact n2Gs
 · exact n2Gt
 · exact n2Gu

open MvPolynomial in
def linearMixed(H:Form baseK):Prop:=
 let P:=MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
 Clipped.endWeight P≤1∧pderiv 2 (pderiv 3 P)≠0

/-- Restrict the unresolved case by the certified slopes and widths.
When the multiplicity estimate applies, rule out linear mixed forms too. -/
def Restricted(H:Form baseK)(h:ℕ):Prop:=
 Inside H h ∧
 ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree) ∧
 newFloor H.totalDegree (Raw.index H)< measuredWidth H ∧
 (linearCase H.totalDegree (Raw.index H)→ ¬ linearMixed H)

def Residual:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R H:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R H →
   Restricted H D.natDegree→False

theorem restricted_of_trace{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H):Restricted H D.natDegree:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hu:=(Swell.bounds hh.band).2.2.2.1
 have hi:=inside_of_trace τ g hh
 refine⟨hi,slope_bound τ g hh hi,?_,?_⟩
 · rcases width_union hi.1 with he | hp
   · rw[he]
     exact hi.2.2.2
   by_contra! hw
   have hm:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
   exact τ.haltRegion g hh hu hp hw ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm)
    hi.2.2.1
 · intro hc hm
   have h₇:Raw.index H=6∨Raw.index H=7:=hc.imp And.left And.left
   exact τ.haltFlexibleNarrowFour g hh hu h₇ hm.1 hm.2 τ.short (linear_plan hc) hi.2.2.1

theorem interior_of_residual(done:Residual):Interior:=by
 intro f D S R H τ g hh _
 exact done τ g hh (restricted_of_trace τ g hh)

end Peak7114Low
end


end
