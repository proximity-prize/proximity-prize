import ProximityPrize.SubmissionLower.Parity
import ProximityPrize.SubmissionLower.LinearCrop
import ProximityPrize.SubmissionLower.BevelHalt
import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.LowRows107
import ProximityPrize.SubmissionLower.Slateord8_12
import ProximityPrize.SubmissionLower.AffineCard
import ProximityPrize.SubmissionLower.OrdinaryGrid
import ProximityPrize.SubmissionLower.SmoothSeven107
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.BevelSelectD
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z χ:ℕ}{xs:List Node}
def lane(χ:ℕ):Scheme:=((if χ%2=1 then 31 else 30,0,false),false)
theorem laneStride(χ:ℕ):stride (lane χ)=1:=by
 unfold stride lane
 split_ifs<;>simp_all
structure CardC(χ b u a w z l e c:ℕ):Prop extends Basics (lane χ) b u a w l e where
 supply:∃r:ℕ→ℕ,
  (∑t∈range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
   ∀t≤w,Mixed (lane χ) b u a w l e u t (r t)
def lineChain(χ b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (nodeTest (lane χ) b u a 0 l e i x || nodeTestF (lane χ) b u a 0 l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest (lane χ) b u a 0 l e i x j y &&
   lineChain χ b u a w l e j y xs
theorem line_march(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:lineChain χ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer (lane χ) b u a 0 l e s z∨OfferF (lane χ) b u a 0 l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def MixedLin(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(Offer (lane χ) b u a w l e k y∨OfferF (lane χ) b u a w l e k y)
def linearPage(χ b u a w l e z i x:ℕ)(xs:List Node):=
 decide (floorCash u≤fuel (lane χ) b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧LinearPermit b u a w z) && lineChain χ b u z w l e i x xs
theorem linearPage_basic(h:linearPage χ b u a w l e z i x xs=true):
  Basics (lane χ) b u a w l e∧LinearPermit b u a w z∧lineChain χ b u z w l e i x xs=true:=by
 rw[linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩
structure LineCardM(χ b u a w l e c:ℕ):Prop extends Basics (lane χ) b u a w l e where
 supply:∃z:ℕ,LinearPermit b u a w z∧ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
   ∀t≤w,MixedLin χ b u z 0 l e t (r t)
end Aster71.Swell.Affine
end
namespace Aster71.Bevel
open Swell
def GapClipSpan(b u χ lo hi g:ℕ):=
 ∀h L,h≤952→(131071+h)*b≤L→lo≤L→ L<hi →
  ∃a w z l d c,Affine.ClipLin.LineCardM χ b u a w z l d c ∧
   Tilt.FundsB b u a w z w 1 u l d c χ g L h
theorem GapClipSpan.join{χ i j k g b u:ℕ}
  (a:GapClipSpan b u χ i j g)(c:GapClipSpan b u χ j k g):
  GapClipSpan b u χ i k g:=by
 intro h L hh hd hi hk
 rcases lt_or_ge L j with hj | hj
 · exact a h L hh hd hi hj
 · exact c h L hh hd hj hk
def GapLinSpan(b u χ lo hi g:ℕ):=
 ∀h L,h≤952→(131071+h)*b≤L→lo≤L→ L<hi →
  ∃a w l d c,Affine.LineCardM χ b u a w l d c ∧
   Tilt.FundsB b u a w w w u u l d c χ g L h
theorem GapLinSpan.join{χ i j k g b u:ℕ}
  (a:GapLinSpan b u χ i j g)(c:GapLinSpan b u χ j k g):
  GapLinSpan b u χ i k g:=by
 intro h L hh hd hi hk
 rcases lt_or_ge L j with hj | hj
 · exact a h L hh hd hi hj
 · exact c h L hh hd hj hk
end Aster71.Bevel
noncomputable section
namespace Aster71.Bevel
variable{ξ χ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem extraCrop(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   Clipped.incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l a w (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hr (t:ℕ):=Clipped.roof_incrementC hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
  ((Clipped.base_top H).trans hZ) hM.meter.cap l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
  (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
  (fun _=>Clipped.roof_finiteC) (fun t _=>hr t)
  (fun P hP=>Clipped.project_capC φ (palette_mono le_rfl (fun _ h=>(DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,Clipped.widen_roof φ hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.Bevel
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
theorem selectExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*Affine.stride (Affine.lane χ)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hgate hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (Affine.stride (Affine.lane χ)):=by
  rw[Affine.laneStride]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum
theorem selectBFExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*Affine.stride (Affine.lane χ)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hgate hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (Affine.stride (Affine.lane χ)):=by
  rw[Affine.laneStride]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum
theorem rejectBExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:Affine.Mixed (Affine.lane χ) b u₁ a w l e (Banner.width H) n r)
  (hd:d≤952)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47224*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectExtra hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectBFExtra hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
theorem selectMExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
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
 obtain⟨B,v,hB,hSet⟩:=linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem selectMFExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roofLin φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.widthLin H*n<2*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=shiftWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold sharpened
 gcongr
theorem rejectMExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)(hW:Banner.widthLin H=3)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roofLin φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:Affine.MixedLin χ b u₁ z₀ 0 l e n r)
  (hd:d≤952)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47224*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectMExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectMFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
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
open Clipped Bevel
open Aster71.Contact.Triple
section
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ} [Fintype ι]
theorem spill_crest(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=u)(hs:b+j≤topSlope H)
  (hl:1≤b)(hm:b< m+j)(d:ℕ):
  262144+(b+j-u)*d≤(∑i,(m-μ i))+altitude d H:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[slope_eq,deg_eq] at hz
 have he':=deg_eq x
 rw[ord_eq] at hw
 rw[Nat.mul_comm]
 exact(Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega:b+j-u≤x.degree)) _).trans
  (crest_bound hi hc hp hx ht (by omega:x 0< m) _)
end
end
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
set_option autoImplicit false
/- AsterGraphLoad71 -/
section
/-! Reconstruction for either dimension on a singular invariant
component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem graph_load_five_aux{c L C₀:ℚ}(hv:0<v₀)(hv':v₀≤5)
  (hl:0<L)(h₂:m=1∨m=2)
  (hC:L*((if v₀=1 then 1 else 2:ℕ):ℚ)^(m+1)≤C₀)
  (hc:95000/2*(64000/2:ℚ)^m≤c):
  ((5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ)) *
   ((7*(m+1)+1:ℕ):ℚ)^(m+1)<c*C₀*((m+1).factorial:ℚ):=by
 have h0:0≤95000/2*(64000/2:ℚ)^m:=by positivity
 apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
  (mul_le_mul hc hC (by positivity) (h0.trans hc)) (by positivity))
 rcases h₂ with rfl|rfl<;>interval_cases v₀ <;>
  norm_num[Nat.factorial]<;>linarith only[hl]
theorem graph_load_five(hb:PhysicalBase k d ι n)
  (g:Reconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (h:JetData f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.motion d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤5)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':ShortEq k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)(h₂:m=1∨m=2)
  {c:ℚ}(hc:95000/2*(64000/2:ℚ)^m≤c):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) (m+1)
   (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)):=by
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,Sees φ (G.motion d) g.deriv (j₀ z):=
  fun z hz=>Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
 have hn:=hb.length
 have hx':=hr.bounds.2.2.1
 have hg:=g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:=RingHom.ker_isPrime φ
 have hl:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hv':=hx.pos
 have ht:=hx.wide
 have hw (i:Coord) (hi:i≠0):1≤three v₀ i:=by
  fin_cases i
  · contradiction
  · exact le_rfl
  · exact(by decide:1≤2)
  · exact hv'
 have hk:=g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
  (hx.index d) hw hx.pos hG hG' hcut hm (e:=5/4*L) (by change L<5/4*L;linarith)
  (a:=(5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ))
  (by rw[mul_div_cancel₀ _ (by positivity)])
 apply hg.mass hp hm (by omega) _ hk
 · refine graph_load_five_aux hx.pos hv hl h₂ ?_ hc
   refine Box.grow_coeff (by split<;>decide) ?_ ?_ hm
   · intro i
     apply le_trans _ ha
     rw[hB]
     exact Nat.mul_le_mul (by split<;>decide) (by fin_cases i<;>simp[four]<;>omega)
   · intro i
     apply le_trans _ hb'
     rw[hV]
     fin_cases i<;>simp[three]<;>split_ifs<;>omega
 intro z hz
 have hsep:MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn)≠0:=by
  rw[G.pd_eqn];exact(hreg z hz).unit
 rcases h₂ with rfl | rfl
 · exact regular_two hp hm (hs z hz) hG hsep
 exact⟨0,regular_three (hs z hz) hG hsep⟩
end Aster71
end
end
/- AsterGraphBoard71 -/
section
/-! Two- and three-dimensional prices for the regular graph. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
structure BoardFive(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:Family}(b:f.Basis)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:Rate)(G:Graph E)
  (B:Box Coord)(s v:ℕ)(R:MvPolynomial Coord E):Prop where
 physical:PhysicalBase k d ι n
 jet:JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
 rate:r.Valid b.d
 bounds:G.Bounded s v
 deg:s≤19
 index:v≤5
 horiz:B.S=four s
 vert:B.T=three v
 left:2*s≤B.a
 right:2*v≤B.b
 regular:∀z∈T,(G.motion d).Regular d (j z)
 sites:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 prime:G.Component R
 short:ShortEq k G.law
namespace BoardFive
variable(h:BoardFive k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem first:(G.motion d).Small B₀.S s:=by rw[h.horiz];exact h.bounds.ordinary d
theorem second:(G.motion d).Small B₀.T v₀:=by rw[h.vert];exact h.bounds.index d
theorem length:2*r.x≤n:=by
 have hn:=h.physical.length
 have hx:=h.rate.bounds.2.2.1
 omega
theorem curve:
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/2):=by
 have hJ:=h.jet
 have H:=(G.motion d).onCurve h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
  hJ.inside hJ.inj (by decide:0<2) h.first h.second h.left h.right
 have hh:=h.rate.bounds
 have ht:=h.physical.length
 have hv:Set.InjOn (fun z=>eval (j₀ z) ((G.motion d).flow d 0)) (T:Set K):=
  by simpa only[Motion.flow,eval_X,motion] using hJ.values
 have hr:=H.all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith
theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.motion d).differential d) D)
  (hch:(G.motion d).check d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.motion d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (price r m*coeff (B₀.chart E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.motion d).differential d (G.motion d).D-
   (G.motion d).D*(G.motion d).R∈D:=by
  rw[G.diff_denom,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact graph_load_five h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
  hG h.short hs hcut hd hh (price_ge h.rate m)
theorem surface[CharP E 2130706433]
  (hf:(G.motion d).check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (price r 1):=by
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 by_cases ht:U.card≤1
 · exact load_unit hd (le_trans (by exact_mod_cast ht) (one_le_price h.rate 1))
 obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
 have hA:G.A∉D:=by
  intro hA
  have he:=hs z hz _ hA
  rw[aeval_eq_eval] at he
  exact(h.regular z (hu hz)).unit he
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 by_contra hh
 have hb:Heavy B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph:=by
  refine⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
  simpa[price,U] using hh
 obtain⟨htan,hch⟩:=h.bounds.test h.horiz h.vert h.deg (p:=2130706433) (by decide)
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact prime_second h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end BoardFive
end Graph
end Aster71
end
end
/- AsterGraphLimit71 -/
section
/-! A global sample bound for a linear regular graph. The remaining
coefficient is the ordinary Hilbert coefficient in the doubled tile. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
namespace BoardFive
variable(h:BoardFive k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd
theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (price r 2*coeff (B₀.chart E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (one_le_price h.rate 2))
 by_cases hf:(G.motion d).check d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
 · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
    (by omega) h.sites (h.prime.fixed d) hf
   intro I hi _ he _
   have hh:G.eqn≠0:=by
    intro hh
    apply h.prime.unit
    rw[←G.pd_eqn,hh,map_zero];exact Ideal.zero_mem _
   exact prime_first hi hh he
 have hh:=h.surface hf
 obtain⟨hd,hx,_⟩:=h.rate.bounds
 have h':b.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:Tariff B₀ s v₀ ((G.motion d).check d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.check _ _ _ _ h' h.length,h.second.check _ _ _ _ h' h.length⟩
 have hw:18817<r.x:=by omega
 have hc:=h.rate.charges.2.1
 generalize hδ:(18817:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.check h.regular rfl b hδ hw.le h.length
 have hs:price r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*price r 2:=by
  have h₀:price r 2=price r 1*((r.graph:ℚ)/2):=by unfold price;ring
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price h.rate 1)) (by decide)
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs
theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤568500000000000/8*coeff (B₀.chart E) (Ideal.span {R}) 3*6:=by
 apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (price_max h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)
end BoardFive
end Graph
end Aster71
end
end
/- AsterGraphCount71 -/
section
/-! A regular graph sample bound using the two explicit numerical
degrees in the last coordinate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
open Census
theorem regular_count_five[CharP E 2130706433]
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤19)(hv:v₀≤5)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:ShortEq k G.law)
  (h₁:firstCost s v₀≤e)
  (h₂:G.a≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤568500000000000*e:=by
 rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
 · have h₀:(v₀:ℚ)≤ s:=by exact_mod_cast hb.wide
   have hn:0≤e:=le_trans (by
    unfold firstCost
    linarith only[mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
     (show(0:ℚ)≤(v₀:ℚ)^3 by positivity)]) h₁
   rw[ht,card_empty,Nat.cast_zero]
   positivity
 have hd:∀y∈T,eval (G.point (j₀ y)) G.A≠0:=by
  intro y hy
  rw[G.keep G.lower];exact ha y hy
 obtain⟨R,hR⟩:=component (G.eval_eqn (he _ hz)) (hd _ hz)
 let B₀:=graphBox s v₀ hb.pos hb.wide
 have hh:Doubled B₀ s v₀:=⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
 have hc:BoardFive k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.jet hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.chart E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.first_cost hR hx).trans h₁
  exact(hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end Graph
end Aster71
end
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
theorem graph_countC_five[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.Scene R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤17)(hv:0<v₀)(hv':v₀≤5)(ht:Clipped.endWeight R≤1)(hmix:pderiv 2 (pderiv 3 R)=0)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:ShortEq k R)
  (h₁:firstCost s v₀≤e):
  (T.card:ℚ)≤568500000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=graph_decompC hm.law hv ht hmix hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.pd_law]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→secondCost s v₀≤e:=by
  rw[G.pd_law] at hmix
  exact fun h _=>(h hmix).elim
 have hg:=Graph.regular_count_five hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb (hs.trans (by decide)) hv' hh ha hshort h₁ hh'
 have hc:=hm.derivative_bound hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end Census.Model
end Aster71
end
section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h
theorem graph_countC_five(g:Concrete k f y)(hF:ShortEq k H)(hu:u=v+2)
  (hs:m≤17)(hv:0<v)(hv':v≤5)(ht:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)=0)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:firstCost m v≤A):
  (T.card:ℚ)≤568500000000000*A+discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[discard,←hg.convert]
 exact(h.model hg.toRoom).graph_countC_five g.properties (g.jets_at h.inside)
  g.rates (h.unit g.toSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁
end Full
end Aster71.Layers
end
end
end
end
end
