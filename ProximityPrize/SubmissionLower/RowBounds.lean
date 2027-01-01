-- Adapted from Mahmoud514, PR 1028, for the existing 71.19 ticket evaluator split.
import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.LinearCrop
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.OrdinaryGrid
import ProximityPrize.SubmissionLower.YCost18
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.PlaneCurve
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.BevelInterpolation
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
theorem cardC(h:pageMix (lane χ) b u a w l e i x xs=true)(hu:0<u)(hn:u≠5)
  (hf₁:fitsTest a w z=true)(hf₂:fitsTest (a-b) (w-u) (z-2)=true)
  (hs:rowSeries (countC a w z b u u) w u u 0 i x xs≤c):
  CardC χ b u a w z l e c:=by
 obtain⟨ha,hc⟩:=page_basic h
 refine⟨ha,bdr u u i x xs,?_,?_⟩
 rw[rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
 rw[totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
 exact hs
 intro t ht
 simpa only[bdr,radius,if_neg hn,laneStride] using bdr_mix ha.positive le_rfl ht hc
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
theorem lineCardM(h:linearPage χ b 6 a w l e z i x xs=true)
  (hs:rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c):
  LineCardM χ b 6 a w l e c:=by
 obtain⟨ha,hp,hc⟩:=linearPage_basic h
 refine⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
 · rw[←cropRow,LinearRows.simple_eq ha.large ha.residual,
    rowSeries_eq _ Dp (Nat.zero_le _),←range_eq_Ico] at hs
   simp_rw [LinearRows.count_eq ha.large ha.residual]
   exact hs
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
 obtain⟨s,y,hs,hy,hO⟩:=line_march ha.positive hk hc
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
 exact⟨s,y,by omega,hy,hO⟩
end Aster71.Swell.Affine
end
namespace Aster71.Bevel
open Swell
def GapC(b u χ:ℕ):= ∃a w z l d c,Affine.CardC χ b u a w z l d c ∧
 Tilt.MapReady b u a w z w 2 u l d c χ
def GapM(b u χ:ℕ):= ∃a w l d c,Affine.LineCardM χ b u a w l d c ∧
 Tilt.MapReady b u a w w w u u l d c χ
def GapClipSpan(b u χ lo hi g:ℕ):=
 ∀h L,h≤923→(131071+h)*b≤L→lo≤L→ L<hi →
  ∃a w z l d c,Affine.ClipLin.LineCardM χ b u a w z l d c ∧
   Tilt.FundsB b u a w z w 1 u l d c χ g L h
theorem GapClipSpan.ofCoverage{χ i j g b u a w z l d c:ℕ}
  (card:Affine.ClipLin.LineCardM χ b u a w z l d c)
  (cover:Tilt.Coverage b u a w z w 1 u l d c χ i j g g):
  GapClipSpan b u χ i j g:=by
 intro h L hh hd hi hj
 exact⟨a,w,z,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩
theorem GapClipSpan.join{χ i j k g b u:ℕ}
  (a:GapClipSpan b u χ i j g)(c:GapClipSpan b u χ j k g):
  GapClipSpan b u χ i k g:=by
 intro h L hh hd hi hk
 rcases lt_or_ge L j with hj | hj
 · exact a h L hh hd hi hj
 · exact c h L hh hd hj hk
def GapClipM(b u χ:ℕ):=
 ∀g≤u,GapClipSpan b u χ (131071*b) ((b+u)*178286+1) g
def GapLinSpan(b u χ lo hi g:ℕ):=
 ∀h L,h≤923→(131071+h)*b≤L→lo≤L→ L<hi →
  ∃a w l d c,Affine.LineCardM χ b u a w l d c ∧
   Tilt.FundsB b u a w w w u u l d c χ g L h
theorem GapLinSpan.ofCoverage{χ i j g b u a w l d c:ℕ}
  (card:Affine.LineCardM χ b u a w l d c)
  (cover:Tilt.Coverage b u a w w w u u l d c χ i j g g):
  GapLinSpan b u χ i j g:=by
 intro h L hh hd hi hj
 exact⟨a,w,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩
theorem GapLinSpan.join{χ i j k g b u:ℕ}
  (a:GapLinSpan b u χ i j g)(c:GapLinSpan b u χ j k g):
  GapLinSpan b u χ i k g:=by
 intro h L hh hd hi hk
 rcases lt_or_ge L j with hj | hj
 · exact a h L hh hd hi hj
 · exact c h L hh hd hj hk
def GapLinChoice(b u χ:ℕ):=
 ∀g≤u,GapLinSpan b u χ (131071*b) ((b+u)*178286+1) g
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
theorem extraLin(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   incrementLin a w H.totalDegree (Raw.index H) (widthLin (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roofLin φ l a w (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hr (t:ℕ):=roof_incrementLin hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
  (roof_startLin φ l a w) (roof_monoLin φ l a w)
  (fun _=>roof_finiteLin) (fun t _=>hr t)
  (fun P hP=>project_capLin φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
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
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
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
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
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
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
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
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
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
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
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
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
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
theorem Trace.split_labels(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hi:Raw.index H=6∨Raw.index H=7):
  ∃χ:ℕ,(χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6)) ∧
   Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card ∧
   (χ%2=1→ ∃z∈fam.labels,eval (jets z) (toE H)≠0):=by
 by_cases hg:∃z∈fam.labels,eval (jets z) (toE H)≠0
 · refine⟨31+2*(Raw.index H-6),Or.inr rfl,?_,fun _=>hg⟩
   have he:(31+2*(Raw.index H-6))%2=1:=by omega
   simpa only[Affine.budget,Affine.lane,he,if_true,show 30≤31 by decide] using hh.large
 refine⟨30+2*(Raw.index H-6),Or.inl rfl,?_,by omega⟩
 have he:(30+2*(Raw.index H-6))%2≠1:=by omega
 have hv:264939999999999998<(hits fam jets H).card:=by
  push Not at hg
  refine lt_of_lt_of_le (show 264939999999999998<fam.labels.card by
   rw[←g.seed.count];decide) (Finset.card_le_card ?_)
  intro z hz
  exact mem_filter.mpr ⟨hz,hg z hz⟩
 simpa only[Affine.budget,Affine.lane,if_neg he,show 30≤30 by decide,if_true,if_neg (show(30:ℕ)≠31 by decide)] using hv
theorem Trace.spill_reserve{χ L₀ L₁ y:ℕ}(τ:Trace ρ fam D S)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hg:χ%2=1→ ∃z∈fam.labels,eval (jets z) (toE H)≠0)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hs:topSlope H=L₁∨y≤L₀-L₁)
  (hlin:Raw.index H=6→H.totalDegree≤11→ Clipped.endWeight H≤1:=by omega):
  Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) y μ:=by
 refine⟨?_,by
  intro hχ hb₁
  have hu:Raw.index H=6:=by omega
  have ht:=hlin hu hb₁.le
  have hb':H.totalDegree≤16:=by omega
  have hd:131071≤131071+D.natDegree:=by omega
  by_cases he:Aster71.Contact.Triple.LineEight.summit H%2=0
  · have a:=Aster71.Contact.Triple.LineEight.plusReserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' he hd
    have b:=Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
    simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a
  have a:=Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
  have ho:Aster71.Contact.Triple.LineEight.summit H%2=1:=by omega
  have b:=Aster71.Contact.Triple.LineEight.plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' ho hd
  simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a⟩
 intro M
 have hu:(if χ≤31 then 6 else 7)=Raw.index H:=by split<;>omega
 rw[Bevel.credit,if_pos (by omega:χ<100),Bevel.baseCredit,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),spill]
 try dsimp only
 rw[hu,max_le_iff,max_le_iff,max_le_iff]
 have hv:∀n:ℕ,1≤n→n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
   H.totalDegree+n≤topSlope H:=by
  intro n hn hn'
  split at hn'<;>omega
 generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
 refine⟨?_,?_,?_,?_⟩
 · split
   next h=>
    obtain⟨h₆,h₁⟩:=h
    split_ifs with h₇ h₈ h₉
    · subst M
      exact Aster71.Contact.Triple.LineEight.reserve7 (grid_inj ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    exact Nat.zero_le _
   exact Nat.zero_le _
 · split
   next ht=>
    obtain⟨z,hz,hz'⟩:=hg ht
    obtain⟨J,hc,hs'⟩:=chosen ρ fam hz
    exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (read_zero.mpr he)) M
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=spill_crest (m:=M) (j:=G) (grid_inj ρ) IRSProfile.card_index hp rfl rfl
     (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl h.1
     (hv 4 Dp h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have:=τ.tight;omega)
    rw[Nat.mul_comm (H.totalDegree-1)]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _
theorem Trace.gapCrop{χ:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hq:Banner.width (toE H)=Raw.index H)(htop:Clipped.endWeight H=2)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hinc:Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
  (hg:χ%2=1→ ∃z∈fam.labels,eval (jets z) (toE H)≠0)
  (hp:Bevel.GapC H.totalDegree (Raw.index H) χ)
  (hbig:Raw.index H=6→12≤H.totalDegree:=by omega):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131994:=(Nat.add_le_add_left τ.tight 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178286:=by
  by_contra! he
  exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
 obtain⟨a,w,z₀,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩:=Bevel.Tilt.choose_funds hfund
  τ.tight (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
 have hξ:ξ=0:=by omega
 subst ξ
 simp only[Nat.mul_zero,Nat.add_zero] at he
 obtain⟨r,hr,hs⟩:=p.supply
 have hr': ∑t∈range (w+1),Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t≤c:=by
  rw[hq];exact hr
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.extraCrop hh.toAtom τ.positive htop (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index
   (τ.spill_reserve hi hb hm hg hμ hS') hφ hF hr'
 have hoff:(fun i=>payAt m e 0 (μ i))=fun i=>m-e*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 rw[hoff] at hy
 obtain⟨table⟩:=g.table
 exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (by rw[hq];exact hs n hn) τ.tight he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.gapLine{χ:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hu₆:Raw.index H=6)(htop:Clipped.endWeight (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hinc:Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
  (hg:χ%2=1→ ∃z∈fam.labels,eval (jets z) (toE H)≠0)
  (hp:Bevel.GapM H.totalDegree (Raw.index H) χ):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131994:=(Nat.add_le_add_left τ.tight 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178286:=by
  by_contra! he
  exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩:=Bevel.Tilt.choose_funds hfund
  τ.tight (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
 have hξ:ξ=0:=by omega
 subst ξ
 simp only[Nat.mul_zero,Nat.add_zero] at he
 have hq:Banner.widthLin (toE H)≤3:=by
  refine Koala73.Loom.cap_equiv.mpr fun x hx=> ?_
  have h₁:Contact.ord x≤6:=(Koala73.Loom.highest Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu₆.le)
  have h₂:Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
  rw[Clipped.tag_eq] at h₂
  rw[Contact.ord_eq] at h₁
  change Banner.tailLin x≤3
  rw[Banner.tail_eqLin]
  omega
 have hw:=le_antisymm hq (Plane.mixed_widthLin hmix)
 obtain⟨z₀,pay,r,hr,hs⟩:=p.supply
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.extraLin hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index
   (τ.spill_reserve hi hb hm hg hμ hS' (fun _ _=>by rw[←Clipped.base_top (E:=E) H];exact htop)) hφ hF (by rw[hw];exact hr)
 have hoff:(fun i=>payAt m e 0 (μ i))=fun i=>m-e*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 rw[hoff] at hy
 obtain⟨table⟩:=g.table
 exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.gapClipLine{χ:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hu₆:Raw.index H=6)(htop:Clipped.endWeight (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hinc:Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
  (hg:χ%2=1→ ∃z∈fam.labels,eval (jets z) (toE H)≠0)
  (hp:Bevel.GapClipM H.totalDegree (Raw.index H) χ):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131994:=(Nat.add_le_add_left τ.tight 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178286:=by
  by_contra! he
  exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
 have hG:=slope_range H
 have hfloor:=altitude_degree d hh.prime.ne_zero
 have hleft:131071*H.totalDegree≤altitude d H:=
  (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
 obtain⟨a,w,z,l,d₀,c,p,hfund⟩:=
  hp (topSlope H-H.totalDegree) (by omega)
   D.natDegree (altitude d H) τ.tight hfloor hleft (Nat.lt_succ_of_le hL)
 obtain⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩:=hfund
 rw[Nat.add_sub_of_le hG.1] at hS hS'
 have hξ:ξ=0:=by omega
 subst ξ
 simp only[Nat.mul_zero,Nat.add_zero] at he
 have hq:Banner.widthLin (toE H)≤3:=by
  refine Koala73.Loom.cap_equiv.mpr fun x hx=> ?_
  have h₁:Contact.ord x≤6:=(Koala73.Loom.highest Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu₆.le)
  have h₂:Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
  rw[Clipped.tag_eq] at h₂
  rw[Contact.ord_eq] at h₁
  change Banner.tailLin x≤3
  rw[Banner.tail_eqLin]
  omega
 have hw:=le_antisymm hq (Plane.mixed_widthLin hmix)
 obtain⟨z₀,pay,r,hr,hs⟩:=p.supply
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hZ:Clipped.endWeight H=1:=by
  have hsep:pderiv 3 (toE H)≠0:=fun hz=>hmix (by rw[hz,map_zero])
  have hvar:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hsep)
  obtain⟨x,hx,hx₃⟩:=(mem_vars_iff_mem_support 3).mp hvar
  have h₁:=Koala73.Loom.highest Clipped.tag (toE H) _ hx
  rw[Clipped.tag_eq] at h₁
  change x 3≤Clipped.endWeight (toE H) at h₁
  have h₂:=Finsupp.mem_support_iff.mp hx₃
  rw[←Clipped.base_top (E:=E) H]
  omega
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.extraClipLin hh.toAtom τ.positive
  hZ (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index
   (τ.spill_reserve hi hb hm hg hμ hS' (fun _ _=>by rw[←Clipped.base_top (E:=E) H];exact htop)) hφ hF (by rw[hw];exact hr)
 have hoff:(fun i=>payAt m e 0 (μ i))=fun i=>m-e*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 rw[hoff] at hy
 obtain⟨table⟩:=g.table
 exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.gapLineChoice{χ:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hu₆:Raw.index H=6)(htop:Clipped.endWeight (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hinc:Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
  (hg:χ%2=1→ ∃z∈fam.labels,eval (jets z) (toE H)≠0)
  (hp:Bevel.GapLinChoice H.totalDegree (Raw.index H) χ):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131994:=(Nat.add_le_add_left τ.tight 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178286:=by
  by_contra! he
  exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
 have hG:=slope_range H
 have hfloor:=altitude_degree d hh.prime.ne_zero
 have hleft:131071*H.totalDegree≤altitude d H:=
  (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=
  hp (topSlope H-H.totalDegree) (by omega)
   D.natDegree (altitude d H) τ.tight hfloor hleft (Nat.lt_succ_of_le hL)
 obtain⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩:=hfund
 rw[Nat.add_sub_of_le hG.1] at hS hS'
 have hξ:ξ=0:=by omega
 subst ξ
 simp only[Nat.mul_zero,Nat.add_zero] at he
 have hq:Banner.widthLin (toE H)≤3:=by
  refine Koala73.Loom.cap_equiv.mpr fun x hx=> ?_
  have h₁:Contact.ord x≤6:=(Koala73.Loom.highest Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu₆.le)
  have h₂:Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
  rw[Clipped.tag_eq] at h₂
  rw[Contact.ord_eq] at h₁
  change Banner.tailLin x≤3
  rw[Banner.tail_eqLin]
  omega
 have hw:=le_antisymm hq (Plane.mixed_widthLin hmix)
 obtain⟨z₀,pay,r,hr,hs⟩:=p.supply
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.extraLin hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index
   (τ.spill_reserve hi hb hm hg hμ hS' (fun _ _=>by rw[←Clipped.base_top (E:=E) H];exact htop)) hφ hF (by rw[hw];exact hr)
 have hoff:(fun i=>payAt m e 0 (μ i))=fun i=>m-e*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 rw[hoff] at hy
 obtain⟨table⟩:=g.table
 exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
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
 have hw:18826<r.x:=by omega
 have hc:=h.rate.charges.2.1
 generalize hδ:(18826:ℕ)=δ₁ at hw hc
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
  (T.card:ℚ)≤569250000000000/8*coeff (B₀.chart E) (Ideal.span {R}) 3*6:=by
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
  (T.card:ℚ)≤569250000000000*e:=by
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
  (T.card:ℚ)≤569250000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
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
  (T.card:ℚ)≤569250000000000*A+discard b u:=by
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
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
section
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem MidReconstruction.graph_old(g:MidReconstruction φ b ι (ν Polynomial.X)
  (G.motion d) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37207):
  OldPoint k (Graph.jets φ g.deriv) g.deriv g.num g.den:=by
 have hb:baseMap (Graph.jets φ g.deriv)=baseMap φ:=
  RingHom.ext fun c=>Graph.jet_C c
 have hx:Graph.jets φ g.deriv (MvPolynomial.X 0)=φ (MvPolynomial.X 0):=
  Graph.graph_jet g.orbit Dp
 refine⟨?_,?_,?_,?_⟩
 · rw[hb,hx]
   exact g.physical hc' he.var hf hn hs
 · rwa[hb]
 · intro c
   have hd:g.deriv (baseMap φ (lifted E c)) =
     baseMap φ (d (lifted E c)):=g.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 · intro i
   rw[hx,Graph.jet_X]
theorem MidReconstruction.graph_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(G.motion d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:G.eqn∈RingHom.ker φ)(hR':ShortEq k G.law)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ₀:=newPoint E H g.num g.den
 let θ:=θ₀.comp G.changeLast
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.graph_old hd hc hι hf hp hr.bounds.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=by
  intro R h'
  have hh:Graph.jets φ g.deriv (G.changeLast R)=0:=ho.specialize h h'
  have eq:=RingHom.congr_fun (Graph.restore g.orbit hR) R
  exact eq.symm.trans hh
 have hgen:θ₀ G.law=0:=
  ho.extend h hchar (Graph.law_jet g.orbit) hR'
 have hsep:Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law)≠0:=by
  rw[G.pd_law,Graph.lowers g.orbit G.lower]
  exact g.orbit.denom
 have hor:Orbit θ.toRingHom (G.motion d) d δ:=
  Graph.from_scalar (ho.orbit h hd hδ hgen hsep) hgen
 have hθ:θ (MvPolynomial.X (G.motion d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (G.changeLast (MvPolynomial.X 0))=_
  rw[G.change_X,ite_eq_right Dp,newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 change θ₀ (G.changeLast G.eqn)=0
 rw[G.change_eqn,map_mul,hgen,mul_zero]
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
open Projection
variable{G:Graph E}{c:ℚ}
theorem Bounded.mid_test[CharP E p][Infinite E](h:G.Bounded s v)
  (hB:B.S=four s)(hv:B.T=three v)(hs:s≤19)
  (h₀:2000000<p)
  (hh:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,(G.motion d).Regular d (j z))
  (hG:G.eqn∈P)(hu:G.A∉P)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧(G.motion d).mid_check d basis ι u n r.x∉I):
  Tangent ((G.motion d).differential d) P ∧
   (G.motion d).mid_check d basis ι u n r.x∈P:=by
 have h₁:(G.motion d).Small B.S s:=by rw[hB];exact h.ordinary d
 have h₂:(G.motion d).Small B.T v:=by rw[hv];exact h.index d
 have ht:=hh.mid_singular_graph hr hn hJ hm rfl h₁ h₂
 refine⟨?_,ht 0 Dp⟩
 have hq:=base_dim hh.prime hh.dim_eq hG (by rwa[G.pd_eqn])
 let _:=hh.prime
 have hp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,he⟩:=prime_surface hp hq
 obtain⟨hd,hx,hx',_,_,_,hg,_⟩:=hr.bounds
 by_cases hdeg:2*q.totalDegree+1000≤r.graph
 · apply h.extend hh.prime hG hu he
   have hw:0<s:=(h.pos.trans_le h.wide)
   have hv':=h.pos
   have hcost:Tariff B s v (Projection.lower E q) (2*q.totalDegree):=by
    have hb:(Projection.lower E q).totalDegree≤q.totalDegree:=totalDegree_rename_le _ _
    constructor
    · rw[hB]
      exact(weight_ordinary (k:=s) (fun i=>by fin_cases i<;>simp[four]<;>omega) _).mono
       (Nat.mul_le_mul_right _ (by omega))
    · rw[hv]
      apply(weight_ordinary (k:=2*v) (fun i=>by fin_cases i<;>simp[three]<;>omega) _).mono
      rw[←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
   have hq':Projection.lower E q∈P:=
    show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
   apply hh.contains ((Motion.controlled h₁ h₂ hm).deriv hcost) (t:=1) Dp (by omega)
   intro z hz
   exact(Motion.controlled h₁ h₂ hm).samples z hz _ (thick_one.mpr (hh.sites z hz _ hq'))
 have hy:basis.d≤r.x:=by omega
 apply h.transverse hh.prime hG hu he ((h.ordinary d).mid_check _ basis ι u hy hn) ht (by omega) _ hf
 have hn':r.x*r.x+2*r.x-basis.d*basis.d≤r.graph*18468:=by
  have hw:=hr.charges.2.1
  unfold MidRate.wt at hw
  exact(Nat.le_of_add_right_le hw).trans (Nat.mul_le_mul_left _ (by omega))
 have hmax:=Nat.mul_le_mul hn' hs
 omega
end Graph
end
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem JetData.mid_assemble
  (h:JetData f ι u d j₀ T i₀ n)(hM:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hp:D.IsPrime)(ht:1<T.card)(hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E D)
  (htan:Tangent (M.differential d) D)
  (hsep:M.differential d M.D-M.D*M.R∈D)
  (hcheck:M.mid_check d b ι u n r.x∈D):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),D=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ b ι u M d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D hp
 obtain⟨z,hz,y,hy,he⟩:=Finset.one_lt_card.mp ht
 have hD:φ M.D≠0:=by
  intro h'
  exact(hreg z hz).unit (by rw[←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
 rw[RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD hsep
 have hm:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a:=by
  rw[hM]
  intro a ha
  have hx:MvPolynomial.X 0-MvPolynomial.C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
  have h' (x:K) (hx':x∈T):j₀ x 0=a:=by
   have hl:=hs _ hx' _ hx
   rwa[MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
    sub_eq_zero] at hl
  exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨a,ha,ha',q,hq,hq'⟩:=hδ.mid_pair (b:=b) h.constant h.unit
  h.char h.fresh hm (by omega:b.d<r.x) hn (RingHom.mem_ker.mp hcheck)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩
end
end
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
def mid_price(r:MidRate)(m:ℕ):=((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m
theorem mid_price_ge(hr:r.Valid b.d)(m:ℕ):95000/2*(64000/2:ℚ)^m≤ mid_price r m:=by
 have hc:(95000:ℚ)≤r.c:=by exact_mod_cast hr.bounds.2.2.2.1
 have hg:(64000:ℚ)≤r.graph:=by exact_mod_cast hr.bounds.2.2.2.2.2.2.1
 exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  (by positivity) (by positivity)
theorem mid_one_le_price(hr:r.Valid b.d)(m:ℕ):1≤ mid_price r m:=
 le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_pow₀ (by norm_num))) (mid_price_ge hr m)
end Graph
end
end Aster71
end
namespace Aster71.Graph
theorem mid_price_max{d:ℕ}{r:MidRate}(hr:r.Valid d):
  ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^2≤573750000000000/8:=by
 have hh:(r.c+1:ℚ)*r.graph*r.graph≤573750000000000:=by
  exact_mod_cast hr.charges.2.2.2.1
 linarith only[hh]
end Aster71.Graph
noncomputable section
namespace Aster71
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem mid_graph_load_five(hb:PhysicalBase k d ι n)
  (g:MidReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (h:JetData f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.motion d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤5)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':ShortEq k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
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
end
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
section
structure MidBoardFive(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:Family}(b:f.MidBasis)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:MidRate)(G:Graph E)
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
namespace MidBoardFive
variable(h:MidBoardFive k b ι d j₀ T n r G B₀ s v₀ R)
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
 have hr:=H.mid_all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith
theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.motion d).differential d) D)
  (hch:(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (mid_price r m*coeff (B₀.chart E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.motion d).differential d (G.motion d).D-
   (G.motion d).D*(G.motion d).R∈D:=by
  rw[G.diff_denom,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.mid_assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact mid_graph_load_five h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
  hG h.short hs hcut hd hh (mid_price_ge h.rate m)
theorem surface[CharP E 2130706433]
  (hf:(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (mid_price r 1):=by
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 by_cases ht:U.card≤1
 · exact load_unit hd (le_trans (by exact_mod_cast ht) (mid_one_le_price h.rate 1))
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
  simpa[mid_price,U] using hh
 obtain⟨htan,hch⟩:=h.bounds.mid_test h.horiz h.vert h.deg (p:=2130706433) Dp
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact prime_second h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end MidBoardFive
end
section
namespace MidBoardFive
variable(h:MidBoardFive k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd
theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (mid_price r 2*coeff (B₀.chart E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (mid_one_le_price h.rate 2))
 by_cases hf:(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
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
 have h':b.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:Tariff B₀ s v₀ ((G.motion d).mid_check d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.mid_check _ _ _ _ h' h.length,h.second.mid_check _ _ _ _ h' h.length⟩
 have hw:18875<r.x:=by omega
 have hc:=h.rate.charges.2.1
 generalize hδ:(18875:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.mid_check h.regular rfl b hδ hw.le h.length
 have hs:mid_price r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*mid_price r 2:=by
  have h₀:mid_price r 2=mid_price r 1*((r.graph:ℚ)/2):=by unfold mid_price;ring
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (mid_one_le_price h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (mid_one_le_price h.rate 1)) Dp
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs
theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤573750000000000/8*coeff (B₀.chart E) (Ideal.span {R}) 3*6:=by
 apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (mid_price_max h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)
end MidBoardFive
end
section
open Census
theorem mid_regular_count_five[CharP E 2130706433]
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤19)(hv:v₀≤5)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:ShortEq k G.law)
  (h₁:firstCost s v₀≤e)
  (h₂:G.a≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤573750000000000*e:=by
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
 have hc:MidBoardFive k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.jet hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.chart E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.first_cost hR hx).trans h₁
  exact(hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end
end Graph
section
namespace Census.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
theorem mid_graph_countC_five[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.Scene R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤17)(hv:0<v₀)(hv':v₀≤5)(ht:Clipped.endWeight R≤1)(hmix:pderiv 2 (pderiv 3 R)=0)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:ShortEq k R)
  (h₁:firstCost s v₀≤e):
  (T.card:ℚ)≤573750000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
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
 have hg:=Graph.mid_regular_count_five hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb (hs.trans Dp) hv' hh ha hshort h₁ hh'
 have hc:=hm.derivative_bound hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end Census.Model
end
end
end Aster71
end
noncomputable section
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
theorem mid_graph_countC_five(g:MidConcrete k f y)(hF:ShortEq k H)(hu:u=v+2)
  (hs:m≤17)(hv:0<v)(hv':v≤5)(ht:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)=0)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:firstCost m v≤A):
  (T.card:ℚ)≤573750000000000*A+mid_discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[mid_discard,←hg.mid_convert]
 exact(h.model hg.toRoom).mid_graph_countC_five g.properties (g.jets_at h.inside)
  g.rates (h.mid_unit g.toMidSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁
end Full
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem MidInvariant.closed(h:MidInvariant D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*v₀*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
section
variable{R:MvPolynomial Coord E}{c:ℚ}
theorem JetData.mid_toInvariant[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0)
  (ht:Heavy B P T j s v l ((r.c+1:ℚ)/l) r.surface):
  MidInvariant P T basis ι u d j n r B l s v Q:=by
 have h₁:(scalarMotion d Q).Small B.S s:=by rw[hs.first];exact hQ.first hs.ordinary hb
 have h₂:(scalarMotion d Q).Small B.T v:=by rw[hs.second];exact hQ.second hw
 have hv (z:K) (hz:z∈T):(scalarMotion d Q).Regular d (j z):=
  (h.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact ht.sites z hz Q hH) (ha z hz)
 exact⟨ht,h,hH,hH',hv,h₁,h₂,ht.implies_tangent hs hp hr.bounds.2.2.2.2.2.1
  hQ hb hw h.aligned ha hH hH' bmax hR hR' hR'' haux,
  ht.mid_singular hr hn h hv rfl h₁ h₂⟩
end
section
theorem MidRate.Valid.scalar_direct{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.surface/l)≤7766500000/(l:ℚ)^2:=
 by
  have hk:0≤((r.c+1:ℚ)/l)*(1/l):=by positivity
  exact(le_add_of_nonneg_right hk).trans h.scalar_end
end
section
theorem JetData.mid_strong[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hn':2*r.beta≤n)
  (hl:l≤r.c)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hi:3∈Q.vars)(bmax:b≤251)(hq:Prime Q)
  (haux:∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (j z) F=0)
  (hex:∀P,Q∈P→ ∀S⊆T, ∀F,Derived d Q F →
   MidInvariant P S basis ι u d j n r B l s v F→False):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 2 (7766500000/(l:ℚ)^2):=by
 intro P hP hprime hdim
 let U:=incident P T j
 let C:=(r.c+1:ℚ)/l
 let A:=C*((r.surface:ℚ)/l)
 let M:=coeff (B.chart E) P 2
 have hm:0≤M:=coeff_nonneg hdim.le
 have hC:0≤C:=by unfold C;positivity
 have hU:U⊆T:=incident_sub
 have hv (z:K) (hz:z∈U):j z∈zeroLocus E P:=(mem_incident.mp hz).2
 have hj:=h.sub hU (le_refl 3)
 have hc:=((hj.mid_curve hQ hi (by omega:b<p) hs hb hw hr hn' hl).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self Q)
 rw[←load_incident]
 by_cases hh:Cap (load P U j (fun _=>1)) 2 (A*M)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_direct hm)
 have he:Heavy B P U j s v l C r.surface:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,hh⟩
 have hR:49584≤r.surface:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,a,hf,hf',hder,hmem,hunk⟩:=
  he.full hs hj.aligned (by omega) hQ hi (by omega:b<p) hbase
 let S:=U.filter (fun z=>eval (j z) (pderiv 3 F)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hwt:2*(a-3)+1≤v:=by omega
 have ha:Cap (load P S j (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':Heavy B P S j s v l C r.surface:=
   ⟨hprime,hdim,fun z hz=>hv z (hS hz),hs.pos,hs.horizontal,hs.vertical,
    hC,hc.sub hS,h'⟩
  obtain⟨G,hg,hg',hg''⟩:=haux
  apply hex P hbase S (Subset.trans hS hU) F hder
  exact(hj.sub hS (le_refl 3)).mid_toInvariant hs hr hn hp hf hb hwt
   (fun z hz=>(mem_filter.mp hz).2) hmem hunk bmax hbase hq (hQ.ordinary.trans bmax)
   ⟨G,hg,hg',fun z hz=>hg'' z (hU (hS hz))⟩ he'
 have ht:=hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk
  (hf.allowed hs hb hwt) (a:=A) ha
 exact cap_mono ht (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_end hm)
end
end
section
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀ b₀:ℕ}
 [Infinite E]
theorem JetData.mid_solid[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hs:Speeds B₀ l s v₀)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hQ:Law R 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)
  (hi:3∈R.vars)(bmax:b₀≤251)(hq:Prime R)
  (hR:PolyBox k h₀ R)(h₀':h₀≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7766500000/(l:ℚ)^2):=by
 obtain⟨F,hF,hF',hS,hFs⟩:=haux
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 refine h.mid_strong hs hr (by omega) (by omega) (by omega) (p:=2130706433)
  (by decide) hQ hb hw hi bmax hq ⟨F,hF,hF',hFs⟩ ?_
 intro P hP T' hT R' hder he
 have hmem:F∈P:=he.heavy.contains (hs.ordinary_charge F)
  (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hFs _ (hT hz)))
 refine he.closed hι hd hchar hr hn hn' hs.index hl h3 hs.second ?_ hs.vertical
  (hder.short hd hR h₀' (hQ.ordinary.trans bmax))
  (chart_two hP (hR.short h₀' (hQ.ordinary.trans bmax)) hq hF hmem (Or.inl hS))
 · intro i
   rwa[hs.first,mul_one]
end
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
namespace Band
variable(h:Band B₀ R b₀ u₀ s v₀ l)
include h
theorem mid_solid(hr:r.Valid b.d)
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hR:PolyBox k m R)(hm:m≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7766500000/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hp.inclusion
 have hn:=hp.length
 have hx:=hr.bounds.2.2.1
 exact hj.mid_solid h.speed hι hp.deriv hp.char hr
  (by omega) hp.upper h.scale h.multiple (h.speed.vertical.trans h.room.flat.le)
  h.law h.deg h.indexSpeed h.active h.small h.prime hR hm haux
end Band
end Census
end
end
end Aster71
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k ι:Type} [Field k][Fintype ι]
/-- A joint form for arbitrary received values on 262144 sites. -/
theorem nh0h(pin msg:ι→k)(hi:Fintype.card ι=262144):
  ∃F:Form k,F≠0∧F.totalDegree≤335∧Raw.index F≤145 ∧
   altitude 132178 F<249*178286∧accepts pin msg 249 F:=by
 have h:=Aster71.Bevel.Tilt.Mix.rankRidge pin msg hi
 have hpos:∃F∈vault pin msg 249 335 145 145 132178 (249*178286),F≠0:=by
  by_contra! hn
  have he:vault pin msg 249 335 145 145 132178 (249*178286)= ⊥ :=
   eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (hn F hF)
  rw[he,finrank_bot] at h
  omega
 obtain⟨F,hF,hn⟩:=hpos
 obtain⟨h₁,h₂⟩:=mem_vault.mp hF
 obtain⟨h₃,h₄⟩:=(physical_iff (by decide:0<249*178286)).mp h₁
 exact⟨F,hn,(full_box.mp h₃).1,(full_box.mp h₃).2,h₄,h₂⟩
variable[CharP k 2130706433]
variable(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- The same form works for every polynomial of degree at most 131071+1107
with at least 178286 agreements, independently of the number of labels. -/
theorem nBA4(pin msg:ι→k)(hi:Fintype.card ι=262144)(inj:Function.Injective pin):
  ∃F:Form k,F≠0∧F.totalDegree≤335∧Raw.index F≤145 ∧
   altitude 132178 F<249*178286∧accepts pin msg 249 F ∧
   ∀(P:Polynomial k) (J:Finset ι),P.natDegree≤132178 →
    178286≤J.card→(∀i∈J,P.eval (pin i)=msg i) →
    eval (point E P) (toE F)=0:=by
 obtain⟨F,hF,hb,hw,ht,ha⟩:=nh0h pin msg hi
 refine⟨F,hF,hb,hw,ht,ha,?_⟩
 intro P J hp hc hx
 obtain⟨T,hsub,hn⟩:=Finset.exists_subset_card_eq hc
 rw[←aeval_eq_eval, ←thick_one]
 exact order_at (j:=0) (g:=46108) inj hp hn (fun i hi=>hx i (hsub hi))
  (by rw[mul_zero,add_zero,hn];exact ht) ha
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.High19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
def Quote(rate b u a w n:ℕ):=
 rate*Tests.mv b u (originRate b u) a w<720*n
instance {rate b u a w n:ℕ}:Decidable (Quote rate b u a w n):=by
 unfold Quote
 infer_instance
theorem Quote.sound{rate b u a w n:ℕ}(h:Quote rate b u a w n):
  ((rate:ℚ)/720)*costM b u (originRate b u) a w<n:=by
 unfold Quote at h
 have h':(rate:ℚ)*(Tests.mv b u (originRate b u) a w:ℚ)<720*n:=by
  exact_mod_cast h
 rw[Tests.mv_eq (show 33*vRate u≤originRate b u from le_max_left ..)] at h'
 linarith only[h']
theorem Quote.basic{b u a w n:ℕ}(h:Quote (118023^2) b u a w n):mid_slice b u a w<n:=by
 have h':=h.sound
 norm_num[mid_slice] at h' ⊢
 exact h'
def Price(b u n a w m:ℕ):=
 let a':=a+(b-1)
 let w':=w+(u-3)
 Quote (118023^2) b u a' w' n ∨
  (a'≤7652∧(m+(b+u))*178286+(a'+w')*102332<2130706433 ∧
   Quote 7766500000 b u a' w' n)
instance {b u n a w m:ℕ}:Decidable (Price b u n a w m):=by
 unfold Price
 infer_instance
def stepTest(b u n i:ℕ)(x:Biv.Step):Bool:=
 decide (x.step*(x.high+178286-132178)+x.high≤x.depth*178286 ∧
  Price b u n x.total x.width x.depth) &&
  Biv.endTest 132178 i b u x.total x.width x.depth x.step x.toll &&
  Biv.endTest 132178 x.high b u x.total x.width x.depth x.step x.toll &&
  Biv.meterTest b u x.total x.width x.depth x.step x.toll
def schedule(b u n:ℕ):ℕ→ List Biv.Step→Bool
 | i,[]=>decide ((b+u)*178286< i)
 | i,x::xs=>stepTest b u n i x && schedule b u n (x.high+1) xs
theorem schedule_sound{b u n i L:ℕ}{xs:List Biv.Step}(h:schedule b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178286):
  ∃a w m e δ,Meter b u a w m e δ∧Gain 132178 L b u a w m e δ∧Price b u n a w m:=by
 induction xs generalizing i with
 | nil=>rw[schedule,decide_eq_true_eq] at h;omega
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · have hs:=h.1
    simp only[stepTest,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain⟨⟨⟨⟨hr,hp⟩,h₁⟩,h₂⟩,hm⟩:=hs
    exact⟨_,_,_,_,_,Biv.meter_sound hm,
     Biv.interpolate (Biv.end_sound h₁) (Biv.end_sound h₂) ⟨by decide,hr⟩ hi hx,hp⟩
  exact ih h.2 (by omega)
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
theorem mapped_frame{a w:ℕ}(h:F∈box k a w w):toE F∈flat.frame E a w:=by
 rw[flat_mem,base_degree,base_index]
 exact full_box.mp h
theorem solid_intersection{G P:MvPolynomial Coord E}{b u a w:ℕ}
  (h:Full fam jets P b u T)(g:MidConcrete k fam jets)(hP:PolyBox k 1100000000 P)
  (hG:G∈flat.frame E a w)(hdegree:a≤7652)(hs:ShortEq k G)
  (hn:¬ P∣G)(hv:∀z∈T,eval (jets z) G=0):
  (T.card:ℚ)≤(7766500000/720)*costM b u (originRate b u) a w:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 have hb:=hg.band h.toTypeCap h.active
 have hjet:=g.jets_at h.inside
 have hout:G∉Ideal.span {P}:=fun he=>hn (Ideal.mem_span_singleton.mp he)
 have hrate:=hb.mid_solid g.rates g.properties hjet hP le_rfl
  ⟨G,hout,(flat_mem.mp hG).1.trans hdegree,hs,hv⟩
 have scene:=hb.mid_scene g.rates (by decide) hjet (w₀:=fun _=>1)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact h.vanishes z hz))
  (by simpa using card_pos.mpr h.nonempty) (by norm_num) hrate
 rw[←cap_eq hg.toStandard] at hG
 have h':=(h.model hg.toRoom).portion_bound scene hout hG
 rw[filter_true_of_mem hv] at h'
 have heq:=renormalize hg.speed.pos B b u a w 7766500000
 rw[hg.mixed_eq] at heq
 linarith only[h',heq]
theorem tall_cost(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (fit:Fits fam 132178)(ht:(H.totalDegree+Raw.index H)*178286≤altitude 132178 H):
  (T.card:ℚ)≤ mid_slice H.totalDegree (Raw.index H) 335 145:=by
 obtain⟨F,hF,hdeg,hidx,hht,hacc,_⟩:=
  nBA4 E (grid ρ) (word ρ fam) IRSProfile.card_index (grid_inj ρ)
 obtain⟨G,hG,hn,m,hh,ha⟩:=remove_tall hA ht hF hht hacc
  (full_box.mpr ⟨hdeg,hidx⟩)
 refine h.mid_intersection g.toMidSetup (mapped_frame hG)
  (fun he=>hn ((local_dvd hA.prime hA.degree_pos).mp he)) ?_
 intro z hz
 have hz':=h.inside hz
 rw[←aeval_eq_eval,←thick_one]
 exact sample_order (j:=0) (g:=46108) hz' (fit z hz') (by decide)
  (by rw[mul_zero,add_zero];exact hh) ha
theorem quote_meter{a w m e δ n:ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))(fit:Fits fam 132178)
  (ht:altitude 132178 H≤(H.totalDegree+Raw.index H)*178286)
  (hm:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hg:Gain 132178 (altitude 132178 H) H.totalDegree (Raw.index H) a w m e δ)
  (hp:Price H.totalDegree (Raw.index H) n a w m):(T.card:ℚ)<n:=by
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick hA hμ IRSProfile.card_index hg
 have hf:F≠0:=fun hzero=>hn (hzero ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
 have hframe:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hder:pderiv 3 (toE H)∈flat.frame E (H.totalDegree-1) (Raw.index H-3):=
  flat.mem_frame.mpr ⟨(flat.mem_frame.mp hframe).1.pd 3,(flat.mem_frame.mp hframe).2.pd 3⟩
 let G:=F*pderiv 3 H
 have hmap:toE G=toE F*pderiv 3 (toE H):=by rw[pderiv_map];exact map_mul _ _ _
 have hG:toE G∈flat.frame E (a+(H.totalDegree-1)) (w+(Raw.index H-3)):=by
  rw[hmap]
  exact flat.frame_mul (mapped_frame hbox) hder
 have hnot:¬ toE H∣toE G:=by
  rw[hmap]
  intro hdiv
  rcases h.prime.dvd_or_dvd hdiv with h₁|h₂
  · exact hn ((local_dvd hA.prime hA.degree_pos).mp h₁)
  exact partial_out h.derivative (Ideal.mem_span_singleton.mpr h₂)
 have hv:∀z∈T,eval (jets z) (toE G)=0:=by
  intro z hz
  have hl:=h.inside hz
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  refine or_iff_not_imp_right.mpr fun h₁=>read_zero.mpr ?_
  obtain⟨J,hc,hJ⟩:=chosen ρ fam hl
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hl))
   hJ hc hμ he (read_zero.mp (h.vanishes z hz)) (mt read_zero.mpr h₁) halt
 rcases hp with hp|⟨hdegree,hbound,hp⟩
 · exact(h.mid_intersection g.toMidSetup hG hnot hv).trans_lt hp.basic
 have hFlt:altitude 132080 F≤ m*178286:=
  (altitude_mono (by decide:132080≤132178) F).trans (halt.le.trans (Nat.sub_le ..))
 have hHlt:altitude 132080 H≤(H.totalDegree+Raw.index H)*178286:=
  (altitude_mono (by decide:132080≤132178) H).trans ht
 have hpd:pderiv 3 H≠0:=by
  intro hz
  apply h.derivative
  rw[pderiv_map,hz,map_zero]
 have hGlt:altitude 132080 G≤(m+(H.totalDegree+Raw.index H))*178286:=by
  rw[show G=F*pderiv 3 H from rfl,altitude_mul hf hpd,Nat.add_mul]
  exact Nat.add_le_add hFlt ((Nat.le_add_right ..).trans ((partial_height 3 hpd 132080).trans hHlt))
 have hs:ShortEq k (toE G):=by
  refine⟨G,_,_,⟨altitude_iff.mp hGlt,?_⟩,hbound,rfl⟩
  intro i hi
  have hB:=flat_mem.mp hG
  rw[base_degree,base_index] at hB
  exact Nat.add_le_add ((le_totalDegree hi).trans hB.1)
   ((le_weightedTotalDegree Fin.val hi).trans hB.2)
 exact(solid_intersection h g hH hG hdegree hs hnot hv).trans_lt hp.sound
/-- A schedule starting at i excludes every larger altitude, including
the tall range handled by the common form of degree 335 and index 145. -/
theorem upper{n i:ℕ}{xs:List Biv.Step}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))(fit:Fits fam 132178)
  (hn:n≤T.card)(quote:Quote (118023^2) H.totalDegree (Raw.index H) 335 145 n)
  (hs:schedule H.totalDegree (Raw.index H) n i xs=true):altitude 132178 H< i:=by
 by_contra! hi
 apply(not_lt_of_ge (Nat.cast_le.mpr hn:(n:ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178286≤altitude 132178 H
 · exact(tall_cost hA h g fit ht).trans_lt quote.basic
 have hl:=(lt_of_not_ge ht).le
 obtain⟨a,w,m,e,δ,hm,hg,hp⟩:=schedule_sound hs hi hl
 exact quote_meter hA h g hH fit hl hm hg hp
/-- A complete schedule gives a direct upper bound, in blocks of a trillion. -/
def cert(b u q:ℕ)(s:List Biv.Step):Bool:=
 decide (Quote (118023^2) b u 335 145 (1000000000000*q+1)) &&
 schedule b u (1000000000000*q+1) (132178*b) s
theorem cert.count{q:ℕ}{xs:List Biv.Step}
  (hc:cert H.totalDegree (Raw.index H) q xs=true)
  (hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))(fit:Fits fam 132178):
  T.card≤1000000000000*q:=by
 by_contra! hn
 rw[cert,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact(upper hA h g hH fit hn hc.1 hc.2).not_ge (altitude_degree _ hA.prime.ne_zero)
end Aster71.Contact.High19
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 512
section TicketCost18
noncomputable section
namespace Aster71.Bevel
open Biv Biv.TicketCost18
namespace Flat
local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixl:70 " /ₚ " => Nat.div
def scoreF(a b d e f n:ℕ):ℕ:=
 atom n fun n=>
 let s:=n *ₚ (n -ₚ 1)
 let p:=s *ₚ (2 *ₚ n -ₚ 1)
 let g:=15 *ₚ s *ₚ s
 60 *ₚ n *ₚ a *ₚ d +ₚ 30 *ₚ s *ₚ b *ₚ d +ₚ 10 *ₚ p *ₚ (a *ₚ f +ₚ 4 *ₚ d) +ₚ
  g *ₚ b *ₚ f +ₚ 2 *ₚ p *ₚ (3 *ₚ s -ₚ 1) *ₚ 4 *ₚ f -ₚ e *ₚ
   (30 *ₚ s *ₚ a +ₚ 10 *ₚ p *ₚ b +ₚ g *ₚ 4)
def rowF(n v f a b x r:ℕ):ℕ:=
 let t:=x -ₚ v *ₚ r
 let q:=t /ₚ 4
 let d:=t -ₚ 2 *ₚ q
 scoreF a b ((q +ₚ 1) *ₚ d) (v *ₚ (d +ₚ 2 *ₚ (q +ₚ 1))) f
   (min ((n +ₚ 3 -ₚ r) /ₚ 4) (q /ₚ v +ₚ 1))
def spanF(n v f x:ℕ):ℕ:=
 atom x fun x=>
 (rowF n v f 1 4 x 0 +ₚ rowF n v f 4 8 x 2 +ₚ
  (rowF n v f 2 6 x 1 +ₚ rowF n v f 6 10 x 3)) /ₚ 60
def lineF(a w y m:ℕ):ℕ:=
 atom y fun y=>
 spanF y 2 8 (m +ₚ w +ₚ y -ₚ (a +ₚ 1)) -ₚ spanF y 1 2 (m +ₚ w -ₚ (a +ₚ 1))
theorem lineF_eq(a w y m:ℕ):lineF a w y m=fastLine a w y m:=rfl
def speedBulk(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧fastCost4 a w m≤δ+fastCost4 (a-b) (w-u) (m-j))
def speedStep(b u a w y v m j δ:ℕ):=
 let out:=lineF (a-b) (w-u) v (m-j)
 let income:=lineF a w y m+δ
 decide (out≤ income) && speedBulk b u a w m j (income-out)
def speedOrder(b u a w y l t j δ:ℕ):=
 let z:=localTrim b u a w y t
 let v:=z+l-(b+u)
 decide (b+u≤l+z∧easy a w z t∧easy (a-b) (w-u) v (t-j)) &&
  speedStep b u a w z v t j δ
def speedMeter(b u a w y l m e δ:ℕ):=
 decide (b≤a∧u≤w∧l≤a+w-y) && hotTest (a-b) (w-u) m &&
 check (fun j=>speedOrder b u a w y l (m-e*j) j δ) (b+u+1)
theorem speedMeter_eq(b u a w y l m e δ:ℕ):speedMeter b u a w y l m e δ=meter b u a w y l m e δ:=by
 simp only[speedMeter,speedOrder,speedStep,speedBulk,fastCost4_eq,lineF_eq,meter,testOrder,step,bulkTest]<;>rfl
end Flat
def directBulk(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧w≤2*w+1∧w-u≤2*(w-u)+1∧w-u≤w-u∧
   fastCost4 a w m≤δ+fastCost4 (a-b) (w-u) (m-j))
theorem directBulk_eq(b u a w m j δ:ℕ):directBulk b u a w m j δ=bulkTest b u a w w w u u m j δ:=by
 simp only[directBulk,bulkTest,if_pos (le_refl w),fastCost4_eq]
def speedMeter(b u a w L₀ L₁ m e δ:ℕ):=
 if L₀<a+w then Flat.speedMeter b u a w (a+w-L₀) L₁ m e δ
 else
  decide (b≤a∧u≤w∧u≤w∧u≤w∧L₁≤L₀) &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  (decide (a-b+(w-u)≤L₀-L₁) &&
   Tests.check (fun j=>directBulk b u a w (m-e*j) j δ) (b+u+1))
theorem speedMeter_eq(b u a w L₀ L₁ m e δ:ℕ):
 speedMeter b u a w L₀ L₁ m e δ=ticketMeter b u a w w w L₀ u u L₁ m e δ:=by
 simp only[speedMeter,ticketMeter,and_true,Flat.speedMeter_eq,directBulk_eq]
 split_ifs with h
 · rfl
 rw[meterTestB,if_pos (le_of_not_gt h)]
def speedCheck (b u a w l d c g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w w w L₀ && ready (a-b) (w-u) (w-u) (w-u) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨131994*b≤ i)∧max i (131994*b)≤j ∧
  e*(j+178286-131071)+j+131071*(a-b)≤m*178286) &&
  cornerB b u a w w w L₀ u u L₁ l m e δ c i 0 && cornerB b u a w w w L₀ u u L₁ l m e δ c (max i (131994*b)) 923 &&
  cornerB b u a w w w L₀ u u L₁ l m e δ c j 0 && cornerB b u a w w w L₀ u u L₁ l m e δ c j 923 &&
  speedMeter b u a w L₀ L₁ m e δ
theorem speedCheck_eq(b u a w l d c g₀ g₁ i:ℕ)(x:Ticket):
 speedCheck b u a w l d c g₀ g₁ i x=x.check b u a w w w u u l d c g₀ g₁ i:=by
 simp only[speedCheck,Ticket.check,speedMeter_eq]
def speedPack (b u a w l d c g₀ g₁ j:ℕ):ℕ→List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>speedCheck b u a w l d c g₀ g₁ i x &&
   speedPack b u a w l d c g₀ g₁ j (x.top+1) xs
theorem speedPack_eq(b u a w l d c g₀ g₁ j i:ℕ)(xs:List Ticket):
 speedPack b u a w l d c g₀ g₁ j i xs=pack b u a w w w u u l d c g₀ g₁ j i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[speedPack,pack,speedCheck_eq,ih]
theorem agreeF {b u a w l d c g₀ g₁ i j:ℕ} {xs:List Ticket}
 (hx:speedPack b u a w l d c g₀ g₁ j i xs=true):
 Coverage b u a w w w u u l d c i j g₀ g₁:=by
 rw[speedPack_eq] at hx
 exact agree hx
end Aster71.Bevel
end
end TicketCost18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open TicketCost18
def nEE3(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (fastCost4 a w n≤n*massFast a w-degFast a w)
theorem nEF8:nEE3=hot:=by
 funext a w m
 simp only[nEE3,hot,fastCost4_eq]
def nEF1(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
 nEE3 (a-b) (w-u) m &&
 Tests.check (fun j=>decide (fastCost4 a w (m-e*j) ≤
  δ+fastCost4 (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem nEH7:nEF1=meterTest:=by
 funext b u a w m e δ
 simp only[nEF1,meterTest,nEF8,fastCost4_eq]
end Aster71.Biv
namespace Aster71.Contact.High19
def nEF9(b u n i:ℕ)(x:Biv.Step):Bool:=
 decide (x.step*(x.high+178286-132178)+x.high≤x.depth*178286 ∧
  Price b u n x.total x.width x.depth) &&
  Biv.endTest 132178 i b u x.total x.width x.depth x.step x.toll &&
  Biv.endTest 132178 x.high b u x.total x.width x.depth x.step x.toll &&
  Biv.nEF1 b u x.total x.width x.depth x.step x.toll
def nED7(b u n:ℕ):ℕ→ List Biv.Step→Bool
 | i,[]=>decide ((b+u)*178286< i)
 | i,x::xs=>nEF9 b u n i x && nED7 b u n (x.high+1) xs
theorem nhw7(b u n i:ℕ)(xs:List Biv.Step):
  nED7 b u n i xs=schedule b u n i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons a as ih=>simp only[nED7,nEF9,schedule,stepTest,Biv.nEH7,ih]
def nEE8(b u q:ℕ)(s:List Biv.Step):Bool:=
 decide (Quote (118023^2) b u 335 145 (1000000000000*q+1)) &&
 nED7 b u (1000000000000*q+1) (132178*b) s
theorem nEH3:nEE8=cert:=by
 funext b u q xs
 simp only[nEE8,cert,nhw7]
end Aster71.Contact.High19
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical
local notation "Coord" => Fin 4
structure FrameBounds where
 degree:ℕ
 index:ℕ
 third:ℕ
 pair:ℕ
 slope:ℕ
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{F H:MvPolynomial Coord E}
 {A:FrameBounds}{ω:Coord→ℕ}{r t:ℕ}{x:Shape}
def FrameBounds.allows(A:FrameBounds)(F:MvPolynomial Coord E):Prop:=
 F.totalDegree≤A.degree∧idx F≤A.index∧Clipped.endWeight F≤A.third ∧
  topPair F≤A.pair∧topSlope F≤A.slope
def FrameBounds.residual(A:FrameBounds)(H:MvPolynomial Coord E):FrameBounds:=
 ⟨A.degree-H.totalDegree,A.index-idx H,A.third-Clipped.endWeight H,
  A.pair-topPair H,A.slope-topSlope H⟩
def FrameBounds.cells(A:FrameBounds):=
 Bevel.tiles A.degree A.index A.third A.pair A.slope
def strip(A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x<r)
def box(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 restrictSupport E (↑(strip A ω r):Set Shape)
theorem mem_strip:x∈strip A ω r↔
  x.degree≤A.degree∧ord x≤A.index∧Finsupp.weight Clipped.tag x≤A.third ∧
  Finsupp.weight DoubleCut.tag x≤A.pair∧Finsupp.weight Bevel.slope x≤A.slope ∧
  Finsupp.weight ω x<r:=by
 rw[strip,mem_filter,FrameBounds.cells,Bevel.tile,Clipped.tag_eq,DoubleCut.tag_eq,Bevel.slope_eq]
 tauto
theorem mem_box:F∈box E A ω r↔ ∀x∈F.support,x∈strip A ω r:=
 mem_restrictSupport_iff E
theorem box_iff(hn:F≠0):
  F∈box E A ω r↔A.allows F∧weightedTotalDegree ω F<r:=by
 rw[mem_box]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight ω y)
   refine⟨⟨Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.2.1⟩,?_⟩
   rw[weightedTotalDegree,hg]
   exact(mem_strip.mp (h x hx)).2.2.2.2.2
 rintro ⟨⟨ha,hw,hz,hp,hs⟩,ht⟩ x hx
 exact mem_strip.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest Clipped.tag F _ hx).trans hz,(highest DoubleCut.tag F _ hx).trans hp,
  (highest Bevel.slope F _ hx).trans hs,(highest ω F _ hx).trans_lt ht⟩
theorem box_mono(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ):
  Monotone (box E A ω):=by
 intro r s hrs F hF
 exact mem_box.mpr fun x hx=>by
  obtain⟨hm,hn⟩:=(Finset.mem_filter.mp (mem_box.mp hF x hx))
  exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩
instance box_finite:Module.Finite E (box E A ω r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem box_size(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):
  finrank E (box E A ω r)=(strip A ω r).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
def view(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 (box E A ω r).map φ.toLinearMap
instance view_finite:Module.Finite E (view φ A ω r):=by
 unfold view
 infer_instance
theorem box_product(hh:H≠0)(ha:A.allows H):
  H*F∈box E A ω r↔F∈box E (A.residual H) ω (r-weightedTotalDegree ω H):=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[box_iff (mul_ne_zero hh he),box_iff he]
 unfold FrameBounds.allows FrameBounds.residual at *
 simp only at *
 unfold idx Clipped.endWeight topPair topSlope at *
 rw[totalDegree_mul_of_isDomain hh he,weight_mul _ hh he,weight_mul _ hh he,
  weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
 omega
theorem box_kernel(hp:principal φ H)(hh:H≠0)(ha:A.allows H):
  box E A ω r⊓LinearMap.ker φ.toLinearMap =
   (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈box E A ω r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(box_product hh ha).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(box_product hh ha).mpr hG,dvd_mul_right _ G⟩
theorem rank_sum(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(r:ℕ):
  finrank E (view φ A ω r)+(strip (A.residual H) ω (r-weightedTotalDegree ω H)).card =
   (strip A ω r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,box_kernel hp hh ha,inj_map_dim _ hx,
  box_size,box_size] at hg
 exact hg
def row(A:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x+q=t)
theorem row_split(A:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):
  (strip A ω (t+1-q)).card=(strip A ω (t-q)).card+(row A ω q t).card:=by
 have he:strip A ω (t+1-q)=strip A ω (t-q) ∪ row A ω q t:=by
  ext x
  by_cases hx:x∈A.cells<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ):
  Monotone (view φ A ω):=fun _ _ hrs=>Submodule.map_mono (box_mono E A ω hrs)
theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ):
  view φ A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((box_iff he).mp hF).2
 rw[hz,map_zero]
 exact zero_mem _
def increment(A B:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):=
 (row A ω 0 t).card-(row B ω q t).card
theorem view_increment(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(t:ℕ):
  finrank E (view φ A ω (t+1))=finrank E (view φ A ω t)+
   increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 have hm:=Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=rank_sum (ω:=ω) hp hh ha t
 have h₂:=rank_sum (ω:=ω) hp hh ha (t+1)
 have he:=row_split A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 omega
theorem row_order(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(t:ℕ):
  (row (A.residual H) ω (weightedTotalDegree ω H) t).card≤(row A ω 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=rank_sum (ω:=ω) hp hh ha t
 have h₂:=rank_sum (ω:=ω) hp hh ha (t+1)
 have he:=row_split A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 omega
def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ)(t:ℕ):=
 Banner.palette l (view φ A ω t)
theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ):
  Monotone (roof φ l A ω):=fun _ _ ht=>palette_mono le_rfl (view_mono φ A ω ht)
theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ):
  roof φ l A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finite {l:ℕ}:Module.Finite E (roof φ l A ω t):=palette_finite
theorem roof_increment(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(l t:ℕ):
  finrank E (roof φ l A ω (t+1))=finrank E (roof φ l A ω t)+
   (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 rw[roof,roof,palette_dim,palette_dim,view_increment hp hh ha t,mul_add]
end Aster71.SlopeTrim
end
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1800000
namespace Aster71.SlopeTrim
open Finset
open scoped Classical
def omitted(m y:ℕ):=
 let n:=min (m+1) y
 n*(2*y+1-n)/2
theorem twice_omit(m y:ℕ):
  2*(∑j∈range (m+1),(y-(m-j))) =
   min (m+1) y*(2*y+1-min (m+1) y):=by
 let n:=min (m+1) y
 have href: ∑j∈range (m+1),(y-(m-j))=∑j∈range (m+1),(y-j):=by
  simpa using sum_range_reflect (fun j=>y-j) (m+1)
 rw[href]
 have hs: ∑j∈range (m+1),(y-j)=∑j∈range n,(y-j):=by
  symm
  refine sum_subset (range_mono (min_le_left ..)) ?_
  intro j hj hn
  simp only[mem_range,not_lt,n] at hj hn
  omega
 rw[hs]
 exact Aster71.DoubleCut.descending (n:=n) fun j hj=>by have hn:n≤y:=min_le_right ..;omega
theorem omit_eq(m y:ℕ):
  ∑j∈range (m+1),(y-(m-j))=omitted m y:=by
 rw[omitted,←twice_omit,Nat.mul_comm,Nat.mul_div_cancel _ (by decide)]
/-- Six times the omitted column count up to a row-position cutoff. -/
def lossNumerator(m y:ℕ):=
 let n:=min m y
 n*(n+1)*(3*y+1-n)+3*(m-n)*y*(y+1)
theorem loss_cast(m y:ℕ):
  (lossNumerator m y:ℤ)=
   let n:ℤ:= ↑(min m y)
   n*(n+1)*(3*(y:ℤ)+1-n)+3*((m:ℤ)-n)*y*(y+1):=by
 unfold lossNumerator
 have hm:min m y≤m:=min_le_left ..
 have hy:min m y≤3*y+1:=(min_le_right ..).trans (by omega)
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_sub hy,Nat.cast_ofNat,Nat.cast_one]
theorem loss_prefix(m y:ℕ):
  lossNumerator m y=6*∑i∈range m,omitted i y:=by
 induction m with
 | zero=>simp[lossNumerator]
 | succ m ih=>
  rw[sum_range_succ,mul_add,←ih]
  apply Nat.cast_injective (R:=ℤ)
  simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,loss_cast]
  have h₀:=twice_omit m y
  rw[omit_eq] at h₀
  have ht:=congrArg (fun x:ℕ=>(x:ℤ)) h₀
  have hy:min (m+1) y≤2*y+1:=(min_le_right ..).trans (by omega)
  simp only[Nat.cast_mul,Nat.cast_sub hy,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at ht
  by_cases h:m<y
  · rw[min_eq_left (by omega:m+1≤y),min_eq_left h.le] at *
    simp only[Nat.cast_succ,Nat.cast_add,Nat.cast_one] at *
    linear_combination -3*ht
  · have hm:=Nat.le_of_not_gt h
    rw[min_eq_right (by omega:y≤m+1),min_eq_right hm] at *
    simp only[Nat.cast_succ,Nat.cast_add,Nat.cast_one] at *
    linear_combination -3*ht
def lossInterval(lo hi y:ℕ):=
 (lossNumerator hi y-lossNumerator lo y)/6
theorem loss_interval(lo hi y:ℕ)(h:lo≤hi):
  ∑i∈Ico lo hi,omitted i y=lossInterval lo hi y:=by
 unfold lossInterval
 rw[loss_prefix,loss_prefix,←Nat.mul_sub,Nat.mul_comm 6,Nat.mul_div_cancel _ (by decide)]
 have hsum:=sum_range_add_sum_Ico (omitted · y) h
 omega
end Aster71.SlopeTrim
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Biv Finset Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{a w z p y q t:ℕ}{ω:Coord→ℕ}
def bareRow(a w z p:ℕ)(ω:Coord→ℕ)(q t:ℕ):=
 (Hinge.pool a w z p).filter (fun x=>Finsupp.weight ω x+q=t)
def removedRow(a w z p y:ℕ)(ω:Coord→ℕ)(q t:ℕ):=
 (bareRow a w z p ω q t).filter (fun x=>a+w-y<Finsupp.weight Bevel.slope x)
def sourceCells(w z p:ℕ)(mark:ℕ→ℕ→ℕ)(q t:ℕ):=
 (sheets w).filter (fun x=>x.2.2.1≤z∧x.2.1+x.2.2.1≤p∧mark x.2.1 x.2.2.1+q=t)
theorem sourceCells_mem{mark:ℕ→ℕ→ℕ}{j c d s:ℕ}:
  (j,c,d,s)∈sourceCells w z p mark q t↔
   j+2*c+3*d+s=w∧d≤z∧c+d≤p∧mark c d+q=t:=by
 rw[sourceCells,mem_filter,sheet_mem]
def cellLoss(y:ℕ)(x:Cell):=
 y-(x.2.1+2*x.2.2.1+x.2.2.2)
theorem sum_ge(n m:ℕ):
  ∑i∈range n,(if m≤ i then 1 else 0)=n-m:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih]
  split<;>omega
theorem removedRow_eq(ha:w≤a)(hy:y≤a-w)
  {mark:ℕ→ℕ→ℕ}
  (hmark:∀i j c d,Finsupp.weight ω (vec i j c d)=mark c d):
  (removedRow a w z p y ω q t).card =
   ∑x∈sourceCells w z p mark q t,cellLoss y x:=by
 let f (x:Shape):=if x 3≤z∧x 2+x 3≤p∧Finsupp.weight ω x+q=t ∧
  a+w-y<Finsupp.weight Bevel.slope x then 1 else 0
 have he:removedRow a w z p y ω q t =
   (Contact.entries a w w).filter (fun x=>x 3≤z∧x 2+x 3≤p∧Finsupp.weight ω x+q=t ∧
    a+w-y<Finsupp.weight Bevel.slope x):=by
  ext x
  simp only[removedRow,bareRow,mem_filter,Hinge.inside,entry,ord_eq]
  constructor<;>intro h<;>omega
 have hcard:(removedRow a w z p y ω q t).card =
   ∑x∈Contact.entries a w w,f x:=by
  rw[he,card_filter]
 rw[hcard,sourceCells,sum_filter]
 refine sheet_transfer a w _ _ fun j c d s h=> ?_
 have hs (i:ℕ):Finsupp.weight Bevel.slope (vec i j c d)=i+2*(j+c+d):=by
  rw[Bevel.slope_eq,deg_eq]
  simp[vec]
  omega
 simp only[f,hmark,hs]
 change (∑i∈range (a+1-(j+c+d)),
   if d≤z∧c+d≤p∧mark c d+q=t∧a+w-y< i+2*(j+c+d) then 1 else 0) =
   if d≤z∧c+d≤p∧mark c d+q=t then y-(c+2*d+s) else 0
 by_cases hq:d≤z∧c+d≤p∧mark c d+q=t
 · have hw:2*(j+c+d)≤a+w-y:=by omega
   have hr (i:ℕ):(a+w-y< i+2*(j+c+d))=((a+w-y-2*(j+c+d))+1≤ i):=
    propext (by omega)
   simp only[←and_assoc,hq,true_and,hr,ite_true,sum_ge]
   omega
 · have hz (i:ℕ):¬(d≤z∧c+d≤p∧mark c d+q=t∧a+w-y< i+2*(j+c+d)):=
    fun h=>hq ⟨h.1,h.2.1,h.2.2.1⟩
   simp[hq,hz]
theorem row_slope_sub(ha:w≤a)(hy:y≤a-w)
  {mark:ℕ→ℕ→ℕ}
  (hmark:∀i j c d,Finsupp.weight ω (vec i j c d)=mark c d):
  (row ⟨a,w,z,p,a+w-y⟩ ω q t).card=(bareRow a w z p ω q t).card -
   ∑x∈sourceCells w z p mark q t,cellLoss y x:=by
 rw[←removedRow_eq ha hy hmark]
 have hpart:bareRow a w z p ω q t=
   row ⟨a,w,z,p,a+w-y⟩ ω q t ∪ removedRow a w z p y ω q t:=by
  ext x
  by_cases hs:Finsupp.weight Bevel.slope x≤a+w-y
  · simp only[row,FrameBounds.cells,Bevel.tiles,removedRow,bareRow,mem_union,mem_filter,
     hs,not_lt.mpr hs,true_and,and_false,or_false]
    tauto
  · simp only[row,FrameBounds.cells,Bevel.tiles,removedRow,bareRow,mem_union,mem_filter,
     hs,lt_of_not_ge hs,false_and,and_false,false_or,and_true]
 have hdis:Disjoint (row ⟨a,w,z,p,a+w-y⟩ ω q t) (removedRow a w z p y ω q t):=by
  rw[disjoint_left]
  intro x h₁ h₂
  simp only[row,FrameBounds.cells,Bevel.tiles,removedRow,bareRow,mem_filter] at h₁ h₂
  omega
 conv=>rhs;lhs;rw[hpart,card_union_of_disjoint hdis]
 omega
end Aster71.SlopeTrim
end
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a w z q₀ l L₀ L₁ Lmax:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] L}{P:Labels k}{ω:Coord→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => FrameBounds.mk a w z q₀ Lmax
theorem base_slope(H:Form k):topSlope (toE H)=topSlope H:=by
 unfold topSlope weightedTotalDegree
 rw[Raw.base_support]
theorem base_pair(H:Form k):Bevel.topPair (toE H)=Bevel.topPair H:=by
 unfold Bevel.topPair weightedTotalDegree
 rw[Raw.base_support]
theorem project_slope(hP:P∈shelf k l a w z q₀ L₀)(hL:L₀≤Lmax)
  (hw:∀x:Shape,Finsupp.weight ω x≤ord x):
  Banner.project k φ P∈roof φ l AB ω (w+1):=by
 obtain⟨hd,hf⟩:=in_shelf.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply mem_box.mpr
 intro x hx
 rw[Raw.base_support] at hx
 have h:=Bevel.tile.mp (Bevel.member.mp (hf i) _ hx)
 exact mem_strip.mpr ⟨h.1,h.2.1,(Clipped.tag_eq x).le.trans h.2.2.1,
  (DoubleCut.tag_eq x).le.trans h.2.2.2.1,
  (Bevel.slope_eq x).le.trans (h.2.2.2.2.trans hL),
  Nat.lt_succ_of_le ((hw x).trans h.2.1)⟩
theorem widen_double{r t:ℕ}:
  roof φ l AB (DoubleCut.rate r) t≤DoubleCut.roofC φ l a w z q₀ r t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine DoubleCut.tail_memC.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 exact DoubleCut.strip_memC.mpr ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,
  (DoubleCut.tag_eq x).symm.le.trans hp,ht⟩
theorem widen_linear{t:ℕ}:
  roof φ l AB Banner.scaleLin t≤Banner.roofLin φ l a w t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine Banner.tail_memLin.mpr fun x hx=> ?_
 obtain⟨ha,hw,_,_,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 exact Banner.strip_memLin.mpr ⟨ha,hw,ht⟩
theorem rate_ord(r:ℕ)(x:Shape):
  Finsupp.weight (DoubleCut.rate r) x≤ord x:=by
 change DoubleCut.mark r x≤ord x
 rw[DoubleCut.mark_eq,ord_eq]
 split<;>omega
theorem linear_ord(x:Shape):Finsupp.weight Banner.scaleLin x≤ord x:=by
 change Banner.tailLin x≤ord x
 rw[Banner.tail_eqLin,ord_eq]
 omega
theorem span_two(H:MvPolynomial Coord E):
  weightedTotalDegree (DoubleCut.rate 2) H=2*topPair H:=by
 have hmark (x:Shape):Finsupp.weight (DoubleCut.rate 2) x=2*Finsupp.weight DoubleCut.tag x:=by
  change DoubleCut.mark 2 x=_
  rw[DoubleCut.mark_eq,DoubleCut.tag_eq,if_pos rfl]
  omega
 by_cases he:H=0
 · subst H
   simp[topPair,weightedTotalDegree]
 apply le_antisymm
 · apply Finset.sup_le
   intro x hx
   rw[hmark]
   exact Nat.mul_le_mul_left 2 (highest DoubleCut.tag H x hx)
 obtain⟨x,hx,heq⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr he)
  (fun y=>Finsupp.weight DoubleCut.tag y)
 have hb:=highest (DoubleCut.rate 2) H x hx
 rw[hmark,←heq] at hb
 exact hb
variable{F H R:Form k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{π:Labels k →ₗ[k] Labels k}
 {χ ξ t₀ r₀ m e δ c:ℕ}{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem weighted_sliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=t₀)(hQ:topPair H≤r₀)
  (hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hS:topSlope H=L₁)
  (hL:L₀≤Lmax)(hω:∀x:Shape,Finsupp.weight ω x≤ord x)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l AB ω (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS.le⟩)
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hf₀:FrameBounds.allows AB (toE H):=by
  unfold FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,base_pair,base_slope,hZ,hS]
  exact⟨hM.meter.size,hM.meter.width,hM.meter.cap,hQ.trans hM.meter.joint,hM.meter.sloped.trans hL⟩
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) hp₀ (Or.inl hS) store_le
  (roof_start φ l AB ω) (roof_mono φ l AB ω)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_slope (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.SlopeTrim
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Aster71
structure Vault where
 order:ℕ
 wage:ℕ
 refund:ℕ
def Vault.pairOrder(M:ℕ):=
 if M=23 then 12 else if M=24 then 10 else if M=25 then 9 else if M=26 then 8 else if M=27 then 11 else 13
def Vault.work(M j:ℕ):=if 23≤M then (Vault.pairOrder M-j)+(Vault.pairOrder M-1-j) else if M=22 then 10-j else
 if M=21 then (8-j)+(10-j) else if M=20 then (7-j)+(9-j) else if M=19 then 10-j else if M=17 then 10-j else if M=16 then 10-j else if M=15 then 10-j else if M=18 then 9-j else M-j
def Vault.level(M L:ℕ):=
 if 23≤M then L+L else if M=22 then
  let excessLevel:ℕ:=L-13*(131071+923)
  L+max ((632*excessLevel+999)/1000) (13081+(400*excessLevel+999)/1000)
 else if M=21 then L+L else if M=20 then L+L else
  if M=19 then L+(632*L+999)/1000 else
  if M=17 then L+(632*(L-1558000)+999)/1000 else
  if M=16 then L+((L-1787000)+1)/2 else
  if M=15 then L+((L-1782000)+2)/3 else
  if M=18 then L+(500*(L-1538000)+999)/1000 else L
def Vault.paid{ι:Type} [Fintype ι](v:Vault)(μ:ι→ℕ):=
 262144*v.refund≤v.wage*∑i,Vault.work v.order (μ i)
end Aster71
noncomputable section
namespace Aster71.Bevel
variable{χ:Vault}{ξ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
section
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure VaultSlide(χ:Vault) (ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h:ℕ):Prop where
 limit:5*ξ≤e
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀
 high:∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
 localFee:∀j≤b+u, ∃U,L₀≤U ∧
  bill a w z q₀ U (payAt m e ξ j)+χ.wage*Vault.work χ.order j≤δ+χ.refund +
   bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (payAt m e ξ j-j)
variable[Fintype ι]{δ L Ht:ℕ}
theorem reserve_vault[CharP k 2130706433](h:VaultSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
  (bal:χ.paid μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ d n):=by
 have fee:=h.localFee
 choose U hu hfee using fun i=>fee (μ i) (contact_bound hH (hp i).divides)
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (payAt m e ξ (μ i))
 let T (i:ι):=Image (pin i) (payAt m e ξ (μ i)) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (payAt m e ξ (μ i))
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 have hf (i:ι):finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
   χ.wage*Vault.work χ.order (μ i)≤δ+χ.refund:=by
  have hv:=payAt_le h.limit m (μ i)
  obtain⟨u,hcap,hb⟩:=h.high
  have hcut:stock k a w z q₀ L₀ d n≤frame k a w z q₀ (U i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=joint_box.mp (stock_le hF)
   exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans (hu i)⟩
  have hh':=modTest_boundC (H:=H) hh
   h.size h.width h.cap h.joint (h.sloped.trans (hu i)) (hp i) hb (show payAt m e ξ (μ i)-μ i≤u by omega)
   (stock k a w z q₀ L₀ d n) hcut
  have hl:=hfee i
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 unfold Vault.paid at bal
 have bound:=bal
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)
end
section
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
section
variable[Fintype ι][CharP k 2130706433]
theorem archive_vault(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:VaultSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
  (bal:χ.paid μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
 have h₃:=exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=reserve_vault hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i=>payAt m e ξ (μ i))
  (131071+h) (n+h*a)
 exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure VaultPlan(χ:Vault) (ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:VaultSlide χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem full_vault(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:VaultPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l a w (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=archive_vault hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
  (roof_start φ l a w) (roof_mono φ l a w)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end
end
end Aster71.Bevel
end
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a w z q₀ l L₀ L₁ Lmax:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] L}{P:Labels k}{ω:Coord→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => FrameBounds.mk a w z q₀ Lmax
variable{F H R:Form k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{π:Labels k →ₗ[k] Labels k}
 {χ:Vault}{ξ t₀ r₀ m e δ c:ℕ}{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem weighted_vault(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)
  (hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hS:topSlope H=L₁)
  (hL:L₀≤Lmax)(hω:∀x:Shape,Finsupp.weight ω x≤ord x)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:VaultPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l AB ω (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS.le⟩)
 have h₁:=archive_vault hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hf₀:FrameBounds.allows AB (toE H):=by
  unfold FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,base_pair,base_slope,hS]
  exact⟨hM.meter.size,hM.meter.width,hZ.trans hM.meter.cap,hQ.trans hM.meter.joint,hM.meter.sloped.trans hL⟩
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) hz₀ hp₀ (Or.inl hS) store_le
  (roof_start φ l AB ω) (roof_mono φ l AB ω)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_slope (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.SlopeTrim
end
end
section
set_option Elab.async false
set_option linter.all false

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Biv Finset Koala73.Geometry.Halyard71
open scoped Classical
variable {a w z p q t y : ℕ}

def linearMark (c d : ℕ) := c+2*d

theorem source_linear (hp : w≤p) (hq : q≤t) :
    sourceCells w z p linearMark q t = ClipLinRows.tails w z (t-q) := by
  ext x
  obtain ⟨i,c,d,s⟩ := x
  rw [sourceCells_mem,ClipLinRows.tails_mem]
  unfold linearMark
  constructor <;> intro h <;> omega

theorem loss_linear_sum (w z t y : ℕ) :
    ∑ x ∈ ClipLinRows.tails w z t,cellLoss y x =
      ∑ i ∈ range (ClipLinRows.length w z t), omitted (ClipLinRows.rem w z t-i) (y-t) := by
  simp_rw [←omit_eq]
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => ClipLinRows.plot w z t x) (fun y _ => ⟨ClipLinRows.bound z t-y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,ClipLinRows.length,ClipLinRows.rem] at hij
    rw [ClipLinRows.plot,ClipLinRows.tails_mem]
    unfold ClipLinRows.rem
    dsimp only
    have hz := ClipLinRows.bound_le z t
    have ht := ClipLinRows.bound_mul z t
    omega
  · rintro ⟨b,c,d,s⟩ h
    rw [ClipLinRows.tails_mem] at h
    simp only [mem_sigma,mem_range,ClipLinRows.length,ClipLinRows.rem]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,ClipLinRows.length] at hij
    change (⟨ClipLinRows.bound z t-(ClipLinRows.bound z t-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show ClipLinRows.bound z t-(ClipLinRows.bound z t-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [ClipLinRows.tails_mem] at h
    simp only [ClipLinRows.plot,ClipLinRows.rem,Prod.mk.injEq,true_and]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,ClipLinRows.length] at hij
    unfold cellLoss ClipLinRows.plot
    dsimp only
    have ht := ClipLinRows.bound_mul z t
    omega

def linearLoss (w z q t y : ℕ) :=
  if q≤t then
    let m := ClipLinRows.rem w z (t-q)
    let n := ClipLinRows.length w z (t-q)
    lossInterval (m+1-n) (m+1) (y-(t-q))
  else 0

theorem linear_loss_eq (hp : w≤p) :
    ∑ x ∈ sourceCells w z p linearMark q t,cellLoss y x = linearLoss w z q t y := by
  unfold linearLoss
  split
  · rename_i hq
    rw [source_linear hp hq,loss_linear_sum]
    let m := ClipLinRows.rem w z (t-q)
    let n := ClipLinRows.length w z (t-q)
    let yy := y-(t-q)
    change ∑ i ∈ range n,omitted (m-i) yy=lossInterval (m+1-n) (m+1) yy
    have hn : n≤m+1 := by unfold n m ClipLinRows.length ClipLinRows.rem;omega
    rw [←loss_interval (m+1-n) (m+1) yy (by omega),sum_Ico_eq_sum_range]
    rw [show m+1-(m+1-n)=n by omega]
    rw [←sum_range_reflect (fun i => omitted (m-i) yy) n]
    refine sum_congr rfl fun i hi => ?_
    rw [show m-(n-1-i)=m+1-n+i by have := mem_range.mp hi; omega]
  · rename_i hq
    apply sum_eq_zero
    rintro ⟨j,c,d,s⟩ hx
    rw [sourceCells_mem] at hx
    omega

theorem row_linear_eq (ha : w≤a) (hy : y≤a-w) (hp : w≤p) :
    (row ⟨a,w,z,p,a+w-y⟩ Banner.scaleLin q t).card =
      (if q≤t then ClipLinRows.vol a w z (t-q) else 0)-linearLoss w z q t y := by
  have hmark (i j c d : ℕ) : Finsupp.weight Banner.scaleLin (vec i j c d)=linearMark c d := by
    change Banner.tailLin (vec i j c d)=_
    rw [Banner.tail_eqLin]
    rfl
  rw [row_slope_sub ha hy hmark,linear_loss_eq hp]
  have hb : bareRow a w z p Banner.scaleLin q t=ClipLin.rowC a w z q t := by
    ext x
    rw [bareRow,ClipLin.rowC,mem_filter,mem_filter,Hinge.inside,entry]
    constructor
    · rintro ⟨⟨ha,hw,hz,_⟩,ht⟩
      exact ⟨⟨ha,hw,hz⟩,ht⟩
    · rintro ⟨⟨ha,hw,hz⟩,ht⟩
      refine ⟨⟨ha,hw,hz,?_⟩,ht⟩
      rw [ord_eq] at hw
      omega
  rw [hb,ClipLinRows.slices]
  split
  · rw [ClipLinRows.volume ha]
  · rfl

end Aster71.SlopeTrim
end

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1900000
noncomputable section
namespace Aster71.SlopeTrim

open Aster71.Contact Aster71.Banner Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Census
open Aster71.Swell
open scoped Classical
local notation "Coord" => Fin 4
variable {a w z p l d c b g Ycap t i x χ : ℕ} {xs : List Node}

def clippedRank (a w z b g Ycap t : ℕ) :=
  (ClipLinRows.plain a w z t-linearLoss w z 0 t Ycap)-
    ((if 3≤t then ClipLinRows.plain (a-b) (w-6) (z-1) (t-3) else 0)-
      linearLoss (w-6) (z-1) 3 t (Ycap+g-6))

theorem normalize_row (a w z p L : ℕ) (ω : Coord → ℕ) (q t : ℕ) :
    row ⟨a,w,z,p,L⟩ ω q t=row ⟨a,w,z,p,min L (a+w)⟩ ω q t := by
  ext x
  simp only [row,FrameBounds.cells,Bevel.tiles,mem_filter]
  constructor
  · rintro ⟨⟨hx,hL⟩,hr⟩
    refine ⟨⟨hx,le_min hL ?_⟩,hr⟩
    obtain ⟨ha,hw,_,_⟩ := Hinge.inside.mp hx
    rw [Bevel.slope_eq,ord_eq] at *
    omega
  · rintro ⟨⟨hx,hL⟩,hr⟩
    exact ⟨⟨hx,hL.trans (min_le_left ..)⟩,hr⟩

theorem clipped_rank_eq {E : Type} [Field E] {H : MvPolynomial Coord E}
    (ha : w≤a) (hY : Ycap≤a-w) (hb : b≤a) (hw : 6≤w)
    (hr : w-6≤a-b) (hY' : Ycap+g-6≤(a-b)-(w-6)) (hg : g≤6)
    (hdg : H.totalDegree=b) (hind : idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H≤6) (hS : Bevel.topSlope H=b+g) (hT : widthLin H=3) :
    increment ⟨a,w,z,w,a+w-Ycap⟩ (FrameBounds.residual ⟨a,w,z,w,a+w-Ycap⟩ H)
      Banner.scaleLin (widthLin H) t=clippedRank a w z b g Ycap t := by
  have hmin : min (a+w-Ycap-(b+g)) ((a-b)+(w-6)) = (a-b)+(w-6)-(Ycap+g-6) := by omega
  unfold increment clippedRank FrameBounds.residual
  simp only [hdg,hind,hZ,hS,hT]
  rw [normalize_row (a-b) (w-6) (z-1) (w-Bevel.topPair H) (a+w-Ycap-(b+g)),hmin]
  rw [row_linear_eq ha hY le_rfl,row_linear_eq hr hY' (Nat.sub_le_sub_left hP _)]
  simp only [if_pos (Nat.zero_le _),Nat.sub_zero,ClipLinRows.plain_eq ha,ClipLinRows.plain_eq hr]

theorem cropRank (i x : ℕ) (xs : List Node) (a w z b g Ycap : ℕ) :
    rowSeries (clippedRank a w z b g Ycap) w 5 9 0 i x xs =
    rowSeries (clippedRank a w z b g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+ClipLinRows.bound z t+1-2*t = 0 := by have hb := ClipLinRows.bound_le z t; omega
  have hz : ClipLinRows.plain a w z t = 0 := by
    simp only [ClipLinRows.plain,ClipLinRows.length,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  simp only [clippedRank,hz,Nat.zero_sub,zero_mul]

structure ClipCard (χ b a w z Ycap g l e c : ℕ) extends Affine.Basics (Affine.ClipLin.lane χ) b 6 a w l e where
  sizeB : b≤a
  width6 : 6≤w
  allowY : Ycap≤a-w
  allowResidual : Ycap+g-6≤(a-b)-(w-6)
  supply : ∃ P : ℕ, LinearPermit b 6 a w P ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),clippedRank a w z b g Ycap t*r t)≤c ∧
    ∀ t≤w,Affine.ClipLin.MixedLin χ b 6 P 0 l e t (r t)

theorem clipCard (h : Affine.ClipLin.linearPage χ b 6 a w l d p i x xs=true)
    (hb : b≤a) (hw : 6≤w) (hy : Ycap≤a-w) (hr : Ycap+g-6≤(a-b)-(w-6))
    (hc : rowSeries (clippedRank a w z b g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs≤c) :
    ClipCard χ b a w z Ycap g l d c := by
  obtain ⟨ha,hp,hx⟩ := Affine.ClipLin.linearPage_basic h
  refine ⟨ha,hb,hw,hy,hr,p,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRank,rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hc
    exact hc
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := Affine.ClipLin.line_march ha.positive hk hx
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.SlopeTrim
end

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {χ : ℕ}
variable {L₀ L₁ t₀ δ Ycap₀₀ Ycap₀₁ X₀ : ℕ}

open Banner
variable {g g₀ g₁ Ycap : ℕ}


def TrimFunds (b u a w z q₀ t₀ r₀ l d c χ Ycap g L h : ℕ) :=
  ∃ L₀ m e δ ξ,L₀≤a+w-Ycap ∧ d+5*ξ≤e ∧
    (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧
    allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ (b+g) m e δ c

def TrimCoverage (b u a w z q₀ t₀ r₀ l d c χ Ycap i j g : ℕ) :=
  ∀ h L,h≤923 → (131071+h)*b≤L → i≤L → L<j →
    TrimFunds b u a w z q₀ t₀ r₀ l d c χ Ycap g L h
theorem Ticket.soundTrim (x : Ticket) (htrim : Ycap≤x.trim)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c χ g g i=true)
    (hh : h≤923) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    TrimFunds b u a w z q₀ t₀ r₀ l d c χ Ycap g L h := by
  rcases x with ⟨m,e,j,δ,Ycap₀,M,V,C,B,R,Z₁⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hopt,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Ycap₀,m,e,δ+(923-h)*Z₁,R,Nat.sub_le_sub_left htrim _,he,hopt,tilt_down ha hr hh,
    slide_sound hm hr hh,hL,hL₀,hL₁,hw,
    by exact (changing (δ:=δ) (R:=Z₁) ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
      (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
      (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd)⟩

variable {i' : ℕ}

theorem agreeTrim {xs : List Ticket}
    (hx : pack b u a w z q₀ t₀ r₀ l d c χ g g j i xs=true)
    (hy : xs.all (fun x => decide (Ycap≤x.trim))=true) :
    TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i j g := by
  induction xs generalizing i with
  | nil =>
    rw [pack,decide_eq_true_eq] at hx
    intro h L hh hd hl hr
    omega
  | cons x xs ih =>
    rw [pack,Bool.and_eq_true] at hx
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hy
    intro h L hh hd hl hr
    by_cases he : L≤x.top
    · exact x.soundTrim hy.1 hx.1 hh hl he hd
    exact ih hx.2 hy.2 h L hh hd (by omega) hr

theorem TrimCoverage.join
    (h₀ : TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i j g)
    (h₁ : TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap j i' g) :
    TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i i' g := by
  intro h L hh hd hl hr
  rcases lt_or_ge L j with hj | hj
  · exact h₀ h L hh hd hl hj
  · exact h₁ h L hh hd hj hr

end Aster71.Bevel.Tilt
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Aster71.SlopeTrim
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial
open scoped Classical
variable{a w z p q t y:ℕ}
def pairedTails(w z p t:ℕ):=(ClipLinRows.tails w z t).filter (fun x=>x.2.1+x.2.2.1≤p)
def pairLength(w z p t:ℕ):=
 min (ClipLinRows.length w z t) (p+ClipLinRows.bound z t+1-t)
theorem pairedTails_mem{b c d s:ℕ}:
  (b,c,d,s)∈pairedTails w z p t↔b+2*c+3*d+s=w∧d≤z∧c+2*d=t∧c+d≤p:=by
 rw[pairedTails,mem_filter,ClipLinRows.tails_mem]
 simp only[and_assoc]
theorem source_paired(hq:q≤t):
  sourceCells w z p linearMark q t=pairedTails w z p (t-q):=by
 ext x
 obtain⟨i,c,d,s⟩:=x
 rw[sourceCells_mem,pairedTails_mem]
 unfold linearMark
 constructor<;>intro h<;>omega
theorem sum_paired(f:Cell→ℕ):
  ∑x∈pairedTails w z p t,f x =
   ∑i∈range (pairLength w z p t),
    ∑j∈range (ClipLinRows.rem w z t-i+1),f (ClipLinRows.plot w z t ⟨i,j⟩):=by
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>ClipLinRows.plot w z t x)
  (fun y _=>⟨ClipLinRows.bound z t-y.2.2.1,y.1⟩) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,pairLength,ClipLinRows.length,ClipLinRows.rem] at hij
   rw[ClipLinRows.plot,pairedTails_mem]
   unfold ClipLinRows.rem
   dsimp only
   have hz:=ClipLinRows.bound_le z t
   have ht:=ClipLinRows.bound_mul z t
   omega
 · rintro ⟨b,c,d,s⟩ h
   rw[pairedTails_mem] at h
   simp only[mem_sigma,mem_range,pairLength,ClipLinRows.length,ClipLinRows.rem]
   obtain⟨h₀,h₁,h₂,hp⟩:=h
   have h₃:=ClipLinRows.le_bound h₁ (by omega:2*d≤t)
   omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,pairLength,ClipLinRows.length] at hij
   change (⟨ClipLinRows.bound z t-(ClipLinRows.bound z t-i),j⟩:Σ _:ℕ,ℕ)=⟨i,j⟩
   rw[show ClipLinRows.bound z t-(ClipLinRows.bound z t-i)=i by omega]
 · rintro ⟨b,c,d,s⟩ h
   rw[pairedTails_mem] at h
   simp only[ClipLinRows.plot,ClipLinRows.rem,Prod.mk.injEq,true_and]
   obtain⟨h₀,h₁,h₂,_⟩:=h
   have h₃:=ClipLinRows.le_bound h₁ (by omega:2*d≤t)
   omega
 · intros
   rfl
def pairedLoss(w z p q t y:ℕ):=
 if q≤t then
  let m:=ClipLinRows.rem w z (t-q)
  let n:=pairLength w z p (t-q)
  lossInterval (m+1-n) (m+1) (y-(t-q))
 else 0
theorem paired_loss_eq:
  ∑x∈sourceCells w z p linearMark q t,cellLoss y x=pairedLoss w z p q t y:=by
 unfold pairedLoss
 split
 · rename_i hq
   rw[source_paired hq,sum_paired]
   let m:=ClipLinRows.rem w z (t-q)
   let n:=pairLength w z p (t-q)
   let yy:=y-(t-q)
   have hn:n≤m+1:=by unfold n m pairLength ClipLinRows.length ClipLinRows.rem;omega
   have hn':n≤ClipLinRows.length w z (t-q):=min_le_left ..
   have hinner (i:ℕ) (hi:i∈range n):
     (∑j∈range (m-i+1),
      cellLoss y (ClipLinRows.plot w z (t-q) ⟨i,j⟩))= omitted (m-i) yy:=by
    have hi':=mem_range.mp hi
    rw[←omit_eq]
    refine sum_congr rfl fun j hj=> ?_
    unfold cellLoss ClipLinRows.plot
    dsimp only
    have ht:=ClipLinRows.bound_mul z (t-q)
    change y-((t-q-2*(ClipLinRows.bound z (t-q)-i))+2*(ClipLinRows.bound z (t-q)-i)+(m-i-j))=_
    unfold yy
    omega
   change (∑i∈range n,∑j∈range (m-i+1),
    cellLoss y (ClipLinRows.plot w z (t-q) ⟨i,j⟩))=_
   rw[sum_congr rfl hinner,←loss_interval (m+1-n) (m+1) yy (by omega),
    sum_Ico_eq_sum_range,show m+1-(m+1-n)=n by omega,
    ←sum_range_reflect (fun i=>omitted (m-i) yy) n]
   refine sum_congr rfl fun i hi=> ?_
   rw[show m-(n-1-i)=m+1-n+i by have:=mem_range.mp hi;omega]
 · rename_i hq
   apply sum_eq_zero
   rintro ⟨j,c,d,s⟩ hx
   rw[sourceCells_mem] at hx
   omega
def pairedPlain(a w z p t:ℕ):=
 let m:=ClipLinRows.rem w z t
 let n:=pairLength w z p t
 let h:=2*(a-ClipLinRows.cut z t)+2
 n*(6*(m+1)*(h-m)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12
theorem paired_volume(ha:w≤a):
  ∑x∈pairedTails w z p t,(a+1-prefixDegree x)=pairedPlain a w z p t:=by
 rw[sum_paired]
 have hm (i:ℕ) (hi:i∈range (pairLength w z p t)):
   (∑j∈range (ClipLinRows.rem w z t-i+1),
    (a+1-prefixDegree (ClipLinRows.plot w z t ⟨i,j⟩))) =
   ∑j∈range (ClipLinRows.rem w z t-i+1),(a+1-(j+ClipLinRows.cut z t+i)):=by
  refine sum_congr rfl fun j hj=> ?_
  have hb:=ClipLinRows.bound_mul z t
  have hp:=(mem_range.mp hi).trans_le (min_le_left .. : pairLength w z p t≤ClipLinRows.length w z t)
  unfold prefixDegree ClipLinRows.plot ClipLinRows.cut
  dsimp only
  unfold ClipLinRows.length at hp
  omega
 rw[sum_congr rfl hm]
 let m:=ClipLinRows.rem w z t
 let n:=pairLength w z p t
 let h:=2*(a-ClipLinRows.cut z t)+2
 have hbound:n≤ClipLinRows.length w z t:=min_le_left ..
 have hz:m≤h:=by
  have hb:=ClipLinRows.bound_mul z t
  unfold h m ClipLinRows.rem ClipLinRows.cut
  omega
 let L:=6*(m+1)*(h-m)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-ClipLinRows.cut z t:ℕ)+2-(m:ℤ)= ↑(h-m):=by unfold h at *;omega
 have he:ClipLinRows.integrated m (↑(h-m:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold ClipLinRows.integrated L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 have hEq:=ClipLinRows.families ha hbound
 rw[hh,he] at hEq
 let B:= ∑i∈range n,∑j∈range (m-i+1),(a+1-(j+ClipLinRows.cut z t+i))
 change 12*(B:ℤ)=(↑(n*L):ℤ)-↑(n*R) at hEq
 have hpos:(0:ℤ)≤12*B:=by positivity
 have hnon:n*R≤n*L:=by
  exact_mod_cast (show(↑(n*R):ℤ)≤↑(n*L) by linarith only[hEq,hpos])
 rw[←Int.ofNat_sub hnon] at hEq
 have hout:12*B=n*L-n*R:=by exact_mod_cast hEq
 change B=n*(L-R)/12
 rw[Nat.mul_sub,←hout]
 omega
theorem paired_bare(ha:w≤a):
  (bareRow a w z p Banner.scaleLin q t).card =
   if q≤t then pairedPlain a w z p (t-q) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq,←paired_volume ha]
   let f (x:Shape):=if x 3≤z∧x 2+x 3≤p∧Banner.tailLin x+q=t then 1 else 0
   have he:bareRow a w z p Banner.scaleLin q t =
     (Contact.entries a w w).filter (fun x=>x 3≤z∧x 2+x 3≤p∧Banner.tailLin x+q=t):=by
    ext x
    simp only[bareRow,mem_filter,Hinge.inside,entry,ord_eq]
    change (x.degree≤a∧x 1+2*(x 2)+3*(x 3)≤w∧x 3≤z∧x 2+x 3≤p) ∧
     Banner.tailLin x+q=t↔_
    constructor<;>intro h<;>omega
   rw[he,card_filter]
   simp only[pairedTails,ClipLinRows.tails,←Finset.filter_filter,sum_filter]
   change ∑x∈Contact.entries a w w,f x=_
   refine sheet_transfer a w _ _ fun b c d s _=> ?_
   simp_rw [f,Banner.tail_eqLin]
   change ∑_∈range (a+1-(b+c+d)),(if d≤z∧c+d≤p∧c+2*d+q=t then 1 else 0)=_
   simp[show(c+2*d+q=t)=(c+2*d=t-q) from propext (by omega),and_left_comm,and_assoc,and_comm]
   by_cases hz:d≤z<;>by_cases hc:c+2*d=t-q<;>by_cases hp:c+d≤p<;>simp[hz,hc,hp,prefixDegree]
 · rw[ite_eq_right hq,card_eq_zero]
   refine eq_empty_of_forall_notMem fun x hx=>hq ?_
   unfold bareRow at hx
   exact(mem_filter.mp hx).2 ▸ Nat.le_add_left _ _
theorem row_paired_eq(ha:w≤a)(hy:y≤a-w):
  (row ⟨a,w,z,p,a+w-y⟩ Banner.scaleLin q t).card =
   (if q≤t then pairedPlain a w z p (t-q) else 0)-pairedLoss w z p q t y:=by
 have hmark (i j c d:ℕ):Finsupp.weight Banner.scaleLin (vec i j c d)=linearMark c d:=by
  change Banner.tailLin (vec i j c d)=_
  rw[Banner.tail_eqLin]
  rfl
 rw[row_slope_sub ha hy hmark,paired_loss_eq,paired_bare ha]
def pairedRank(a w z p b r g Ycap t:ℕ):=
 (pairedPlain a w z p t-pairedLoss w z p 0 t Ycap)-
  ((if 3≤t then pairedPlain (a-b) (w-6) (z-1) (p-r) (t-3) else 0)-
   pairedLoss (w-6) (z-1) (p-r) 3 t (Ycap+g-6))
theorem paired_rank_eq{E:Type} [Field E]{H:MvPolynomial (Fin 4) E}
  {b r g Ycap:ℕ}
  (ha:w≤a)(hY:Ycap≤a-w)(hb:b≤a)(hw:6≤w)
  (hr:w-6≤a-b)(hY':Ycap+g-6≤(a-b)-(w-6))(hg:g≤6)
  (hdg:H.totalDegree=b)(hind:Census.idx H=6)(hZ:Clipped.endWeight H=1)
  (hP:Bevel.topPair H=r)(hS:Bevel.topSlope H=b+g)(hT:Banner.widthLin H=3):
  increment ⟨a,w,z,p,a+w-Ycap⟩ (FrameBounds.residual ⟨a,w,z,p,a+w-Ycap⟩ H)
   Banner.scaleLin (Banner.widthLin H) t=pairedRank a w z p b r g Ycap t:=by
 have hmin:min (a+w-Ycap-(b+g)) ((a-b)+(w-6))=(a-b)+(w-6)-(Ycap+g-6):=by omega
 unfold increment pairedRank FrameBounds.residual
 simp only[hdg,hind,hZ,hP,hS,hT]
 rw[normalize_row (a-b) (w-6) (z-1) (p-r) (a+w-Ycap-(b+g)),hmin]
 rw[row_paired_eq ha hY,row_paired_eq hr hY']
 simp only[if_pos (Nat.zero_le _),Nat.sub_zero]
open Swell
theorem cropPairRank(i x:ℕ)(xs:List Node)(a w z p b r g Ycap:ℕ):
  rowSeries (pairedRank a w z p b r g Ycap) w 5 9 0 i x xs =
  rowSeries (pairedRank a w z p b r g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs:=by
 rw[rowSeries_eq _ Dp (Nat.zero_le _),rowSeries_eq _ Dp (Nat.zero_le _)]
 symm
 refine sum_subset (fun t ht=> ?_) ?_
 · simp only[mem_Ico] at ht ⊢
   omega
 intro t ht hn
 simp only[mem_Ico] at ht hn
 have h₀:w+ClipLinRows.bound z t+1-2*t=0:=by have hz:=ClipLinRows.bound_le z t;omega
 have hz:pairedPlain a w z p t=0:=by
  simp only[pairedPlain,pairLength,ClipLinRows.length,h₀,Nat.min_zero,Nat.zero_min,
   Nat.zero_mul,Nat.zero_div]
 simp only[pairedRank,hz,Nat.zero_sub,zero_mul]
structure PairCard(χ b a w z p r Ycap g l d c:ℕ)
  : Prop extends Affine.Basics (Affine.ClipLin.lane χ) b 6 a w l d where
 sizeB:b≤a
 width6:6≤w
 allowY:Ycap≤a-w
 allowResidual:Ycap+g-6≤(a-b)-(w-6)
 supply:∃P,LinearPermit b 6 a w P∧ ∃cost:ℕ→ℕ,
  (∑t∈range (w+1),pairedRank a w z p b r g Ycap t*cost t)≤c ∧
  ∀t≤w,Affine.ClipLin.MixedLin χ b 6 P 0 l d t (cost t)
theorem pairCard{χ b r Ycap g l d c P i x:ℕ}{xs:List Node}
  (h:Affine.ClipLin.linearPage χ b 6 a w l d P i x xs=true)
  (hb:b≤a)(hw:6≤w)(hy:Ycap≤a-w)(hr:Ycap+g-6≤(a-b)-(w-6))
  (hc:rowSeries (pairedRank a w z p b r g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs≤c):
  PairCard χ b a w z p r Ycap g l d c:=by
 obtain⟨ha,hp,hx⟩:=Affine.ClipLin.linearPage_basic h
 refine⟨ha,hb,hw,hy,hr,P,hp,bdr 5 9 i x xs,?_,?_⟩
 · rw[←cropPairRank,rowSeries_eq _ Dp (Nat.zero_le _),←range_eq_Ico] at hc
   exact hc
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
 obtain⟨s,y,hs,hy,hO⟩:=Affine.ClipLin.line_march ha.positive hk hx
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
 exact⟨s,y,by omega,hy,hO⟩
theorem PairCard.zero_grade{χ b a w z p r g g' l d c:ℕ}
  (h:PairCard χ b a w z p r 0 g l d c)(hg:g≤6)(hg':g'≤6):
  PairCard χ b a w z p r 0 g' l d c:=by
 obtain⟨P,hP,cost,hprice,hunit⟩:=h.supply
 have he (t:ℕ):pairedRank a w z p b r g' 0 t=pairedRank a w z p b r g 0 t:=by
  simp[pairedRank,Nat.sub_eq_zero_of_le hg,Nat.sub_eq_zero_of_le hg']
 refine⟨h.toBasics,h.sizeB,h.width6,h.allowY,?_,P,hP,cost,?_,hunit⟩
 · simp[Nat.sub_eq_zero_of_le hg']
 · simpa only[he] using hprice
end Aster71.SlopeTrim
end
noncomputable section
namespace Aster71.Swell.PairCalc
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
open Finset
open Aster71.SlopeTrim
open scoped Classical
section
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
def table(a w z p t:ℕ):=
 ∑i∈range (pairLength w z p t),∑j∈range (ClipLinRows.rem w z t-i+1),
  (a+1-(j+ClipLinRows.cut z t+i))
theorem plain_table(ha:w≤a):pairedPlain a w z p t=table a w z p t:=by
 let m:=ClipLinRows.rem w z t
 let n:=pairLength w z p t
 let h:=2*(a-ClipLinRows.cut z t)+2
 have hbound:n≤ClipLinRows.length w z t:=min_le_left ..
 have hz:m≤h:=by
  have hb:=ClipLinRows.bound_mul z t
  unfold h m ClipLinRows.rem ClipLinRows.cut
  omega
 let L:=6*(m+1)*(h-m)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-ClipLinRows.cut z t:ℕ)+2-(m:ℤ)= ↑(h-m):=by unfold h at *;omega
 have he:ClipLinRows.integrated m (↑(h-m:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold ClipLinRows.integrated L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 have hEq:=ClipLinRows.families ha hbound
 rw[hh,he] at hEq
 let B:=table a w z p t
 change 12*(B:ℤ)=(↑(n*L):ℤ)-↑(n*R) at hEq
 have hnon:n*R≤n*L:=by
  exact_mod_cast (show(↑(n*R):ℤ)≤↑(n*L) by linarith only[hEq,show(0:ℤ)≤12*B by positivity])
 rw[←Int.ofNat_sub hnon] at hEq
 have hout:12*B=n*L-n*R:=by exact_mod_cast hEq
 change n*(L-R)/12=B
 rw[Nat.mul_sub,←hout]
 omega
def partialRow(a w z p q t:ℕ):=if q≤t then pairedPlain a w z p (t-q) else 0
theorem shrink(ha:w≤a)(hb:b≤a)(hw:6≤w)(hres:w-6≤a-b)
  (hb₀:3≤b)(hz:1≤z)(hp:2≤r)(hr:r≤p):
  partialRow (a-b) (w-6) (z-1) (p-r) 3 t≤partialRow a w z p 0 t:=by
 by_cases ht:3≤t
 · simp only[partialRow,if_pos ht,if_pos (Nat.zero_le _),Nat.sub_zero,plain_table ha,plain_table hres]
   have hbound:ClipLinRows.bound (z-1) (t-3)+1≤ClipLinRows.bound z t ∧
     ClipLinRows.bound z t≤ClipLinRows.bound (z-1) (t-3)+2:=by
    unfold ClipLinRows.bound;omega
   have hlen:pairLength (w-6) (z-1) (p-r) (t-3)≤pairLength w z p t:=by
    unfold pairLength ClipLinRows.length;omega
   have hm:ClipLinRows.rem (w-6) (z-1) (t-3)≤ClipLinRows.rem w z t:=by
    unfold ClipLinRows.rem;omega
   unfold table
   refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hlen) (fun _ _ _=>Nat.zero_le _)) ?_
   refine sum_le_sum fun i _=> ?_
   refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ (Nat.sub_le_sub_right hm i))) (fun _ _ _=>Nat.zero_le _)) ?_
   refine sum_le_sum fun j _=> ?_
   unfold ClipLinRows.cut
   omega
 · simp[partialRow,ht]
def whole(a w z p q t:ℕ):ℤ:=12*(partialRow a w z p q t:ℤ)
def gate(w z p q i j:ℕ):Bool:=
 decide (j≤q∨q+(w+z)/2< i ∨
  (q≤ i∧j≤q+(w+z)/2+1 ∧
   (j≤q+2*z+1∨q+2*z< i) ∧
   (j≤q+p+1∨(q+p< i∧j≤q+(w-p)+1)∨q+(w-p)< i)))
theorem integrated_cubic{f g t:ℕ→ℕ}
  (hf:LinearOn n f)(hg:LinearOn n g)(ht:LinearOn n t):
  Cubic n (fun k=>ClipLinRows.integrated (f k) (g k) (t k)):=by
 obtain⟨a,b,hf⟩:=hf
 obtain⟨c,d,hg⟩:=hg
 obtain⟨e,x,ht⟩:=ht
 let A:=6*(a+1)*c+3*(a+1+c)+1
 let B:=6*((a+1)*d+b*c)+3*(b+d)
 let C:=6*b*d
 let U:= -3*(a+1+c)-3
 let V:= -3*(b+d)
 refine⟨A*e+U*e^2+2*e^3,
  A*x+B*e+2*e*x*U+V*e^2+6*e^2*x,
  B*x+C*e+U*x^2+2*e*x*V+6*e*x^2,C*x+V*x^2+2*x^3,fun k hk=> ?_⟩
 dsimp only
 rw[hf k hk,hg k hk,ht k hk]
 unfold ClipLinRows.integrated A B C U V
 ring
theorem phase(ha:w≤a)(hz:3*z≤w)(hp:2*p≤w)(he:w≤2*p+z)
  (hc:gate w z p q i j=true):Series (whole a w z p q) 2 i j:=by
 intro r hr
 let n:=many (j-i) 2 r
 let T:=fun k=>i+r+2*k-q
 have hT (k) (hk:k<n):i≤ i+r+2*k∧i+r+2*k<j:=by
  have hstep:=(within (by decide:0<2) hr).mp hk
  omega
 rw[gate,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj,hf,hl⟩
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   simp[whole,partialRow,show ¬q≤ i+r+2*k by omega]
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   have he:pairLength w z p (T k)=0:=by
    unfold pairLength ClipLinRows.length ClipLinRows.bound T
    omega
   simp only[whole,partialRow,if_pos (show q≤ i+r+2*k by omega),pairedPlain]
   change 12*((pairLength w z p (T k)*_/12:ℕ):ℤ)=0
   rw[he];simp
 have hu (k) (hk:k<n):
   2*T k≤w+ClipLinRows.bound z (T k)∧T k≤p+ClipLinRows.bound z (T k) ∧
   T k≤a∧ClipLinRows.bound z (T k)≤T k:=by
  have:=hT k hk
  unfold ClipLinRows.bound T
  omega
 have hlin:LinearOn n (fun k=>ClipLinRows.bound z (T k)):=by
  rcases hf with h|h
  · refine⟨↑((i+r-q)/2:ℕ),1,fun k hk=> ?_⟩
    have:=hT k hk
    unfold ClipLinRows.bound T
    try dsimp only
    omega
  · refine⟨z,0,fun k hk=> ?_⟩
    have:=hT k hk
    unfold ClipLinRows.bound T
    try dsimp only
    omega
 obtain⟨c,d,hlin⟩:=hlin
 have hrem:LinearOn n (fun k=>ClipLinRows.rem w z (T k)):=by
  refine⟨(w:ℤ)+c-2*(i+r-(q:ℤ)),d-4,fun k hk=> ?_⟩
  have:=hu k hk
  unfold ClipLinRows.rem
  rw[Nat.cast_sub this.1,Nat.cast_add,hlin k hk]
  unfold T
  rw[Nat.cast_mul,Nat.cast_sub (by omega:q≤ i+r+2*k)]
  push_cast
  ring
 have hht:LinearOn n (fun k=>2*(a-ClipLinRows.cut z (T k))+2-ClipLinRows.rem w z (T k)):=by
  refine⟨2*(a:ℤ)+2-w+c,d,fun k hk=> ?_⟩
  have hv:=hu k hk
  have eq:2*(a-ClipLinRows.cut z (T k))+2-ClipLinRows.rem w z (T k) =
    2*a+2-w+ClipLinRows.bound z (T k):=by
   unfold ClipLinRows.cut ClipLinRows.rem
   omega
  dsimp only
  rw[eq,Nat.cast_add,hlin k hk,Nat.cast_sub (by omega:w≤2*a+2)]
  push_cast
  ring
 have hn:LinearOn n (fun k=>pairLength w z p (T k)):=by
  rcases hl with h|⟨h,h'⟩|h
  · refine⟨c+1,d,fun k hk=> ?_⟩
    have hv:=hT k hk
    have eq:pairLength w z p (T k)=ClipLinRows.bound z (T k)+1:=by
     unfold pairLength ClipLinRows.length T
     omega
    dsimp only
    rw[eq,Nat.cast_add,hlin k hk]
    push_cast
    ring
  · refine⟨p+c+1-(i+r-(q:ℤ)),d-2,fun k hk=> ?_⟩
    have hv:=hT k hk
    have hu':=hu k hk
    have eq:pairLength w z p (T k)=p+ClipLinRows.bound z (T k)+1-T k:=by
     unfold pairLength ClipLinRows.length
     have hw:p<T k∧T k≤w-p:=by unfold T;omega
     omega
    dsimp only
    rw[eq,Nat.cast_sub (by omega:T k≤p+ClipLinRows.bound z (T k)+1),Nat.cast_add,Nat.cast_add,hlin k hk]
    unfold T
    rw[Nat.cast_sub (by omega:q≤ i+r+2*k)]
    push_cast
    ring
  · obtain⟨u,v,hrem'⟩:=hrem
    refine⟨u+1,v,fun k hk=> ?_⟩
    have hv:=hT k hk
    have hu':=hu k hk
    have eq:pairLength w z p (T k)=ClipLinRows.rem w z (T k)+1:=by
     have hw:w-p<T k:=by unfold T;omega
     unfold pairLength ClipLinRows.length ClipLinRows.rem
     omega
    dsimp only
    rw[eq,Nat.cast_add,hrem' k hk]
    push_cast
    ring
 refine(integrated_cubic hrem hht hn).congr ?_
 intro k hk
 have hv:=hu k hk
 have hh:=hT k hk
 have hlen:pairLength w z p (T k)≤ClipLinRows.length w z (T k):=min_le_left ..
 have he:=ClipLinRows.families ha hlen
 simp only[whole,partialRow,if_pos (show q≤ i+r+2*k by omega),plain_table ha,table]
 change 12*((table a w z p (T k)):ℤ)=_
 refine he.trans ?_
 congr 1
 unfold ClipLinRows.rem ClipLinRows.cut
 omega
end
section
variable{a b c d e h i j k l m n p q r s t u v w x y z g:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 38000
def edges(w z p q:ℕ):=[q,q+p+1,q+(w-p)+1,q+2*z+1,q+(w+z)/2+1]
def addBreak(x:ℕ):List ℕ→ List ℕ
 | []=>[x]
 | y::ys=>if x≤y then x::y::ys else y::addBreak x ys
def sorted:List ℕ→ List ℕ
 | []=>[]
 | x::xs=>addBreak x (sorted xs)
def plan(a w z p b r:ℕ):RowPlan where
 eval:=fun t=>whole a w z p 0 t-whole (a-b) (w-6) (z-1) (p-r) 3 t
 stride:=2
 valid:=fun i j=>gate w z p 0 i j && gate (w-6) (z-1) (p-r) 3 i j
 breaks:=sorted (edges w z p 0 ++ edges (w-6) (z-1) (p-r) 3)
def legal(a w z p b r g:ℕ):=decide
  (w≤a∧b≤a∧6≤w∧w-6≤a-b∧3≤b∧1≤z∧2≤r∧r≤p∧g≤6 ∧
   3*z≤w∧2*p≤w∧w≤2*p+z∧3*(z-1)≤w-6∧2*(p-r)≤w-6∧w-6≤2*(p-r)+(z-1))
theorem sound(hl:legal a w z p b r g=true):
  (plan a w z p b r).Sound (fun t=>2*pairedRank a w z p b r g 0 t):=by
 rw[legal,decide_eq_true_eq] at hl
 obtain⟨ha,hb,hw,hres,hb₀,hz,hp,hr,hg,h₁,h₂,h₃,h₄,h₅,h₆⟩:=hl
 refine⟨by change 0<2;decide,?_,?_⟩
 · intro t
   have hzero (w z p q t:ℕ):pairedLoss w z p q t 0=0:=by
    simp[pairedLoss,lossInterval,lossNumerator]
   have le:=shrink (t:=t) ha hb hw hres hb₀ hz hp hr
   change whole a w z p 0 t-whole (a-b) (w-6) (z-1) (p-r) 3 t=_
   rw[pairedRank,hzero,Nat.zero_add,Nat.sub_eq_zero_of_le hg,hzero,Nat.sub_zero,Nat.sub_zero]
   have ht:partialRow a w z p 0 t=pairedPlain a w z p t:=by simp[partialRow]
   rw[←ht]
   change _=6*((2*(partialRow a w z p 0 t-partialRow (a-b) (w-6) (z-1) (p-r) 3 t):ℕ):ℤ)
   rw[Nat.cast_mul,Nat.cast_sub le]
   unfold whole
   norm_num
   ring
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(phase ha h₁ h₂ h₃ hj.1).sub (phase hres h₄ h₅ h₆ hj.2)
def charge(P:RowPlan)(w s i x:ℕ):List Node→Option ℕ
 | []=>P.splitSum (w+1) x 0 1 s P.breaks
 | ⟨j,y⟩::xs=>
  if w<s then some 0 else
  let r:=max s (stop w 5 9 j)
  let d:=j-i
  let b:=y-x
  if i<j∧4*i≤3*s then
   RowPlan.add (P.splitSum r (4*((x:ℤ)*d-i*b)) (3*b) (4*d) s P.breaks)
    (charge P w r j y xs) else none
theorem bill{P:RowPlan}{f:ℕ→ℕ}{xs:List Node}
  (h:P.Sound (fun t=>2*f t))(hs:s≤w+1)
  (hc:charge P w s i x xs=some c):
  2*rowSeries f w 5 9 s i x xs≤c:=by
 induction xs generalizing s i x c with
 | nil=>
  rw[charge] at hc
  have hv:=RowPlan.split_sound h (by decide:0<1) hc (R:=fun _=>x) (by intros;simp)
  rw[sum_Ico_eq_sum_range] at hv
  rw[rowSeries,Contact.loop_eq,mul_sum]
  simp_rw [←mul_assoc]
  exact hv
 | cons v xs ih=>
  obtain⟨j,y⟩:=v
  by_cases he:w<s
  · rw[rowSeries_eq _ Dp hs]
    simp[show Ico s (w+1)=∅ by exact Ico_eq_empty_of_le (by omega)]
  rw[charge,if_neg he] at hc
  dsimp only at hc
  split at hc
  · rename_i ha
    obtain⟨m,n,hm,hn,rfl⟩:=RowPlan.add_some hc
    let r:=max s (stop w 5 9 j)
    have hu:r≤w+1:=max_le hs (min_le_left ..)
    rw[rowSeries,mul_add]
    refine add_le_add ?_ (ih hu hn)
    have H:0<4*(j-i):=by omega
    have bound:=RowPlan.split_sound h H hm
     (R:=fun k=>x+(9*k/12-i)*(y-x)/(j-i)) (by
      intro k hk
      rw[mem_Ico] at hk
      have h₀:i≤9*k/12:=by omega
      have h₁:4*(9*k/12-i)≤3*k-4*i:=by omega
      have h₂:=Nat.div_mul_le_self ((9*k/12-i)*(y-x)) (j-i)
      have h₃:4*((9*k/12-i)*(y-x)/(j-i))*(j-i)≤(3*k-4*i)*(y-x):=by
       rw[mul_assoc]
       exact(Nat.mul_le_mul_left 4 h₂).trans (by rw[←mul_assoc];exact Nat.mul_le_mul_right _ h₁)
      have h₄:=Int.ofNat_le.mpr h₃
      simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub (show 4*i≤3*k by omega)] at h₄
      rw[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination h₄)
    rw[Contact.loop_eq,mul_sum]
    rw[sum_Ico_eq_sum_range] at bound
    simp_rw [←mul_assoc]
    exact bound
  · contradiction
def approved(a w z p b r g i x c:ℕ)(xs:List Node):=
 legal a w z p b r g &&
  ((charge (plan a w z p b r) (min w ((w+z)/2)) 0 i x xs).any (fun n=>decide (n≤2*c)))
theorem enough{xs:List Node}(hc:approved a w z p b r g i x c xs=true):
  rowSeries (pairedRank a w z p b r g 0) (min w ((w+z)/2)) 5 9 0 i x xs≤c:=by
 rw[approved,Bool.and_eq_true] at hc
 obtain⟨h,he⟩:=hc
 cases hs:charge (plan a w z p b r) (min w ((w+z)/2)) 0 i x xs with
 | none=>rw[hs] at he;contradiction
 | some n=>
  have hv:=bill (sound h) (Nat.zero_le _) hs
  rw[hs] at he
  have hn:n≤2*c:=of_decide_eq_true he
  omega
end
end
section
open Aster71.SlopeTrim Finset
open scoped Classical
variable{a w t y z p q i j k r n:ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 38000
def omittedAt(w z t y i j:ℕ):ℕ:=
 y-t-(ClipLinRows.rem w z t-i-j)
def netCount(a w z t y i j:ℕ):=
 a+1-(j+ClipLinRows.cut z t+i)-omittedAt w z t y i j
def netRows(a w z p t y:ℕ):=
 ∑i∈range (pairLength w z p t),∑j∈range (ClipLinRows.rem w z t-i+1),
  netCount a w z t y i j
theorem net_eq(ha:w+y≤a)(ht:q≤t):
  partialRow a w z p q t=netRows a w z p (t-q) y+pairedLoss w z p q t y:=by
 let u:=t-q
 let n:=pairLength w z p u
 let m:=ClipLinRows.rem w z u
 have hn:n≤ m+1:=by unfold n m pairLength ClipLinRows.length ClipLinRows.rem;omega
 have hsum:(∑i∈range n,∑j∈range (m-i+1),omittedAt w z u y i j) =
   pairedLoss w z p q t y:=by
  rw[pairedLoss,if_pos ht]
  change (∑i∈range n,∑j∈range (m-i+1),(y-u-(m-i-j))) =
   lossInterval (m+1-n) (m+1) (y-u)
  simp_rw [omit_eq]
  rw[←loss_interval (m+1-n) (m+1) (y-u) (by omega),
   sum_Ico_eq_sum_range,show m+1-(m+1-n)=n by omega,
   ←sum_range_reflect (fun i=>omitted (m-i) (y-u)) n]
  exact sum_congr rfl fun i hi=>by rw[show m-(n-1-i)=m+1-n+i by have:=mem_range.mp hi;omega]
 rw[partialRow,if_pos ht,plain_table (by omega:w≤a),←hsum]
 change (∑i∈range n,∑j∈range (m-i+1),(a+1-(j+ClipLinRows.cut z u+i))) =
  (∑i∈range n,∑j∈range (m-i+1),netCount a w z u y i j)+_
 rw[←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[←sum_add_distrib]
 refine sum_congr rfl fun j hj=> ?_
 have hi':=mem_range.mp hi
 have hj':=mem_range.mp hj
 have hb:=ClipLinRows.bound_mul z u
 unfold n pairLength ClipLinRows.length at hi'
 unfold m ClipLinRows.rem at hj'
 unfold netCount omittedAt ClipLinRows.cut
 omega
theorem net_le(ht:3≤t):
  netRows 1450138 581131 169013 262598 (t-3) 205514 ≤
   netRows 1450149 581137 169014 262600 t 205516:=by
 have hb:ClipLinRows.bound 169013 (t-3)+1≤ClipLinRows.bound 169014 t ∧
   ClipLinRows.bound 169014 t≤ClipLinRows.bound 169013 (t-3)+2:=by
  unfold ClipLinRows.bound;omega
 have hn:pairLength 581131 169013 262598 (t-3)≤pairLength 581137 169014 262600 t:=by
  unfold pairLength ClipLinRows.length;omega
 have hm:ClipLinRows.rem 581131 169013 (t-3)≤ClipLinRows.rem 581137 169014 t:=by
  unfold ClipLinRows.rem;omega
 unfold netRows
 refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _=>Nat.zero_le _)) ?_
 refine sum_le_sum fun i _=> ?_
 refine le_trans (sum_le_sum_of_subset_of_nonneg
  (range_mono (Nat.succ_le_succ (Nat.sub_le_sub_right hm i))) (fun _ _ _=>Nat.zero_le _)) ?_
 refine sum_le_sum fun j _=> ?_
 unfold netCount omittedAt ClipLinRows.cut
 omega
def lossZ(w z p q y t:ℕ):ℤ:=12*(pairedLoss w z p q t y:ℤ)
theorem loss_small(hy:2*y≤w)(hp:y≤p)(hz:y≤2*z)
  (ht:q≤t)(hu:t<q+y):
  lossZ w z p q y t=6*((↑((t-q)/2:ℕ):ℤ)+1)*↑(y-(t-q):ℕ)*(↑(y-(t-q):ℕ)+1):=by
 let m:=ClipLinRows.rem w z (t-q)
 let u:=y-(t-q)
 let n:=(t-q)/2+1
 have hn:pairLength w z p (t-q)=n:=by
  unfold pairLength ClipLinRows.length ClipLinRows.bound n;omega
 have hm:u+n≤m+1:=by unfold n u m ClipLinRows.rem ClipLinRows.bound;omega
 have he:lossNumerator (m+1) u=lossNumerator (m+1-n) u+3*n*u*(u+1):=by
  unfold lossNumerator
  rw[min_eq_right (by omega:u≤m+1),min_eq_right (by omega:u≤m+1-n)]
  dsimp only
  rw[show m+1-u=(m+1-n-u)+n by omega]
  ring
 rw[lossZ,pairedLoss,if_pos ht]
 change 12*(lossInterval (m+1-pairLength w z p (t-q)) (m+1) u:ℤ)=_
 rw[hn,lossInterval,he,Nat.add_sub_cancel_left]
 have h:6∣3*n*u*(u+1):=by
  rcases Nat.even_or_odd u with ⟨k,hk⟩|⟨k,hk⟩<;>rw[hk]
  · exact⟨n*k*(k+k+1),by ring⟩
  · exact⟨n*(2*k+1)*(k+1),by ring⟩
 have hh:12*(3*n*u*(u+1)/6)=6*n*u*(u+1):=by
  calc
   _=2*(6*(3*n*u*(u+1)/6)):=by ring
   _=_:=by rw[Nat.mul_div_cancel' h];ring
 have hZ:=congrArg (fun x:ℕ=>(x:ℤ)) hh
 simp only[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at hZ
 unfold n at hZ
 rw[Nat.cast_add,Nat.cast_one] at hZ
 exact hZ
def lossCut(q y i j:ℕ):=decide (j≤q∨q+y≤ i∨(q≤ i∧j≤q+y))
theorem lossSeries(hy:2*y≤w)(hp:y≤p)(hz:y≤2*z)
  (hc:lossCut q y i j=true):Series (lossZ w z p q y) 2 i j:=by
 intro r hr
 let n:=many (j-i) 2 r
 have hT (k) (hk:k<n):i≤ i+r+2*k∧i+r+2*k<j:=by
  have:=(within (by decide:0<2) hr).mp hk
  omega
 rw[lossCut,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj⟩
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   simp[lossZ,pairedLoss,if_neg (show ¬q≤ i+r+2*k by omega)]
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   simp[lossZ,pairedLoss,if_pos (show q≤ i+r+2*k by omega),
    show y-(i+r+2*k-q)=0 by omega,lossInterval,lossNumerator]
 let A:ℤ:= ↑((i+r-q)/2:ℕ)+1
 let B:ℤ:=(y:ℤ)+q-i-r
 refine⟨6*A*B*(B+1),6*(B*(B+1)-2*A*(2*B+1)),6*(4*A-2*(2*B+1)),24,fun k hk=> ?_⟩
 have:=hT k hk
 dsimp only
 rw[loss_small hy hp hz (by omega:q≤ i+r+2*k) (by omega)]
 have ha:(↑((i+r+2*k-q)/2:ℕ):ℤ)+1=A+k:=by unfold A;omega
 have hb:(↑(y-(i+r+2*k-q):ℕ):ℤ)=B-2*k:=by unfold B;omega
 rw[ha,hb]
 ring
def kept(a w z p q y t:ℕ):=whole a w z p q t-lossZ w z p q y t
def highPlan:RowPlan where
 eval:=fun t=>kept 1450149 581137 169014 262600 0 205516 t -
  kept 1450138 581131 169013 262598 3 205514 t
 stride:=2
 valid:=fun i j=>gate 581137 169014 262600 0 i j && gate 581131 169013 262598 3 i j &&
  lossCut 0 205516 i j && lossCut 3 205514 i j
 breaks:=sorted (edges 581137 169014 262600 0 ++ edges 581131 169013 262598 3 ++ [205516,205517])
theorem kept_eq(ha:w+y≤a)(ht:q≤t):
  kept a w z p q y t=12*(netRows a w z p (t-q) y:ℤ):=by
 rw[kept,whole,lossZ,net_eq ha ht,Nat.cast_add]
 ring
abbrev highCost:=pairedRank 1450149 581137 169014 262600 11 2 4 205516
theorem highSound:highPlan.Sound (fun t=>2*highCost t):=by
 refine⟨by change 0<2;decide,?_,?_⟩
 · intro t
   change kept 1450149 581137 169014 262600 0 205516 t -
    kept 1450138 581131 169013 262598 3 205514 t=6*((2*highCost t:ℕ):ℤ)
   rw[kept_eq (by decide:581137+205516≤1450149) (Nat.zero_le t)]
   have hu:=net_eq (z:=169014) (p:=262600) (by decide:581137+205516≤1450149) (Nat.zero_le t)
   rw[partialRow,if_pos (Nat.zero_le t),Nat.sub_zero] at hu
   unfold highCost pairedRank
   rw[hu,Nat.add_sub_cancel]
   by_cases ht:3≤t
   · have hv:=net_eq (z:=169013) (p:=262598) (by decide:581131+205514≤1450138) ht
     rw[partialRow,if_pos ht] at hv
     rw[kept_eq (by decide:581131+205514≤1450138) ht]
     change 12*(netRows 1450149 581137 169014 262600 t 205516:ℤ)-_ =
      6*((2*(netRows 1450149 581137 169014 262600 t 205516-
       ((if 3≤t then pairedPlain 1450138 581131 169013 262598 (t-3) else 0)-
       pairedLoss 581131 169013 262598 3 t 205514)):ℕ):ℤ)
     rw[if_pos ht,hv,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_sub (net_le ht)]
     push_cast
     ring
   · simp[kept,whole,partialRow,lossZ,pairedLoss,ht]
     ring
 intro i j hj
 change (_ && _ && _ && _)=true at hj
 simp only[Bool.and_eq_true] at hj
 exact((phase (by decide:581137≤1450149) Dp Dp Dp hj.1.1.1).sub
  (lossSeries (by decide:2*205516≤581137) Dp Dp hj.1.2)).sub
  ((phase (by decide:581131≤1450138) Dp Dp Dp hj.1.1.2).sub
  (lossSeries (by decide:2*205514≤581131) Dp Dp hj.2))
def highCheck(i x c:ℕ)(xs:List Node):=
 (charge highPlan 375075 0 i x xs).any fun n=>decide (n≤2*c)
theorem highBound{i x c:ℕ}{xs:List Node}(hc:highCheck i x c xs=true):
  rowSeries highCost 375075 5 9 0 i x xs≤c:=by
 unfold highCheck at hc
 cases hs:charge highPlan 375075 0 i x xs with
 | none=>rw[hs] at hc;contradiction
 | some n=>
  have hv:=bill highSound (Nat.zero_le _) hs
  rw[hs] at hc
  have hn:n≤2*c:=of_decide_eq_true hc
  omega
end
end Aster71.Swell.PairCalc
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim.PairOrder
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial Swell
open scoped Classical
variable{a b w z p q t y i j n g l:ℕ}
def drop3(i:ℤ):=i*(i+1)*(i+2)
theorem drop3_diff(v:ℕ):
  drop3 (v:ℤ)-drop3 (↑(v-1:ℕ):ℤ)=3*(v:ℤ)*(v+1):=by
 cases v<;>simp only[drop3,Nat.succ_sub_one]<;>push_cast<;>ring
theorem sum_drop(m v:ℕ)(hv:v≤ m+1):
  6*(↑(∑s∈range (m+1),(v-s)):ℤ)=drop3 v-drop3 (↑(v-1:ℕ):ℤ):=by
 rw[drop3_diff]
 have h:=twice_omit m v
 rw[min_eq_right hv] at h
 have hs:=sum_range_reflect (fun i=>v-i) (m+1)
 simp only[Nat.add_sub_cancel] at hs
 rw[hs,show 2*v+1-v=v+1 by omega] at h
 have hh:=congrArg (Nat.cast:ℕ→ℤ) h
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hh
 linear_combination 3*hh
theorem tower(m v n:ℕ)(hv:v≤m+1):
  6*(↑(∑d∈range n,∑s∈range (m-d+1),(v-d-s)):ℤ) =
  drop3 v-drop3 (↑(v-n:ℕ):ℤ):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih,sum_drop _ _ (by omega),Nat.sub_sub]
  ring
def axis(c d:ℕ):=c+d
theorem removed(hz:w≤z)(hp:w≤p)(hy:2*y≤w)
  (hq:q≤t)(ht:2*(t-q)≤w):
  6*(↑(∑x∈sourceCells w z p axis q t,cellLoss y x):ℤ) =
   drop3 (↑(y-(t-q):ℕ):ℤ)-drop3 (↑(y-2*(t-q)-1:ℕ):ℤ):=by
 let r:=t-q
 have hs:(∑x∈sourceCells w z p axis q t,cellLoss y x) =
   ∑d∈range (r+1),∑s∈range (w-2*r-d+1),(y-r-d-s):=by
  by_cases hm:r≤w-2*r
  · symm
    rw[sum_sigma']
    refine sum_bij' (fun x _=>(w-2*r-x.1-x.2,r-x.1,x.1,x.2))
     (fun x _=>⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d,s⟩ hx
      simp only[mem_sigma,mem_range] at hx
      rw[sourceCells_mem]
      simp only[axis]
      unfold r at *
      omega
    · rintro ⟨b,c,d,s⟩ hx
      rw[sourceCells_mem] at hx
      unfold axis at hx
      simp only[mem_sigma,mem_range,r]
      omega
    · rintro ⟨d,s⟩ _
      rfl
    · rintro ⟨b,c,d,s⟩ hx
      rw[sourceCells_mem] at hx
      unfold axis at hx
      simp only[Prod.mk.injEq,true_and,and_true,r]
      omega
    · rintro ⟨d,s⟩ hx
      simp only[mem_sigma,mem_range] at hx
      dsimp only[cellLoss]
      omega
  let nn:=w-2*r+1
  have hx:(∑d∈range (r+1),∑s∈range (w-2*r-d+1),(y-r-d-s)) =
    ∑d∈range nn,∑s∈range (w-2*r-d+1),(y-r-d-s):=by
   symm
   apply sum_subset (range_mono (by unfold nn;omega))
   intro d hd hn
   simp only[mem_range,nn] at hd hn
   exact sum_eq_zero fun s _=>by omega
  rw[hx]
  symm
  rw[sum_sigma']
  refine sum_bij' (fun x _=>(w-2*r-x.1-x.2,r-x.1,x.1,x.2))
   (fun x _=>⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,s⟩ hx
    simp only[mem_sigma,mem_range,nn] at hx
    rw[sourceCells_mem]
    simp only[axis]
    unfold r at *
    omega
  · rintro ⟨b,c,d,s⟩ hx
    rw[sourceCells_mem] at hx
    unfold axis at hx
    simp only[mem_sigma,mem_range,nn,r]
    omega
  · rintro ⟨d,s⟩ _
    rfl
  · rintro ⟨b,c,d,s⟩ hx
    rw[sourceCells_mem] at hx
    unfold axis at hx
    simp only[Prod.mk.injEq,true_and,and_true,r]
    omega
  · rintro ⟨d,s⟩ hx
    simp only[mem_sigma,mem_range,nn] at hx
    dsimp only[cellLoss]
    omega
 rw[hs,tower _ _ _ (by unfold r;omega),show y-r-(r+1)=y-2*(t-q)-1 by unfold r;omega]
def clear(a w y q t:ℕ):ℤ:=
 let r:=t-q
 if q≤t∧2*r≤w then
  DoubleCut.integrated (w-2*r:ℕ) (a-r:ℕ) (min (w-2*r) r+1:ℕ) -
  drop3 (↑(y-r:ℕ):ℤ)+drop3 (↑(y-2*r-1:ℕ):ℤ) else 0
theorem clear_eq(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)(q t:ℕ):
  clear a w y q t=6*((row ⟨a,w,z,p,a+w-y⟩ DoubleCut.tag q t).card:ℤ):=by
 have hmark (i j c d:ℕ):Finsupp.weight DoubleCut.tag (vec i j c d)=axis c d:=by
  rw[DoubleCut.tag_eq]
  rfl
 have hb:bareRow a w z p DoubleCut.tag q t=DoubleCut.rowC a w z p 2 (2*q) (2*t):=by
  ext x
  simp only[bareRow,DoubleCut.rowC,mem_filter,DoubleCut.mark_eq,ite_true,DoubleCut.tag_eq]
  constructor<;>rintro ⟨h,k⟩<;>exact⟨h,by omega⟩
 have hl: ∑x∈sourceCells w z p axis q t,cellLoss y x≤(bareRow a w z p DoubleCut.tag q t).card:=by
  rw[←removedRow_eq ha hy hmark]
  exact card_le_card (filter_subset ..)
 rw[row_slope_sub ha hy hmark,Nat.cast_sub hl,mul_sub]
 dsimp only[clear]
 split
 next hc=>
  have bare:6*((bareRow a w z p DoubleCut.tag q t).card:ℤ) =
    DoubleCut.integrated (w-2*(t-q):ℕ) (a-(t-q):ℕ) (min (w-2*(t-q)) (t-q)+1:ℕ):=by
   rw[hb,DoubleCut.volume_eq ha (Or.inl rfl)]
   change clearRow a w z p 2 (2*q) (2*t)=_
   rw[two_formula ha (by omega) (by omega) (by omega) (by omega)]
   unfold DoubleCut.choices
   rw[show 2*t-2*q=2*(t-q) by omega,show 2*(t-q)/2=t-q by omega,
    min_eq_right (by omega:t-q≤z)]
  rw[bare,removed hz hp hY hc.1 hc.2]
  ring
 next hc=>
  have he:bareRow a w z p DoubleCut.tag q t=∅ := by
   apply eq_empty_of_forall_notMem
   intro x hx
   simp only[bareRow,mem_filter,Hinge.inside,ord_eq,DoubleCut.tag_eq] at hx
   omega
  rw[he,card_empty] at hl ⊢
  rw[Nat.eq_zero_of_le_zero hl]
  simp
def bounds(w y q i j:ℕ):=
 decide (j≤q∨2*(i-q)>w∨(q≤ i∧2*j≤2*q+w+2 ∧
   (3*j≤3*q+w+3∨w+3*q≤3*i) ∧
   (j≤q+y∨q+y≤ i)∧(2*j≤2*q+y+1∨y+2*q≤2*i+1)))
theorem polyDrop{f:ℕ→ℕ}(hf:LinearOn n f):
  Cubic n (fun k=>drop3 (f k:ℤ)):=by
 have h:=hf.fits
 exact((h.mul (h.add (fixed 1))).mul (h.add (fixed 2))).cubic
theorem series(ha:w≤a)(hc:bounds w y q i j=true):Series (clear a w y q) 1 i j:=by
 intro r hr
 obtain rfl:r=0:=by omega
 let n:=many (j-i) 1 0
 have reach (k:ℕ) (hk:k<n):i+k<j:=by
  have:=(within (by decide:0<1) (by decide:0<1)).mp hk
  omega
 rw[bounds,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨h₁,h₂,h₃,h₄,h₅⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=reach k hk
   simp[clear,show ¬q≤ i+k by omega]
 · refine Cubic.zero fun k hk=> ?_
   simp[clear,show ¬2*(i+k-q)≤w by omega]
 let f:=fun k=>i+k-q
 have hA:LinearOn n (fun k=>w-2*f k):=by
  refine⟨↑(w-2*(i-q)),-2,fun k hk=> ?_⟩
  have:=reach k hk
  dsimp only[f]
  omega
 have hB:LinearOn n (fun k=>a-f k):=by
  refine⟨↑(a-(i-q)),-1,fun k hk=> ?_⟩
  have:=reach k hk
  dsimp only[f]
  omega
 have hC:LinearOn n (fun k=>min (w-2*f k) (f k)+1):=by
  rcases h₃ with h₃|h₃
  · refine⟨↑(i-q+1),1,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  · refine⟨↑(w-2*(i-q)+1),-2,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
 have hD:LinearOn n (fun k=>y-f k):=by
  rcases h₄ with h₄|h₄
  · refine⟨↑(y-(i-q)),-1,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 have hE:LinearOn n (fun k=>y-2*f k-1):=by
  rcases h₅ with h₅|h₅
  · refine⟨↑(y-2*(i-q)-1),-2,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 refine((hA.integrate hB hC).sub ((polyDrop hD).sub (polyDrop hE))).congr fun k hk=> ?_
 have:=reach k hk
 simp only[clear,f,Nat.add_zero,one_mul,if_pos (by omega:q≤ i+k∧2*(i+k-q)≤w)]
 ring
def addBreak(x:ℕ):List ℕ→ List ℕ
 | []=>[x]
 | y::ys=>if x≤y then x::y::ys else y::addBreak x ys
def sorted:List ℕ→ List ℕ
 | []=>[]
 | x::xs=>addBreak x (sorted xs)
def edges(w y q:ℕ):=[q,q+w/3+1,q+w/2+1,q+y,q+(y+1)/2]
def plan(a w b y g:ℕ):RowPlan where
 eval:=fun t=>clear a w y 0 t-clear (a-b) (w-6) (y+g-6) 2 t
 stride:=1
 valid:=fun i j=>bounds w y 0 i j && bounds (w-6) (y+g-6) 2 i j
 breaks:=sorted (edges w y 0 ++ edges (w-6) (y+g-6) 2)
theorem sound{z' p':ℕ}
  (ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)
  (ha':w-6≤a-b)(hy':y+g-6≤a-b-(w-6))(hY':2*(y+g-6)≤w-6)
  (hz':w-6≤z')(hp':w-6≤p')
  (h:∀t,(row ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ DoubleCut.tag 2 t).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ DoubleCut.tag 0 t).card):
  (plan a w b y g).Sound
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ DoubleCut.tag 2):=by
 refine⟨Nat.succ_pos 0,?_,?_⟩
 · intro t
   simp only[plan,increment,Nat.cast_sub (h t),clear_eq ha hy hY hz hp,
    clear_eq ha' hy' hY' hz' hp',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(series ha hj.1).sub (series ha' hj.2)
end Aster71.SlopeTrim.PairOrder
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim
open Contact Bevel Banner MvPolynomial Finset Module Swell
open Layers Raw Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable{a b w z p q r i j t l y g s L₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] L}{H:MvPolynomial (Fin 4) E}
theorem widen_tag:
  roof φ l ⟨a,w,w,w,L₀⟩ DoubleCut.tag (t+1)≤DoubleCut.roofC φ l a w w w 2 (2*t+1):=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine DoubleCut.tail_memC.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 apply DoubleCut.strip_memC.mpr
 refine⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,(DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
 rw[DoubleCut.tag_eq] at ht
 rw[DoubleCut.mark_eq,if_pos rfl]
 omega
theorem tag_ord(x:Shape):Finsupp.weight DoubleCut.tag x≤ord x:=by
 rw[DoubleCut.tag_eq,ord_eq]
 omega
namespace Bare
open Swell.PairCalc
def zone(a w z p:ℕ):=w≤a∧w≤2*min p (w/2)+min z (w/3)
instance:Decidable (zone a w z p):=by unfold zone;infer_instance
theorem raw(ha:w≤a)(hL:a+w≤L₀)(z p q t:ℕ):
  whole a w (min z (w/3)) (min p (w/2)) q t =
   12*((row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t).card:ℤ):=by
 have he:row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t =
   bareRow a w (min z (w/3)) (min p (w/2)) Banner.scaleLin q t:=by
  ext x
  simp only[row,FrameBounds.cells,Bevel.tiles,bareRow,mem_filter,Hinge.inside,Bevel.slope_eq,ord_eq]
  constructor
  · rintro ⟨⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩,h₆⟩
    exact⟨⟨h₁,h₂,by omega,by omega⟩,h₆⟩
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₆⟩
    exact⟨⟨⟨h₁,h₂,by omega,by omega⟩,by omega⟩,h₆⟩
 rw[he,paired_bare ha]
 rfl
def plan(a w z p b r:ℕ):RowPlan:=
 let Z₁:=min z (w/3)
 let P₁:=min p (w/2)
 let Z₂:=min (z-1) ((w-6)/3)
 let P₂:=min (p-r) ((w-6)/2)
 { eval:=fun t=>whole a w Z₁ P₁ 0 t-whole (a-b) (w-6) Z₂ P₂ 3 t
   stride:=2
   valid:=fun i j=>gate w Z₁ P₁ 0 i j && gate (w-6) Z₂ P₂ 3 i j
   breaks:=sorted (edges w Z₁ P₁ 0 ++ edges (w-6) Z₂ P₂ 3) }
theorem sound(ha:zone a w z p)(hb:zone (a-b) (w-6) (z-1) (p-r))
  (hs:a-b+(w-6)≤L₀)
  (h:∀t,(row ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t).card ≤
   (row ⟨a,w,z,p,a+w⟩ Banner.scaleLin 0 t).card):
  (plan a w z p b r).Sound
   (fun t=>2*increment ⟨a,w,z,p,a+w⟩ ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t):=by
 refine⟨by change 0<2;decide,?_,?_⟩
 · intro t
   dsimp only[plan]
   rw[raw ha.1 le_rfl,raw hb.1 hs,increment,Nat.cast_mul,Nat.cast_sub (h t)]
   norm_num
   ring
 intro i j hj
 dsimp only[plan] at hj
 rw[Bool.and_eq_true] at hj
 exact(phase ha.1 (by omega) (by omega) ha.2 hj.1).sub (phase hb.1 (by omega) (by omega) hb.2 hj.2)
theorem direct(ha:zone a w z p)(hb:zone (a-b) (w-6) (z-1) (p-r))
  (hw:6≤w)(hd:b≤a)(hg:g≤6)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,z,p,a+w⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=6)(hZ:Clipped.endWeight H=1)
  (hP:Bevel.topPair H=r)(hS:Bevel.topSlope H=b+g)(hT:Banner.widthLin H=3):
  (plan a w z p b r).Sound (fun t=>2*increment ⟨a,w,z,p,a+w⟩
   (FrameBounds.residual ⟨a,w,z,p,a+w⟩ H) Banner.scaleLin (Banner.widthLin H) t):=by
 have hm:=row_order (ω:=Banner.scaleLin) hp hh hf
 change ∀t,(row _ _ (Banner.widthLin H) t).card≤_ at hm
 simp only[FrameBounds.residual,hdg,hind,hZ,hP,hS,hT] at hm ⊢
 exact sound ha hb (by omega) hm
end Bare
namespace PairOrder
theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-6≤a-b)(hy':y+g-6≤a-b-(w-6))(hY':2*(y+g-6)≤w-6)
  (hw:6≤w)(hd:b≤a)(hg:6≤y+g)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=6)(hZ:Clipped.endWeight H=1)
  (hP:Bevel.topPair H=2)(hS:Bevel.topSlope H=b+g):
  (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) DoubleCut.tag (Bevel.topPair H)):=by
 have hm:=row_order (ω:=DoubleCut.tag) hp hh hf
 change ∀t,(row _ _ (Bevel.topPair H) t).card≤_ at hm
 have hs:a+w-y-(b+g)=a-b+(w-6)-(y+g-6):=by omega
 simp only[FrameBounds.residual,hdg,hind,hZ,hP,hS,hs] at hm ⊢
 exact sound ha hy hY le_rfl le_rfl ha' hy' hY' (by omega) (by omega) hm
end PairOrder
end Aster71.SlopeTrim
end
end
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
variable[Fintype ι][CharP k 2130706433]
open Aster71.Bevel
theorem slope_seven(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤topSlope H)
  (hl:7≤b)(hr:b≤13)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 by_cases hb8:8≤b
 · exact slope_four hi hc hp hb hu hs hb8 hr hm d hd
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
 have hdeg:b-1≤x.degree:=by omega
 exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
  (crest_bound hi hc hp hx ht (by omega:x 0< m) _)
end Triple
end Aster71.Contact
end
end TripleFour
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
theorem Trace.spill_seven{χ L₀ L₁ y:ℕ}(τ:Trace ρ fam D S)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:7≤H.totalDegree)
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hg:χ%2=1→ ∃z∈fam.labels,eval (jets z) (toE H)≠0)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hs:topSlope H=L₁∨y≤L₀-L₁)
  (hlin:Raw.index H=6→H.totalDegree≤11→ Clipped.endWeight H≤1:=by omega):
  Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) y μ:=by
 refine⟨?_,by
  intro hχ hb₁
  have hu:Raw.index H=6:=by omega
  have ht:=hlin hu hb₁.le
  have hb':H.totalDegree≤16:=by omega
  have hd:131071≤131071+D.natDegree:=by omega
  by_cases he:Aster71.Contact.Triple.LineEight.summit H%2=0
  · have a:=Aster71.Contact.Triple.LineEight.plusReserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' he hd
    have b:=Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
    simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a
  have a:=Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
  have ho:Aster71.Contact.Triple.LineEight.summit H%2=1:=by omega
  have b:=Aster71.Contact.Triple.LineEight.plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' ho hd
  simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a⟩
 intro M
 have hu:(if χ≤31 then 6 else 7)=Raw.index H:=by split<;>omega
 rw[Bevel.credit,if_pos (by omega:χ<100),Bevel.baseCredit,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),spill]
 try dsimp only
 rw[hu,max_le_iff,max_le_iff,max_le_iff]
 have hv:∀n:ℕ,1≤n→n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
   H.totalDegree+n≤topSlope H:=by
  intro n hn hn'
  split at hn'<;>omega
 generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
 refine⟨?_,?_,?_,?_⟩
 · split
   next h=>
    obtain⟨h₆,h₁⟩:=h
    split_ifs with h₇ h₈ h₉
    · subst M
      exact Aster71.Contact.Triple.LineEight.reserve7 (grid_inj ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    exact Nat.zero_le _
   exact Nat.zero_le _
 · split
   next ht=>
    obtain⟨z,hz,hz'⟩:=hg ht
    obtain⟨J,hc,hs'⟩:=chosen ρ fam hz
    exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (read_zero.mpr he)) M
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=spill_crest (m:=M) (j:=G) (grid_inj ρ) IRSProfile.card_index hp rfl rfl
     (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=slope_seven (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl h.1
     (hv 4 (by decide) h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have:=τ.tight;omega)
    rw[Nat.mul_comm (H.totalDegree-1)]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _
end Aster71.Swell
end
end
end
