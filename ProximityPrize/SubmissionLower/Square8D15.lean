import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.SingleDispatch
import ProximityPrize.SubmissionLower.JetEdgeBand
import ProximityPrize.SubmissionLower.TwinJetAffected
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.JetDispatch
import ProximityPrize.SubmissionLower.PeakHeight7114
import ProximityPrize.SubmissionLower.SquareWindow
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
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
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
open Bevel.Tilt Bevel.Tilt.Four
open Deck
theorem JetTrace.n5Ax{gap:ℕ}(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hpair:Bevel.topPair H=r)(hr₃:r≤3)(hs:topSlope H=H.totalDegree+j)
  (hm:MidMeans ρ fam E H (data14 H r 2 gap 0))
  (hc:sheet.witnessCheck (data14 H r 2 gap 0) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):Widespread ρ fam E H:=by
 let f:=data14 H r 2 gap 0

 intro L hL' hAL φ hφ hff
 change sheet.witnessCheck f j x=true at hc
 rw[Aster71.Step14.Sheet.witnessCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨htest,hu₇,hzero⟩,hwin'⟩:=hc
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.doubleQuad_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (fun _=>ht) (fun _=>hpair) (by intro h;cases h) (by intro h;cases h)
  (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) hμ
 have hpay:=Bevel.Window.tallLicensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have hw:Banner.width (toE H)=6∨Banner.width (toE H)=7∧f.u=7∧f.r=3:=by
  have hw:=quadWidth14 (E:=E) ht hu (hpair.le.trans hr₃)
  rw[hpair] at hw
  exact hw
 have ht₄:=fourth14 ht hu

 simp only[Aster71.Step14.Sheet.witnessTest,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hZones,hpage⟩,h6⟩,h7⟩:=htest
 have hcost:sheet.quadPrice f sheet.fast 5 (Banner.width (toE H))=true:=by
  rcases hw with hw₆|⟨hw₇,hu₇',hr⟩
  · rw[hw₆]
    exact h6
  rw[hw₇]
  rw[if_pos hr] at h7
  exact h7
 obtain⟨page,hchain,ha₀,h18,hw₀⟩:=QuotaAffine.page_basic hpage
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hpos:0<Banner.width (toE H):=by clear * - hw;omega
 let N:=sheet.fast
 let v:ℕ:=5
 let A:FourthMotion.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.R⟩
 have hA:A.allows (toE H):=by
  unfold FourthMotion.FrameBounds.allows
  dsimp only[A]
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄]
  exact⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
 have charge: ∑t∈range (sheet.w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
   (Banner.width (toE H)) t*N.cost v (Banner.width (toE H)) t≤ sheet.c:=by
  have ho:=FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
  change ∀t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card≤_ at ho
  simp only[FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
   SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄] at ho ⊢
  exact Nodes.bound (FourthMotion.sound hZones.1 hZones.2 ho) hpos hcost
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.Tilt.Four.interpolateSliding hh.toAtom τ.positive ht hpair ht₄ hs.le (Or.inl hs)
  (bdr:=N.cost v (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]

 rw[hoff] at hy
 have small:Banner.width (toE H)*n/12≤Raw.index H*sheet.w/(6*Affine.stride (Affine.lane f.lane)):=by
  rw[Affine.laneStride]
  have hx:=Nat.mul_le_mul hq hn
  clear * - hx
  omega
 obtain⟨s,t,hs',hl',ht',he'⟩:=QuotaAffine.checked_march page.positive small hchain

 have hs'₀:Banner.width (toE H)*n<12*(s+1):=by
  rw[Nat.mul_comm 12]
  exact(Nat.div_lt_iff_lt_mul (by decide:0<12)).mp (Nat.lt_succ_of_le hs')
 obtain⟨c,hc,hc',hb⟩:=rejectAffected (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band
  (hh.short) hh.mixed hφ hff ρ h₀ (FourthMotion.ordinary hroof)
  page (r:=N.cost v (Banner.width (toE H)) n) ⟨s,t,hs'₀,hl',ht',he'⟩ τ.tight hstep
  (fun z hz i j h₁ h₂=>τ.upperSevenFurther hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
 exact⟨table,y,sheet.a,sheet.w,sheet.l,n,c,h₀,FourthMotion.ordinary hroof,page.large,
  page.labels,page.bound,page.small,hn,hc,hc',ha₀,h18,hw₀,hb⟩

end Aster71.Swell
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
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
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
inductive WitnessReady14(b u r t g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.WitnessCovered ⟨b,u,r,t,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.WitnessCovered ⟨b,u,r,t,1,0⟩ g i j) (h₂:Aster71.Step14.WitnessCovered ⟨b,u,r,t,2,0⟩ g i j)
 | both (ht:t=1) (hb:b≤13) (h₁:Aster71.Step14.WitnessCovered ⟨b,u,r,t,1,1⟩ g i j) (h₂:Aster71.Step14.WitnessCovered ⟨b,u,r,t,1,2⟩ g i j)
  (h₃:Aster71.Step14.WitnessCovered ⟨b,u,r,t,2,1⟩ g i j)(h₄:Aster71.Step14.WitnessCovered ⟨b,u,r,t,2,2⟩ g i j)

theorem WitnessReady14.get(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (h:WitnessReady14 H.totalDegree (Raw.index H) r t v i j):
  ∃gap parity:ℕ,MidMeans ρ fam E H (data14 H r t gap parity) ∧
   (parity=1→H.totalDegree≤13∧summit H%2=0) ∧
   (parity=2→H.totalDegree≤13∧summit H%2=1) ∧
   (t=2→parity=0) ∧
   Aster71.Step14.WitnessCovered (data14 H r t gap parity) v i j:=by
 have hsplit:∃gap:ℕ,(gap=1∨gap=2)∧ ∀p,MidMeans ρ fam E H (data14 H r t gap p):=by
  by_cases hg:twoSpare14 ρ fam E H
  · exact⟨1,Or.inl rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised,fun _=>hg⟩⟩
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  exact⟨2,Or.inr rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv,fun h=>by cases h⟩⟩
 obtain⟨gap,hg,hm⟩:=hsplit
 cases h with
 | fixed h=>exact⟨0,0,MidMeans.standard hh rfl,by omega,by omega,by omega,h⟩
 | pair h₁ h₂=>
  refine⟨gap,0,hm 0,by omega,by omega,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₁
  exact h₂
 | both ht hb h₁ h₂ h₃ h₄=>
  by_cases he:summit H%2=0
  · refine⟨gap,1,hm 1,fun _=>⟨hb,he⟩,by omega,by omega,?_⟩
    rcases hg with rfl|rfl
    · exact h₁
    exact h₃
  refine⟨gap,2,hm 2,by omega,fun _=>⟨hb,by omega⟩,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₂
  exact h₄

theorem JetTrace.n4Ol(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:WitnessReady14 H.totalDegree (Raw.index H) (Bevel.topPair H) 2 v i j):Widespread ρ fam E H:=by
 obtain⟨gap,p,hm,_,_,hp,hc⟩:=hc.get g hh
 obtain rfl:=hp rfl
 obtain⟨sheet,x,h₁,h₂,hc⟩:=hc _ hl hr
 exact τ.n5Ax g hh hd hgate hu ht rfl (pairHigh14 hu) hs hm hc h₁ h₂

end Aster71.Swell
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
def RemainingJet(f:Family)(H:Form baseK):Prop:=
 H.totalDegree≤17∧Raw.index H≤7∧Clipped.endWeight H=2 ∧
 Widespread embedK f extK H

end Peak7114Low
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Swell Biv Contact Banner
variable{a b c d e g h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ localY₀ localY₁ X₀ g₀ g₁ g₂ i' M:ℕ}
theorem allowed_ceiling(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤1091):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem GoodB.ceiling67(hm:M≤1091)(hs:allowed 131071 j m e)
  (hi:i=131071*b∨(131071+M)*b≤ i)(hj:max i ((131071+M)*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M)
  (hh:h≤M)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=allowed_ceiling hs (hh₀.trans hr) (hh.trans hm)
 have hy:=allowed_ceiling hs le_rfl (hh.trans hm)
 have hA:=GoodB.linear hp (limited_line hh hq hi) hq
  (allowed_ceiling hs (hl.trans hr) Dp) hx
  (allowed_ceiling hs hj hm) h₀ h₁
 have hB:=GoodB.linear hp (OnLine.fixed p q j) hq
  (allowed_ceiling hs le_rfl Dp) hy
  (allowed_ceiling hs le_rfl hm) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (allowed_ceiling hs hr (hh.trans hm)) hy hA hB

def Ticket.ceiling67(M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ)(x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨(131071+M)*b≤ i)∧max i ((131071+M)*b)≤j ∧
  e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M &&
  ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.n0uF (x:Ticket) (hM₀:M≤1091) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.ceiling67 M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hh:h≤M) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L) :
  FundsB b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,localY₀⟩
 simp only [ceiling67,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain ⟨hM,hF⟩:=ready_sound hA
 obtain ⟨hN,hG⟩:=ready_sound hB
 obtain ⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
  unfold limitAt
  omega
 exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h => congrArg (b+·) (by omega:g=g₁)),he,allowed_ceiling ha hr (hh.trans hM₀),
  ticketMeter_sound hm,hL,hL₀,hL₁,hw,
  GoodB.ceiling67 hM₀ ha hi hj (corner_soundB hM hN hF hG h₀)
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
   (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def n0av(M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,M≤1091→h≤M→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c g L h

def n2rM(M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.ceiling67 M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   n2rM M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem n2rK{xs:List Ticket}
  (hx:n2rM M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  n0av M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[n2rM,decide_eq_true_eq] at hx
  intro h L g hM hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[n2rM,Bool.and_eq_true] at hx
  intro h L g hM hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.n0uF hM hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hM hh hd (by omega) hr hg hk

theorem n0av.join(h₀:n0av M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:n0av M b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  n0av M b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hM hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hM hh hd hl he hg hk
 exact h₁ h L g hM hh hd he hr hg hk

end Aster71.Bevel
end
noncomputable section
namespace Aster71.Swell
section
open Finset Banner Bevel Aster71.Step14
open scoped Classical
variable{a b c d e i j l q u w:ℕ}{N:Nodes}
/-- A single quota page covers every jet width between three and the index.
The row cost divides by twelve, retaining the exceptional labels in BadLedger. -/
def n0ai(b u a w l e c:ℕ):=
 ∃N:Nodes,QuotaAffine.pageMix (Affine.lane 31) b u a w l e N.origin N.rest=true ∧
  ∀q,3≤q→ q≤u →
   ∑t∈range (w+1),Banner.increment a w b u q t*N.cost 5 q t≤c

theorem page67(h:QuotaAffine.pageMix (Affine.lane 31) b u a w l e N.origin N.rest=true)
  (hb:b≤a)(hu:u≤w)(hd:u≤3*b)
  (hc:∀q,3≤q→ q≤u→N.test (ordinaryPlan a w b u q) w 5 q c=true):
  n0ai b u a w l e c:=by
 have ha:=(QuotaAffine.page_basic h).1
 refine⟨N,h,fun q hq hk=> ?_⟩
 refine Nodes.bound (ordinaryPlan_sound ha.large ha.residual hb hu hk ?_) (by omega) (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h₀|h₀|h₀
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩

def n0ak(b u i j:ℕ):=
 ∃a w l d c,n0ai b u a w l d c ∧
  Bevel.n0av 1091 b u a w w w u u l d c i j 0 u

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
open Clipped Bevel Aster71.Step14 Deck
theorem JetTrace.ceiling_widespread(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hp:n0ak H.totalDegree (Raw.index H) i j)
  (hi:i≤altitude (131071+D.natDegree) H)
  (hj:altitude (131071+D.natDegree) H<j):Widespread ρ fam E H:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 obtain⟨a,w,l,d₀,c,⟨N,hpage,parts⟩,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) le_rfl τ.tight
   (altitude_degree d hh.prime.ne_zero) hi hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have charge:=parts _ (Plane.partial_width hh.full.derivative) hq
 obtain⟨page,hchain,ha₀,h18,hw₀⟩:=QuotaAffine.page_basic hpage
 obtain⟨table⟩:=g.table
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 intro L hL hAL φ hφ hff
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=N.cost 5 (Banner.width (toE H))) (π:=S.swap l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF charge
 have small:Banner.width (toE H)*n/12≤Raw.index H*w/(6*Affine.stride (Affine.lane 31)):=by
  rw[Affine.laneStride]
  have hx:=Nat.mul_le_mul hq hn
  clear * - hx
  omega
 obtain⟨s,t,hs',hl',ht',he'⟩:=QuotaAffine.checked_march page.positive small hchain
 have hs'₀:Banner.width (toE H)*n<12*(s+1):=by
  rw[Nat.mul_comm 12]
  exact(Nat.div_lt_iff_lt_mul (by decide:0<12)).mp (Nat.lt_succ_of_le hs')
 have hcash:mid_cost (Affine.budget (Affine.lane 31) H.totalDegree (Raw.index H)) <
   (hits fam jets H).card:=by
  simpa[Affine.lane,Affine.budget] using hh.raised
 obtain⟨k,hk,hk',hb⟩:=rejectAffected (χ:=31) hh.full table hh.raised hgate hcash hh.band
  hh.short hh.mixed hφ hff ρ h₀ hroof page
  (r:=N.cost 5 (Banner.width (toE H)) n) ⟨s,t,hs'₀,hl',ht',he'⟩ τ.tight he
  (fun z hz i j h₁ h₂=>τ.upperSevenFurther hh hu hμ hφ hallow hy hz h₁ h₂)
 exact⟨table,y,a,w,l,n,k,h₀,hroof,page.large,page.labels,page.bound,page.small,
  hn,hk,hk',ha₀,h18,hw₀,hb⟩

theorem Widespread.no_mixed(hw:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H)
  (ht:Clipped.endWeight H≤1):pderiv 2 (pderiv 3 (toE H))=0:=by
 by_contra hm
 obtain⟨L,hL,hAL,φ,hφ,hff⟩:=field hh.full.prime
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 obtain⟨table,η,hη,hbad⟩:=hw.singlyRuled hh L φ hφ hff
 have hsep:φ (pderiv 3 (toE H))≠0:=fun he=>
  partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 exact hbad (Plane.linear_multiplicity hφ hff hsep hη ((Clipped.base_top _).le.trans ht) hm)
end
section
open Bevel Aster71.Step14
private def n5k6:Nodes:=⟨24321215,[⟨4154,24321215⟩,⟨9955,24738838⟩,⟨19462,33250000⟩,⟨31160,45139457⟩,⟨62321,78382249⟩]⟩
private theorem n5k7:n0ai 2 6 153000 62321 747720 1030 6523351770251195657662:=by
 refine page67 (N:=n5k6) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5k5:n0av 1091 2 6 153000 62321 62321 62321 6 6 747720 1030 6523351770251195657662 1391000 1426441 0 6:=
 n2rK (xs:=[⟨120989,1030,1426440,10857225974813661215,0⟩]) Kq
theorem up6b2:n0ak 2 6 1391000 1426441:=
 ⟨_,_,_,_,_,n5k7,n5k5⟩
private def n5k9:Nodes:=⟨12282646,[⟨4256,12282646⟩,⟨10199,14748678⟩,⟨19940,23792637⟩,⟨31925,36133951⟩,⟨63851,70524121⟩]⟩
private theorem n5la:n0ai 3 6 153000 63851 766080 2280 4330066680706126515669:=by
 refine page67 (N:=n5k9) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5k8:n0av 1091 3 6 153000 63851 63851 63851 6 6 766080 2280 4330066680706126515669 1570000 1604746 0 6:=
 n2rK (xs:=[⟨133369,2280,1586670,12001118543280742358,0⟩,⟨133601,2280,1604745,12050403813968210812,0⟩]) Kq
theorem up6b3:n0ak 3 6 1570000 1604746:=
 ⟨_,_,_,_,_,n5la,n5k8⟩
private def n5lc:Nodes:=⟨12459849,[⟨4365,12459849⟩,⟨10460,15033250⟩,⟨20450,24344343⟩,⟨32741,37020313⟩,⟨65482,72558801⟩]⟩
private theorem n5ld:n0ai 4 6 153000 65482 785700 1801 4783190311254469646948:=by
 refine page67 (N:=n5lc) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lb:n0av 1091 4 6 153000 65482 65482 65482 6 6 785700 1801 4783190311254469646948 1650000 1783051 0 6:=
 n2rK (xs:=[⟨139677,2842,1659349,12891659866149114099,0⟩,⟨139865,2845,1669328,12927790965926457616,0⟩,⟨140034,2845,1679916,12966106068634826205,0⟩,⟨140231,2847,1691037,13006478976814633779,0⟩,⟨140434,2849,1702517,13048276562184406635,0⟩,⟨140660,2853,1714184,13090884710369404018,0⟩,⟨140867,2855,1725874,13133659839653536142,0⟩,⟨141072,2857,1737423,13176074741090787396,0⟩,⟨130704,1801,1757363,13220169302767198260,0⟩,⟨130964,1801,1783050,13279978691603906615,0⟩]) Kq
theorem up6b4:n0ak 4 6 1650000 1783051:=
 ⟨_,_,_,_,_,n5ld,n5lb⟩
private def n5lg:Nodes:=⟨15722166,[⟨5821,15722166⟩,⟨11569,17515831⟩,⟨20989,25892387⟩,⟨32579,37533666⟩,⟨65158,72802500⟩]⟩
private theorem n5lh:n0ai 5 6 153000 65158 1047912 1811 5464170142559666548500:=by
 refine page67 (N:=n5lg) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5le:n0av 1091 5 6 153000 65158 65158 65158 6 6 1047912 1811 5464170142559666548500 1750000 1890082 0 6:=
 n2rK (xs:=[⟨140034,2723,1757318,13117079525872062440,0⟩,⟨140188,2725,1766067,13147674583185865556,0⟩,⟨140366,2727,1776372,13183788328618287562,0⟩,⟨140579,2730,1788276,13225668822159815539,0⟩,⟨140817,2733,1801783,13273338919275275033,0⟩,⟨141050,2733,1816979,13327003714703963337,0⟩,⟨141338,2736,1833698,13386346824605738169,0⟩,⟨141658,2740,1851769,13450702465776666120,0⟩,⟨141981,2743,1870682,13518462233843520805,0⟩,⟨142323,2747,1890081,13588239479844398385,0⟩]) Kq
private theorem n5lf:n0av 1091 5 6 153000 65158 65158 65158 6 6 1047912 1811 5464170142559666548500 1890082 1961356 0 6:=
 n2rK (xs:=[⟨142665,2751,1909423,13658203178575768295,0⟩,⟨142912,2747,1928298,13726593187880349977,0⟩,⟨132878,1811,1961355,13788321395212489897,0⟩]) Kq
theorem up6b5:n0ak 5 6 1750000 1961356:=
 ⟨_,_,_,_,_,n5lh,(n5le.join n5lf)⟩
private def n5lk:Nodes:=⟨14442217,[⟨5289,14442217⟩,⟨11240,16601511⟩,⟨20993,25467147⟩,⟨32992,37671069⟩,⟨65985,73497270⟩]⟩
private theorem n5ll:n0ai 6 6 153000 65985 952101 1748 5562451455839553482476:=by
 refine page67 (N:=n5lk) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5li:n0av 1091 6 6 153000 65985 65985 65985 6 6 952101 1748 5562451455839553482476 1770000 1915487 0 6:=
 n2rK (xs:=[⟨140604,2748,1777926,13528743279752679514,0⟩,⟨140770,2750,1787359,13563010823890150770,0⟩,⟨140971,2753,1798374,13603193421020082049,0⟩,⟨141189,2755,1811138,13649784215470548972,0⟩,⟨141443,2758,1825533,13702574939032672932,0⟩,⟨141691,2758,1841560,13761419691947113685,0⟩,⟨142005,2762,1859089,13826043777676477818,0⟩,⟨142323,2765,1877521,13894397334337439637,0⟩,⟨142661,2769,1896498,13965058457156113683,0⟩,⟨143000,2773,1915486,14036132399405013770,0⟩]) Kq
private theorem n5lj:n0av 1091 6 6 153000 65985 65985 65985 6 6 952101 1748 5562451455839553482476 1915487 2139661 0 6:=
 n2rK (xs:=[⟨142035,2659,1934916,14105864809310078832,0⟩,⟨142425,2663,1958043,14189565014759268186,0⟩,⟨142882,2668,1984817,14287068794102492910,0⟩,⟨143396,2674,2014520,14396052081879864358,0⟩,⟨143944,2680,2046352,14513682227704382028,0⟩,⟨144509,2686,2079170,14635867186331146828,0⟩,⟨145002,2686,2111884,14758179489044398181,0⟩,⟨133917,1748,2139660,14800818534727058801,0⟩]) Kq
theorem up6b6:n0ak 6 6 1770000 2139661:=
 ⟨_,_,_,_,_,n5ll,(n5li.join n5lj)⟩
private def n5lo:Nodes:=⟨11844339,[⟨5074,11844339⟩,⟨11110,14881161⟩,⟨21003,24474932⟩,⟨33174,37197891⟩,⟨66349,73180864⟩]⟩
private theorem n5lp:n0ai 7 6 153000 66349 913390 1974 5272271290495237806830:=by
 refine page67 (N:=n5lo) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lm:n0av 1091 7 6 153000 66349 66349 66349 6 6 913390 1974 5272271290495237806830 1810000 2003139 0 6:=
 n2rK (xs:=[⟨141461,2764,1822677,13846621079723538208,0⟩,⟨141686,2764,1837186,13900610609673393295,0⟩,⟨141988,2769,1853225,13960661831613652446,0⟩,⟨142257,2769,1870540,14025634576749895551,0⟩,⟨142573,2772,1888784,14094408375648500457,0⟩,⟨142919,2777,1907508,14165276383592444765,0⟩,⟨143185,2775,1926002,14235562847679628781,0⟩,⟨142302,2666,1947614,14312908100166636466,0⟩,⟨142733,2670,1973398,14407978008024502922,0⟩,⟨143236,2675,2003138,14518271275191657506,0⟩]) Kq
private theorem n5ln:n0av 1091 7 6 153000 66349 66349 66349 6 6 913390 1974 5272271290495237806830 2003139 2317966 0 6:=
 n2rK (xs:=[⟨143786,2680,2035893,14640674908048167113,0⟩,⟨144379,2686,2070592,14771289128185489289,0⟩,⟨144979,2692,2105600,14904144041831095947,0⟩,⟨144324,2592,2143584,15041783891263876454,0⟩,⟨145039,2599,2186720,15201779301748684036,0⟩,⟨145819,2607,2233194,15375974197677707302,0⟩,⟨146619,2615,2280748,15556076659939096046,0⟩,⟨138663,1974,2317965,15653845270781954896,0⟩]) Kq
theorem up6b7:n0ak 7 6 1810000 2317966:=
 ⟨_,_,_,_,_,n5lp,(n5lm.join n5ln)⟩
private def n5ls:Nodes:=⟨13093333,[⟨5193,13093333⟩,⟨11277,15762837⟩,⟨21247,25170915⟩,⟨33515,37856150⟩,⟨67031,74408413⟩]⟩
private theorem n5lt:n0ai 8 6 153000 67031 934830 1600 5850799501503845955203:=by
 refine page67 (N:=n5ls) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lq:n0av 1091 8 6 153000 67031 67031 67031 6 6 934830 1600 5850799501503845955203 1890000 2122124 0 6:=
 n2rK (xs:=[⟨142996,2791,1902670,14445447035405750289,0⟩,⟨143219,2793,1915506,14495504334919185447,0⟩,⟨142176,2680,1928866,14545386811864125722,0⟩,⟨142434,2680,1946024,14609921184603234039,0⟩,⟨142834,2687,1967367,14690713094648071987,0⟩,⟨143257,2690,1993149,14788610634094698249,0⟩,⟨143723,2692,2022488,14900954743603016581,0⟩,⟨144268,2697,2054670,15024961734126934954,0⟩,⟨144850,2703,2088384,15155824136806486809,0⟩,⟨144218,2609,2122123,15283545741339486553,0⟩]) Kq
private theorem n5lr:n0av 1091 8 6 153000 67031 67031 67031 6 6 934830 1600 5850799501503845955203 2122124 2496271 0 6:=
 n2rK (xs:=[⟨144808,2609,2162430,15436046738869960028,0⟩,⟨145575,2617,2207916,15610233980304561061,0⟩,⟨146287,2617,2256408,15797360413022194958,0⟩,⟨147112,2625,2305408,15988720796777762939,0⟩,⟨146700,2534,2360882,16194354849135786675,0⟩,⟨147707,2545,2421002,16426004021233683591,0⟩,⟨148579,2545,2482071,16663609846247320413,0⟩,⟨148953,2557,2496270,16720075866188837014,0⟩]) Kq
theorem up6b8:n0ak 8 6 1890000 2496271:=
 ⟨_,_,_,_,_,n5lt,(n5lq.join n5lr)⟩
private def n5lw:Nodes:=⟨13751456,[⟨5197,13751456⟩,⟨11407,16305725⟩,⟨21586,25779141⟩,⟨34110,38657858⟩,⟨68221,75542794⟩]⟩
private theorem n5lx:n0ai 9 6 153000 68221 935531 2093 6465949866584755648237:=by
 refine page67 (N:=n5lw) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lu:n0av 1091 9 6 153000 68221 68221 68221 6 6 935531 2093 6465949866584755648237 1950000 2302183 0 6:=
 n2rK (xs:=[⟨143086,2710,1966898,15227661421582352853,0⟩,⟨143459,2714,1988427,15313204492803904264,0⟩,⟨143901,2718,2014417,15417184215596303734,0⟩,⟨144416,2723,2044344,15537635350200558375,0⟩,⟨144975,2728,2077035,15670190984026717673,0⟩,⟨145565,2734,2110839,15808295018766629166,0⟩,⟨144900,2631,2150242,15961115839802243226,0⟩,⟨145704,2640,2197035,16148214626568708123,0⟩,⟨146585,2649,2248691,16357060179388210371,0⟩,⟨147380,2649,2302182,16574918535415580524,0⟩]) Kq
private theorem n5lv:n0av 1091 9 6 153000 68221 68221 68221 6 6 935531 2093 6465949866584755648237 2302183 2674576 0 6:=
 n2rK (xs:=[⟨147065,2559,2362839,16811396825048468266,0⟩,⟨148191,2571,2429655,17081274800749007736,0⟩,⟨149177,2571,2498010,17360069566366147934,0⟩,⟨149105,2491,2574568,17659279799113568045,0⟩,⟨150224,2491,2654633,17984149173591745005,0⟩,⟨150732,2506,2674575,18066958065664397737,0⟩]) Kq
theorem up6b9:n0ak 9 6 1950000 2674576:=
 ⟨_,_,_,_,_,n5lx,(n5lu.join n5lv)⟩
private def n5kC:Nodes:=⟨13558752,[⟨4743,13558752⟩,⟨11107,16135784⟩,⟨21537,25777495⟩,⟨34369,38960803⟩,⟨68738,76159988⟩]⟩
private theorem n5kD:n0ai 10 6 153000 68738 853740 2042 6786956012400678303049:=by
 refine page67 (N:=n5kC) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5kA:n0av 1091 10 6 153000 68738 68738 68738 6 6 853740 2042 6786956012400678303049 1990000 2371549 0 6:=
 n2rK (xs:=[⟨143908,2726,2008875,15637434074248549223,0⟩,⟨144290,2729,2031565,15730439304928574345,0⟩,⟨144739,2733,2057807,15838526639381485210,0⟩,⟨145226,2737,2086446,15957221558187217805,0⟩,⟨145743,2742,2116163,16081185947821392282,0⟩,⟨145032,2637,2154216,16230645367124360863,0⟩,⟨145826,2645,2201065,16421511388882803233,0⟩,⟨146726,2654,2253886,16639336096376113134,0⟩,⟨147654,2663,2308224,16866285444400239750,0⟩,⟨147230,2562,2371548,17116969550791623013,0⟩]) Kq
private theorem n5kB:n0av 1091 10 6 153000 68738 68738 68738 6 6 853740 2042 6786956012400678303049 2371549 2852881 0 6:=
 n2rK (xs:=[⟨148412,2574,2442123,17407946339433872772,0⟩,⟨148294,2493,2514536,17701423848716341712,0⟩,⟨149554,2500,2597196,18039390424884789419,0⟩,⟨150859,2507,2682594,18395106483281795474,0⟩,⟨151045,2436,2775734,18769354210991528621,0⟩,⟨152100,2436,2852880,19088915556129582721,0⟩]) Kq
theorem up6b10:n0ak 10 6 1990000 2852881:=
 ⟨_,_,_,_,_,n5kD,(n5kA.join n5kB)⟩
private def n5kG:Nodes:=⟨16058839,[⟨5851,16058839⟩,⟨12015,18090821⟩,⟨22118,27131629⟩,⟨34548,39671309⟩,⟨69096,76933094⟩]⟩
private theorem n5kH:n0ai 11 6 153000 69096 1053204 2107 7636584352687346233330:=by
 refine page67 (N:=n5kG) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5kE:n0av 1091 11 6 153000 69096 69096 69096 6 6 1053204 2107 7636584352687346233330 2050000 2472555 0 6:=
 n2rK (xs:=[⟨145001,2741,2068750,16057350947864082158,0⟩,⟨145339,2743,2089171,16143331766480918476,0⟩,⟨145704,2746,2110530,16233634797232183148,0⟩,⟨144867,2641,2139797,16350060334054482966,0⟩,⟨145525,2648,2178308,16508622191508239953,0⟩,⟨146318,2656,2224823,16702045874942115457,0⟩,⟨147087,2656,2276429,16918185252103980300,0⟩,⟨146707,2565,2332429,17146142968203001058,0⟩,⟨147828,2576,2399835,17425479732569185715,0⟩,⟨148879,2576,2472554,17730482487788934381,0⟩]) Kq
private theorem n5kF:n0av 1091 11 6 153000 69096 69096 69096 6 6 1053204 2107 7636584352687346233330 2472555 3031186 0 6:=
 n2rK (xs:=[⟨148897,2498,2552488,18056060590898983673,0⟩,⟨150352,2513,2640172,18423990040579383002,0⟩,⟨150341,2428,2733407,18804179888609292143,0⟩,⟨151997,2446,2833620,19225811835422726192,0⟩,⟨152110,2365,2940762,19662308148157645483,0⟩,⟨153310,2365,3031185,20042075294719653145,0⟩]) Kq
theorem up6b11:n0ak 11 6 2050000 3031186:=
 ⟨_,_,_,_,_,n5kH,(n5kE.join n5kF)⟩
private def n5kK:Nodes:=⟨13519138,[⟨4649,13519138⟩,⟨11141,16178865⟩,⟨21782,26030380⟩,⟨34873,39496176⟩,⟨69746,77449224⟩]⟩
private theorem n5kL:n0ai 12 6 153000 69746 836820 1766 7474533819848370316296:=by
 refine page67 (N:=n5kK) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5kI:n0av 1091 12 6 153000 69746 69746 69746 6 6 836820 1766 7474533819848370316296 2120000 2808685 0 6:=
 n2rK (xs:=[⟨145071,2648,2147798,16706244767252730654,0⟩,⟨145790,2660,2186077,16868335640819593130,0⟩,⟨146508,2660,2234188,17073004221150133057,0⟩,⟨147423,2668,2288477,17306960761727746825,0⟩,⟨147125,2576,2351244,17567588915181973611,0⟩,⟨148401,2589,2427050,17891124463271879841,0⟩,⟨149564,2589,2507115,18237072485040273489,0⟩,⟨149752,2510,2600829,18626085242983144155,0⟩,⟨151408,2528,2698736,19051840220810641473,0⟩,⟨151606,2443,2808684,19508501882919603223,0⟩]) Kq
private theorem n5kJ:n0av 1091 12 6 153000 69746 69746 69746 6 6 836820 1766 7474533819848370316296 2808685 3209491 0 6:=
 n2rK (xs:=[⟨151843,2363,2923207,19989792406823073157,0⟩,⟨153819,2383,3046077,20520527629709740135,0⟩,⟨154248,2310,3176888,21068768949010369799,0⟩,⟨154671,2310,3209490,21210056065557205982,0⟩]) Kq
theorem up6b12:n0ak 12 6 2120000 3209491:=
 ⟨_,_,_,_,_,n5kL,(n5kI.join n5kJ)⟩
private def n5kO:Nodes:=⟨14232709,[⟨4711,14232709⟩,⟨11289,16762178⟩,⟨22070,26601722⟩,⟨35334,40167285⟩,⟨70669,78628920⟩]⟩
private theorem n5kP:n0ai 13 6 153000 70669 847980 1776 8156036531466912833202:=by
 refine page67 (N:=n5kO) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5kM:n0av 1091 13 6 153000 70669 70669 70669 6 6 847980 1776 8156036531466912833202 2160000 3008685 0 6:=
 n2rK (xs:=[⟨146071,2672,2194845,17376116080017158584,0⟩,⟨146839,2678,2240939,17579819483304986976,0⟩,⟨147733,2685,2294322,17818252163463681152,0⟩,⟨147474,2592,2360494,18102121040678999302,0⟩,⟨148856,2605,2443041,18467363299462006488,0⟩,⟨148797,2512,2531014,18848722412076400894,0⟩,⟨150548,2529,2637093,19318091425820074694,0⟩,⟨150819,2444,2750177,19808928658119435809,0⟩,⟨152863,2465,2874146,20363877386099677117,0⟩,⟨153404,2388,3008684,20947071148475468698,0⟩]) Kq
private theorem n5kN:n0av 1091 13 6 153000 70669 70669 70669 6 6 847980 1776 8156036531466912833202 3008685 3387796 0 6:=
 n2rK (xs:=[⟨153970,2314,3149962,21562496387118399252,0⟩,⟨155054,2269,3298489,22215270069322657873,0⟩,⟨156191,2269,3387795,22610493170405718461,0⟩]) Kq
theorem up6b13:n0ak 13 6 2160000 3387796:=
 ⟨_,_,_,_,_,n5kP,(n5kM.join n5kN)⟩
private def n5kS:Nodes:=⟨15730761,[⟨4785,15730761⟩,⟨11296,17812724⟩,⟨21966,27161720⟩,⟨35095,40356451⟩,⟨70190,78393914⟩]⟩
private theorem n5kT:n0ai 14 6 153000 70190 861398 1911 8653964591390336902001:=by
 refine page67 (N:=n5kS) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5kQ:n0av 1091 14 6 153000 70190 70190 70190 6 6 861398 1911 8653964591390336902001 2230000 3146865 0 6:=
 n2rK (xs:=[⟨147064,2665,2267194,17451524006278515508,0⟩,⟨147750,2670,2308656,17634161769145294730,0⟩,⟨147436,2578,2370988,17895002692610878092,0⟩,⟨148747,2590,2450007,18239119905746504122,0⟩,⟨148668,2499,2535272,18601911287655352756,0⟩,⟨150371,2515,2639538,19055590764791462468,0⟩,⟨150643,2432,2751129,19531343943215662342,0⟩,⟨152646,2452,2873909,20071457166775716644,0⟩,⟨153160,2375,3007148,20638864189647903223,0⟩,⟨153732,2303,3146864,21236939521710379869,0⟩]) Kq
private theorem n5kR:n0av 1091 14 6 153000 70190 70190 70190 6 6 861398 1911 8653964591390336902001 3146865 3566101 0 6:=
 n2rK (xs:=[⟨154779,2258,3293132,21868756824736389819,0⟩,⟨156734,2258,3447442,22544579268069530416,0⟩,⟨157002,2197,3566100,23047724027622171883,0⟩]) Kq
theorem up6b14:n0ak 14 6 2230000 3566101:=
 ⟨_,_,_,_,_,n5kT,(n5kQ.join n5kR)⟩
private def n5kW:Nodes:=⟨17776852,[⟨4801,17776852⟩,⟨11504,19516418⟩,⟨22491,28679933⟩,⟨36009,41982005⟩,⟨72018,80910490⟩]⟩
private theorem n5kX:n0ai 15 6 153000 72018 864180 2004 10171123299054782597449:=by
 refine page67 (N:=n5kW) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5kU:n0av 1091 15 6 153000 72018 72018 72018 6 6 864180 2004 10171123299054782597449 2300000 3601186 0 6:=
 n2rK (xs:=[⟨147443,2601,2350142,18795138135514448056,0⟩,⟨148724,2612,2427462,19152986056701582001,0⟩,⟨150238,2624,2518989,19584179611184794771,0⟩,⟨150856,2553,2633474,20105977115379617471,0⟩,⟨151405,2471,2761996,20691935576299015917,0⟩,⟨153397,2471,2905679,21365111431076317415,0⟩,⟨154287,2397,3062980,22084254482388568725,0⟩,⟨155818,2357,3231510,22865145500958772174,0⟩,⟨156954,2293,3411280,23690627648204222638,0⟩,⟨158190,2234,3601185,24564576849600867672,0⟩]) Kq
private theorem n5kV:n0av 1091 15 6 153000 72018 72018 72018 6 6 864180 2004 10171123299054782597449 3601186 3744406 0 6:=
 n2rK (xs:=[⟨159986,2234,3744405,25247187689947163993,0⟩]) Kq
theorem up6b15:n0ak 15 6 2300000 3744406:=
 ⟨_,_,_,_,_,n5kX,(n5kU.join n5kV)⟩
private def n5k0:Nodes:=⟨17717086,[⟨4791,17717086⟩,⟨11480,19457880⟩,⟨22445,28608931⟩,⟨35934,41886365⟩,⟨71869,80878186⟩]⟩
private theorem n5k1:n0ai 16 6 153000 71869 862380 1886 10362588977540507932884:=by
 refine page67 (N:=n5k0) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5kY:n0av 1091 16 6 153000 71869 71869 71869 6 6 862380 1886 10362588977540507932884 2340000 3840358 0 6:=
 n2rK (xs:=[⟨148343,2606,2407150,18981032986878224284,0⟩,⟨149869,2619,2498824,19409196830425657966,0⟩,⟨150347,2533,2618868,19951108502709498544,0⟩,⟨150946,2452,2750445,20549601963754894264,0⟩,⟨153454,2476,2903874,21268728710072490196,0⟩,⟨154502,2403,3071218,22031173957143300980,0⟩,⟨155690,2337,3249851,22847652176621319585,0⟩,⟨156905,2273,3437914,23708320424548859308,0⟩,⟨158263,2217,3635076,24612929894137543879,0⟩,⟨159661,2164,3840357,25556219097146290597,0⟩]) Kq
private theorem n5kZ:n0av 1091 16 6 153000 71869 71869 71869 6 6 862380 1886 10362588977540507932884 3840358 3922711 0 6:=
 n2rK (xs:=[⟨159348,2105,3922710,25918222309830916123,0⟩]) Kq
theorem up6b16:n0ak 16 6 2340000 3922711:=
 ⟨_,_,_,_,_,n5k1,(n5kY.join n5kZ)⟩
private def n5k3:Nodes:=⟨15792854,[⟨4800,15792854⟩,⟨11502,18005724⟩,⟨22487,27688084⟩,⟨36002,41312323⟩,⟨72005,80420042⟩]⟩
private theorem n5k4:n0ai 17 6 153000 72005 864000 1879 10040071449282251616627:=by
 refine page67 (N:=n5k3) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5k2:n0av 1091 17 6 153000 72005 72005 72005 6 6 864000 1879 10040071449282251616627 2390000 4101016 0 6:=
 n2rK (xs:=[⟨149719,2607,2500334,19497640640565783429,0⟩,⟨150785,2537,2645489,20162517152244750658,0⟩,⟨151882,2461,2808059,20907248182931852295,0⟩,⟨153124,2391,2984198,21715860267011340954,0⟩,⟨154463,2325,3172859,22582603667293515232,0⟩,⟨155914,2265,3372297,23501122279978799591,0⟩,⟨157434,2209,3581581,24466412262483045216,0⟩,⟨159086,2160,3800170,25477164726710171428,0⟩,⟨160726,2112,4025961,26523148269379042697,0⟩,⟨160220,2052,4101015,26851178673091234888,0⟩]) Kq
theorem up6b17:n0ak 17 6 2390000 4101016:=
 ⟨_,_,_,_,_,n5k4,n5k2⟩
private def n5mb:Nodes:=⟨17550685,[⟨5288,17550685⟩,⟨11667,19214268⟩,⟨22123,28055958⟩,⟨34987,40747899⟩,⟨69975,78539892⟩]⟩
private theorem n5mc:n0ai 9 7 153000 59979 951963 1979 6552342149415108726202:=by
 refine page67 (N:=n5mb) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5l7:n0av 1091 9 7 153000 59979 59979 59979 7 7 951963 1979 6552342149415108726202 1930000 2148147 0 7:=
 n2rK (xs:=[⟨137526,2240,1946937,12651774630897072416,0⟩,⟨137794,2242,1966463,12707040987509665500,0⟩,⟨138089,2244,1988099,12768505701297476480,0⟩,⟨138404,2246,2011283,12834627942029326668,0⟩,⟨138728,2248,2035140,12902948173068614385,0⟩,⟨139026,2248,2058766,12970816780626054054,0⟩,⟨139335,2250,2081371,13036072827475867521,0⟩,⟨139623,2252,2102274,13096655730007019137,0⟩,⟨139068,2184,2123879,13156677557612175339,0⟩,⟨139390,2186,2148146,13225362504481018220,0⟩]) Kq
private theorem n5l8:n0av 1091 9 7 153000 59979 59979 59979 7 7 951963 1979 6552342149415108726202 2148147 2427597 0 7:=
 n2rK (xs:=[⟨139727,2187,2174606,13300494014197265716,0⟩,⟨140090,2189,2202131,13379171333108465767,0⟩,⟨140455,2191,2229769,13458528749178763935,0⟩,⟨140825,2194,2256713,13536218754387290314,0⟩,⟨141161,2196,2281885,13609162913703494117,0⟩,⟨140595,2129,2307768,13681130359158521777,0⟩,⟨140976,2132,2336305,13761971490252580594,0⟩,⟨141378,2135,2366515,13848038453052861289,0⟩,⟨141788,2138,2397307,13936248204083187231,0⟩,⟨142193,2141,2427596,14023511403312066919,0⟩]) Kq
private theorem n5l9:n0av 1091 9 7 153000 59979 59979 59979 7 7 951963 1979 6552342149415108726202 2427597 2747504 0 7:=
 n2rK (xs:=[⟨142568,2143,2456474,14107102948008053282,0⟩,⟨141991,2078,2485266,14187569323674040352,0⟩,⟨142399,2081,2516559,14276240341545222788,0⟩,⟨142825,2084,2549301,14369584836615713110,0⟩,⟨143257,2087,2582461,14464679446187499950,0⟩,⟨143697,2091,2614934,14558363036611973183,0⟩,⟨144058,2091,2645703,14647513660075882005,0⟩,⟨143520,2031,2678010,14737190479423480962,0⟩,⟨143958,2034,2712370,14834813685760717648,0⟩,⟨144406,2037,2747503,14935341325993411648,0⟩]) Kq
private theorem n5ma:n0av 1091 9 7 153000 59979 59979 59979 7 7 951963 1979 6552342149415108726202 2747504 2852881 0 7:=
 n2rK (xs:=[⟨144869,2041,2782457,15035902913404608363,0⟩,⟨145302,2044,2816060,15133204134590272496,0⟩,⟨144637,1979,2850172,15228229337085714023,0⟩,⟨144668,1979,2852880,15236095793835521223,0⟩]) Kq
theorem up7b9:n0ak 9 7 1930000 2852881:=
 ⟨_,_,_,_,_,n5mc,(((n5l7.join n5l8).join n5l9).join n5ma)⟩
private def n5lB:Nodes:=⟨15297302,[⟨5120,15297302⟩,⟨11676,17628379⟩,⟨22422,27298700⟩,⟨35643,40722075⟩,⟨71286,79438769⟩]⟩
private theorem n5lC:n0ai 10 7 153000 61103 921777 1871 6492935242427915267130:=by
 refine page67 (N:=n5lB) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5ly:n0av 1091 10 7 153000 61103 61103 61103 7 7 921777 1871 6492935242427915267130 1950000 2299021 0 7:=
 n2rK (xs:=[⟨138280,2271,1978958,13222887627818178544,0⟩,⟨138732,2274,2011712,13320904522609468668,0⟩,⟨139191,2276,2045847,13423761463736109676,0⟩,⟨139684,2281,2079782,13526584202585696772,0⟩,⟨140085,2281,2111114,13621995103942367828,0⟩,⟨139672,2212,2145134,13721138665571602744,0⟩,⟨140179,2215,2182960,13834220233081405526,0⟩,⟨140726,2219,2222876,13954292322578419038,0⟩,⟨141255,2222,2262243,14073616942454274304,0⟩,⟨141753,2225,2299020,14185809809252899042,0⟩]) Kq
private theorem n5lz:n0av 1091 10 7 153000 61103 61103 61103 7 7 921777 1871 6492935242427915267130 2299021 2748041 0 7:=
 n2rK (xs:=[⟨141387,2160,2339394,14303318980179195795,0⟩,⟨141955,2163,2382886,14433598417090518394,0⟩,⟨142546,2167,2427009,14566912612477512107,0⟩,⟨143100,2170,2469090,14695079810562812907,0⟩,⟨142740,2108,2512628,14822732747283831062,0⟩,⟨143286,2108,2558790,14960980548024271274,0⟩,⟨143917,2113,2605848,15103043917904125626,0⟩,⟨144516,2117,2651264,15241314968661678026,0⟩,⟨144169,2058,2698539,15379865892758336907,0⟩,⟨144819,2063,2748040,15528532284140356490,0⟩]) Kq
private theorem n5lA:n0av 1091 10 7 153000 61103 61103 61103 7 7 921777 1871 6492935242427915267130 2748041 3031186 0 7:=
 n2rK (xs:=[⟨145391,2063,2797454,15677907815875955767,0⟩,⟨145860,2058,2844976,15822289658929730441,0⟩,⟨145690,2012,2896010,15971716096398697702,0⟩,⟨146365,2017,2948358,16129419870820218065,0⟩,⟨147032,2022,2999743,16285620009676967056,0⟩,⟨147389,2022,3031185,16381664282273929175,0⟩]) Kq
theorem up7b10:n0ak 10 7 1950000 3031186:=
 ⟨_,_,_,_,_,n5lC,((n5ly.join n5lz).join n5lA)⟩
private def n5lG:Nodes:=⟨17070244,[⟨5142,17070244⟩,⟨11919,19101914⟩,⟨23027,28713388⟩,⟨36694,42552188⟩,⟨73389,82539360⟩]⟩
private theorem n5lH:n0ai 11 7 153000 62905 925562 1665 7595764520646122384326:=by
 refine page67 (N:=n5lG) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lD:n0av 1091 11 7 153000 62905 62905 62905 7 7 925562 1665 7595764520646122384326 1990000 2395708 0 7:=
 n2rK (xs:=[⟨139390,2321,2020621,14146789761552658075,0⟩,⟨139878,2325,2054473,14257010834880646555,0⟩,⟨140357,2328,2088438,14368388045371087929,0⟩,⟨140768,2328,2119903,14472081349173688543,0⟩,⟨140425,2260,2158031,14591845395717455755,0⟩,⟨140979,2260,2201720,14733062739862926768,0⟩,⟨141617,2264,2247973,14883944598204466670,0⟩,⟨142244,2268,2293198,15032673089455448513,0⟩,⟨141965,2201,2341819,15186496259262504799,0⟩,⟨142699,2206,2395707,15361171858035881999,0⟩]) Kq
private theorem n5lE:n0av 1091 11 7 153000 62905 62905 62905 7 7 925562 1665 7595764520646122384326 2395708 3019848 0 7:=
 n2rK (xs:=[⟨143449,2211,2450641,15541051900728628103,0⟩,⟨143169,2145,2504198,15712371234391407671,0⟩,⟨143942,2149,2563558,15904278316678197600,0⟩,⟨144768,2155,2624604,16103907095617269620,0⟩,⟨144598,2097,2684020,16294759182608215945,0⟩,⟨145359,2097,2748696,16503729340223343077,0⟩,⟨146247,2104,2814617,16719581608942076231,0⟩,⟨146059,2045,2880760,16930987891651776974,0⟩,⟨146926,2049,2950456,17157445820302263250,0⟩,⟨147827,2055,3019847,17385492995059596485,0⟩]) Kq
private theorem n5lF:n0av 1091 11 7 153000 62905 62905 62905 7 7 925562 1665 7595764520646122384326 3019848 3209491 0 7:=
 n2rK (xs:=[⟨147760,2004,3091904,17615031899708011585,0⟩,⟨148589,2004,3165627,17855437708352783158,0⟩,⟨142891,1665,3209490,17973615118523319268,0⟩]) Kq
theorem up7b11:n0ak 11 7 1990000 3209491:=
 ⟨_,_,_,_,_,n5lH,((n5lD.join n5lE).join n5lF)⟩
private def n5lL:Nodes:=⟨17704290,[⟨5139,17704290⟩,⟨11967,19619230⟩,⟨23159,29155507⟩,⟨36928,42866893⟩,⟨73857,83106735⟩]⟩
private theorem n5lM:n0ai 12 7 153000 63306 925158 1781 8061329355837693531073:=by
 refine page67 (N:=n5lL) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lI:n0av 1091 12 7 153000 63306 63306 63306 7 7 925158 1781 8061329355837693531073 2120000 2623195 0 7:=
 n2rK (xs:=[⟨140438,2265,2154246,14768807007194870172,0⟩,⟨141017,2269,2195846,14905560245310830663,0⟩,⟨141632,2272,2241129,15055648526990019902,0⟩,⟨142258,2276,2286129,15206005419645816463,0⟩,⟨141965,2209,2333230,15358100525616053822,0⟩,⟨142703,2214,2387265,15536060993276221149,0⟩,⟨143400,2214,2443372,15722369592775658033,0⟩,⟨144157,2220,2497417,15903729207353333695,0⟩,⟨144017,2158,2558930,16100945287348226472,0⟩,⟨144885,2164,2623194,16314523331453108194,0⟩]) Kq
private theorem n5lJ:n0av 1091 12 7 153000 63306 63306 63306 7 7 925158 1781 8061329355837693531073 2623195 3364117 0 7:=
 n2rK (xs:=[⟨144646,2099,2685557,16517690399432727324,0⟩,⟨145569,2106,2754587,16745032526660032901,0⟩,⟨146492,2112,2824518,16978279465121088533,0⟩,⟨146347,2052,2895853,17209563261240855824,0⟩,⟨147310,2058,2970671,17457579960604815088,0⟩,⟨148241,2063,3043787,17702806570488998128,0⟩,⟨148272,2014,3121697,17954672254692414328,0⟩,⟨149159,2014,3200186,18215940611906098136,0⟩,⟨149180,1966,3281335,18479492457258693245,0⟩,⟨150208,1972,3364116,18755016211192195230,0⟩]) Kq
private theorem n5lK:n0av 1091 12 7 153000 63306 63306 63306 7 7 925158 1781 8061329355837693531073 3364117 3387796 0 7:=
 n2rK (xs:=[⟨150471,1972,3387795,18834619641108870299,0⟩]) Kq
theorem up7b12:n0ak 12 7 2120000 3387796:=
 ⟨_,_,_,_,_,n5lM,((n5lI.join n5lJ).join n5lK)⟩
private def n5lP:Nodes:=⟨18044452,[⟨5123,18044452⟩,⟨12072,19962975⟩,⟨23462,29618552⟩,⟨37476,43691191⟩,⟨74953,84521339⟩]⟩
private theorem n5lQ:n0ai 13 7 153000 64246 922174 1721 8655824189134802753166:=by
 refine page67 (N:=n5lP) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lN:n0av 1091 13 7 153000 64246 64246 64246 7 7 922174 1721 8655824189134802753166 2160000 2763725 0 7:=
 n2rK (xs:=[⟨141363,2291,2201290,15377403870112571648,0⟩,⟨142021,2295,2248472,15540093133878124348,0⟩,⟨142666,2298,2295501,15703639558198666011,0⟩,⟨142447,2231,2348330,15880635274566639443,0⟩,⟨143210,2231,2409283,16089650205093616341,0⟩,⟨144084,2237,2472330,16308437308364924461,0⟩,⟨144021,2175,2538957,16532739160931868698,0⟩,⟨145007,2181,2612418,16785684586135207478,0⟩,⟨145884,2181,2684083,17035235414441758097,0⟩,⟨145960,2124,2763724,17302116021563230419,0⟩]) Kq
private theorem n5lO:n0av 1091 13 7 153000 64246 64246 64246 7 7 922174 1721 8655824189134802753166 2763725 3566101 0 7:=
 n2rK (xs:=[⟨147051,2132,2844381,17582625894399548848,0⟩,⟨147022,2070,2928452,17865506991012348359,0⟩,⟨148184,2079,3015187,18166337376472833408,0⟩,⟨148354,2030,3103995,18467405889251718461,0⟩,⟨149399,2030,3195738,18784189273027204542,0⟩,⟨149590,1983,3289728,19102850692257247789,0⟩,⟨150657,1983,3385621,19434578178292810179,0⟩,⟨150906,1940,3484544,19769946807131365330,0⟩,⟨151794,1940,3566100,20052375547546905117,0⟩]) Kq
theorem up7b13:n0ak 13 7 2160000 3566101:=
 ⟨_,_,_,_,_,n5lQ,(n5lN.join n5lO)⟩
private def n5lT:Nodes:=⟨19539705,[⟨5493,19539705⟩,⟨12430,21195071⟩,⟨23800,30592854⟩,⟨37788,44267138⟩,⟨75577,85392927⟩]⟩
private theorem n5lU:n0ai 14 7 153000 64781 988884 1896 9431592969431451438102:=by
 refine page67 (N:=n5lT) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lR:n0av 1091 14 7 153000 64781 64781 64781 7 7 988884 1896 9431592969431451438102 2280000 3015101 0 7:=
 n2rK (xs:=[⟨142236,2238,2324096,16069456226081678436,0⟩,⟨143038,2244,2381456,16270065558297922524,0⟩,⟨143849,2244,2445868,16496997330394418989,0⟩,⟨143737,2181,2508698,16714757748828290427,0⟩,⟨144772,2189,2583629,16977485845280130066,0⟩,⟨145723,2189,2661057,17251676332827253802,0⟩,⟨145847,2132,2743796,17536802488887512209,0⟩,⟨147034,2141,2830878,17845452437914047803,0⟩,⟨147099,2080,2920813,18155648436129045788,0⟩,⟨148354,2089,3015100,18489654919612784693,0⟩]) Kq
private theorem n5lS:n0av 1091 14 7 153000 64781 64781 64781 7 7 988884 1896 9431592969431451438102 3015101 3744406 0 7:=
 n2rK (xs:=[⟨148464,2031,3112162,18824797163584589864,0⟩,⟨149799,2042,3211664,19178479838743523523,0⟩,⟨149927,1986,3314996,19534914089613150931,0⟩,⟨151273,1996,3418340,19903577691809390148,0⟩,⟨151448,1944,3527035,20278018406789545912,0⟩,⟨151658,1896,3637214,20660562107857976088,0⟩,⟨152969,1904,3744405,21040847805237663930,0⟩]) Kq
theorem up7b14:n0ak 14 7 2280000 3744406:=
 ⟨_,_,_,_,_,n5lU,(n5lR.join n5lS)⟩
private def n5lX:Nodes:=⟨19046963,[⟨5261,19046963⟩,⟨12300,20833487⟩,⟨23836,30441975⟩,⟨38029,44386745⟩,⟨76059,85753818⟩]⟩
private theorem n5lY:n0ai 15 7 153000 65194 947067 1921 9671360912263062143352:=by
 refine page67 (N:=n5lX) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lV:n0av 1091 15 7 153000 65194 65194 65194 7 7 947067 1921 9671360912263062143352 2320000 3190710 0 7:=
 n2rK (xs:=[⟨143094,2250,2379476,16478111284655071775,0⟩,⟨144058,2256,2449182,16728574964642358878,0⟩,⟨143955,2188,2518342,16971527760168012668,0⟩,⟨145102,2195,2603295,17274712907233551868,0⟩,⟨146276,2203,2688651,17584238766616548175,0⟩,⟨146427,2139,2783054,17913737922080199203,0⟩,⟨147710,2148,2877652,18256990285491641513,0⟩,⟨147924,2088,2979926,18614573168772270176,0⟩,⟨148295,2041,3081997,18976390447926613014,0⟩,⟨149540,2041,3190709,19365918557669568124,0⟩]) Kq
private theorem n5lW:n0av 1091 15 7 153000 65194 65194 65194 7 7 947067 1921 9671360912263062143352 3190710 3922711 0 7:=
 n2rK (xs:=[⟨150003,1998,3301658,19758608326401510726,0⟩,⟨151272,1998,3414849,20166537002102881233,0⟩,⟨151783,1958,3532050,20580703625490951197,0⟩,⟨152317,1921,3650493,21001448408667793471,0⟩,⟨153615,1921,3770910,21435443188794859805,0⟩,⟨154846,1921,3885110,21852804256097838008,0⟩,⟨155252,1921,3922710,21991641587699185409,0⟩]) Kq
theorem up7b15:n0ak 15 7 2320000 3922711:=
 ⟨_,_,_,_,_,n5lY,(n5lV.join n5lW)⟩
private def n5l1:Nodes:=⟨19123591,[⟨4649,19123591⟩,⟨11966,20969130⟩,⟨23959,30798788⟩,⟨38715,45376231⟩,⟨77430,87544430⟩]⟩
private theorem n5l2:n0ai 16 7 153000 66369 836970 1841 10445144024163167447653:=by
 refine page67 (N:=n5l1) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5lZ:n0av 1091 16 7 153000 66369 66369 66369 7 7 836970 1841 10445144024163167447653 2380000 3476535 0 7:=
 n2rK (xs:=[⟨144405,2275,2455584,17381477549363458604,0⟩,⟨144495,2212,2534086,17671133273350343927,0⟩,⟨145855,2221,2632764,18042052472735971983,0⟩,⟨146108,2157,2733149,18412515404159421031,0⟩,⟨147656,2168,2846304,18839798499871226276,0⟩,⟨148083,2108,2964724,19276327092844447726,0⟩,⟨149684,2119,3083750,19730238442509148045,0⟩,⟨150179,2063,3211461,20200176215814263872,0⟩,⟨150695,2010,3343095,20686896338023037838,0⟩,⟨151449,1972,3476534,21184466106243490779,0⟩]) Kq
private theorem n5l0:n0av 1091 16 7 153000 66369 66369 66369 7 7 836970 1841 10445144024163167447653 3476535 4101016 0 7:=
 n2rK (xs:=[⟨152971,1972,3614081,21704244192755123576,0⟩,⟨153502,1923,3756537,22230877783333025710,0⟩,⟨154368,1891,3902484,22775124579394276616,0⟩,⟨154816,1841,4053063,23331314320826359424,0⟩,⟨155428,1846,4101015,23513630921048766157,0⟩]) Kq
theorem up7b16:n0ak 16 7 2380000 4101016:=
 ⟨_,_,_,_,_,n5l2,(n5lZ.join n5l0)⟩
private def n5l5:Nodes:=⟨20351726,[⟨4620,20351726⟩,⟨11975,21983200⟩,⟨24030,31545150⟩,⟨38862,46510915⟩,⟨77725,88796510⟩]⟩
private theorem n5l6:n0ai 17 7 153000 66622 831650 1645 11197635136307531857108:=by
 refine page67 (N:=n5l5) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n5l3:n0av 1091 17 7 153000 66622 66622 66622 7 7 831650 1645 11197635136307531857108 2480000 3733010 0 7:=
 n2rK (xs:=[⟨144993,2218,2567182,17938229535284270986,0⟩,⟨146427,2226,2672603,18340664102986343098,0⟩,⟨146880,2164,2787801,18769166948149426076,0⟩,⟨148292,2164,2904090,19215162034879831695,0⟩,⟨149027,2116,3032913,19695775993184167808,0⟩,⟨149595,2060,3165744,20191793780232623330,0⟩,⟨150326,2016,3300455,20698131886857933503,0⟩,⟨152002,2021,3439971,21232209337575466428,0⟩,⟨152585,1969,3584786,21772782432342382298,0⟩,⟨153523,1936,3733009,22331475973146720142,0⟩]) Kq
private theorem n5l4:n0av 1091 17 7 153000 66622 66622 66622 7 7 831650 1645 11197635136307531857108 3733010 4279321 0 7:=
 n2rK (xs:=[⟨154185,1891,3885307,22901989234081252602,0⟩,⟨154830,1847,4041172,23486257016835155140,0⟩,⟨155500,1806,4200048,24082759254138736330,0⟩,⟨152397,1645,4279320,24368031234941664530,0⟩]) Kq
theorem up7b17:n0ak 17 7 2480000 4279321:=
 ⟨_,_,_,_,_,n5l6,(n5l3.join n5l4)⟩

end
end Aster71.Swell
end
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
open Aster71.Census
private theorem ceiling_priceSeventeen:
  569750000000000*firstCost 16 4+mid_discard 17 6 ≤
   (mid_cost (income 17 6):ℚ):=by decide+kernel


theorem n0uG{b u:ℕ}
  (h:(u=6∧2≤b∧b≤17)∨(u=7∧9≤b∧b≤17)):
  n0ak b u (altEnd b u) ((b+u)*178305+1):=by
 rcases h with ⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩
 · interval_cases b
   · exact up6b2
   · exact up6b3
   · exact up6b4
   · exact up6b5
   · exact up6b6
   · exact up6b7
   · exact up6b8
   · exact up6b9
   · exact up6b10
   · exact up6b11
   · exact up6b12
   · exact up6b13
   · exact up6b14
   · exact up6b15
   · exact up6b16
   · exact up6b17
 · interval_cases b
   · exact up7b9
   · exact up7b10
   · exact up7b11
   · exact up7b12
   · exact up7b13
   · exact up7b14
   · exact up7b15
   · exact up7b16
   · exact up7b17

theorem n2zB{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:JetTrace embedK f D S)(g:JetInlet embedK f R extK)
  (hh:MidPrimeCase f (sitesK f) R H)(_hd:980<D.natDegree)(_hd':D.natDegree≤1054)
  (hp:Pending H.totalDegree (Raw.index H) D.natDegree)
  (hu:6≤Raw.index H)
  (hnom:Raw.index H=7→14≤H.totalDegree→ Clipped.endWeight H≤1 →
   pderiv 2 (pderiv 3 (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H))≠0)
  (hupper:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1):
  altitude (131071+D.natDegree) H<altEnd H.totalDegree (Raw.index H)∨RemainingJet f H:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 by_cases hl:altitude (131071+D.natDegree) H<altEnd H.totalDegree (Raw.index H)
 · exact Or.inl hl
 have hgate:=priceGate14 hp.2.2
 have hx:=hp.2.2.resolve_left (fun h=>by omega)
 have hu₇:Raw.index H≤7:=by clear * - hx;omega
 have hb₁₇:H.totalDegree≤17:=by clear * - hx;omega
 have hw:=τ.ceiling_widespread g hh (hu₇.trans Dp) hgate
  (n0uG hx) (le_of_not_gt hl) hupper
 by_cases ht:Clipped.endWeight H=2
 · exact Or.inr ⟨hb₁₇,hu₇,ht,hw⟩
 have hlin:Clipped.endWeight H≤1:=by
  have he:Clipped.endWeight H≤Raw.index H/3:=by
   refine Finset.sup_le fun x hx=> ?_
   have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
   rw[Clipped.tag_eq]
   rw[Contact.ord_eq] at hx'
   omega
  omega
 exfalso
 have ho:=hw.no_mixed hh hlin
 rcases hx with ⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
 · obtain⟨table⟩:=g.table
   have hte:Clipped.endWeight (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H)≤1:=by
    rw[Clipped.base_top]
    exact hlin
   by_cases hb:H.totalDegree≤16
   · exact hh.close_sixteen table he h₁ hb hte ho
   have h17:H.totalDegree=17:=by omega
   have hf:=hh.full.mid_graph_countC_five table hh.short
    (show Raw.index H=4+2 from he) (show 16≤17 by decide)
    Dp Dp hte ho (by omega) Dp
    (show firstCost 16 4≤firstCost 16 4 from le_rfl)
   apply hh.raised.not_ge
   rw[h17,he] at hf ⊢
   exact(Nat.cast_le (α:=ℚ)).mp (hf.trans ceiling_priceSeventeen)
 by_cases hb:H.totalDegree≤13
 · obtain⟨table⟩:=g.table
   have he':Clipped.endWeight (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H)≤1:=
    (Clipped.base_top _).le.trans hlin
   have hf:=hh.full.mid_graph_countC_five table hh.short
    (show Raw.index H=5+2 from he) (show H.totalDegree-1≤17 by omega)
    Dp Dp he' ho (by omega) (by omega)
    (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
   rw[he] at hf
   apply hh.raised.not_ge
   rw[he]
   exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using mid_priceSeven14 h₁ hb))
 exact hnom he (by omega) hlin ho

end Peak7114Low
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Bevel
open Swell Biv Contact Banner
variable{a b c d e g h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ localY₀ localY₁ X₀ g₀ g₁ g₂ i' M:ℕ}
def Ticket.ceiling618(M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ)(x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i≤(131071+981)*b∨(131071+M)*b≤ i)∧max i ((131071+M)*b)≤j ∧
  e*(j+178305-(131071+981))+j+131071*(a-b)≤m*178305) &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+981)*b)) 981 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 981 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M &&
  ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.n0uE (x:Ticket) (hM₀:M≤1091) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.ceiling618 M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hn:981≤h) (hh:h≤M) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L) :
  FundsB b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,localY₀⟩
 simp only [ceiling618,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain ⟨hM,hF⟩:=ready_sound hA
 obtain ⟨hN,hG⟩:=ready_sound hB
 obtain ⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed (131071+981) j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+981) by omega)
  unfold limitAt
  omega
 exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h => congrArg (b+·) (by omega:g=g₁)),he,Tilt.squareDown ha hn hr (hh.trans hM₀),
  ticketMeter_sound hm,hL,hL₀,hL₁,hw,
  Tilt.square_from hM₀ hn ha hi hj (corner_soundB hM hN hF hG h₀)
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
   (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def n0au(M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,M≤1091→981≤h→h≤M→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c g L h

def n2rL(M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.ceiling618 M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   n2rL M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem n2rJ{xs:List Ticket}
  (hx:n2rL M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  n0au M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[n2rL,decide_eq_true_eq] at hx
  intro h L g hM hn hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[n2rL,Bool.and_eq_true] at hx
  intro h L g hM hn hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.n0uE hM hg hk hx.1 hn hh hl he hd
  exact ih hx.2 h L g hM hn hh hd (by omega) hr hg hk

theorem n0au.join(h₀:n0au M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:n0au M b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  n0au M b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hM hn hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hM hn hh hd hl he hg hk
 exact h₁ h L g hM hn hh hd he hr hg hk

end Aster71.Bevel
end
noncomputable section
namespace Aster71.Swell
section
def n0aj(b u i j:ℕ):=
 ∃a w l d c,n0ai b u a w l d c ∧
  Bevel.n0au 1042 b u a w w w u u l d c i j 0 u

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
open Clipped Bevel Aster71.Step14 Deck
section
theorem JetTrace.ceiling618(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hp:n0aj H.totalDegree (Raw.index H) i j)
  (hi:i≤altitude (131071+D.natDegree) H)
  (hj:altitude (131071+D.natDegree) H<j):Widespread ρ fam E H:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 obtain⟨a,w,l,d₀,c,⟨N,hpage,parts⟩,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) (by decide) hn₀ hn₁
   (altitude_degree d hh.prime.ne_zero) hi hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have charge:=parts _ (Plane.partial_width hh.full.derivative) hq
 obtain⟨page,hchain,ha₀,h18,hw₀⟩:=QuotaAffine.page_basic hpage
 obtain⟨table⟩:=g.table
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 intro L hL hAL φ hφ hff
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=N.cost 5 (Banner.width (toE H))) (π:=S.swap l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF charge
 have small:Banner.width (toE H)*n/12≤Raw.index H*w/(6*Affine.stride (Affine.lane 31)):=by
  rw[Affine.laneStride]
  have hx:=Nat.mul_le_mul hq hn
  clear * - hx
  omega
 obtain⟨s,t,hs',hl',ht',he'⟩:=QuotaAffine.checked_march page.positive small hchain
 have hs'₀:Banner.width (toE H)*n<12*(s+1):=by
  rw[Nat.mul_comm 12]
  exact(Nat.div_lt_iff_lt_mul (by decide:0<12)).mp (Nat.lt_succ_of_le hs')
 have hcash:mid_cost (Affine.budget (Affine.lane 31) H.totalDegree (Raw.index H)) <
   (hits fam jets H).card:=by
  simpa[Affine.lane,Affine.budget] using hh.raised
 obtain⟨k,hk,hk',hb⟩:=rejectAffected (χ:=31) hh.full table hh.raised hgate hcash hh.band
  hh.short hh.mixed hφ hff ρ h₀ hroof page
  (r:=N.cost 5 (Banner.width (toE H)) n) ⟨s,t,hs'₀,hl',ht',he'⟩ τ.tight he
  (fun z hz i j h₁ h₂=>τ.upperSevenFurther hh hu hμ hφ hallow hy hz h₁ h₂)
 exact⟨table,y,a,w,l,n,k,h₀,hroof,page.large,page.labels,page.bound,page.small,
  hn,hk,hk',ha₀,h18,hw₀,hb⟩

private def n0l2:Nodes:=⟨4777517,[⟨1182,4777517⟩,⟨1455,4777517⟩,⟨1927,4777517⟩,⟨2524,4934147⟩,⟨3219,5386066⟩,⟨3997,5967740⟩,⟨4848,6671385⟩,⟨5767,7487670⟩,⟨6746,8402610⟩,⟨7783,9407641⟩,⟨8872,10491220⟩,⟨17744,20149359⟩]⟩
private theorem n0l3:n0ai 18 6 38062 17744 212780 445 42518031956957508698:=by
 refine page67 (N:=n0l2) Kq (by decide) (by decide) (by decide) ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n0l0:n0au 1042 18 6 38062 17744 17744 17744 6 6 212780 445 42518031956957508698 2376936 3254493 0 6:=
 n2rJ (xs:=[⟨37226,645,2509726,73349356963124596,0⟩,⟨37563,627,2678670,76251585804009199,0⟩,⟨37915,609,2861968,79401078604597920,0⟩,⟨38295,593,3054371,82717231963284596,0⟩,⟨38684,578,3254492,86170798315314605,0⟩]) Kq
private theorem n0l1:n0au 1042 18 6 38062 17744 17744 17744 6 6 212780 445 42518031956957508698 3254493 4279321 0 6:=
 n2rJ (xs:=[⟨39080,564,3461252,89744684112647201,0⟩,⟨39480,551,3673063,93413164937814710,0⟩,⟨39449,519,3891314,97074637353821814,0⟩,⟨39856,508,4118983,101009274781962960,0⟩,⟨38786,445,4279320,103677337519191965,0⟩]) Kq
theorem n0lZ:n0aj 18 6 2376936 4279321:=
 ⟨_,_,_,_,_,n0l3,(n0l0.join n0l1)⟩

theorem JetTrace.n40D(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=18)(hu:Raw.index H=6)
  (hj:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1):
  Widespread ρ fam E H:=by
 have hlow:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 rw[hb] at hlow
 rw[hb,hu] at hj
 exact τ.ceiling618 (i:=2376936) (j:=4279321) g hh (by omega) hn₀ hn₁
  (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact n0lZ)
  (by omega) hj

end
section
private def n4Zf:Nodes:=⟨28022289,[⟨4737,28022289⟩,⟨7828,28022289⟩,⟨13181,29178573⟩,⟨19938,33338572⟩,⟨27807,40698748⟩,⟨36620,49935084⟩,⟨46268,60211194⟩,⟨92536,110220076⟩]⟩
private theorem n4Zg:n0ai 15 8 175278 69402 852742 1481 19334714352801556280310:=by
 refine page67 (N:=n4Zf) Kq (by decide) (by decide) (by decide) ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n4Y9:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 1980780 2400288 0 8:=
 n2rJ (xs:=[⟨157956,2354,2158627,25042927915692092014,0⟩,⟨158375,2303,2239859,25446951294444786050,0⟩,⟨159272,2303,2309278,25801073515608026101,0⟩,⟨159846,2303,2353699,26029572517507622410,0⟩,⟨160159,2303,2377922,26154891671164604358,0⟩,⟨160323,2303,2390614,26220671042680960925,0⟩,⟨160406,2303,2397037,26253992433233206170,0⟩,⟨160448,2303,2400287,26270861694164306601,0⟩]) Kq
private theorem n4Ze:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 2400288 2457553 0 8:=
 n2rJ (xs:=[⟨160469,2303,2401913,26279298298301401352,0⟩,⟨158552,2162,2403476,26286751619448341693,0⟩,⟨158582,2162,2405949,26298953313276308848,0⟩,⟨158628,2162,2409741,26317667830583987253,0⟩,⟨158699,2162,2415593,26346565760004245190,0⟩,⟨158808,2162,2424579,26390959645011212733,0⟩,⟨158971,2162,2438015,26457413346579229838,0⟩,⟨159208,2162,2457552,26554178272575725133,0⟩]) Kq
private theorem n4Za:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 2457553 2872221 0 8:=
 n2rJ (xs:=[⟨159542,2162,2485085,26690832710868465008,0⟩,⟨159990,2162,2522016,26874652516847277424,0⟩,⟨160557,2162,2568756,27108155547449144745,0⟩,⟨161229,2162,2624152,27386133265040182265,0⟩,⟨161972,2162,2685400,27695030204315047013,0⟩,⟨162738,2162,2748545,28015183076522667788,0⟩,⟨163479,2162,2809628,28326513418507404140,0⟩,⟨163469,2115,2872220,28637688924621275825,0⟩]) Kq
private theorem n4Zb:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 2872221 3288856 0 8:=
 n2rJ (xs:=[⟨164231,2115,2936430,28963210420253465946,0⟩,⟨164975,2115,2999123,29282652059469143703,0⟩,⟨165669,2115,3057603,29582049268232181200,0⟩,⟨166275,2115,3108668,29845396897328386341,0⟩,⟨166773,2115,3150632,30063407313985697960,0⟩,⟨164672,1974,3189185,30249320923946756414,0⟩,⟨165182,1974,3235228,30477223636174458134,0⟩,⟨165776,1974,3288855,30743598979150512578,0⟩]) Kq
private theorem n4Zc:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 3288856 3781339 0 8:=
 n2rJ (xs:=[⟨166448,1974,3349524,31046158462296758666,0⟩,⟨167187,1974,3416241,31380349549833414302,0⟩,⟨167940,1974,3484223,31724811618485158410,0⟩,⟨168683,1974,3551302,32066521141475234185,0⟩,⟨169397,1974,3615763,32396333890684191543,0⟩,⟨170066,1974,3676161,32706628655847736875,0⟩,⟨170679,1974,3731503,32992016688754395264,0⟩,⟨171231,1974,3781338,33249870837722817595,0⟩]) Kq
private theorem n4Zd:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 3781339 4101016 0 8:=
 n2rJ (xs:=[⟨171719,1974,3825395,33478505903178524674,0⟩,⟨172145,1974,3863855,33678608463952515936,0⟩,⟨172512,1974,3896988,33851379841468464726,0⟩,⟨168149,1763,3927645,33995189755138282001,0⟩,⟨168543,1763,3967471,34185965070104036118,0⟩,⟨169048,1763,4018516,34431104251674950507,0⟩,⟨169686,1763,4083005,34741788362791516276,0⟩,⟨169865,1763,4101015,34829150987266520787,0⟩]) Kq
theorem n4Y8:n0aj 15 8 1980780 4101016:=
 ⟨_,_,_,_,_,n4Zg,(((((n4Y9.join n4Ze).join n4Za).join n4Zb).join n4Zc).join n4Zd)⟩

theorem JetTrace.n40G(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=15)(hu:Raw.index H=8)
  (hj:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1):
  Widespread ρ fam E H:=by
 have hlow:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 rw[hb] at hlow
 rw[hb,hu] at hj
 exact τ.ceiling618 (i:=1980780) (j:=4101016) g hh (by omega) hn₀ hn₁
  (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact n4Y8)
  (by omega) hj

end
end
end Aster71.Swell
end
end
