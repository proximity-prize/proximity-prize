import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.TwinJetAffected
import ProximityPrize.SubmissionLower.JetCoverSix1
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.SingleDispatch
import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.PeakLinearBand7114
import ProximityPrize.SubmissionLower.JetCoverSix2
import ProximityPrize.SubmissionLower.JetCoverSix3
import ProximityPrize.SubmissionLower.JetCoverSix4
import ProximityPrize.SubmissionLower.JetCoverSix5
import ProximityPrize.SubmissionLower.JetCoverSix6
import ProximityPrize.SubmissionLower.JetCoverSix7
import ProximityPrize.SubmissionLower.JetCoverSix8
import ProximityPrize.SubmissionLower.JetCoverSix9
import ProximityPrize.SubmissionLower.JetCoverSix10
import ProximityPrize.SubmissionLower.JetCoverSix11
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Swell
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
private theorem quota_lane₆(b u a w χ:ℕ):Affine.cost (Affine.lane χ) b u a w=price b u a w:=rfl

theorem rejectAffectedSix(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:∃(k:ℕ)(y:ℚ),Banner.width H*n<12*(k+1)∧l/180≤k∧y<r+1 ∧
    (JetAffineSix.Offer (Affine.lane χ) b u₁ a w l e k y ∨
    JetAffineSix.OfferF (Affine.lane χ) b u₁ a w l e k y))
  (hd:d≤2118)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  ∃k:ℕ,Banner.width H*n<12*(k+1)∧l/180≤k ∧
   BadLedger φ g.d H J I₀ (fun z=>lifted E (ρ z)) h k:=by
 obtain⟨k,y,hu,hstep,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine⟨k,hu,hstep,?_⟩
   have hpay:=hcost.tollReduced hp page.bound hμ hk
   rw[quota_lane₆,quota_lane₆] at hpay
   refine affectedSelect (χ:=χ) hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hpay ?_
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
   refine⟨k,hu,hstep,?_⟩
   have hpay:=hcost.tollReduced hp page.bound hμ hk₀ hk
   rw[quota_lane₆,quota_lane₆] at hpay
   refine affectedSelectF (χ:=χ) hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hpay ?_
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
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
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
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
theorem JetTraceCore.n4Tz{gap:ℕ}(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hpair:Bevel.topPair H=r)(hr₃:r≤3)(hs:topSlope H=H.totalDegree+j)
  (hm:MidMeans ρ fam E H (data14 H r 2 gap 0))
  (hc:sheet.sixCheck (data14 H r 2 gap 0) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):Widespread ρ fam E H:=by
 let f:=data14 H r 2 gap 0

 intro L hL' hAL φ hφ hff
 change sheet.sixCheck f j x=true at hc
 rw[Aster71.Step14.Sheet.sixCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨htest,hu₆,hzero⟩,hwin'⟩:=hc
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.jetQuad_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (fun _=>ht) (fun _=>hpair) (by intro h;cases h) (by intro h;cases h)
  (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) hμ
 have hpay:=Bevel.Window.jetLicensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have hw:Banner.width (toE H)=6∨Banner.width (toE H)=7∧f.u=7∧f.r=3:=by
  have hw:=quadWidth14 (E:=E) ht hu (hpair.le.trans hr₃)
  rw[hpair] at hw
  exact hw
 have ht₄:=fourth14 ht hu
 obtain⟨f₁,f₂,hFit⟩:=Jet.exists_fits τ.clean
 have hqD:D.natDegree<2130706433:=τ.tight.trans_lt (by decide)
 have htime:=τ.toTrace.toll
 simp only[Aster71.Step14.Sheet.sixTest,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨hZones,hpage⟩,h6⟩:=htest
 have hcost:sheet.quadPrice f sheet.fast 5 (Banner.width (toE H))=true:=by
  have hw₆:Banner.width (toE H)=6:=by clear * - hw hu₆;omega
  rw[hw₆]
  exact h6
 obtain⟨page,hchain,ha₀,h18,hw₀⟩:=JetAffineSix.page_basic hpage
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
 obtain⟨K₀,V₀,N₀,hK₀,hK,hJ,hN,hV,n,hn,y,hy,hroof,h₀⟩:=Bevel.Tilt.Four.jet_interpolateSliding hh.toAtom τ.positive τ.splits hqD S 0 f₁ f₂ ht hpair ht₄ hs.le (Or.inl hs)
  (bdr:=N.cost v (Banner.width (toE H)))
  hμ IRSProfile.card_index hpay hφ plan charge
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 rw[hoff] at hV
 have small:Banner.width (toE H)*n/12≤Raw.index H*sheet.w/(6*Affine.stride (Affine.lane f.lane)):=by
  rw[Affine.laneStride]
  have hx:=Nat.mul_le_mul hq hn
  clear * - hx
  omega
 obtain⟨s,t,hs',hl',ht',he'⟩:=JetAffineSix.checked_march page.positive small hchain

 have hs'₀:Banner.width (toE H)*n<12*(s+1):=by
  rw[Nat.mul_comm 12]
  exact(Nat.div_lt_iff_lt_mul (by decide:0<12)).mp (Nat.lt_succ_of_le hs')
 obtain⟨c,hc,hc',hb⟩:=rejectAffectedSix (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band
  (hh.short) hh.mixed hφ hff ρ h₀ (FourthMotion.ordinary hroof)
  page (r:=N.cost v (Banner.width (toE H)) n) ⟨s,t,hs'₀,hl',ht',he'⟩ htime hstep
  (fun z hz i j h₁ h₂=>τ.toTrace.jet_further_rad hh.toPrimeCase (hu.trans (by decide)) hμ hφ hallow hN hK₀ hK hJ hFit hV hy hz h₁ h₂)
 exact⟨table,y,sheet.a,sheet.w,sheet.l,n,c,h₀,FourthMotion.ordinary hroof,page.large,
  page.labels,page.bound,page.small,hn,hc,hc',ha₀,h18,hw₀,hb⟩

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
inductive SixReady14(b u r t g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.SixCovered ⟨b,u,r,t,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.SixCovered ⟨b,u,r,t,1,0⟩ g i j) (h₂:Aster71.Step14.SixCovered ⟨b,u,r,t,2,0⟩ g i j)
 | both (ht:t=1) (hb:b≤13) (h₁:Aster71.Step14.SixCovered ⟨b,u,r,t,1,1⟩ g i j) (h₂:Aster71.Step14.SixCovered ⟨b,u,r,t,1,2⟩ g i j)
  (h₃:Aster71.Step14.SixCovered ⟨b,u,r,t,2,1⟩ g i j)(h₄:Aster71.Step14.SixCovered ⟨b,u,r,t,2,2⟩ g i j)

theorem SixReady14.get(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (h:SixReady14 H.totalDegree (Raw.index H) r t v i j):
  ∃gap parity:ℕ,MidMeans ρ fam E H (data14 H r t gap parity) ∧
   (parity=1→H.totalDegree≤13∧summit H%2=0) ∧
   (parity=2→H.totalDegree≤13∧summit H%2=1) ∧
   (t=2→parity=0) ∧
   Aster71.Step14.SixCovered (data14 H r t gap parity) v i j:=by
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

theorem JetTraceCore.n4Ok(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:SixReady14 H.totalDegree (Raw.index H) (Bevel.topPair H) 2 v i j):Widespread ρ fam E H:=by
 obtain⟨gap,p,hm,_,_,hp,hc⟩:=hc.get g hh
 obtain rfl:=hp rfl
 obtain⟨sheet,x,h₁,h₂,hc⟩:=hc _ hl hr
 exact τ.n4Tz g hh hd hgate hu ht rfl (pairHigh14 hu) hs hm hc h₁ h₂

end
end Aster71.Swell
end
namespace Aster71.Step14
open Bevel PackedSix
set_option maxHeartbeats 36000000
set_option maxRecDepth 40000
private theorem v0:SixCovered ⟨2,6,2,2,0,0⟩ 6 262142 779438:=
 sixChecked [(n0,0xe3d07d4a5763f6492d640d1af78e6e06883081),(n1,0xf3b5a5da8c9802921023fd9b280e715e491ef8),(n2,0xfb716ab85c5f7f212264649b50be72a249c5d6),(n2,0xfd8d4b00e66631e4b1a4661b688072a24a370d),(n2,0xfedd0a4fa60972a1a2a4649b771272a24a7d33),(n2,0x100259f3f897b600795a3589b74a272a24ac611),(n3,0x1066ddeab373974af8363b89b89ee73e60b0f07),(n3,0x107e049a69a1e8e5869e3ba9b99cc73e60b5bb7),(n3,0x1093f1ac92113ff3aeda3bc9ba8ca73e60ba414),(n3,0x10a7923d3bb4b49c828a3be1bb62873e60be4ad)] Kq
private theorem v1:SixCovered ⟨2,6,2,2,0,0⟩ 6 779438 843147:=
 sixChecked [(n4,0x110ac329a9043c7000de41e1bc8aa7529cc1c64),(n4,0x111a545faa762d60cac241f9bd30c7529cc4deb),(n4,0x1127bd81b9cdfc94f9a24211bdbfe7529cc787a),(n4,0x11332613365f3929f1be4241be32a65ac8c99f3),(n4,0x113be38438a06491fee24249be8f065ac8cb596),(n4,0x1142f1bb8b066449ee9a4249bed9065ac8ccbdb),(n4,0x11488cc205a852a478e64259bf15065ac8cdd8a)] Kq
private theorem v2:SixCovered ⟨2,6,2,2,0,0⟩ 6 843147 856915:=
 sixChecked [(n5,0x119b75cbad0ddc6fb3fe46d9bf9be766d8ceb03),(n5,0x119f938b417dc74380ca4721bfc2466c58cf4cc),(n5,0x11a2210a3c2b7525890a4721bfdc866c58cfca2),(n5,0x11a3d7eb2aca8ef23b063559be8a866c58d02cb),(n5,0x11a63a21bec615c632d634c9be97c66c58d0a5c),(n5,0x11a90fbff13cdaf2051e34d1beb5866c58d1352)] Kq
private theorem v3:SixCovered ⟨2,6,2,2,0,0⟩ 6 856915 905904:=
 sixChecked [(n5,0x11ac6239831a79ceab3a34d9bed8466c58d1dd7),(n5,0x11b002f0d0aac5afb91234e1befe266c58d2959),(n5,0x11b4ba7066c1551d76823509bf2c85a538d36a7),(n5,0x11b993f6c62a5e93c3ea3511bf5ee5a538d45f9),(n5,0x11bf71084f038663ff363539bf9b4504a4d578f),(n5,0x11c5c5ffa90d6e4fd1263549bfdd6504a4d6b8b),(n5,0x11cced94129ada7e8c663559c027e504a4d8212),(n5,0x11d4e5e779f0ff1b36323569c07aa504a4d9b2e),(n5,0x11ddb0c4052d99b0afc23581c0d66504a4db6cd),(n5,0x11e690b368a6a25503aa3599c132e504a4dd2af)] Kq
private theorem v4:SixCovered ⟨2,6,2,2,0,0⟩ 6 905904 971706:=
 sixChecked [(n6,0x12406bae595e4ee66b7e3999c1e9c5125cdf075),(n6,0x124ace72c01fb9bfb59e39b1c253a5125ce1031),(n6,0x1255b2f1163f05b6c5ba39d1c2c325125ce3175),(n6,0x1260eb55b88444032d8a39f1c335c5125ce539c),(n6,0x126c5739decb76e61de23a11c3aa45125ce765c),(n6,0x1276d95db71aed109bee3a29c414e5125ce964c),(n6,0x128123bc70a65c81ebc63a49c47de5125ceb57f),(n6,0x128b1dd99e6f53cdccee3a61c4e305125ced3b9)] Kq
private theorem v5:SixCovered ⟨2,6,2,2,0,0⟩ 6 971706 1012812:=
 sixChecked [(n7,0x12e749783bcf2530c3623e59c59d652014ef0bf),(n7,0x12f08d2044a609f814823e79c5fa652014f0c11),(n7,0x12f93959f7b024a94b5e3e89c650252014f259b),(n7,0x13013cf1786c23cf02623ea1c6a0252014f3d30),(n7,0x13088c9340958330c1863eb9c6e9452014f52af),(n7,0x130e99c28683ef1dd47a3ec1c724a52014f646a),(n7,0x13140295df27ad6e69463ed1c75a852014f744b)] Kq
private theorem v6:SixCovered ⟨2,6,2,2,0,0⟩ 6 1012812 1037030:=
 sixChecked [(n7,0x1318ddef34edecf2db663ed1c789852014f828e),(n7,0x131d2b9922e607dbd77a3ed1c7b3252014f8f24),(n7,0x1320f552b579a1b2f32e3ed1c7d7c52014f9a39),(n7,0x13244194b6d30bee8b823ed1c7f7a52014fa3ea),(n7,0x13272abed9429c54cb8e3f01c818452014fac6b),(n7,0x1329b0bae580aba468ba3ed1c82c252014fb3d0),(n7,0x132be0b705df5a01e4e63ee1c842c52014fba35),(n7,0x132dec5c8f072bf0807a2c81c69d852014fc148),(n7,0x1330a13282cb9cf25dfa2c81c6b7a52014fc975),(n7,0x1333c0584a99ac35db862c91c6d7452014fd2e5)] Kq
private theorem v7:SixCovered ⟨2,6,2,2,0,0⟩ 6 1037030 1091334:=
 sixChecked [(n8,0x138c111729b6e4d337fa3021c751252dccfddd8),(n8,0x13906093ad88e9bd25323039c77c452dccfea92),(n8,0x1395637f18aa2b81ecb23041c7ac852dccff950),(n8,0x139b2e61f9d4ae1629f23059c7e5a52dcd00a5a),(n8,0x13a1c1920026b4b8df423069c825652dcd01dab),(n8,0x13a942a7d78b355f6d623089c86f652dcd033b8),(n8,0x13b1a7fe0f27d8f9300a3099c8c0452dcd04c5a),(n8,0x13baeebd04207b5ba04230b9c91ae52dcd06783),(n8,0x13c5403241f661559b9230d9c97f452dcd085b7),(n8,0x13d0a757460ce94ec11e30f9c9edc52dcd0a705)] Kq
private theorem v8:SixCovered ⟨2,6,2,2,0,0⟩ 6 1091334 1150614:=
 sixChecked [(n9,0x1433b8f6b7bea4f9e21e34a9cac0c53b850cb11),(n9,0x1440c33163f89fbc175e34d1cb3d253b850f026),(n9,0x144e76f2ee9b22e53a563501cbc0453b8511713),(n9,0x145cbdcb35590b220f6e3531cc48853b8513f8d),(n9,0x146ab01b5e58858275463559ccccc53b85166fa),(n9,0x1478b68488ba72e637b23589cd52653b8518e95)] Kq
private theorem v9:SixCovered ⟨2,6,2,2,0,0⟩ 6 1150614 1204409:=
 sixChecked [(n10,0x14df5de46daba05753f63941ce35c5493d1b59d),(n10,0x14ed7cdb3102bfa1684a3969ceb905493d1dc74),(n10,0x14fb0f70ed6304a5f1663999cf3805493d201b7),(n10,0x15074f2642f62e50575639b1cfa865493d22347),(n10,0x1512f86f6916a1cc2e3639c9d01365493d24329),(n10,0x151dca5f1d84a8efc29239c9d07425493d260b8)] Kq
private theorem v10:SixCovered ⟨2,6,2,2,0,0⟩ 6 1204409 1271956:=
 sixChecked [(n11,0x158264e97229f380fa4e3d81d1368556f527c0e),(n11,0x158c5ef279d8bd7a71ba2c81cfb22556f5298a2),(n11,0x15983cbcb71b2b8cecae2c81d01a4556f52b936),(n11,0x15a5b3066de7e32ccf362c81d0904556f52de1c),(n11,0x15b4d1d1342807e772ea2c81d114a556f53078c),(n11,0x15c5b0ae4eb7f5114f022c81d1a82556f5335b0),(n11,0x15d85179d09f1e62717e2c81d24ac556f536893)] Kq
private theorem v11:SixCovered ⟨2,6,2,2,0,0⟩ 6 1271956 1391000:=
 sixChecked [(n12,0x164a6324cba48fd0cbc62ef9d34ca564b13a223),(n12,0x1661b314539fad7a42a62f51d41de564b13e01a),(n12,0x1679176c4a48c0af2e862fa1d4ee8564b141e13),(n12,0x169142e04fd8623e03723001d5c74564b145de2),(n13,0x1709631fc34722fab36e3391d70925726949f3e),(n13,0x17228fe2d6acb27a95c233e9d7e54572694dfd9),(n13,0x1739c385beb0b16bc7963439d8afa5726951b46),(n13,0x1745a1194ec616f1ca3a3421d90ee5726953997)] Kq
theorem n39Q:SixCovered ⟨2,6,2,2,0,0⟩ 6 262142 1391000:=(((v0.join (v1.join v2)).join (v3.join (v4.join v5))).join ((v6.join (v7.join v8)).join (v9.join (v10.join v11))))
private theorem v12:SixCovered ⟨5,6,2,2,0,0⟩ 3 655355 1380770:=
 sixChecked [(n14,0x1f6eba9daefdbaaa54147f905c663ef74e6882),(n15,0x218a5cab8c12da53a8d44090829842084fdfe4),(n16,0x2217f68fc947b92bdfd3aa9090bc420850db8e),(n17,0x25acf102ae6039bac4d48a90c572450a11dad5),(n17,0x263cee399b95666bd2949210e02e450a12b654),(n17,0x26bad885f50dd9712e13f010e4f8450a137de8),(n17,0x274205f5ac5f209c1553f810fdda450a144ec3),(n17,0x27c154054dd127edcdd400111532450a1511a1)] Kq
private theorem v13:SixCovered ⟨5,6,2,2,0,0⟩ 3 1380770 1750000:=
 sixChecked [(n18,0x2d28794349937b7319952b914f1e495795b9f9),(n18,0x2dad309b48282aaec69479114d6c4957966f1a),(n18,0x2e4a4b299c500e2abc14849167204957973c38),(n18,0x2edd8d7c94a0d70e6fd48f117f0c495797faa4),(n18,0x2f6c2e12567b6deaa613e1117c32495798b9a9),(n18,0x301428a233bd037d7e93ee1197564957999638),(n18,0x30b93f168311be10c353fb11b1e449579a6c81),(n18,0x30f0ab622375334d4013fd91ba7c49579ab3ef)] Kq
theorem n4aw:SixCovered ⟨5,6,2,2,0,0⟩ 3 655355 1750000:=(v12.join v13)
private theorem v14:SixCovered ⟨6,6,2,2,1,0⟩ 3 786426 1339240:=
 sixChecked [(n19,0x20fe426b6fcd93a883546a90896c3f3b4ff81c),(n20,0x1381ced924da8a8e294666b0131b681e3d5693522c58086b8114def),(n21,0x665a305a9ff374e0257bc54a868d68aeb2944b10d314448c5289ea),(n21,0x260d2f8de9b5835a8893af90dc7c448c537525),(n21,0x154e1ccae5a5cd0026aac73dc1d0997b5e53b890f9e0448c546f67)] Kq
private theorem v15:SixCovered ⟨6,6,2,2,1,0⟩ 3 1339240 1770000:=
 sixChecked [(n22,0x4b942b824546d1002b447de2166290de5d14bd91338a481295496c),(n22,0x16d9ee8748af27202bd0d1a1ab3c25458854131134d04812960f47),(n22,0x2c7712d1d1fb8b2cb1141e9150d6481296f4c9),(n22,0x169dbd57cff639202d1c2be535aaf2268b1429916c6e481297d621),(n22,0x2da527403c8ee588929385116ac64812989637),(n22,0x2e4ad5738b8699e4c553909186364812997b7f),(n22,0x28197642c5b761402eeb5ec07ca38a669f939c11a0b048129a5730),(n22,0x82904f0c37dd19402f6964403f3be0cd3d93a511b55c48129b020f)] Kq
theorem n4aK:SixCovered ⟨6,6,2,2,1,0⟩ 3 786426 1770000:=(v14.join v15)
private theorem v16:SixCovered ⟨6,6,2,2,2,0⟩ 6 786426 1157548:=
 sixChecked [(n23,0x21ebd5d1069c1341ec541f90b45a60ec91a9ab)] Kq
private theorem v17:SixCovered ⟨6,6,2,2,2,0⟩ 6 1157548 1770000:=
 sixChecked [(n24,0x267d2690e8c934fcf7548890e82a4512d3030c),(n24,0x272fc5798b2a342f9453eb90f6b04512d41d6c),(n24,0x27ddad4dc485a24e5693f59116604512d52765),(n25,0x2ad17e1959f70702f093d8112c8e4732960a84),(n25,0x2b83ccc537ecbd3a9913e3114b0647329708b5),(n25,0x2c3352f551f67b470253ee9168e2473297ffcf),(n25,0x2cca6f415d608120ed934f916aac473298db50),(n25,0x2d68b188a6413ba9ce935b11856c473299bcc8),(n25,0x2e15e81ef669472121536791a28247329ab0bd),(n25,0x2e4d0141fb439c563992c61191de47329b020f)] Kq
theorem n4aU:SixCovered ⟨6,6,2,2,2,0⟩ 6 786426 1770000:=(v16.join v17)
theorem n4bu:SixCovered ⟨7,6,3,2,2,0⟩ 3 917497 1810000:=
 sixChecked [(n26,0x29c118a4796d5d23f93a9ffa31528922552415c),(n27,0x2684ca388299a74fe1d4a910ff64425293a7de),(n28,0x28b0c99d5d489b85c3946b111d42437e14e45c),(n28,0x296a4506b1fdf1e3ed9475113e12437e15f10b),(n29,0x2ddfd8f1eac7d01d4a5451915ce649371720d0),(n29,0x2ec312b9352eb9768154601181b24937184a46),(n29,0x2f8adec977ab063aa113bc91890249371959d6),(n29,0x30616855018e58d8abd3cb91ab6649371a7493),(n29,0x31380833f0bd4646fb53d811cd2849371b8bb3),(n29,0x313f128097c751e859532f11b3ca49371b9e4f)] Kq
theorem n4bf:SixCovered ⟨7,6,2,2,1,0⟩ 3 917497 1810000:=
 sixChecked [(n30,0x299d9b502ea932062fd69ffa308fe9225520eed),(n31,0x264fb24e313f4c38c0946610f46044a0938cba),(n31,0x272811a1a0b7b4639993cf910aa044a094ea20),(n32,0x2a8bbc1f13fe486c7ad472113e9e470d55f90b),(n32,0x594acb5f0a8701202b528237cf592efdfb93d3914b6a470d571eb9),(n32,0x7212b250fe1eb1202c11ccfe4ebe1ddf1193df916c08470d582e16),(n32,0x2cc679a5ca4434ed87534591735c470d59372b),(n32,0x27fdf37c29d891402d826b5d8f114b5bd1935211930a470d5a43d8),(n32,0x47e67246c1aad1402e2b0e5fd2ff9fd397935d91af50470d5b3209),(n32,0x1c277ba9547db602e71a5e36a7add12f9d2c091a1d0470d5b9e4f)] Kq
theorem n4bH:SixCovered ⟨8,6,3,2,0,0⟩ 5 1048568 1890000:=
 sixChecked [(n33,0x2650c6e6702adb1e2414551104a464ff1428f8),(n34,0x27a3973a51985b2ec4d3c9111f025200d5a49d),(n35,0x2dd140b4a71f4343a8d4489152a4495796d358),(n35,0x2ebbf8b21668a3200894569178664957980663),(n35,0x2f90860c90d3bde15713b51181ce495799242e),(n35,0x306fbbb77d2b7911fc93c391a54849579a49c2),(n35,0x31495d3b19cab4ab5893d211c7a849579b63f3),(n35,0x32273a33d587aeab06d33791cffc49579c9145),(n35,0x325c440e0ef6aba8b3d33b91d85649579cd6cf)] Kq
theorem n4bJ:SixCovered ⟨9,6,2,2,0,0⟩ 0 1179639 1950000:=
 sixChecked [(n36,0x273ca78bdadaf5a9e51407111bf0448f1544d7),(n37,0x2b4997d222f7a9dd2cd4229149cc449516b35e),(n38,0x2edb9531bdbf3def8f9461117fb24957983809),(n38,0x2fe46d9baebe354a6713c411919a4957999bc4),(n38,0x30fa80632e71204baf93d511bd8649579b06d4),(n38,0x31f8189fcc1b4e71f3133d11cb0649579c5c17),(n38,0x3309b6e1e4185d60ce534f91f5b849579dc12f)] Kq
theorem n36O:SixCovered ⟨11,6,2,2,1,0⟩ 5 1441781 2050000:=
 sixChecked [(n39,0x2d7a4c2f5cc7e7bd6313fc91994a6943599476),(n40,0x2e3cc3704915eb94f9d33191ace654f15b5c56),(n40,0x2f3bbf26e0c61a565fd2a811beea54f15cd34a),(n40,0x300c01e9cd25601d7c92b411e0c054f15dfb4d),(n40,0x30de6bfdf28ac6b546d22c91e94c54f15f31f2),(n40,0xefedc6aaef60d5398030ec2d51ea03ceb301919d11d13854f15f47cf)] Kq
theorem n36B:SixCovered ⟨10,6,2,2,0,0⟩ 6 1310710 1990000:=
 sixChecked [(n41,0x2b9c0d79d4982aeb2fd3a31173e86980d8c0c0),(n42,0x2dd728ae27f21598d4d33691905a5543da523c),(n42,0x2eb92e52cf2ca0dd7e134311b55e5543db8f46),(n42,0x2f816537757ad3b86452b491bde45543dcb5f0),(n42,0x304bf6b88534740f6e92c111dec05543ddd369),(n42,0x30a8461ef8b70cbcafd23011d3be5543de5d6f)] Kq
theorem n37q:SixCovered ⟨12,6,2,2,1,0⟩ 5 1572852 2120000:=
 sixChecked [(n43,0x3004b0abd3c494ef8853bb91d1d06a395bddd4),(n44,0x2f40954c820b70a894129591d35a54685db039),(n44,0x302da979c46d1524c1d21211e11454685f119e),(n44,0x75af84a2a2d1d8030f74e329e3fd426fbd21e1201c654686036c6),(n44,0xe6b718b78cfa8ebf80310ac2d45ecbd49547110811d096546860593f)] Kq
theorem n37d:SixCovered ⟨11,6,3,2,1,0⟩ 6 1441781 2050000:=
 sixChecked [(n45,0x2f1786a7f5b36035f0141a91b2206a78da444a),(n46,0x31528c16fc592dcff6d3f911d8746bae5bbfaa),(n47,0x6e9476212cc41d602ede3b15359efebf49d29011c33c54685d21fb),(n47,0x2fa003e0cffa30104f129b91e30c54685e392d),(n47,0x3052d1e7926931baac521491e72c54685f47cf)] Kq
theorem n37x:SixCovered ⟨12,6,2,2,2,0⟩ 5 1572852 2120000:=
 sixChecked [(n48,0x3053270efbb1ff95fe93bf11de366a395c460c),(n49,0x2f85e3417028d4065dd29911de9c54685e13da),(n49,0x306eda4e4823e2bfd5521611ebb254685f70c1),(n49,0x310f37af42b82894f8d21f9205a6546860593f)] Kq
theorem n37G:SixCovered ⟨12,6,3,2,2,0⟩ 0 1572852 2120000:=
 sixChecked [(n50,0x2deb96629a979fe925932991b61c48875bbbc8),(n51,0x332f5e42d3dc95e1ef53919201d646709dc664),(n51,0x347c1bde90b09b25fa53029218b046709f7cf5),(n51,0x3527c6d97b5ccc7a04530d1232bc4670a0593f)] Kq
theorem n38P:SixCovered ⟨15,6,3,2,0,0⟩ 1 1966065 2300000:=
 sixChecked [(n52,0x320f73de5198ca4d4b125992227646a721025f),(n53,0x36cdb73fbd50a1de6b526f125c9a4638230026),(n54,0x3744888164a054fbe7d1e792434e4670a3185f)] Kq
theorem n38f:SixCovered ⟨13,6,3,2,1,0⟩ 4 1703923 2160000:=
 sixChecked [(n55,0x2fa0428983181a34ab930611e0c454ba9d774e),(n56,0x343c03cbc8d659cc27d2ea120e9c5758df49f3),(n56,0x35887c67aed6ebbbb552fd9240d45758e0f57f)] Kq
theorem n37U:SixCovered ⟨13,6,2,2,2,0⟩ 0 1703923 2160000:=
 sixChecked [(n57,0x2f28a825a6acc78de3931a11e47447459d794e),(n58,0x346dff3b1ee6308e2452f812186046641f8bff),(n58,0x3587eb5254f59fadd993089242f4466420f57f)] Kq
theorem n37O:SixCovered ⟨13,6,2,2,1,0⟩ 1 1703923 2160000:=
 sixChecked [(n59,0x300d26db82579cea1e137911ed2a44a31d33fa),(n60,0x3433b3c4ad1aaab8be138f1229d246641f2e50),(n60,0x358963c943ef9db2989306924290466420f57f)] Kq
theorem n38J:SixCovered ⟨15,6,2,2,0,0⟩ 2 1966065 2300000:=
 sixChecked [(n61,0x32bc6147a4b93b4d7112389228c0475ea17b76),(n62,0x3761caf11aaa742ba692851263b04670a3185f)] Kq
theorem n38X:SixCovered ⟨15,6,3,2,2,0⟩ 4 1966065 2300000:=
 sixChecked [(n63,0x3352b0dd415896075f523b123eaa475ea2481c),(n64,0x374725314570aaa2ead275926080576863185f)] Kq
theorem n39s:SixCovered ⟨16,6,3,2,2,0⟩ 4 2097136 2340000:=
 sixChecked [(n65,0x37f213098b8cad48b2d2879274d4576863b49f)] Kq
theorem n39D:SixCovered ⟨17,6,3,2,0,0⟩ 2 2228207 2390000:=
 sixChecked [(n66,0x345622ffbfa84ca0cc51d29262f646a72477ef)] Kq
end Aster71.Step14
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Peak7114Low
open Aster71.Step14 Aster71.Swell
def n0aI(b u r t:ℕ):=
 ∀g,g≤u→ ¬excludedSlope b u g→ SixReady14 b u r t g (altStart b u) (altEnd b u)
theorem n4TQ:n0aI 2 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n39K
 · exact .fixed n39L
 · exact .fixed n39M
 · exact .fixed n39N
 · exact .fixed n39O
 · exact .fixed n39P
 · exact .fixed n39Q

theorem n4TR:n0aI 3 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n39R
 · exact .fixed n39S
 · exact .fixed n39T
 · exact .fixed n39U
 · exact .fixed n39V
 · exact .fixed n39W
 · exact .fixed n39X

theorem n4TS:n0aI 3 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n39Y
 · exact .fixed n39Z
 · exact .fixed n4aa
 · exact .fixed n4ab
 · exact .fixed n4ac
 · exact .fixed n4ad
 · exact .fixed n4ae

theorem n4TT:n0aI 4 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4af
 · exact .fixed n4ag
 · exact .fixed n4ah
 · exact .fixed n4ai
 · exact .fixed n4aj
 · exact .fixed n4ak
 · exact .fixed n4al

theorem n4TU:n0aI 4 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4am
 · exact .fixed n4an
 · exact .fixed n4ao
 · exact .fixed n4ap
 · exact .fixed n4aq
 · exact .fixed n4ar
 · exact .fixed n4as

theorem n4TV:n0aI 5 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4at
 · exact .fixed n4au
 · exact .fixed n4av
 · exact .fixed n4aw
 · exact .fixed n4ax
 · exact .fixed n4ay
 · exact .fixed n4az

theorem n4TW:n0aI 5 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4aA
 · exact .fixed n4aB
 · exact .fixed n4aC
 · exact .fixed n4aD
 · exact .fixed n4aE
 · exact .fixed n4aF
 · exact .fixed n4aG

theorem n4TX:n0aI 6 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n4aH n4aO
 · exact .pair n4aI n4aP
 · exact .pair n4aJ n4aQ
 · exact .pair n4aK n4aR
 · exact .pair n4aL n4aS
 · exact .pair n4aM n4aT
 · exact .pair n4aN n4aU

theorem n4TY:n0aI 6 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n4aV n4a2
 · exact .pair n4aW n4a3
 · exact .pair n4aX n4a4
 · exact .pair n4aY n4a5
 · exact .pair n4aZ n4a6
 · exact .pair n4a0 n4a7
 · exact .pair n4a1 n4a8

theorem n4TZ:n0aI 7 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n4bc n4bg
 · exact .pair n4bd n4bh
 · exact .pair n4be n4bi
 · exact .pair n4bf n4bj
 · exact .fixed n4a9
 · exact .fixed n4ba
 · exact .fixed n4bb

theorem n4T0:n0aI 7 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n4bn n4br
 · exact .pair n4bo n4bs
 · exact .pair n4bp n4bt
 · exact .pair n4bq n4bu
 · exact .fixed n4bk
 · exact .fixed n4bl
 · exact .fixed n4bm

theorem n4T1:n0aI 8 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4bv
 · exact .fixed n4bw
 · exact .fixed n4bx
 · exact .fixed n4by
 · exact .fixed n4bz
 · exact .fixed n4bA
 · exact .fixed n4bB

theorem n4T2:n0aI 8 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4bC
 · exact .fixed n4bD
 · exact .fixed n4bE
 · exact .fixed n4bF
 · exact .fixed n4bG
 · exact .fixed n4bH
 · exact .fixed n4bI

theorem n4T3:n0aI 9 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4bJ
 · exact .fixed n4bK
 · exact .fixed n4bL
 · exact .fixed n4bM
 · exact .fixed n4bN
 · exact .fixed n4bO
 · exact .fixed n4bP

theorem n4T4:n0aI 9 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4bQ
 · exact .fixed n4bR
 · exact .fixed n4bS
 · exact .fixed n4bT
 · exact .fixed n4bU
 · exact .fixed n4bV
 · exact .fixed n4bW

theorem n4TA:n0aI 10 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n36v
 · exact .fixed n36w
 · exact .fixed n36x
 · exact .fixed n36y
 · exact .fixed n36z
 · exact .fixed n36A
 · exact .fixed n36B

theorem n4TB:n0aI 10 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n36C
 · exact .fixed n36D
 · exact .fixed n36E
 · exact .fixed n36F
 · exact .fixed n36G
 · exact .fixed n36H
 · exact .fixed n36I

theorem n4TC:n0aI 11 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n36J n36Q
 · exact .pair n36K n36R
 · exact .pair n36L n36S
 · exact .pair n36M n36T
 · exact .pair n36N n36U
 · exact .pair n36O n36V
 · exact .pair n36P n36W

theorem n4TD:n0aI 11 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n36X n37e
 · exact .pair n36Y n37f
 · exact .pair n36Z n37g
 · exact .pair n37a n37h
 · exact .pair n37b n37i
 · exact .pair n37c n37j
 · exact .pair n37d n37k

theorem n4TE:n0aI 12 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n37l n37s
 · exact .pair n37m n37t
 · exact .pair n37n n37u
 · exact .pair n37o n37v
 · exact .pair n37p n37w
 · exact .pair n37q n37x
 · exact .pair n37r n37y

theorem n4TF:n0aI 12 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n37z n37G
 · exact .pair n37A n37H
 · exact .pair n37B n37I
 · exact .pair n37C n37J
 · exact .pair n37D n37K
 · exact .pair n37E n37L
 · exact .pair n37F n37M

theorem n4TG:n0aI 13 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n37N n37U
 · exact .pair n37O n37V
 · exact .pair n37P n37W
 · exact .pair n37Q n37X
 · exact .pair n37R n37Y
 · exact .pair n37S n37Z
 · exact .pair n37T n38a

theorem n4TH:n0aI 13 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n38b n38i
 · exact .pair n38c n38j
 · exact .pair n38d n38k
 · exact .pair n38e n38l
 · exact .pair n38f n38m
 · exact .pair n38g n38n
 · exact .pair n38h n38o

theorem n4TI:n0aI 14 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n38p
 · exact .fixed n38q
 · exact .fixed n38r
 · exact .fixed n38s
 · exact .fixed n38t
 · exact .fixed n38u
 · exact .fixed n38v

theorem n4TJ:n0aI 14 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n38w
 · exact .fixed n38x
 · exact .pair n38z n38D
 · exact .pair n38A n38E
 · exact .pair n38B n38F
 · exact .pair n38C n38G
 · exact .fixed n38y

theorem n4TK:n0aI 15 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n38H
 · exact .fixed n38I
 · exact .fixed n38J
 · exact .fixed n38K
 · exact .fixed n38L
 · exact .fixed n38M
 · exact .fixed n38N

theorem n4TL:n0aI 15 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n38O
 · exact .fixed n38P
 · exact .pair n38S n38V
 · exact .pair n38T n38W
 · exact .pair n38U n38X
 · exact .fixed n38Q
 · exact .fixed n38R

theorem n4TM:n0aI 16 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n38Y
 · exact .fixed n38Z
 · exact .fixed n39a
 · exact .pair n39d n39f
 · exact .pair n39e n39g
 · exact .fixed n39b
 · exact .fixed n39c

theorem n4TN:n0aI 16 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n39i n39o
 · exact .pair n39j n39p
 · exact .pair n39k n39q
 · exact .pair n39l n39r
 · exact .pair n39m n39s
 · exact .pair n39n n39t
 · exact .fixed n39h

theorem n4TO:n0aI 17 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n39u
 · exact .fixed n39v
 · exact .fixed n39w
 · exact .fixed n39x
 · exact .fixed n39y
 · exact .fixed n39z
 · exact .fixed n39A

theorem n4TP:n0aI 17 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n39B
 · exact .fixed n39C
 · exact .fixed n39D
 · exact .fixed n39E
 · exact .pair n39G n39I
 · exact .pair n39H n39J
 · exact .fixed n39F

theorem sixPlan_quad6{b r:ℕ}(hl:2≤b)(hr:b≤17)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  n0aI b 6 r 2:=by
 interval_cases r
 · interval_cases b
   · exact n4TQ
   · exact n4TR
   · exact n4TT
   · exact n4TV
   · exact n4TX
   · exact n4TZ
   · exact n4T1
   · exact n4T3
   · exact n4TA
   · exact n4TC
   · exact n4TE
   · exact n4TG
   · exact n4TI
   · exact n4TK
   · exact n4TM
   · exact n4TO
 · interval_cases b
   · exact n4TS
   · exact n4TU
   · exact n4TW
   · exact n4TY
   · exact n4T0
   · exact n4T2
   · exact n4T4
   · exact n4TB
   · exact n4TD
   · exact n4TF
   · exact n4TH
   · exact n4TJ
   · exact n4TL
   · exact n4TN
   · exact n4TP

end Peak7114Low
