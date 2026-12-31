import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.TwinJetCase
import ProximityPrize.SubmissionLower.TwinJetWitnessBand
import ProximityPrize.SubmissionLower.TwinJetGuard
import ProximityPrize.SubmissionLower.UpperSinglePlain
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.Quad107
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
