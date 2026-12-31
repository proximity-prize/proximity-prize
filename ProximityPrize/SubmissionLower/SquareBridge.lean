import ProximityPrize.SubmissionLower.SquareWindow
import ProximityPrize.SubmissionLower.SquareSelect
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
