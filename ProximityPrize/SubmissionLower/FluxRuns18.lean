import ProximityPrize.SubmissionLower.FluxGuard18
import ProximityPrize.SubmissionLower.AngularView18
/-! A screened motion for quadratic interpolation. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
 {μ:I→ℕ}{J:Finset I}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
open Deck
namespace Flux18
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => visible P G₂ J₀ I₀
theorem screening(hp:Full fam J₀ P b u I₀)(hdg:P.degreeOf 3=2):
  G₂∈flat.frame E (b-2) (u-6)∧ ¬ P∣G₂:=by
 have hw:WeightCap Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 constructor
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨(((WeightCap.of_total hp.degree.le).pd 3).pd 3).mono
    (by change b-1-1≤b-2;omega),((hw.pd 3).pd 3).mono (by change u-3-3≤u-6;omega)⟩
 have hn:=Plane.Flux18.second_ne_zero hdg
 rintro ⟨Q,hQ⟩
 have hv:P*Q≠0:=hQ ▸ hn
 have h₁:=degreeOf_pderiv_le_sub_one 3 (pderiv 3 P)
 have h₂:=degreeOf_pderiv_le_sub_one 3 P
 rw[hQ,degreeOf_mul_eq (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv)] at h₁
 omega
theorem run_or_guard
  (hp:Full fam J₀ P b u I₀)(g:MidConcrete k fam J₀)
  (hφ:principal φ P)(hf:Fractions φ.toRingHom)
  (hd:Follows φ P g.d δ₀)(hdg:P.degreeOf 3=2)
  (hl:8≤b)(hh:b≤39)(hu:7≤u):
  Runs18 P g.d J₀ screen (2*b-4) (2*u-10)∨Plane.Flux18.Safe φ δ₀ (width P):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 P)≠0:=fun h=>
  partial_out hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hw:WeightCap Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 rcases Plane.Flux18.speed_or_guard hφ hf hn hd hdg hp.degree.le hl hh hw hu with ⟨R,V,hq⟩|h
 · have hs:screen⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
   exact .inl (Runs18.fast (g.jets_at (hs.trans hp.inside)) (fun z hz=>hp.vanishes z (hs hz))
    (fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2) hq (fun _ hz=>(mem_filter.mp hz).2))
 exact .inr h
theorem finish
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:7≤Raw.index H)
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hguard:Plane.Flux18.Safe φ δ₀ (width (toE H))→False)
  (hplan:Angular18.Screened H.totalDegree (Raw.index H) n j q c d
   (2*H.totalDegree-4) (2*Raw.index H-10)):False:=by
 obtain⟨hG,hno⟩:=screening hh.full hdg
 rcases run_or_guard hh.full g hφ hf hd hdg hbl hbh hu with hrun|h
 · exact Angular18.finish_visible τ hh g hH hl hφ hf hd hdg hfit hG hno hrun hplan
 exact hguard h
end Flux18
end Aster71.Swell
end
