import ProximityPrize.SubmissionLower.Stronger18
import ProximityPrize.SubmissionLower.FluxClear18
/-! Pad only the speed upper bounds. The screening budget and all
coefficient counts use the actual b and u. -/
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
namespace Padded18
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => visible P G₂ J₀ I₀
theorem run_or_guard
  (hp:Full fam J₀ P b u I₀)(g:MidConcrete k fam J₀)
  (hφ:principal φ P)(hf:Fractions φ.toRingHom)
  (hd:Follows φ P g.d δ₀)(hdg:P.degreeOf 3=2)
  (hh:b≤39):
  Runs18 P g.d J₀ screen (2*max b 8-4) (2*max u 7-10)∨Plane.Flux18.Safe φ δ₀ (width P):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 P)≠0:=fun h=>
  partial_out hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hw:WeightCap Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 rcases Plane.Flux18.speed_or_guard hφ hf hn hd hdg (b:=max b 8)
   (u:=max u 7) (hp.degree.le.trans (le_max_left ..)) (le_max_right ..) (by omega)
   (hw.mono (le_max_left ..)) (le_max_right ..) with ⟨R,V,hq⟩|h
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
  (hbh:H.totalDegree≤39)
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hguard:Plane.Flux18.Safe φ δ₀ (width (toE H))→False)
  (hplan:Angular18.Screened H.totalDegree (Raw.index H) n j q c d
   (2*max H.totalDegree 8-4) (2*max (Raw.index H) 7-10)):False:=by
 obtain⟨hG,hno⟩:=Flux18.screening hh.full hdg
 rcases run_or_guard hh.full g hφ hf hd hdg hbh with hrun|h
 · exact Angular18.finish_visible τ hh g hH hl hφ hf hd hdg hfit hG hno hrun hplan
 exact hguard h
open Plane
structure Plans(b u n j:ℕ):Prop where
 short:Angular18.Screened b u n j (min u 8) 4 6 (2*max b 8-4) (2*max u 7-10)
 high:8<u→ Angular18.Screened b u n j (min u 12) (max 4 ((min u 12+1)/2)) 12 (2*max b 8-4) (2*max u 7-10)
/-- Both screened branches only use the double schedule to rule out
the bounded guard. This does not require an a priori full multiplicity bound. -/
theorem regular
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:YClip18.Strong H.totalDegree (Raw.index H) (YClip18.excess H) n j)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)(hm:¬ Multiplicity φ δ₀ 2)
  (hbh:H.totalDegree≤39)
  (hplan:Plans H.totalDegree (Raw.index H) n j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 (toE H))≠0:=fun h=>
  partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hwide:=width_of_not_multiplicity hφ hn hd hm
 have hlead:∀ν∈(toE H).support,ν 3=2→ν 2=0:=
  fun ν hν he=>leading_of_not_multiplicity hφ hn hd hm ν hν (he.trans hdg.symm)
 have hcap:=(width_bound _).trans hh.full.index.le
 have hsafe:=YClip18.safe_impossible τ hh g hH hl hφ hf hs hd hdg
 by_cases hsmall:width (toE H)≤8
 · have hfit:Angular18.Fits φ (toE H) δ₀ (min (Raw.index H) 8) 4 6:=
    Angular18.Fits.short hdg (le_min hcap hsmall)
     ((Angle18.width_range hdg hlead).2.trans (by omega))
   exact finish τ hh g hH hl hφ hf hd hdg hbh hfit hsafe hplan.short
 have hu':8<Raw.index H:=by omega
 have hfit:Angular18.Fits φ (toE H) δ₀ (min (Raw.index H) 12)
   (max 4 ((min (Raw.index H) 12+1)/2)) 12:=
  Angular18.Fits.regular hdg (le_min hcap (by omega)) hlead
   (fun _=>Angular18.stronger hφ hf hn hd ((hh.full.degree.le.trans hbh).trans_lt (by decide)) hdg (by omega))
 exact finish τ hh g hH hl hφ hf hd hdg hbh hfit hsafe (hplan.high hu')
theorem bound_plain
  (hl:Reach18.High b u (unit18*q) j)
  (hs:Reach18.Strong b u (unit18*q) j)
  (h₀:Reach18.Linear b u (unit18*q) j 6 1)
  (hbh:b≤39)(hu':u≤17)
  (hplan:Plans b u (unit18*q) j):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 have hx:=p.widebox r.toAtom
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 have hstrong:=YClip18.Strong.plain (γ:=YClip18.excess H) hs
 obtain⟨_,hm⟩:=YClip18.rigid hτ r g c.fixed hx hl hu' hφ hf hstrong
 have hdeg:=(YClip18.joint hτ r g c.fixed hx hl hu' hφ hf hstrong
  (YClip18.Linear.plain h₀)).1
 exact regular hτ r g hx hl hφ hf hstrong hd hdeg (hm _ hd) hbh hplan
end Padded18
end Aster71.Swell
end
