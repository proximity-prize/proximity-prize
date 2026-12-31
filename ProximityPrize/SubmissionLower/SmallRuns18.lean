import ProximityPrize.SubmissionLower.PaddedBridge18
import ProximityPrize.SubmissionLower.LineResult18
import ProximityPrize.SubmissionLower.FluxGuard18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! Route the proved linear exclusion and the strong schedule to the padded quadratic bound. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.FluxEight18
open Finset
open scoped Classical
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open Deck
variable{b u q j:ℕ}
theorem plain
  (hl:Reach18.High b u (unit18*q) j)
  (hs:Reach18.Strong b u (unit18*q) j)
  (h₀:LineResult18 b u q)
  (hbh:b≤39)(hu:u≤8)
  (hplan:Angular18.Screened b u (unit18*q) j (min u 8) 4 6
   (2*max b 8-4) (2*max u 7-10)):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 have hlow:=h₀ p r hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 have hx:=p.widebox r.toAtom
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 have hstrong:=YClip18.Strong.plain (γ:=YClip18.excess H) hs
 obtain⟨hdg,hm⟩:=YClip18.rigid hτ r g c.fixed hx hl (hu.trans (by decide)) hφ hf hstrong
 have hdeg:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3=2:=by
  omega
 exact Padded18.regular hτ r g hx hl hφ hf hstrong hd hdeg (hm _ hd) hbh ⟨hplan,by omega⟩
end Aster71.Swell.FluxEight18
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable{v:ℕ}
theorem quick_small[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)(ha₀:pd 3 (pd 3 H)≠0)
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤b)(hl:3≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:6≤u)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)(ht₀:12*b*t<2130706433)
  (he:v=1∨v=2∧((discr H).degreeOf 2%2=0∨7≤u)):
  ∃R V,Quick d₀ H R V (2*b-4) (2*u-8-v):=by
 obtain⟨h,s,heq⟩:=package hp hφ hH hd ha₀ ha hb (by omega) hh
 obtain⟨W,Q,U,V,hW,hu,hv,hwq,hsharp⟩:=h.peel_acceleration s hf hz ht hx hr hm ht₀ (C₀:=rootPart H) rfl
 let A₀:=pd 3 (pd 3 H)
 let B₀:=middle H
 let Δ₀:=discr H
 have hn:discr H≠0:=fun e=>pow_ne_zero 2 hH (h.sq.trans (by rw[e,map_zero]))
 have hn':W*Q≠0:=hW ▸ hn
 have hl':active (W*Q) 2:=hW ▸ h.disc
 have hdeg:=hf.half hp hφ hH hz ht hx hH hl' (W:=1)
  (kept_iff.mp WeightCap.one) one_ne_zero (h.sq.trans (congrArg φ hW))
  (quadratic_out hp hd h.linear) (by rwa[mul_one])
 have hdeg':1≤Δ₀.degreeOf 2:=by
  unfold Δ₀
  rw[hW,degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]
  omega
 have h₀:Δ₀.totalDegree≤2*b-2:=
  total_of_cap (disc_bound (WeightCap.of_total hb) (by change 2*1≤b;omega))
 have h₁:Δ₀.weightedTotalDegree Fin.val≤2*u-6:=
  Finset.sup_le_iff.mpr (disc_bound hw hs)
 have hvv:v≤2:=by omega
 obtain⟨hWb,hWu⟩:W.totalDegree≤b-2∧W.weightedTotalDegree Fin.val≤u-3-v:=by
  rcases he with he|⟨he,he' | he'⟩
  · exact cost_gap hW hn hwq hdeg h₀ h₁ hs (Or.inl he)
  · exact cost_gap hW hn hwq hdeg h₀ h₁ hs (Or.inr ⟨he,he'⟩)
  have hwb:=(cost_gap hW hn hwq hdeg h₀ h₁ hs (v:=1) (Or.inl rfl)).1
  have hwu:=improved_cost h.coeff ha₀ (quad_ranges hw hs).2.2 hn hW rfl hu hv hsharp hwq hdeg h₁ he'
  exact⟨hwb,by omega⟩
 let L:=2*A₀*(W*1)
 let N:=numerator d₀ A₀ B₀ 1 W U V
 have hL:active L 2:=low_mul
  (low_mul low_two (h.coeff.weaken (by decide))) (by rw[mul_one];exact(low_factor hl' hn').1)
 have he':Δ₀=W*(1*Q):=by rw[one_mul];exact hW
 have hu':U*(1*Q)=A₀*pathD d₀ Δ₀-B₀*pd 2 Δ₀:=by rw[one_mul];exact hu.symm
 have hv':Q*V=pathD d₀ Δ₀*B₀-pd 2 Δ₀*rootPart H:=by rw[mul_comm];exact hv.symm
 have hm':φ N=φ L*δ (φ TT):=
  hf.velocity7 h.coeff h.coeffnz h.mid h.disc h.sq h.form h.nz rfl he' hu' hv'
 refine⟨L,N,hL,?_,?_,rapid_nonzero he' heq,rapid_contact hp hH hf hm'⟩
 · obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
   have ha':WeightCap (fun _=>1) (b-2) (W*1):=by rw[mul_one];exact WeightCap.of_total hWb
   exact fast_size he' hn hu' hv' ha₁ hb₁ hc₁ ha'
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change b-2+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
    (by rw[weighed_singleton];exact hdeg'.trans (degreeOf_le_totalDegree Δ₀ 2)) (after_one 3)
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges hw hs
 have ha':WeightCap Fin.val (u-3-v) (W*1):=by rw[mul_one];exact Finset.sup_le_iff.mp hWu
 exact fast_size he' hn hu' hv' ha₁ hb₁ hc₁ ha' hs (by decide:(2:Coord).val+1=(3:Coord).val)
  (by change u-3-v+(u-6)+1≤_;omega) (Nat.zero_le _)
  (by have:=val_bound Δ₀;change 2≤_;omega) (after_index 3)
theorem speed_small[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:3≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:6≤u)(hs':v=1∨(v=2∧7≤u))
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)(ht₀:12*b*t<2130706433):
  ∃R V,Quick d₀ H R V (2*b-4) (2*u-8-v):=by
 obtain⟨c,_,hc⟩:=Slope18.affine_cost hp (Slope18.affine_integral hf ht hz hx)
 rw[hd] at hc
 have ha:active (pd 3 (pd 3 H)) 1:=by
  have cap:WeightCap (Slope18.scale (c+3)) ((c+3)*2) H:=cap_equiv.mp hc
  have cap₀:WeightCap (Slope18.scale (c+3)) 0 (pd 3 (pd 3 H)):=
   ((cap.pd 3).pd 3).mono (by simp[Slope18.scale];omega)
  intro i hi
  obtain⟨ν,hν,hi⟩:=(mem_vars_iff_mem_support i).mp hi
  have hv:=cap₀ ν hν
  rw[Slope18.scale_eq] at hv
  have hi':=Finsupp.mem_support_iff.mp hi
  by_contra hg
  have:i=2∨i=3:=by omega
  rcases this with rfl|rfl
  · omega
  rw[add_mul] at hv
  omega
 have hv:=quick_small hp hφ hH hd (second_ne_zero hd) ha hb hl hh hw (by omega) hf hz ht hx hr hm ht₀
  (v:=v) (hs'.imp_right fun h=>⟨h.1,.inr h.2⟩)
 exact hv
theorem speed_or_double_small[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:Follows φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:3≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:6≤u)(hs':v=1∨(v=2∧7≤u)):
  (∃R V,Quick d₀ H R V (2*b-4) (2*u-8-v))∨BoundedDouble φ δ b:=by
 by_cases hq:∃R V,Quick d₀ H R V (2*b-4) (2*u-8-v)
 · exact .inl hq
 right
 intro z m t hz ht hr hm ht₀
 obtain⟨D,hD,hf⟩:=has_flow hd hn
 refine⟨fun i=>if i=0 then axis φ 2 else 1,linearIndependent_fin2.mpr ?_⟩
 simp only[one_ne_zero,↓reduceIte]
 refine⟨one_ne_zero,fun a ha=>hq (speed_small hp hφ hn hdeg hb hl hh hw hs hs' hD (hf _ hz) ht ?_ hr hm ht₀)⟩
 rw[←ha,Algebra.smul_def,mul_one]
 exact a.property
theorem speed_or_guard_small[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:Follows φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:3≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:6≤u)(hs':v=1∨(v=2∧7≤u)):
  (∃R V,Quick d₀ H R V (2*b-4) (2*u-8-v))∨Safe φ δ (Banner.width H):=
 (speed_or_double_small hp hφ hn hd hdeg hb hl hh hw hs hs').imp_right
  (BoundedDouble.guard hp hφ hn hd hb hh)
end Flux18
end Aster71.Plane
end
end
section
set_option autoImplicit false
end
section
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
namespace ShortRows18
variable{β:ℕ}
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => visible P G₂ J₀ I₀
theorem run_or_guard
  (hp:Full fam J₀ P b u I₀)(g:MidConcrete k fam J₀)
  (hφ:principal φ P)(hf:Fractions φ.toRingHom)
  (hd:Follows φ P g.d δ₀)(hdg:P.degreeOf 3=2)
  (hb:b≤β)(hl:3≤β)(hh:β≤39)(hs:2*β-4≤s)
  (hu:6≤u)(hv:v=1∨(v=2∧7≤u)):
  Runs18 P g.d J₀ screen s (2*u-8-v)∨Plane.Flux18.Safe φ δ₀ (width P):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 P)≠0:=fun h=>
  partial_out hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hw:WeightCap Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 rcases Plane.Flux18.speed_or_guard_small hφ hf hn hd hdg (hp.degree.le.trans hb)
   hl hh hw hu hv with ⟨R,V,hq⟩|h
 · have hs':=hq.first
   have hq':Plane.Quick g.d P R V s (2*u-8-v):=
    ⟨hq.lower,⟨hs'.denom.mono hs,hs'.rate.mono hs,fun i=>(hs'.velocity i).mono
     (Nat.add_le_add_left hs _),hs'.start.trans hs⟩,hq.second,hq.regular,hq.contact⟩
   have hs:screen⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
   exact .inl (Runs18.fast (g.jets_at (hs.trans hp.inside)) (fun z hz=>hp.vanishes z (hs hz))
    (fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2) hq' (fun _ hz=>(mem_filter.mp hz).2))
 exact .inr h
theorem plain
  (hl:Reach18.High b u (unit18*q) j)
  (hs:Reach18.Strong b u (unit18*q) j)
  (h₀:LineResult18 b u q)
  (hβ:b≤β)(hbl:3≤β)(hbh:β≤39)(hs₀:2*β-4≤s)
  (hu:u≤7)(hu':6≤u)(hv:v=1∨(v=2∧7≤u))
  (hplan:Angular18.Screened b u (unit18*q) j u 4 6 s (2*u-8-v)):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 have hlow:=h₀ p r hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 have hx:=p.widebox r.toAtom
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 have hstrong:=YClip18.Strong.plain (γ:=YClip18.excess H) hs
 obtain⟨hdg,hm⟩:=YClip18.rigid hτ r g c.fixed hx hl (hu.trans (by decide)) hφ hf hstrong
 have hdeg:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3=2:=by
  omega
 obtain⟨hG,hno⟩:=Flux18.screening r.full hdeg
 rcases run_or_guard r.full g hφ hf hd hdeg hβ hbl hbh hs₀ hu' hv with hrun|h
 · let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
   have hn:φ (pderiv 3 (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H))≠0:=fun h=>
    partial_out r.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
   have hlead:∀ν∈(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).support,ν 3=2→ν 2=0:=
    fun ν hν he=>Plane.leading_of_not_multiplicity hφ hn hd (hm _ hd) ν hν (he.trans hdeg.symm)
   have hcap:=(width_bound _).trans r.full.index.le
   have hfit:=Angular18.Fits.short (φ:=φ) (δ₀:=δ₀) hdeg hcap
    (show Angle18.width (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H)≤4 from
     (Angle18.width_range hdeg hlead).2.trans (by omega))
   exact Angular18.finish_visible hτ r g hx hl hφ hf hd hdeg hfit hG hno hrun hplan
 exact YClip18.safe_impossible hτ r g hx hl hφ hf hstrong hd hdeg h
end ShortRows18
end Aster71.Swell
end
end
