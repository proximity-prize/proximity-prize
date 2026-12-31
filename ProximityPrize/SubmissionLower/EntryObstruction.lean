import ProximityPrize.SubmissionLower.EntryForcedCheck
import ProximityPrize.SubmissionLower.EntryForcedCurve
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Aster71.Contact.JointSeed Aster71.Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {P:Ideal (MvPolynomial Coord E)}{H Q:MvPolynomial Coord E}
 {b w m v l:ℕ}{f:Family}{T S:Finset K}{y:K→ Coord→E}{B:Box Coord}
local notation "ν" => algebraMap (Polynomial k) E
structure Obstruction(g:MidConcrete k f y) (H:MvPolynomial Coord E)
  (b w:ℕ)(T:Finset K)(B:Box Coord)(l v:ℕ)
  (P:Ideal (MvPolynomial Coord E))(Q:MvPolynomial Coord E):Prop where
 speeds:Speeds B l 291 v
 window:v=126∨v=93
 prime:P.IsPrime
 contains:H∈P
 rigid:Jammed g.d y (incident P T y) v
 plane:NoFlat y (incident P T y) v
 law:Law Q 3 b w
 derived:Derived g.d H Q
 mem:Q∈P
 regular:pderiv 3 Q∉P
 nonlinear:pderiv 3 (pderiv 3 Q)∉P
 fast:dim P=2∨affineDegree P≤1470000 →
  Tangent ((Stationary.fast g.d Q).differential g.d) P
 full:dim P=2∨affineDegree P≤1470000 →
  Tangent ((scalarMotion g.d Q).differential g.d) P
 charge:
  Trace B P (incident P T y) y l 291 v (g.rate.c+1) ∨
  (Heavy B P (incident P T y) y 291 v l ((g.rate.c+1:ℚ)/l) 49000 ∧
   ¬ Cap (load P T y (fun _=>1)) 2 ((6102441394/(l:ℚ)^2)*coeff (B.chart E) P 2) ∧
   (scalarMotion g.d Q).mid_check g.d g.basis g.ι (ν Polynomial.X) 2130706433 g.rate.x∉P)

theorem Incidence.obstruction(h:Incidence f y H b w T)(g:MidConcrete k f y)
  (hi:3∈H.vars)(hb:b≤292)(hw:w≤v+2)
  (hU:PolyBox k m H)(hm:m≤1100000000)
  (hs:(occupancy 7619 3284 b w 0 0 0 7619:ℚ)< midShortSum)
  (he:Speeds B l 291 v)(hv:v=126∨v=93)
  (hl:l≤49584)(h3:3∣l)(ha:l*v≤B.a)
  (hr:Room B)(hlow:3≤w)
  (hp:P.IsPrime)(hH:H∈P)
  (hj:Jammed g.d y (incident P T y) v)(hf:NoFlat y (incident P T y) v)
  (hc:
   (dim P=1∧ ¬ Cap (load P T y (fun _=>1)) 1
    (((g.rate.c+1:ℚ)/l)*coeff (B.chart E) P 1)) ∨
   (Heavy B P (incident P T y) y 291 v l ((g.rate.c+1:ℚ)/l) 49000 ∧
    ¬ Cap (load P T y (fun _=>1)) 2 ((6102441394/(l:ℚ)^2)*coeff (B.chart E) P 2))):
  ∃Q,Obstruction g H b w T B l v P Q:=by
 have hW:incident P T y⊆T:=incident_sub
 have hj':=g.jets_at (hW.trans h.inside)
 have hmodel:=(h.toTypeCap.model hr).law
 have hlo:=g.rates.bounds.2.2.2.1
 rcases hc with ⟨hd,hc⟩ | ⟨hh,hx⟩
 · have ht:Trace B P (incident P T y) y l 291 v (g.rate.c+1):=by
    refine⟨hp,hd,he,hj'.inj,fun _ hz=>(mem_incident.mp hz).2,?_⟩
    rw[load_incident,Nat.cast_add,Nat.cast_one]
    exact hc
   obtain⟨Q,hQ,hd',hq,h₃,h₂,htan⟩:=ht.forced (by omega) (by omega) (by omega)
    hj'.aligned hj'.values hf hj hH hmodel hi hb hw
   have hv':dim P=2∨affineDegree P≤1470000→affineDegree P≤1470000:=
    fun he'=>he'.resolve_left (by omega)
   exact⟨Q,he,hv,hp,hH,hj,hf,hQ,hd',hq,h₃,h₂,fun a=>(htan (hv' a)).1,
    fun a=>(htan (hv' a)).2,Or.inl ht⟩
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=
  Prior.none _ _ _ _ _
 have hpd:=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have ha':=g.supply'.auxiliary (prior.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
  h.toTypeCap hpd (h.coprime (by simp)) (by decide) hs
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=ha'.subset (hW.trans h.inside)
 have hx':=hx
 rw[←load_incident] at hx'
 have hmax:=g.rates.bounds.2.2.1
 obtain⟨Q,a,hQ,ha₀,hd,hq,h₃,h₂,ht,ht',hchk⟩:=hh.forced_check he hv hx'
  hj' hι g.properties.deriv g.properties.char g.rates (by omega) g.properties.upper
  hl h3 ha hj hH h.prime hmodel hi hb hw hU hm ⟨V,hV,hVd.trans (by decide),hVk,hVz⟩
 exact⟨Q,he,hv,hp,hH,hj,hf,⟨hQ.ordinary,hQ.index.mono (by omega),hQ.upper⟩,
  hd,hq,h₃,h₂,fun _=>ht,fun _=>ht',Or.inr ⟨hh,hx,hchk⟩⟩

end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
theorem Leading.obstruction(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hu:65≤Raw.index H):
  ∃(B:Box Coord) (l v:ℕ) (P:Ideal (MvPolynomial Coord E)) (Q:MvPolynomial Coord E),
   Obstruction g (toE H) H.totalDegree (Raw.index H) (hits f jets H) B l v P Q:=by
 by_cases hv:95≤Raw.index H
 · obtain⟨B,l,s,P,hb,h⟩:=a.bottleneck g fit hv
   have hs:=(coupledTable hv a.weight a.degree a.incidence.index_le).1
   have he:Speeds B l 291 126:=hb.speed
   obtain⟨Q,hQ⟩:=a.incidence.obstruction g a.active a.degree a.weight a.box le_rfl hs
    he (Or.inl rfl) hb.scale hb.multiple (he.vertical.trans hb.flat.le) hb.toRoom hb.low
    h.prime h.contains h.rigid.jammed h.rigid.plane h.charge
   exact⟨B,l,126,P,Q,hQ⟩
 have hv':Raw.index H≤95:=by omega
 obtain⟨B,l,s,P,hb,h⟩:=a.swift_block g fit hu hv'
 have hs:=(swiftTable hu hv' a.degree a.incidence.index_le).1
 have he:Speeds B l 291 93:=hb.speed
 refine⟨B,l,93,P,?_⟩
 apply a.incidence.obstruction g a.active a.degree hv' a.box le_rfl hs he (Or.inr rfl)
  hb.scale hb.multiple (he.vertical.trans hb.flat.le) hb.toRoom hb.low
  h.prime h.contains h.rigid.jammed h.rigid.plane
 rcases h.charge with h'|⟨hh,hx⟩
 · exact Or.inl h'
 refine Or.inr ⟨hh,fun h'=>hx (cap_mono h' (fun _=>le_rfl) ?_)⟩
 exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num)
  (by positivity)) (coeff_nonneg hh.dim_eq.le)

end Aster71.Contact.Entry
end
#print axioms Aster71.Contact.Entry.Leading.obstruction
