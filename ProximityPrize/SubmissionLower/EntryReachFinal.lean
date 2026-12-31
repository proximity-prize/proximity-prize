import ProximityPrize.SubmissionLower.EntryPulse
import ProximityPrize.SubmissionLower.EntryMotion
import ProximityPrize.SubmissionLower.EntryCoupled
import ProximityPrize.SubmissionLower.EntryGate
import ProximityPrize.SubmissionLower.EntryMinorTable
import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.LegacyPart030
import ProximityPrize.SubmissionLower.FrobeniusTerms
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.FrobBound
import ProximityPrize.SubmissionLower.FrobField
import ProximityPrize.SubmissionLower.FrobeniusPair
import ProximityPrize.SubmissionLower.FrobeniusCore
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.EntryGenericMore
import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.EntryStripWide
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace Aster71.Trace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem reach_window{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤2234384)(hm:a≤292*m)
  (hb:40000≤b)(hx:b≤8257*a):
  ∃n c k j:ℕ,2*n≤k*127∧k+j≤78100∧j≤45000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 by_cases hhi:800*a≤b
 · by_cases hbig:7500*a≤b
   · refine⟨4870800,min m 48708,77315,650,by decide,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 48708 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   refine⟨4450000,min m 44500,70635,5563,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 44500 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 let t:=min 210000 ⌊11000*b/a⌋₊
 have ht:t≤210000:=min_le_left _ _
 have hta:(t:ℚ)*a≤11000*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:190≤(t:ℚ):=by
  have hh:(190:ℚ)≤11000*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:190≤210000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 210000 ⌊11000*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=210000:=by rw[show t=210000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (11000*b/a))
  rw[show ⌊11000*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,32989,45000,?_,by omega,by decide,min_le_left _ _,by omega,?_,?_⟩
 · omega
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]


theorem reach_degree_budget:75334*302≤(78100-75334)*8257:=Dp

theorem reach_toll{a b:ℕ}(ha:3*a≤128)(hb:3*b≤3284):
  a*7652+b*292≤2207*302∧a*3284+b*128≤2207*127:=by omega

theorem reach_charge{x y:ℕ}(hx:x≤117768)(hy:y≤75334)
  (hc:x*y+117768<7729500000):
  78100*y+2207*x+117768≤6111882232:=by
 have hd:=Nat.mul_le_mul_left (75334-y) hx
 rw[Nat.sub_mul,Nat.sub_mul] at hd
 have hx':=Nat.mul_le_mul_left 75334 hx
 have hy':=Nat.mul_le_mul_right 117768 hy
 have hr:=Nat.mul_le_mul_right x hy
 rw[Nat.mul_comm y x] at hd hr
 omega

end Aster71.Trace
noncomputable section
namespace Aster71.Trace
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s l:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem tangent_reach[CharP E 2130706433][Infinite E](h:Trace B P T j l s 127 78100)
  (hc:Controlled B D T j s 127)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤292)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤2234384)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤8257*affineDegree I)
  (hs:127≤ s):Tangent D P:=by
 have he:=Projection.base_dim hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.prime_surface hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤292*p.totalDegree:=by
  apply(sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  reach_window (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 rw[←hp'] at hlarge
 have hrank:=((Nat.cast_le.mpr (Projection.base_bound P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt hlarge
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=shrink_section hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have hcost:Tariff B s 127 L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*127:=hn
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*127 by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact WeightCap.var _
 have hc':Still D P j₁ L:=h.still hcost (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
open Trace in
theorem Trace.reach_long[CharP E 2130706433](h:Trace B₀ D T j₀ l 302 127 78100)
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S 302)(h₂:M.Small B₀.T 127)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75334)
  (hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤2234384)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤292)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 have hs:127≤302:=by decide
 have hv:25≤127:=by decide
 have hs':=Trace.reach_degree_budget
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ 302 127 H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 generalize hδ:(18830:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega

 have hlen:(78100-75334)*t<2130706433:=by
  have ht₀:t≤37233:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show 78100-75334≤17000 by omega) ht₀) Dp
 have hw:r.wt b.d≤75334*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D ((78100-75334)*t) H:=
  h.still hfee ht' (by
   have he:75334*t+(78100-75334)*t=t*78100:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75334≤78100 by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.mid_check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 have htotal:0<(78100-75334)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(8257:ℚ)*affineDegree G
 · exact h.tangent_reach hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤(78100-75334)*t*8257:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul_right 302 hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75334 302,Nat.mul_right_comm (78100-75334) (8257)] at hbudget
   exact hbudget))
 calc
  _≤(((78100-75334)*t*8257:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=(((78100-75334)*t:ℕ):ℚ)*((8257:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)


end Aster71
end
noncomputable section
namespace Aster71.Shadow
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{b w l:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem split_reach[Infinite E][CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=2)(hm:R∈P)(hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l 302 127)
  (hq:Prime Q)(ha:3∈Q.vars)(hl:Law Q 3 b w)
  (hb:b≤292)(hw:w≤128)
  (hF:F∉Ideal.span {Q})(hF':F.totalDegree≤7652)(hfw:WeightCap Fin.val 3284 F)
  (hqp:Q∈P)(hfp:F∈P):
  ∃L∉P,Tariff B 302 127 L 2207 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((scalarMotion d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=exact_elim hq hu hF
 have pd:=Projection.base_dim hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':WeightCap Fin.val w Q:=hl.index
 have h₁:=order_cap hq'
 have h₂:=order_cap hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤3284 at h₂
 have hfull:Tariff B 302 127 (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 2207:=by
  have ha':3*(roll E 3 Q).natDegree≤128:=by omega
  have hb':3*(roll E 3 F).natDegree≤3284:=by omega
  refine⟨?_,?_⟩
  · rw[he.first]
    exact charge (WeightCap.of_total (hl.ordinary.trans hb)) (WeightCap.of_total hF') hn
     (dvd_refl _) (Trace.reach_toll ha' hb').1
  · rw[he.second]
    exact charge (hq'.mono hw) hfw hn (dvd_refl _) (Trace.reach_toll ha' hb').2
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=total_of_cap H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤2207*127:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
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
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem reach_scale_short(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49000≤r)(hl:0<l)
  (hs:l=3*q)(hv:v=127)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*251*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49000:ℚ)≤r:=by exact_mod_cast hr
 subst v
 have hh:(270000000:ℚ)*251≤(c+1:ℚ)*r*127^2:=
  calc
   _≤(95000:ℚ)*49000*127^2:=by norm_num
   _≤_:=mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only[hc']) hr' (by norm_num) (by positivity)) (by norm_num)
 calc
  _=270000000*251*(L*q^2):=by ring
  _≤((c+1:ℚ)*r*127^2)*(L*q^2):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring

theorem CoupledStable.reachclosed{limit:ℕ}(h:CoupledStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
  (ht:49000≤limit)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:v₀=127)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) hl ht
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*251*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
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
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=30000000*251*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply reach_scale_short _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]

end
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
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Trace.reach_closed(h:Trace B₀ D T j₀ l s v₀ (78100))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T 251)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hpay:77250≤78100:=by decide
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤(78100) from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.coupled_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) Dp hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 have hpp:0<78100:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(77250:ℚ)≤78100 by norm_num)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]

end
end Aster71
end
namespace Aster71.Trace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem reach_costs{r:MidRate}{l:ℕ}(hc:r.c+1≤117768)(hm:r.surface≤75334)
  (hprod:(r.c+1)*r.surface+117768<7729500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤6111764464/(l:ℚ)^2 ∧
  (78100/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*(2207/l)≤6111764464/(l:ℚ)^2 ∧
  6111764464/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤6111882232/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
 have hv:78100*(r.surface:ℚ)+2207*(r.c+1:ℚ)+117768≤6111882232:=by
  exact_mod_cast reach_charge hc hm hprod
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · linarith only[hh]
 · linarith only[hv]
 · linarith only[hh]

end Aster71.Trace
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Trace.reach_cap[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 302 127)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*127≤B₀.a)
  (h₀:M.value=0)
  (hπ:Parallel d G M (scalarMotion d R))
  (hD:M.differential d M.D-M.D*M.R∈G)
  (hsmall:(scalarMotion d R).Small B₀.T 251)
  (hregS:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤2234384)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S 302)(h₂:M.Small B₀.T 127)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤292)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.Isolated d G R U V L)
  (hcheckM:M.mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G):
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 (78100/(l:ℚ)):=by
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l 302 127 78100:=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hregS y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.reach_long hj h₀ hreg' h₁ h₂ hr (by omega) hmax hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheckM
 have hmD:M.D∉D:=fun hd=>(hreg y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ hd)
 have hsD:(scalarMotion d R).D∉D:=fun hd=>
  (hregS y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ hd)
 have htS:=hπ.tangent hprime hle hmD hc'
 obtain⟨hb,hx,_⟩:=hr.bounds
 have hsC:=(hπ.coupled_check hprime hle hmD hsD hc' hD (Aster71.scalar_rate d R)
  h₀ (fun i hi=>hchar i (by omega:i+1<2130706433)) b ι (ν Polynomial.X)
  (y:=r.x) (n:=n) (by omega) (by omega)).mp hc
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.reach_closed hj (hle hR) hrd (fun z hz=>hregS z (hY hz)) hsmall htS hsC
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')

end
section
variable{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
section
theorem Trace.reach_trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 302 127)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*127≤B₀.a)
  (h₀:M.value=0)
  (h₁:M.Small B₀.S 302)(h₂:M.Small B₀.T 127)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hh:Heavy B₀ G T j₀ 302 127 l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤292)(hw:w₀≤128)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤251)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((6111764464/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hs₁:(scalarMotion d R).Small B₀.S 582:=by
  rw[he.first]
  exact hLaw.first Dp (by omega)
 have hs₂:(scalarMotion d R).Small B₀.T 251:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.coupled_implies_tangent he (p:=2130706433) Dp Dp
  hLaw (Motion.controlled h₁ h₂ hm) hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hπ:=hh.coupled_parallel he Dp h₁ hs₁ hm hreg'
 have hD:=hh.coupled_rate he Dp h₁ hm
 have hdm:M.D∉G:=by
  intro h'
  have hun:(1:MvPolynomial Coord E)∈G:=by
   refine hh.contains (he.ordinary_charge _) (t:=1) Dp (by simp) ?_
   intro z hz
   exact False.elim ((hm z hz).unit (by rw[←aeval_eq_eval];exact hh.sites z hz _ h'))
  exact hh.prime.one_notMem hun
 have hds:(scalarMotion d R).D∉G:=hh.prime.mul_notMem hR' hR'
 have htS:=hπ.tangent hh.prime (le_refl G) hdm ht
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:CoupledStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l 302 127 R 49000:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,htS,h'⟩
  exact hstable.reachclosed Dp hι hd' hchar hr hn hn' rfl hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨hb₁,hx,_⟩:=hr.bounds
 have hcheckM:M.mid_check d b ι (ν Polynomial.X) n r.x∉G:=fun hz=>hcheck
  ((hπ.coupled_check hh.prime (le_refl G) hdm hds ht hD (Aster71.scalar_rate d R)
   h₀ (fun i hi=>hchar i (by omega:i+1<2130706433)) b ι (ν Polynomial.X)
   (y:=r.x) (n:=n) (by omega) (by omega)).mp hz)
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.split_reach hh.prime hh.dim_eq hR hR' htS he
  hU hi hu hb' hw hV hVd hVw hU' hmem
 have hgd:affineDegree G≤2234384:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:292*7652≤2234384)
 have hpd:=active_partial (hdeg.trans_lt (by decide:292<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hm z (hy hz)
 have hyc:=Trace.reach_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha
  h₀ hπ hD hs₂ (fun z hz=>hreg' z (hy hz)) hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd hdeg hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheckM hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (reach_costs (l:=l) hc hmax hr.charges.2.2.1).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hheavy:Heavy B₀ G Y₀ j₀ 302 127 l (78100/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheckM (hheavy.mid_singular hr (by omega) hj hreg₁ h₀ h₁ h₂)

end
section
theorem JetData.reach_reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 302 127)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*127≤B₀.a)
  (h₀:M.value=0)
  (hsmall₁:M.Small (fun _=>1) 302)(hsmall₂:M.Small Fin.val 127)
  (hMotion:∀z∈T,M.Regular d (j₀ z))
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤128)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6111882232/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.reach_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have h₁:M.Small B₀.S 302:=by rw[he.first];exact hsmall₁
 have h₂:M.Small B₀.T 127:=by rw[he.second];exact hsmall₂
 have hon:=M.onCurve (fun z hz=>hMotion z (hW hz))
  (by rw[h₀];exact hj.init) hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj he.pos
  h₁ h₂ he.horizontal he.vertical
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=by
  refine(hon.mid_all hr (by omega) (by omega) ?_).mono ?_
  · simpa only[Motion.flow,eval_X,h₀] using hj.values
  · exact div_le_div_of_nonneg_right (by linarith:(r.c:ℚ)≤r.c+1) (by positivity)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6111764464/(l:ℚ)^2≤6111882232/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ 302 127 l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤251:=by omega
 have hallow:Allowed (B₀.chart E) (pderiv 3 R) (1/(l:ℚ)):=by
  have hl':=he.pos
  refine⟨l,1,hl',B₀.power (a:=302) (b:=127) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
  · rw[he.second,one_mul]
    exact(hf.index.pd 3).mono (by omega)
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk hallow ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ 302 127 l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.reach_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha h₀ h₁ h₂ (fun z hz=>hMotion z (hW (hS hz)))
  hh₁ hq hbase hi hu hb' hw' hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.coupled_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.coupled_short hu' (hu.ordinary.trans hb')) hVk

end
end
end Aster71
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{f h M g l τ X₀ S₀ Y₀ ε κ:ℚ}

theorem reach_cube_error(hl:0<l)(hf:0<f)
  (hτ:0≤τ)(hy:0≤Y₀)
  (hs:S₀≤(f/720)*M)
  (hε:190000*Y₀*τ*M≤ε^2*f):
  2*(190000/l*(τ/l))*(Y₀*l^2/(2*720))*S₀≤((f/720)*ε)^2:=by
 calc
  _≤2*(190000/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M):=
   mul_le_mul_of_nonneg_left hs (by positivity)
  _=f/720^2*(190000*Y₀*τ*M):=by field_simp<;>ring
  _≤f/720^2*(ε^2*f):=mul_le_mul_of_nonneg_left hε (by positivity)
  _=_:=by ring


end Aster71.Layers
end
section
/-! The multiplicity budget and the maximum error allowed for
the moving part, uniform over all residual layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{l:ℕ}{f τ Y₀ ε κ:ℚ}

structure ReachTested(B:Box Coord) (H:MvPolynomial Coord E) (b u l:ℕ)
  (T:Finset J)(y:J→ Coord→E)(e:J→ℕ)(f κ:ℚ):Prop where
 model:Model B H b u
 chart:Accessible (Ideal.span {H})
 sep:pderiv 3 H≠0
 scale:0<l
 price:0<f
 scene:B.Scene H T y e (f/(l:ℚ)^2) (190000/(l:ℚ))
 orders:∀x∈T,Exact (y x) H (e x)
 positive:∀x∈T,0<e x
 top:charge B l b u b u≤κ

structure ReachMargin(B:Box Coord) (b u l a w:ℕ) (N:ℕ) (f κ ε:ℚ):Prop where
 pos:0<ε
 window:∃τ:ℚ,0≤τ∧((a+3:ℕ):ℚ)≤(τ/l)*B.a∧((w+3:ℕ):ℚ)≤(τ/l)*B.b ∧
  190000*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6)≤ε^2*f

namespace ReachTested
variable(h:ReachTested B H b u l T y e f κ)
include h

theorem singular:((∑x∈T,(e x-1)*e x:ℕ):ℚ)≤(f/720)*κ:=by
 have hf:=B.mem_frame.mp h.model.frame
 have hf':pderiv 3 H∈B.frame E b u:=B.mem_frame.mpr
  ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
 have hh:=h.scene.proper (v:=fun x=>e x-1) (partial_out h.sep) hf' (h.model.cost b u)
  (fun x hx=>Ideal.mem_sup_right (Box.diff_thick 3 (h.scene.orders x hx)))
 rw[renormalize h.scale] at hh
 exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.price.le (by norm_num)))

theorem total:((∑x∈T,e x:ℕ):ℚ)≤T.card+(f/720)*κ/2:=by
 linarith only[Box.sum_extra e T,h.singular]

theorem total_min:((∑x∈T,e x:ℕ):ℚ)≤(f/720) *
  min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6):=by
 have hf:=h.price
 have one:f/720*(720/f)=1:=by field_simp
 have hi (n:ℕ):6*n≤(n-1)*n+12:=by
  by_cases he:n≤3
  · interval_cases n<;>decide
  have hn:(n-1)*n+n=n*n:=by
   rw[←Nat.succ_mul,show Nat.succ (n-1)=n by omega]
  nlinarith
 have hn:=Finset.sum_le_sum (s:=T) (fun x _=>hi (e x))
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
 have hr:6*((∑x∈T,e x:ℕ):ℚ) ≤
   ((∑x∈T,(e x-1)*e x:ℕ):ℚ)+T.card*12:=by exact_mod_cast hn
 rw[mul_min_of_nonneg _ _ (show 0≤f/720 by positivity)]
 refine le_min ?_ ?_
 · rw[mul_add,←mul_assoc,one,one_mul]
   linarith only[h.total]
 rw[mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
 linarith only[hr,h.singular]

theorem error(hm:ReachMargin B b u l a w T.card f κ ε):
  ∃L:ℚ,0≤L∧((a+3:ℕ):ℚ)≤L*B.a∧((w+3:ℕ):ℚ)≤L*B.b ∧
   2*(190000/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑x∈T,e x:ℕ):ℚ) ≤
   ((f/720)*ε)^2:=by
 obtain⟨τ,hτ,h₁,h₂,hε⟩:=hm.window
 exact⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
  reach_cube_error (Nat.cast_pos.mpr h.scale) h.price hτ
   (charge_nonneg h.model.room _ _ _ _ _) h.total_min hε⟩

end ReachTested
end Aster71.Layers
end
end

/- AsterLayerBound71 -/
section
/-! The normalized positive-part cube bounds the rank surviving
each power of the tested factor. A missing box contributes zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{l a₀ w₀:ℕ}{f τ Y₀ ε κ:ℚ}{v:J→ℕ}

namespace ReachTested
variable(h:ReachTested B H b u l S y e f κ)
include h

theorem bound[Infinite E](hm:ReachMargin B b u l a w S.card f κ ε)
  (ha:a₀≤a)(hw:w₀≤w)(hV:V≤flat.frame E a₀ w₀)
  (hv:∀F∈V,∀x∈S,F∈thick (y x) (v x)):
  6*720*(strength B l b u)^2*Box.imageDim (Ideal.span {H}) V ≤
   cube (charge B l b u (a₀+3) (w₀+3)+ε -
    (720/f)*((∑x∈S,v x*e x:ℕ):ℚ)):=by
 obtain⟨L,hL,h₁,h₂,h₃⟩:=h.error hm
 have ha':=Nat.add_le_add_right ha 3
 have hw':=Nat.add_le_add_right hw 3
 rw[←cap_eq h.model.room.toStandard] at hV
 have he:=h.scene.bound h.chart hV (h.model.cost _ _) (h.model.cost _ _)
  (charge_le h.scale (charge_mono h.model.room _ _ _ ha' hw'))
  hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
  (mul_pos (div_pos h.price (by norm_num)) hm.pos) h₃
  (v:=v) (fun F hF x hx=>Ideal.mem_sup_right (hv F hF x hx))
 rw[h.model.leading,renormalize h.scale] at he
 exact cube_bound (Nat.cast_pos.mpr h.scale) h.price he

theorem residual_bound[Infinite E](hm:ReachMargin B b u l a w S.card f κ ε)
  (hp:Prior D T y a w r t z)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*partAt H D V j z i ≤
   cube (charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope hV.cap hp hH j i
 by_cases h₀:residual D H V j z i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.residual_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[charge_balance h.model.room l ha hw]

end ReachTested
end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{g h d k c p Z₀:ℚ}{l:ℕ}{f κ ε:ℚ}

theorem ReachTested.budget(h:ReachTested B H b u l S y e f κ):
  density f S.card*(∑x∈S,((e x:ℚ)-1)*e x)≤S.card*κ:=by
 have he:(∑x∈S,((e x:ℚ)-1)*e x)=((∑x∈S,(e x-1)*e x:ℕ):ℚ):=by
  rw[Nat.cast_sum]
  refine sum_congr rfl fun x hx=> ?_
  rw[Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
 rw[he,density]
 have hf:=h.price
 refine(mul_le_mul_of_nonneg_left h.singular (by positivity:0≤(720/f)*(S.card:ℚ))).trans ?_
 exact le_of_eq (by field_simp)

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ:ℚ}

namespace Supply
variable(h:Supply T y a w N P σ)
include h

theorem reach_layer[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:ReachTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ReachMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  finrank E (h.spaces j) ≤
   roomAt a w b u r t z (j+1) +
   ∑i∈range (min (j+1) (depthBound a r z L)),
    meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t z ε) (density f S.card) S e i (j+1):=by
 have hH:TypeCap H b u:=by
  have h₁:=hd.model.degree
  have h₂:=hd.model.index
  rw[hd.model.room.first,one_weight] at h₁
  rw[hd.model.room.second] at h₂
  exact⟨hd.model.prime,h₁,h₂⟩
 refine(Nat.cast_le.mpr ((h.proper j hj).rank_trim hp hH hl hb)).trans ?_
 rw[Nat.cast_add,Nat.cast_sum]
 refine add_le_add le_rfl (sum_le_sum fun i _=> ?_)
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*meanDebt S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density meanDebt debt
  rw[←Nat.cast_sum]
  field_simp
 unfold meanCell scaled center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 exact hd.residual_bound hm hp (h.proper j hj) hS hD i

theorem reach_account[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:ReachTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ReachMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  σ≤occupancy a w b u r t z N +
   meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f S.card) (depthBound a r z L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.reach_layer hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t z ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a r z L) hn
 unfold meanBill occupancy
 exact h.lower.trans (h₀.trans (add_le_add le_rfl h₁))

end Supply
end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s:ℚ}{l:ℕ}

def ReachvRate(_:ℕ):=127
def ReachsRate(_ _:ℕ):=302

def ReachcostH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=ReachvRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2

def ReachcostM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=ReachvRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure ReachGauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (ReachsRate b u) (ReachvRate u)
 enlarged:120≤l
 scale:l≤49584
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*ReachvRate u
 low:3≤u
 high:b≤292

namespace ReachGauge
variable(h:ReachGauge B b u l s)
include h

theorem volume_eq:strength B l b u=ReachcostH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume ReachcostH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

theorem mixed_eq(a w:ℕ):charge B l b u a w=ReachcostM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed ReachcostM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

end ReachGauge

theorem Reachgauge{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hv:33*(ReachvRate u:ℚ)≤ s)(hs:6040≤ s)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,ReachGauge B b u l s:=by
 have h₁:33*(l*ReachvRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*ReachvRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:6040*l≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 6040*(l:ℚ)≤(j:ℚ) by linarith only[hh,he])
 have hv':0<ReachvRate u:=by unfold ReachvRate;omega
 have hp:0<l*ReachvRate u:=by positivity
 have hm:120*l*ReachvRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*ReachvRate u)=120*l*ReachvRate u:=by ring
 have hd:6*(20*l*ReachvRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*ReachsRate b u≤6*j:=by
  unfold ReachsRate
  omega
 have h₀:=standard (show 0<20*l*ReachvRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold ReachsRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)

include hs hb he


theorem ReachcostH_blend(u:ℕ):
  ReachcostH b u s=p₀*ReachcostH l u s₁+q₀*ReachcostH v u s₂:=by
 unfold ReachcostH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(ReachvRate u:ℚ)^3*hs.symm

theorem ReachcostM_blend(u a w:ℕ):
  ReachcostM b u s a w=p₀*ReachcostM l u s₁ a w+q₀*ReachcostM v u s₂ a w:=by
 unfold ReachcostM
 rw[hb,he]
 linear_combination 20*(ReachvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Reachself_blend(u:ℕ):
  ReachcostM b u s b u=p₀*ReachcostM l u s₁ l u+q₀*ReachcostM v u s₂ v u:=by
 unfold ReachcostM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(ReachvRate u:ℚ)^2*hs.symm

theorem Reachcenter_blend(u a w r t z:ℕ)(ε:ℚ):
  ReachcostM b u s (a+3) (w+3)+ε+z*ReachcostM b u s r t =
   p₀*(ReachcostM l u s₁ (a+3) (w+3)+ε+z*ReachcostM l u s₁ r t)+
   q₀*(ReachcostM v u s₂ (a+3) (w+3)+ε+z*ReachcostM v u s₂ r t):=by
 rw[ReachcostM_blend hs hb he,ReachcostM_blend hs hb he]
 linear_combination ε*hs.symm

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}

variable{L₀:ℕ}

structure ReachGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ReachvRate u:ℚ)≤ s
 second:6040≤ s
 pos:0<ReachcostH b u s
 cap:ReachcostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ReachvRate u
 margin:190000*ReachcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (ReachcostH b u s) (ReachcostM b u s b u) (ReachcostM b u s r t)
  (ReachcostM b u s (a+3) (w+3)+ε+z*ReachcostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500

namespace ReachGate

theorem blend(h₁:ReachGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:ReachGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  ReachGate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=ReachcostH_blend hs hb he u
 have hk:=Reachself_blend hs hb he u
 have hm:=ReachcostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (ReachcostM_blend hs hb he ..) (Reachcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring

variable(h:ReachGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,ReachGauge B b u l s:=by
 exact Reachgauge hu hb h.first h.second hl hl' he

theorem fit(hg:ReachGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  ReachMargin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin

end ReachGate

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s κ ε τ f σ:ℚ}{l v:ℕ}

theorem reach_bracket{s₁ s₂:ℕ}(hl:l≤b)(hv:b≤v)(hc:v≤292):
  ∃(p q:ℚ) (i j:ℕ),0≤p∧0≤q∧p+q=1∧(b:ℚ)=p*l+q*v ∧
   1≤ i∧i≤292∧i*(p*s₁+q*s₂)=(j:ℚ):=by
 rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
 · have h₀:(0:ℚ)<(v:ℚ)-l:=sub_pos.mpr (by exact_mod_cast ht)
   have h₁:(l:ℚ)≤b:=by exact_mod_cast hl
   have h₂:(b:ℚ)≤v:=by exact_mod_cast hv
   refine⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
    div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
    ?_,?_,by omega,by omega,?_⟩
   · field_simp
     ring
   · field_simp
     ring
   rw[Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
    Nat.cast_sub hl]
   field_simp
 have he:b=l:=by omega
 exact⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp[he],
  by decide,by decide,by simp⟩


def ReachLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧ReachGauge B b u l s∧ReachGate a w b u r t z n m L₀ s f κ ε τ σ
theorem ReachLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:ReachGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:ReachGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤292)(hl:l≤b)(hv:b≤v):
  ReachLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=reach_bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=ReachGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]

theorem ReachGate.deny{L₀:ℕ}(h:ReachGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:ReachGauge B b u l s)
  (ht:ReachTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.reach_account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁

theorem ReachLicensed.deny(h:ReachLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},ReachGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (190000/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:ReachTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Tests
set_option backward.isDefEq.respectTransparency false
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem reachMargin{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:190000*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  190000*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:190000*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:190000*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]

def reachSlopes:ℕ→ List SlopeBand
 | 2=>[⟨119,0,141701572587,141701572587⟩,
   ⟨190,51,140057638162,1320911943557⟩,
   ⟨276,32,138066393647,878994585267⟩,
   ⟨401,22,135172142898,644560274637⟩,
   ⟨626,14,129962491551,454118575385⟩,
   ⟨994,9,121441817347,329827871241⟩,
   ⟨1596,5,107503105742,223273135683⟩,
   ⟨2040,3,97222727084,166684745049⟩]
 | 3=>[⟨81,0,147969823038,147969823038⟩,
   ⟨119,78,147080709208,1972103833830⟩,
   ⟨155,53,146238390843,1386318206292⟩,
   ⟨196,41,145279083816,1104586110861⟩,
   ⟨252,32,143968810803,892696246546⟩,
   ⟨335,25,142026799017,726970108191⟩,
   ⟨480,18,138634127823,559793310428⟩,
   ⟨746,12,132410331014,413183119418⟩,
   ⟨1237,7,120922044422,284706170991⟩,
   ⟨1936,4,104567029497,198157958965⟩,
   ⟨2068,3,101478528825,171671725926⟩]
 | 4=>[⟨50,0,153796613802,153796613802⟩,
   ⟨66,130,153418350462,3226807987412⟩,
   ⟨76,99,153181935875,2493686351706⟩,
   ⟨84,86,152992804205,2186158256341⟩,
   ⟨91,77,152827313994,1973219637419⟩,
   ⟨97,71,152685465241,1831229036191⟩,
   ⟨103,67,152543616489,1736521352456⟩,
   ⟨109,63,152401767736,1641813668720⟩,
   ⟨115,60,152259918984,1570747443730⟩,
   ⟨122,56,152094428773,1476016118536⟩,
   ⟨129,53,151928938561,1404926252087⟩,
   ⟨138,50,151716165433,1333789102722⟩,
   ⟨148,47,151479750845,1262628311897⟩,
   ⟨160,44,151196053340,1191420238154⟩,
   ⟨177,40,150794148541,1096452498372⟩,
   ⟨201,36,150226753532,1001319268380⟩,
   ⟨234,32,149446585393,905973265258⟩,
   ⟨287,27,148193588079,786512974215⟩,
   ⟨374,22,146136781169,666248873576⟩,
   ⟨521,17,142661486733,544566285412⟩,
   ⟨782,12,136491066000,420188570950⟩,
   ⟨1285,7,124599412251,290089623472⟩,
   ⟨2007,4,107530279037,202096114021⟩,
   ⟨2093,3,105497113585,176421489823⟩]
 | 5=>[⟨50,0,157453907063,157453907063⟩,
   ⟨66,132,157071744101,3309916180547⟩,
   ⟨77,100,156809007065,2545327519524⟩,
   ⟨86,86,156594040399,2210719961114⟩,
   ⟨93,77,156426844103,1995586098697⟩,
   ⟨100,71,156259647807,1852107791653⟩,
   ⟨107,66,156092451511,1732514669734⟩,
   ⟨114,62,155925255215,1636806732940⟩,
   ⟨121,58,155758058919,1541098796146⟩,
   ⟨130,54,155543092253,1445343088981⟩,
   ⟨139,51,155328125587,1373472566942⟩,
   ⟨151,47,155041503366,1277645204222⟩,
   ⟨167,43,154659340404,1181722300762⟩,
   ⟨188,39,154157751516,1085679971375⟩,
   ⟨216,35,153488966333,989470445694⟩,
   ⟨260,30,152438018187,868993571925⟩,
   ⟨330,25,150766055228,747895683343⟩,
   ⟨458,19,147708751532,601527268900⟩,
   ⟨707,13,141761340436,452268747056⟩,
   ⟨1168,8,130750270094,321831751091⟩,
   ⟨1973,4,111522696069,207063436568⟩,
   ⟨2108,3,108298196077,179953751451⟩]
 | 6=>[⟨50,0,161153481164,161153481164⟩,
   ⟨67,134,160743289669,3394017431127⟩,
   ⟨78,100,160477871642,2573369021984⟩,
   ⟨87,86,160260711439,2235347100733⟩,
   ⟨95,77,160067680147,2017993865910⟩,
   ⟨103,70,159874648855,1848898454094⟩,
   ⟨110,65,159705746474,1728084994196⟩,
   ⟨118,61,159512715182,1631376316891⟩,
   ⟨128,56,159271426067,1510490470259⟩,
   ⟨139,52,159006008041,1413709406219⟩,
   ⟨152,48,158692332191,1316880084355⟩,
   ⟨168,44,158306269607,1219978375758⟩,
   ⟨192,39,157727175731,1098754724365⟩,
   ⟨227,34,156882663828,977265654944⟩,
   ⟨280,29,155603831519,855342265118⟩,
   ⟨372,23,153383971660,708348936239⟩,
   ⟨540,17,149330314528,559521810086⟩,
   ⟨872,11,141319515909,406737542447⟩,
   ⟨1508,6,125973528192,270746997213⟩,
   ⟨2122,4,111158376529,207674022543⟩]
 | 7=>[⟨50,0,164895336105,164895336105⟩,
   ⟨67,135,164481001261,3454787115363⟩,
   ⟨79,101,164188529607,2625824955713⟩,
   ⟨88,86,163969175866,2260016033739⟩,
   ⟨96,77,163774194763,2040467311695⟩,
   ⟨105,70,163554841022,1869639492779⟩,
   ⟨114,64,163335487281,1723184311744⟩,
   ⟨124,59,163091760902,1601077395954⟩,
   ⟨136,54,162799289248,1478921734889⟩,
   ⟨149,50,162482444955,1381114339067⟩,
   ⟨167,45,162043737473,1258812442174⟩,
   ⟨192,40,161434421526,1136339936816⟩,
   ⟨227,35,160581379200,1013623705079⟩,
   ⟨285,29,159167766203,865974264788⟩,
   ⟨384,23,156754875053,717325546345⟩,
   ⟨562,17,152416545510,566751389508⟩,
   ⟨909,11,143959240165,412058256870⟩,
   ⟨1564,6,127995162352,274230989646⟩,
   ⟨2136,3,114054013483,187171927130⟩]
 | 8=>[⟨50,0,168679471886,168679471886⟩,
   ⟨67,137,168260993694,3540702897459⟩,
   ⟨79,102,167965597323,2678834751951⟩,
   ⟨89,87,167719433680,2309343124392⟩,
   ⟨98,77,167497886402,2062957934504⟩,
   ⟨107,70,167276339124,1890421837398⟩,
   ⟨116,64,167054791845,1742502104553⟩,
   ⟨127,59,166784011838,1619149503241⟩,
   ⟨139,54,166488615467,1495772285565⟩,
   ⟨155,49,166094753639,1372296602431⟩,
   ⟨176,44,165577809990,1248697837477⟩,
   ⟨205,39,164863935426,1124902141608⟩,
   ⟨251,33,163731582670,976071603285⟩,
   ⟨325,27,161909971715,826551806764⟩,
   ⟨466,20,158439064354,650766349576⟩,
   ⟨725,14,152063426010,496692525665⟩,
   ⟨1252,8,139090602045,336021516134⟩,
   ⟨2133,4,117403585131,215869042176⟩,
   ⟨2151,3,116960490574,190809583358⟩]
 | 9=>[⟨50,0,172505888508,172505888508⟩,
   ⟨67,139,172083266967,3627635865911⟩,
   ⟨79,104,171784945879,2757234372427⟩,
   ⟨89,88,171536344973,2359224321283⟩,
   ⟨99,78,171287744066,2110374813977⟩,
   ⟨109,70,171039143160,1911245487952⟩,
   ⟨119,64,170790542253,1761836343206⟩,
   ⟨131,58,170492221166,1612377478279⟩,
   ⟨145,53,170144179897,1487728983811⟩,
   ⟨163,48,169696698265,1362981048980⟩,
   ⟨190,42,169025475818,1213149282693⟩,
   ⟨230,36,168031072192,1062994335228⟩,
   ⟨292,30,166489746573,912292465770⟩,
   ⟨405,23,163680556330,735462641048⟩,
   ⟨627,16,158161616208,555923066447⟩,
   ⟨1056,10,147496637324,396097543723⟩,
   ⟨1865,5,127384823996,251685277196⟩,
   ⟨2165,3,119926796804,194507068724⟩]
 | 10=>[⟨75,0,174550863903,174550863903⟩,
   ⟨110,93,173672230307,2508327213047⟩,
   ⟨145,63,172793596712,1754334068891⟩,
   ⟨188,48,171714132580,1376697349478⟩,
   ⟨250,37,170157695925,1098998925617⟩,
   ⟨356,27,167496691321,845299750826⟩,
   ⟨546,19,162726966087,639699489443⟩,
   ⟨913,12,153513865241,454759669466⟩,
   ⟨1654,6,134911936831,285534838944⟩,
   ⟨2172,3,121908159615,197219610672⟩]
 | 11=>[⟨107,0,176022695416,176022695416⟩,
   ⟨174,65,174324410008,1821914730847⟩,
   ⟨261,40,172119173733,1186020909634⟩,
   ⟨405,26,168469127484,827505255820⟩,
   ⟨685,16,161371815332,566932509693⟩,
   ⟨1226,9,147658794354,375786684932⟩,
   ⟨2176,4,123578628126,224968801717⟩]
 | 12=>[⟨139,0,177490241601,177490241601⟩,
   ⟨244,50,174803158274,1454366647092⟩,
   ⟨406,28,170657372570,887212926308⟩,
   ⟨716,16,162724078940,572184395362⟩,
   ⟨1355,8,146371257553,351101415764⟩,
   ⟨2180,4,125258459987,227623539093⟩]
 | 13=>[⟨170,0,178979337453,178979337453⟩,
   ⟨320,40,175104088030,1208503934237⟩,
   ⟨575,21,168516164010,711051083269⟩,
   ⟨1074,11,155624500929,439809458636⟩,
   ⟨1993,5,131882139462,261057120238⟩,
   ⟨2183,3,126973490193,204478478659⟩]
 | 14=>[⟨201,0,180464635430,180464635430⟩,
   ⟨397,34,175353205814,1062029771970⟩,
   ⟨745,17,166277810372,609616093450⟩,
   ⟨1438,8,148205255656,356835035928⟩,
   ⟨2187,4,128672292478,232987182614⟩]
 | 15=>[⟨231,0,181972457981,181972457981⟩,
   ⟨479,29,175444490650,938795509122⟩,
   ⟨961,13,162757070274,504948906141⟩,
   ⟨1833,6,139803894822,297738588299⟩,
   ⟨2191,3,130380458112,209347804851⟩]
 | _=>[]

def reachTop(u:ℕ):=([254,263,271,275,279,283,287,291]:List ℕ)[u-95]?.getD 292

def Reachhv(b u s:ℕ):=
 let v:=ReachvRate u
 (120*b*v+18*u*s-220*u*v)*v^2

def Reachmv(b u s a w:ℕ):=
 let v:=ReachvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Reachhv_eq(hs:33*ReachvRate u≤ s)(b:ℕ):(Reachhv b u s:ℚ)=ReachcostH b u s:=by
 have he:220*u*ReachvRate u≤120*b*ReachvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*ReachvRate u),Nat.zero_le (b*ReachvRate u)]
 unfold Reachhv ReachcostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring

theorem Reachmv_eq(hs:33*ReachvRate u≤ s)(b a w:ℕ):
  (Reachmv b u s a w:ℚ)=ReachcostM b u s a w:=by
 have he:220*u*w*ReachvRate u≤20*ReachvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*ReachvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*ReachvRate u)]
 unfold Reachmv ReachcostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def reachValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then coupledCenteredI A h k c z d f κ n
   else scanSlope coupledBudget A h k z d f κ n 0 (reachSlopes j)=true)
instance:Decidable (reachValidI A h k c z d f κ n l j):=by unfold reachValidI;infer_instance
theorem reachValidI.sound(Reachhv:reachValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ midLongSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Reachhv
  split at h₅
  · exact coupledCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ coupledBudget_lt c l
def reachGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Reachmv b u s b u
 let c:=Reachmv b u s r t
 let y:=Reachmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*ReachvRate u≤ s∧6040≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*ReachvRate u ∧
  190000*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  reachValidI (occI 144500 63000 b u r t z) (Reachhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (reachGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold reachGateI;dsimp only;infer_instance

theorem reachGateI.sound(hg:reachGateI b u r t z n m L₀ s f κ ε p q j):
  ReachGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) midLongSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Reachhv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Reachmv_eq hs]
   exact_mod_cast hk
 · rw[←Reachmv_eq hs]
   exact reachMargin hg'.2.2.2.1 hq he
 rw[←Reachhv_eq hs,←Reachmv_eq hs,←Reachmv_eq hs,←Reachmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Reachhv b u s) (Reachmv b u s b u) (Reachmv b u s r t)
   (↑(Reachmv b u s 144503 63003+ε+z*Reachmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ midLongSum:=reachValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def reachWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Reachmv D.lo u D.left D.lo u) (Reachmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=ReachvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  reachGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  reachGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (reachWindowI D u r t z n f):=by
 unfold reachWindowI;dsimp only;infer_instance

theorem reachWindowI.sound(h:reachWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Reachhv:b≤D.hi):
  ReachLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact ReachLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Reachhv


def reachAllowance(u:ℕ):=2069*u*1000000000000

def reachScan:ℕ→ List Window→Bool
 | i,[]=>decide (128< i)
 | i,D::Ds=>decide (D.lo=(i+2)/3∧reachTop i≤D.hi∧coupledLight D.lo i 0 0 0 ∧
   reachWindowI D i 0 0 0 (reachAllowance i) 6112100000) && reachScan (i+1) Ds

def ReachPrice(b u:ℕ):=
 (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
 ReachLicensed 144500 63000 b u 0 0 0 (reachAllowance u) 6112100000 midLongSum

theorem reachScan.sound{L:List Window}(hs:reachScan i L=true)(hl:i≤u)
  (hu:95≤u)(hu':u≤128)(hb:b≤reachTop u)(hx:u≤3*b):ReachPrice b u:=by
 induction L generalizing i with
 | nil=>rw[reachScan,decide_eq_true_eq] at hs;omega
 | cons d ds ih=>
  rw[reachScan,Bool.and_eq_true,decide_eq_true_eq] at hs
  rcases eq_or_lt_of_le hl with rfl|hlt
  · obtain⟨h₁,h₂,h₃,h₄⟩:=hs.1
    exact⟨h₃.sound (by omega),h₄.sound (by omega) (by omega) (by omega)⟩
  exact ih hs.2 hlt

def reachRows:List Window:=[
 ⟨32,254,6040,6040,314969727082,1,2⟩,
 ⟨32,263,6040,6040,321064129098,1,3⟩,
 ⟨33,271,6040,6040,326838466705,1,4⟩,
 ⟨33,275,6040,6040,331233016049,1,5⟩,
 ⟨33,279,6040,6040,335642478131,1,6⟩,
 ⟨34,283,6040,6040,340066811544,1,7⟩,
 ⟨34,287,6040,6040,344505975083,1,8⟩,
 ⟨34,291,6040,6040,348959927743,1,9⟩,
 ⟨35,292,6040,6040,352350192224,1,10⟩,
 ⟨35,292,6040,6040,355384813362,1,11⟩,
 ⟨35,292,6040,6040,358421731326,1,12⟩,
 ⟨36,292,6040,6040,361460964973,1,13⟩,
 ⟨36,292,6040,6040,364502532490,1,14⟩,
 ⟨36,292,6040,6040,367546451416,1,15⟩,
 ⟨37,292,6040,6040,370592738670,1,1⟩,
 ⟨37,292,6040,6040,373641410575,1,1⟩,
 ⟨37,292,6040,6040,376692482878,1,1⟩,
 ⟨38,292,6040,6040,379745970778,1,1⟩,
 ⟨38,292,6040,6040,382801888942,1,1⟩,
 ⟨38,292,6040,6040,385860251525,1,1⟩,
 ⟨39,292,6040,6040,388921072193,1,1⟩,
 ⟨39,292,6040,6040,391984364138,1,1⟩,
 ⟨39,292,6040,6040,395050140099,1,1⟩,
 ⟨40,292,6040,6040,398118412372,1,1⟩,
 ⟨40,292,6040,6040,401189192834,1,1⟩,
 ⟨40,292,6040,6040,404262492952,1,1⟩,
 ⟨41,292,6040,6040,407338323803,1,1⟩,
 ⟨41,292,6040,6040,410416696084,1,1⟩,
 ⟨41,292,6040,6040,413497620125,1,1⟩,
 ⟨42,292,6040,6040,416581105907,1,1⟩,
 ⟨42,292,6040,6040,419667163068,1,1⟩,
 ⟨42,292,6040,6040,422755800920,1,1⟩,
 ⟨43,292,6040,6040,425847028455,1,1⟩,
 ⟨43,292,6040,6040,428940854362,1,1⟩]

set_option maxHeartbeats 48000000 in
theorem reachReady:reachScan 95 reachRows=true:=by decide+kernel

theorem reachTable(hu:95≤u)(hu':u≤128)(hb:b≤reachTop u)(hx:u≤3*b):
  ReachPrice b u:=
 reachScan.sound reachReady hu hu hu' hb hx

end Aster71.Tests
end
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Layers
open scoped Classical Pointwise
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {n m i j:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{d:Derivation ℤ E E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "Coord" => Fin 4
variable{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}
 {r:MidRate}{l:ℕ}{κ₀:K →+* k}
 {T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 {U V:MvPolynomial Coord E}{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
/-- A prime component on which all local motions vanish. In the surface
case every curve still satisfies its bound, so Heavy.contains applies. -/
structure ReachStop(H:MvPolynomial Coord E) (d:Derivation ℤ E E)
  (T:Finset K)(y:K→ Coord→E)(B:Box Coord)(l c:ℕ)
  (P:Ideal (MvPolynomial Coord E)):Prop where
 contains:H∈P
 prime:P.IsPrime

 charge:
  (Trace B P (incident P T y) y l 302 127 190000 ∧
   ∀F∈flat.frame E 228 99,(∀z∈incident P T y,eval (y z) F=0)→F=0) ∨
  (Heavy B P (incident P T y) y 302 127 l (190000/(l:ℚ)) 30000 ∧
   ¬ Cap (load P T y (fun _=>1)) 2 ((6112100000/(l:ℚ)^2)*coeff (B.chart E) P 2) ∧
   ∀F∈flat.frame E 152 66,(∀z∈incident P T y,eval (y z) F=0)→F=0)

theorem Speeds.down_reach{B:Box Coord}(h:Speeds B l 302 127):Speeds B l 291 126:=
 ⟨h.first,h.second,h.pos,by decide,by decide,
  (Nat.mul_le_mul_left l (by decide:291≤302)).trans h.horizontal,
  (Nat.mul_le_mul_left l (by decide:126≤127)).trans h.vertical⟩


theorem JetData.reach_curve
  (hjet:JetData f ι u d j₀ T 3 n)(he:Speeds B₀ l 302 127)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)(hlo:120≤l)
  (ht:∀P, ¬ ReachStop U d T j₀ B₀ l r.c P):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 1 (190000/(l:ℚ)):=by
 intro P hP hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 rw[←load_incident]
 by_contra hbad
 have hh:Trace B₀ P W j₀ l 302 127 190000:=
  ⟨hp,hd,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hbad⟩
 apply ht P
 refine⟨hP (Ideal.mem_span_singleton_self U),hp,Or.inl ⟨hh,?_⟩⟩
 intro Q hQ hv
 by_contra hne
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hQ
 have hdQ:=total_of_cap hQ.1
 have hm:Q∈P:=hh.contains (he.ordinary_charge _) (t:=1) Dp
  (by omega) (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hv z hz))
 let i:=Q.vars.max' (has_variable hp.ne_top hm hne)
 have hi:i∈Q.vars:=max'_mem _ _
 have law:Law Q i 228 99:=⟨hdQ,hQ.2,fun _ hz=>le_max' _ _ hz⟩
 let m:=l*127/199
 have hm₀:0< m:=by unfold m;omega
 have hscale:Speeds B₀ m 454 199:=by
  refine⟨he.first,he.second,hm₀,by decide,by decide,?_,?_⟩
  · exact(show m*454≤l*302 by unfold m;omega).trans he.horizontal
  exact(show m*199≤l*127 by unfold m;omega).trans he.vertical
 have hcurve:=(hj.sub (show W⊆W from fun _ hz=>hz) (show i≤3 from Fin.le_last i)).mid_curve law hi
  (by decide:228<2130706433) hscale Dp (by omega) hr hn
  (by unfold m;omega) P ((Ideal.span_singleton_le_iff_mem _).mpr hm) hp hd
 have hrate:((r.c:ℚ)+1)/m≤190000/l:=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)]
  have hc:r.c+1≤117768:=by have:=hr.tight;omega
  exact_mod_cast (Nat.mul_le_mul_right l hc).trans (show 117768*l≤190000*m by unfold m;omega)
 exact hbad (cap_mono hcurve (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hrate (coeff_nonneg hd.le)))

theorem JetData.reach_surface
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hw:Speeds B₀ l 302 127)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*126≤B₀.a)
  (hlo:120≤l)(ht:∀P, ¬ ReachStop U d T j₀ B₀ l r.c P)
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤128)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6112100000/(l:ℚ)^2):=by
 have he:=hw.down_reach
 have hv:l*127≤B₀.a:=(Nat.mul_le_mul_left l (by decide:127≤302)).trans hw.horizontal
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.coupled_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hcur:=((hjet.reach_curve hw hr (by omega) (by omega) hlo ht).sub hW).restrict hP

 by_contra hbad
 apply ht P
 refine⟨hP (Ideal.mem_span_singleton_self U),hp,Or.inr ⟨?_,hbad,?_⟩⟩
 · refine⟨hp,hd,fun _ hz=>(mem_incident.mp hz).2,hw.pos,hw.horizontal,
    hw.vertical,by positivity,hcur,?_⟩
   intro hgood
   apply hbad
   rw[←load_incident]
   have hfee:(190000/(l:ℚ))*(30000/l)≤6112100000/(l:ℚ)^2:=by
    rw[div_mul_div_comm,pow_two]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
   exact cap_mono hgood (fun _=>le_rfl)
    (mul_le_mul_of_nonneg_right hfee (coeff_nonneg hd.le))
 intro F hF hvan
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hF
 induction F using WellFounded.induction (measure totalDegree).wf with
 | h F ih=>
  have hdeg:=total_of_cap hF.1
  by_cases hiF:3∈F.vars
  · have hder:=active_partial (hdeg.trans_lt (by decide:152<2130706433)) hiF
    have hlt:=partial_degree _ hder
    have hnot:pderiv 3 F∉P:=by
     intro hmem
     refine hder (ih _ (show(pderiv 3 F).totalDegree<F.totalDegree by omega)
      ⟨(hF.1.pd 3).mono (Nat.sub_le ..),(hF.2.pd 3).mono (Nat.sub_le ..)⟩ ?_)
     intro z hz
     rw[←aeval_eq_eval]
     exact(mem_incident.mp hz).2 _ hmem
    have hL:Law F 3 152 66:=⟨hdeg,hF.2,fun _ _=>by omega⟩
    apply False.elim
    apply hbad
    rw[←load_incident]
    have hmore:6111882232/(l:ℚ)^2+(190000/(l:ℚ))*(1/l)≤6112100000/(l:ℚ)^2:=by
     have hh:(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
     rw[pow_two,div_mul_div_comm,←add_div]
     exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hmore (coeff_nonneg hd.le))
    refine hcur.discard (d:=2) (by positivity) Dp le_rfl hp hd hnot
     (hL.allowed hw Dp Dp) ?_
    let S:=W.filter fun z=>eval (j₀ z) (pderiv 3 F)≠0
    have hs:S⊆W:=filter_subset _ _
    have hrF (z:K) (hz:z∈S):(scalarMotion d F).Regular d (j₀ z):=
     (hj.aligned z (hs hz)).full_regular (hvan z (hs hz)) (mem_filter.mp hz).2
    exact(hj.sub hs (le_refl 3)).reach_reduced (M:=scalarMotion d F) hw hι hd' hchar hr
     hn hn' hmax hl h3 hv rfl (hL.first Dp Dp)
     (hL.second Dp) hrF hu hi hb' hw' hq hU hu'
     ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hp hd

  by_contra hnF
  apply hbad
  rw[←load_incident]
  have hmore:6102441394/(l:ℚ)^2≤6112100000/(l:ℚ)^2:=
   div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hmore (coeff_nonneg hd.le))
  exact hj.plane_surface he hι hd' hchar hr hn hn' hmax hl h3 ha
   hnF (hdeg.trans Dp) (hF.2.mono Dp) hiF hvan hu hi hb' hw' hq hU hu'
   ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW hz)⟩ P hP hp hd

end Aster71
end
noncomputable section
namespace Aster71.Layers
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def ReachClear(g:MidConcrete k f y)(H:MvPolynomial Coord E)(T:Finset K)
  (b u:ℕ):Prop:=
 ∀{B:Box Coord} {l:ℕ} {s:ℚ},ReachGauge B b u l s →
  ∀P, ¬ ReachStop H g.d T y B l g.rate.c P

theorem Incidence.reach_clear_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (ht:ReachClear g H T b u)
  (haux:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0)
  (he:ReachLicensed 144500 63000 b u r t z n 6112100000 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=haux
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine ReachLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hg e ho hw
 have hj:=g.jets_at h.inside
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 302 127:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact(hj.reach_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    ((Nat.mul_le_mul_left _ (by decide:126≤127)).trans (hspeed.vertical.trans hg.flat.le)) hg.enlarged (ht hg) hmodel.law hi hb hu h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,hv⟩).sub hS
 · exact(hj.reach_curve hspeed g.rates (by omega) (by omega) hg.enlarged (ht hg)).sub hS

theorem Incidence.reach_clear(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (ht:ReachClear g H T b u)
  (hs:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (he:ReachLicensed 144500 63000 b u r t z n 6112100000 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have hh:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hp' (h.coprime hd) Dp hs
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hh.subset h.inside
 exact h.reach_clear_aux g hp hd ha hR hm h₀ hi hb hu ht
  ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩ he

end
section
open Aster71.Tests
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Incidence.reach_clear_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:95≤u)(h₁:b≤reachTop u)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (ht:ReachClear g H T b u)

  : T.card<reachAllowance u:=by
 have hindex:=h.index_le
 obtain⟨hs,he⟩:=reachTable h₀ hu h₁ hindex
 have hn:0<reachAllowance u:=by
  unfold reachAllowance
  omega
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=by
  exact Prior.none _ _ _ _ _
 exact h.reach_clear g prior (by simp) ha hR hm hn hi hb hu ht hs he

end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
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
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Leading.reach_stop(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hu:95≤Raw.index H)(h₁:H.totalDegree≤reachTop (Raw.index H)):
  ∃(B:Box Coord) (l:ℕ) (s:ℚ) (P:Ideal (MvPolynomial Coord E)),
   ReachGauge B H.totalDegree (Raw.index H) l s ∧
    ReachStop (toE H) g.d (hits f jets H) jets B l g.rate.c P:=by
 by_contra hn
 have ht:ReachClear g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=
  fun {B l s} hg P hp=>hn ⟨B,l,s,P,hg,hp⟩
 have hc:=a.incidence.reach_clear_table g (a.access_all g fit) a.box le_rfl hu h₁
  a.active a.degree a.weight ht
 apply a.many.not_ge
 refine hc.le.trans ?_
 exact le_rfl

end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Layers.Frob
section
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E K:Type} [Field E][Field K][Algebra E K]
variable{q:ℕ}{x:Fin 4→K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
private abbrev Index:=Fin 4 →₀ ℕ

private theorem euler_single(i:Fin 4)(e:Index)(w:K):
  «X» i*pderiv i (monomial e w)=monomial e ((e i:K)*w):=by
 rw[pderiv_monomial]
 by_cases h:e i=0
 · simp[h]
 have hh:Finsupp.single i 1≤e:=Finsupp.single_le_iff.mpr (by omega)
 rw[ «X»,monomial_mul,add_tsub_cancel_of_le hh,one_mul,mul_comm]

private theorem euler_pow(S:Finset Index)(w:Index→K)(i:Fin 4)(r:ℕ)
  {n d:ℕ}(h:(∑e∈S,monomial e (w e))∈thick x (n+d)):
  (∑e∈S,monomial e ((((e i:K)-r)^n)*w e))∈thick x d:=by
 induction n generalizing d with
 | zero=>simpa using h
 | succ n ih=>
  rw[show n+1+d=n+(d+1) by omega] at h
  have hp:=ih h
  have he:=(thick x d).sub_mem ((thick x d).mul_mem_left («X» i) (partial_thick i hp))
   ((thick x d).mul_mem_left (C (r:K)) (thick_anti x (Nat.le_succ d) hp))
  rw[map_sum,mul_sum,mul_sum,←sum_sub_distrib] at he
  convert he using 1
  refine sum_congr rfl fun e _=> ?_
  rw[euler_single,C_mul_monomial,←map_sub]
  congr 1
  ring


variable[Fact q.Prime][CharP K q]

private theorem residue_power(t r:ℕ)(hr:r<q):
  ((t:K)-r)^(q-1)=if t%q=r then 0 else 1:=by
 have hm:(t:K)=(r:K)↔t%q=r:=by
  rw[CharP.natCast_eq_natCast K q,Nat.ModEq,Nat.mod_eq_of_lt hr]
 have hp:q.Prime:=Fact.out
 split
 · rename_i he
   rw[hm.mpr he,sub_self,zero_pow (by have:=hp.two_le;omega:q-1≠0)]
 · rename_i he
   have hn:=sub_ne_zero.mpr (mt hm.mp he)
   have hf:((t:K)-r)^q=(t:K)-r:=by
    rw[←frobenius_def,map_sub,map_natCast,map_natCast]
   apply mul_right_cancel₀ hn
   rw[←pow_succ,Nat.sub_add_cancel hp.pos,hf,one_mul]

private theorem restrict_one(S:Finset Index)(w:Index→K)(i:Fin 4)
  {r d:ℕ}(hr:r<q)
  (h:(∑e∈S,monomial e (w e))∈thick x (q-1+d)):
  (∑e∈S.filter (fun e=>e i%q=r),monomial e (w e))∈thick x d:=by
 have hp:=euler_pow S w i r h
 have he:=(thick x d).sub_mem (thick_anti x (Nat.le_add_left d (q-1)) h) hp
 rw[←sum_sub_distrib] at he
 rw[sum_filter]
 convert he using 1
 refine sum_congr rfl fun e _=> ?_
 rw[residue_power _ _ hr]
 split<;>simp


private def rest(i:Fin 4):Finset (Fin 4):=univ.erase i

private theorem three_left(i:Fin 4):
  ∃u v t:Fin 4, ∀a:Fin 4,a∈rest i↔a=u∨a=v∨a=t:=by
 revert i
 decide+kernel

private theorem outside(x:Fin 4→K)(i:Fin 4)
  {H:MvPolynomial (Fin 4) E}
  (hh:MvPolynomial.map (algebraMap E K) H∈thick x (3*q-2))
  (r:Fin 4→ℕ)(hr:∀i,r i<q):
  (∑e∈H.support.filter (fun e=> ∀a∈rest i,e a%q=r a),
   aeval x (monomial e (H.coeff e)))=0:=by
 obtain⟨u,v,t,huv⟩:=three_left i
 let w:=fun e=>algebraMap E K (H.coeff e)
 have h₀:(∑e∈H.support,monomial e (w e))∈thick x (q-1+(q-1+(q-1+1))):=by
  have eq:MvPolynomial.map (algebraMap E K) H= ∑e∈H.support,monomial e (w e):=by
   conv_lhs=>rw[H.as_sum,map_sum]
   simp only[map_monomial,w]
  rwa[←eq,show q-1+(q-1+(q-1+1))=3*q-2 by have:0<q:=(Fact.out:q.Prime).pos;omega]
 have h₁:=restrict_one H.support w u (hr u) h₀
 have h₂:=thick_one.mp (restrict_one _ w t (hr t) (restrict_one _ w v (hr v) h₁))
 have hs:
   ((H.support.filter (fun e=>e u%q=r u)).filter (fun e=>e v%q=r v)).filter
    (fun e=>e t%q=r t) =
   H.support.filter (fun e=> ∀a∈rest i,e a%q=r a):=by
  ext e
  simp only[mem_filter,huv]
  constructor
  · rintro ⟨⟨⟨hm,he⟩,he'⟩,het⟩
    refine⟨hm,fun a ha=> ?_⟩
    rcases ha with rfl|rfl|rfl<;>assumption
  · exact fun h=>⟨⟨⟨h.1,h.2 u (Or.inl rfl)⟩,h.2 v (Or.inr (Or.inl rfl))⟩,
    h.2 t (Or.inr (Or.inr rfl))⟩
 rw[hs,map_sum] at h₂
 simpa only[aeval_monomial,show algebraMap K K=RingHom.id K from rfl,RingHom.id_apply,w] using h₂

private theorem fibers{I:Type} [Fintype I][DecidableEq I](B:IntermediateField E K)
  {A:I→K}(hi:LinearIndependent B A)
  (S:Finset Index)(p:Index→I)(f:Index→K)(c:K)
  (hf:∀e∈S, ∃b:B,f e=c*(b•A (p e)))
  (hs:(∑e∈S,f e)=0)(a:I):
  (∑e∈S.filter (fun e=>p e=a),f e)=0:=by
 classical
 have he (j:I):∃b:B,(∑e∈S.filter (fun e=>p e=j),f e)=c*(b•A j):=by
  let T:=S.filter fun e=>p e=j
  have hb:∀e∈T, ∃b:B,f e=c*(b•A j):=by
   intro e hem
   obtain⟨h₁,h₂⟩:=mem_filter.mp hem
   rw[←h₂]
   exact hf e h₁
  choose! b hb' using hb
  refine⟨∑e∈T,b e,?_⟩
  rw[sum_smul,mul_sum]
  exact sum_congr rfl hb'
 choose b hb using he
 rw[hb]
 by_cases hc:c=0
 · rw[hc,zero_mul]
 have hz:(∑j,b j•A j)=0:=by
  apply(mul_eq_zero.mp _).resolve_left hc
  rw[mul_sum]
  simp_rw [←hb]
  exact(sum_fiberwise S p f).trans hs
 rw[Fintype.linearIndependent_iff.mp hi b hz a,zero_smul,mul_zero]


private theorem term_factor(x:Fin 4→K)(B:IntermediateField E K)
  (hp:∀a:K,a^q∈B)(i:Fin 4)
  (r:Fin 4→ℕ)(e:Index)(c:E)(he:∀a∈rest i,e a%q=r a):
  ∃b:B,aeval x (monomial e c) =
   (∏a∈rest i,x a^r a)*(b•(x i^(e i%q))):=by
 let b:=algebraMap E K c * ∏a,(x a^q)^(e a/q)
 have hb:b∈B:=B.mul_mem (B.algebraMap_mem c)
  (B.prod_mem fun a _=>pow_mem (hp (x a)) (e a/q))
 refine⟨⟨b,hb⟩,?_⟩
 have hprod:(∏a,x a^e a) =
   (∏a,(x a^q)^(e a/q))*(∏a,x a^(e a%q)):=by
  rw[←prod_mul_distrib]
  refine prod_congr rfl fun a _=> ?_
  rw[←pow_mul,←pow_add,Nat.div_add_mod]
 have hrest:(∏a∈rest i,x a^(e a%q))= ∏a∈rest i,x a^r a:=
  prod_congr rfl fun a ha=>by rw[he a ha]
 have hrest':(∏a,x a^(e a%q))=x i^(e i%q) *
   (∏a∈rest i,x a^(e a%q)):=
  (mul_prod_erase _ (fun a=>x a^(e a%q)) (mem_univ i)).symm
 rw[aeval_monomial,Finsupp.prod_pow,hprod,hrest',hrest,IntermediateField.smul_def,smul_eq_mul]
 change _=_*(b*_)
 unfold b
 ac_rfl

theorem block_vanish_one(x:Fin 4→K)(B:IntermediateField E K)(hp:∀a:K,a^q∈B)
  (i:Fin 4)
  (hlin:LinearIndependent B (fun a:Fin q=>x i^a.val))
  {H:MvPolynomial (Fin 4) E}
  (hh:MvPolynomial.map (algebraMap E K) H∈thick x (3*q-2))
  (r:Fin 4→ℕ):aeval x (block q r H)=0:=by
 have hpos:0<q:=(Fact.out:q.Prime).pos
 unfold block
 rw[map_sum]
 by_cases hr:∀a,r a<q
 · let S:=H.support.filter (fun e=> ∀a∈rest i,e a%q=r a)
   let p:Index→Fin q:=fun e=>⟨e i%q,Nat.mod_lt _ hpos⟩
   let ab:Fin q:=⟨r i,hr i⟩
   have hs:H.support.filter (fun e=> ∀a,e a%q=r a) =
     S.filter (fun e=>p e=ab):=by
    ext e
    simp only[S,p,ab,mem_filter,Fin.mk.injEq]
    constructor
    · exact fun hu=>⟨⟨hu.1,fun a _=>hu.2 a⟩,hu.2 i⟩
    · rintro ⟨⟨hm,hr'⟩,hi⟩
      refine⟨hm,fun a=> ?_⟩
      by_cases hai:a=i
      · exact hai.symm ▸ hi
      exact hr' a (by simp[rest,hai])
   rw[hs]
   refine fibers B hlin S p _ (∏a∈rest i,x a^r a) ?_ (outside x i hh r hr) ab
   intro e hme
   exact term_factor x B hp i r e _ (mem_filter.mp hme).2
 · apply sum_eq_zero
   intro e he
   exfalso
   apply hr
   intro a
   rw[←(mem_filter.mp he).2 a]
   exact Nat.mod_lt _ hpos

end
section
open MvPolynomial Koala73.Geometry
variable{E:Type} [Field E]
set_option maxHeartbeats 1500000
theorem point_vanish(q:ℕ)[Fact q.Prime][CharP E q]
  (P:Ideal (MvPolynomial (Fin 4) E))[P.IsPrime]
  (hd:(affineHilbertPolynomial P).natDegree=2):
  let K:=FractionRing (MvPolynomial (Fin 4) E ⧸ P)
  ∃x:Fin 4→K,
   RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom=P ∧
   ∀H:MvPolynomial (Fin 4) E,
    MvPolynomial.map (algebraMap E K) H∈thick x (2*q-1) →
    ∀r:Fin 4→ℕ,aeval x (block q r H)=0:=by
 let K:=FractionRing (MvPolynomial (Fin 4) E ⧸ P)
 haveI:CharP K q:=charP_of_injective_algebraMap (algebraMap E K).injective q
 obtain⟨x,hx,_,hp⟩:=generic_point q P
 obtain⟨i,j,hij,hlin⟩:=point_pair P hd x hx hp
 exact⟨x,hx,fun _ hh r=>block_vanish x _ hp i j hij hlin hh r⟩

theorem point_vanish_one(q:ℕ)[Fact q.Prime][CharP E q]
  (P:Ideal (MvPolynomial (Fin 4) E))[P.IsPrime]
  (hd:(affineHilbertPolynomial P).natDegree=1):
  let K:=FractionRing (MvPolynomial (Fin 4) E ⧸ P)
  ∃x:Fin 4→K,
   RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom=P ∧
   ∀H:MvPolynomial (Fin 4) E,
    MvPolynomial.map (algebraMap E K) H∈thick x (3*q-2) →
    ∀r:Fin 4→ℕ,aeval x (block q r H)=0:=by
 let K:=FractionRing (MvPolynomial (Fin 4) E ⧸ P)
 haveI:CharP K q:=charP_of_injective_algebraMap (algebraMap E K).injective q
 obtain⟨x,hx,_,hp⟩:=generic_point q P
 obtain⟨i,hlin⟩:=point_one P hd x hx hp
 exact⟨x,hx,fun _ hh r=>block_vanish_one x _ hp i hlin hh r⟩

end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Protocol
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
private theorem gap{m fee:ℕ}
  (hfee:(803480617171045050:ℚ)*fee<(m:ℚ)*midLongSum)
  {n:ℕ}(hl:midLongSum≤(n:ℚ))
  (hu:m*n≤(gridBox (144500+4) (63000+6)).card*fee):False:=by
 have hframe:(gridBox (144500+4) (63000+6)).card=803480617171045050:=
  gridBox_count
 rw[hframe] at hu
 have hh:(m:ℚ)*n≤(803480617171045050:ℚ)*fee:=by exact_mod_cast hu
 exact(hfee.not_ge ((mul_le_mul_of_nonneg_left hl (by positivity)).trans hh))

private theorem generic_surface{E:Type} [Field E]
  (q:ℕ)[Fact q.Prime][CharP E q]
  (P:Ideal (MvPolynomial (Fin 4) E))[P.IsPrime](hd:dim P=2)
  (finish:∀{L:Type} [Field L][Algebra E L](x:Fin 4→ L),
   RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] L).toRingHom=P →
   (∀H:MvPolynomial (Fin 4) E,
    MvPolynomial.map (algebraMap E L) H∈thick x (2*q-1) →
    ∀r:Fin 4→ℕ,aeval x (block q r H)=0)→False):False:=by
 obtain⟨x,hx,hz⟩:=point_vanish q P hd
 exact finish x hx hz

private theorem generic_curve{E:Type} [Field E]
  (q:ℕ)[Fact q.Prime][CharP E q]
  (P:Ideal (MvPolynomial (Fin 4) E))[P.IsPrime](hd:dim P=1)
  (finish:∀{L:Type} [Field L][Algebra E L](x:Fin 4→ L),
   RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] L).toRingHom=P →
   (∀H:MvPolynomial (Fin 4) E,
    MvPolynomial.map (algebraMap E L) H∈thick x (3*q-2) →
    ∀r:Fin 4→ℕ,aeval x (block q r H)=0)→False):False:=by
 obtain⟨x,hx,hz⟩:=point_vanish_one q P hd
 exact finish x hx hz


theorem surface_exit{E J:Type} [Field E][CharP E 2130706433]
  {P:Ideal (MvPolynomial (Fin 4) E)}
  {T S:Finset J}{y:J→Fin 4→E}{B:Box (Fin 4)}
  {s v l r:ℕ}{c:ℚ}{predicate:ℕ→MvPolynomial (Fin 4) E→ Prop}
  (supply:Supply S y 144500 63000 144500 predicate midLongSum)
  (hTS:T⊆S)
  (h:Heavy B P T y s v l c r)(hr:1300≤r)
  (hs:Speeds B l s v)(hb:291≤ s)(hv:50≤v)
  (ht:∀F∈flat.frame E 152 66,(∀z∈T,eval (y z) F=0)→F=0):False:=by
 letI:Fact (Nat.Prime 2130706433):=
  ⟨(CharP.char_is_prime_or_zero E 2130706433).resolve_right Dp⟩
 letI:P.IsPrime:=h.prime
 refine generic_surface 2130706433 P h.dim_eq ?_
 intro L fieldL algL x hx hz
 have sites (F) (hf:F∈P) (z) (hs:z∈T):eval (y z) F=0:=by
  rw[←aeval_eq_eval]
  exact h.sites z hs F hf
 refine gap (m:=2250000) (fee:=2130706432)
  (by norm_num[midLongSum,Contact.Entry.longSum]) supply.lower ?_
 refine dense_bound (E:=E) (x:=x) (P:=P) (p:=2130706433) (u:=152) (v₀:=66) (m:=2250000)
  (a:=144500) (w:=63000) (N:=144500) (fee:=2130706432) (j₀:=2*2130706433-1)
  Dp Dp Dp Dp Dp Dp
  h.prime sites ht hx hz Dp supply.spaces (fun j hj=>(supply.proper j hj).cap) ?_
 intro j hj F hF
 have h':=supply.proper j hj
 exact h.thick_generic' hr hs hb hv hx (h'.cap hF) hj (fun z hz=>h'.contact F hF z (hTS hz))

namespace Curve

theorem curve_exit{E:Type} [Field E][CharP E 2130706433]
  {P:Ideal (MvPolynomial (Fin 4) E)}
  {T S:Finset K}{y:K→Fin 4→E}{B:Box (Fin 4)}
  {s v l:ℕ}{predicate:ℕ→MvPolynomial (Fin 4) E→ Prop}
  (supply:Supply S y 144500 63000 144500 predicate midLongSum)
  (hTS:T⊆S)
  (h:Trace B P T y l s v 190000)
  (hs:Speeds B l s v)(hb:291≤ s)(hv:50≤v)
  (ht:∀F∈flat.frame E 228 99,(∀z∈T,eval (y z) F=0)→F=0):False:=by
 letI:Fact (Nat.Prime 2130706433):=
  ⟨(CharP.char_is_prime_or_zero E 2130706433).resolve_right Dp⟩
 letI:P.IsPrime:=h.prime
 refine generic_curve 2130706433 P h.dim_eq ?_
 intro L fieldL algL x hx hz
 have sites (F) (hf:F∈P) (z) (hs:z∈T):eval (y z) F=0:=by
  rw[←aeval_eq_eval]
  exact h.sites z hs F hf
 refine gap (m:=3375000) (fee:=3196059648)
  (by norm_num[midLongSum,Contact.Entry.longSum]) supply.lower ?_
 refine dense_bound (E:=E) (x:=x) (P:=P) (p:=2130706433) (u:=228) (v₀:=99) (m:=3375000)
  (a:=144500) (w:=63000) (N:=144500) (fee:=3196059648) (j₀:=3*2130706433-2)
  Dp Dp Dp Dp Dp Dp
  h.prime sites ht hx hz Dp supply.spaces (fun j hj=>(supply.proper j hj).cap) ?_
 intro j hj F hF
 have h':=supply.proper j hj
 exact h.thick_generic hs hb hv hx (h'.cap hF) hj (fun z hz=>h'.contact F hF z (hTS hz))

end Curve
end
end Aster71.Layers.Frob
end
noncomputable section
namespace Aster71.Tests
set_option backward.isDefEq.respectTransparency false
open Layers Raw Census Finset Contact
variable{b u i n r t z c:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def reachPriorCover(r t z u n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (292-r< i)
 | i,D::Ds=>decide (D.lo≤ i∧reachWindowI D u r t z n 6112100000) &&
   reachPriorCover r t z u n (D.hi+1) Ds

theorem reachPriorCover.sound{R:List Window}
  (ht:reachPriorCover r t z u n i R=true)(hi:i≤b)
  (hb:b≤292-r)(hu:3≤u):
  ReachLicensed 144500 63000 b u r t z n 6112100000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[reachPriorCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[reachPriorCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · exact hg.sound hu (hl.trans hi) he
  exact ih hn he


def reachPriorGrid(r t z c:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (128< i)
 | i,R::Rs=>decide (coupledLight ((i+2)/3) i r t z) && reachPriorCover r t z i (c*i*1000000000000) ((i+2)/3) R && reachPriorGrid r t z c (i+1) Rs

theorem reachPriorGrid.sound{R:List (List Window)}(ht:reachPriorGrid r t z c i R=true)
  (hi:i≤u)(hb:b≤292-r)(hu:3≤u)(hu':u≤128)(hl:u≤3*b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
  ReachLicensed 144500 63000 b u r t z (c*u*1000000000000) 6112100000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[reachPriorGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[reachPriorGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound (by omega),reachPriorCover.sound ht.1.2 (by omega) hb (by omega)⟩
  exact ih ht.2 hlt



def reachPriorRows3_6:List (List Window):=[
[⟨29,157,6040,6040,245698324221,1,1⟩,⟨158,286,6040,6040,288169096985,1,1⟩],
[⟨29,157,6040,6040,248396582465,1,1⟩,⟨158,286,6040,6040,291086325317,1,1⟩],
[⟨29,157,6040,6040,251097899213,1,1⟩,⟨158,286,6040,6040,294005538001,1,1⟩],
[⟨30,158,6040,6040,254137841684,1,1⟩,⟨159,286,6040,6040,296926769941,1,1⟩],
[⟨30,286,6040,6040,299850054642,1,1⟩],
[⟨30,286,6040,6040,302775424274,1,1⟩],
[⟨31,286,6040,6040,305702909732,1,1⟩],
[⟨31,286,6040,6040,308632540696,1,1⟩],
[⟨31,286,6040,6040,311564345687,1,1⟩],
[⟨32,286,6040,6040,314498352116,1,1⟩],
[⟨32,286,6040,6040,317434586338,1,1⟩],
[⟨32,286,6040,6040,320373073692,1,1⟩],
[⟨33,286,6040,6040,323313838552,1,1⟩],
[⟨33,286,6040,6040,326256904364,1,1⟩],
[⟨33,286,6040,6040,329202293689,1,1⟩],
[⟨34,286,6040,6040,332150028238,1,1⟩],
[⟨34,286,6040,6040,335100128911,1,1⟩],
[⟨34,286,6040,6040,338052615826,1,1⟩],
[⟨35,286,6040,6040,341007508359,1,1⟩],
[⟨35,286,6040,6040,343964825165,1,1⟩],
[⟨35,286,6040,6040,346924584216,1,1⟩],
[⟨36,286,6040,6040,349886802823,1,1⟩],
[⟨36,286,6040,6040,352851497665,1,1⟩],
[⟨36,286,6040,6040,355818684815,1,1⟩],
[⟨37,286,6040,6040,358788379760,1,1⟩],
[⟨37,286,6040,6040,361760597429,1,1⟩],
[⟨37,286,6040,6040,364735352211,1,1⟩],
[⟨38,286,6040,6040,367712657976,1,1⟩],
[⟨38,286,6040,6040,370692528099,1,1⟩],
[⟨38,286,6040,6040,373674975472,1,1⟩],
[⟨39,286,6040,6040,376660012530,1,1⟩],
[⟨39,286,6040,6040,379647651260,1,1⟩],
[⟨39,286,6040,6040,382637903225,1,1⟩],
[⟨40,286,6040,6040,385630779574,1,1⟩],
[⟨40,286,6040,6040,388626291062,1,1⟩],
[⟨40,286,6040,6040,391624448059,1,1⟩],
[⟨41,286,6040,6040,394625260569,1,1⟩],
[⟨41,286,6040,6040,397628738240,1,1⟩],
[⟨41,286,6040,6040,400634890378,1,1⟩],
[⟨42,286,6040,6040,403643725959,1,1⟩],
[⟨42,286,6040,6040,406655253639,1,1⟩],
[⟨42,286,6040,6040,409669481768,1,1⟩],
[⟨43,286,6040,6040,412686418398,1,1⟩],
[⟨43,286,6040,6040,415706071296,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem reachPriorReady3_6:reachPriorGrid 6 3 16 1900 85 reachPriorRows3_6=true:=
  by decide+kernel

def reachPriorRows4_4:List (List Window):=[
[⟨32,160,6040,6040,264742075498,1,1⟩,⟨161,288,6040,6040,308760591614,1,1⟩],
[⟨32,160,6040,6040,267398888592,1,1⟩,⟨161,288,6040,6040,311628277647,1,1⟩],
[⟨33,160,6040,6040,270058961354,1,1⟩,⟨161,288,6040,6040,314498355695,1,1⟩],
[⟨33,160,6040,6040,272722300127,1,1⟩,⟨161,288,6040,6040,317370848274,1,1⟩],
[⟨33,160,6040,6040,275388910891,1,1⟩,⟨161,288,6040,6040,320245777043,1,1⟩],
[⟨34,161,6040,6040,278411464117,1,1⟩,⟨162,288,6040,6040,323123162830,1,1⟩],
[⟨34,161,6040,6040,281086227890,1,1⟩,⟨162,288,6040,6040,326003025677,1,1⟩],
[⟨34,288,6040,6040,328885384865,1,1⟩],
[⟨35,288,6040,6040,331770258952,1,1⟩],
[⟨35,288,6040,6040,334657665797,1,1⟩],
[⟨35,288,6040,6040,337547622592,1,1⟩],
[⟨36,288,6040,6040,340440145890,1,1⟩],
[⟨36,288,6040,6040,343335251625,1,1⟩],
[⟨36,288,6040,6040,346232955144,1,1⟩],
[⟨37,288,6040,6040,349133271225,1,1⟩],
[⟨37,288,6040,6040,352036214102,1,1⟩],
[⟨37,288,6040,6040,354941797485,1,1⟩],
[⟨38,288,6040,6040,357850034580,1,1⟩],
[⟨38,288,6040,6040,360760938109,1,1⟩],
[⟨38,288,6040,6040,363674520328,1,1⟩],
[⟨39,288,6040,6040,366590793046,1,1⟩],
[⟨39,288,6040,6040,369509767639,1,1⟩],
[⟨39,288,6040,6040,372431455069,1,1⟩],
[⟨40,288,6040,6040,375355865896,1,1⟩],
[⟨40,288,6040,6040,378283010298,1,1⟩],
[⟨40,288,6040,6040,381212898079,1,1⟩],
[⟨41,288,6040,6040,384145538687,1,1⟩],
[⟨41,288,6040,6040,387080941224,1,1⟩],
[⟨41,288,6040,6040,390019114459,1,1⟩],
[⟨42,288,6040,6040,392960066842,1,1⟩],
[⟨42,288,6040,6040,395903806512,1,1⟩],
[⟨42,288,6040,6040,398850341311,1,1⟩],
[⟨43,288,6040,6040,401799678790,1,1⟩],
[⟨43,288,6040,6040,404751826224,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem reachPriorReady4_4:reachPriorGrid 4 4 25 1722 95 reachPriorRows4_4=true:=
  by decide+kernel

def reachPriorRows7_18:List (List Window):=[
[⟨27,88,6040,6040,185003557816,1,1⟩,⟨89,150,6040,6040,204547394597,1,1⟩,⟨151,274,6040,6040,243525780130,1,1⟩],
[⟨27,88,6040,6040,187310414572,1,1⟩,⟨89,150,6040,6040,206964640185,1,1⟩,⟨151,274,6040,6040,246169076331,1,1⟩],
[⟨28,89,6040,6040,189940389533,1,1⟩,⟨90,151,6040,6040,209703871275,1,1⟩,⟨152,274,6040,6040,248814782594,1,1⟩],
[⟨28,89,6040,6040,192256992085,1,1⟩,⟨90,151,6040,6040,212129967799,1,1⟩,⟨152,274,6040,6040,251462933175,1,1⟩],
[⟨28,89,6040,6040,194577586864,1,1⟩,⟨90,151,6040,6040,214559605401,1,1⟩,⟨152,274,6040,6040,254113560828,1,1⟩],
[⟨29,151,6040,6040,216992792985,1,1⟩,⟨152,274,6040,6040,256766696886,1,1⟩],
[⟨29,151,6040,6040,219429538888,1,1⟩,⟨152,274,6040,6040,259422371328,1,1⟩],
[⟨29,151,6040,6040,221869850907,1,1⟩,⟨152,274,6040,6040,262080612844,1,1⟩],
[⟨30,152,6040,6040,224642761227,1,1⟩,⟨153,274,6040,6040,264741448897,1,1⟩],
[⟨30,152,6040,6040,227091964194,1,1⟩,⟨153,274,6040,6040,267404905784,1,1⟩],
[⟨30,152,6040,6040,229544746760,1,1⟩,⟨153,274,6040,6040,270071008686,1,1⟩],
[⟨31,152,6040,6040,232001114969,1,1⟩,⟨153,274,6040,6040,272739781725,1,1⟩],
[⟨31,152,6040,6040,234461074451,1,1⟩,⟨153,274,6040,6040,275411248010,1,1⟩],
[⟨31,152,6040,6040,236924630435,1,1⟩,⟨153,274,6040,6040,278085429685,1,1⟩],
[⟨32,153,6040,6040,239731130107,1,1⟩,⟨154,274,6040,6040,280762347970,1,1⟩],
[⟨32,153,6040,6040,242203591028,1,1⟩,⟨154,274,6040,6040,283442023208,1,1⟩],
[⟨32,153,6040,6040,244679655707,1,1⟩,⟨154,274,6040,6040,286124474896,1,1⟩],
[⟨33,153,6040,6040,247159328081,1,1⟩,⟨154,274,6040,6040,288809721732,1,1⟩],
[⟨33,153,6040,6040,249642611776,1,1⟩,⟨154,274,6040,6040,291497781640,1,1⟩],
[⟨33,153,6040,6040,252129510117,1,1⟩,⟨154,274,6040,6040,294188671812,1,1⟩],
[⟨34,154,6040,6040,254969460192,1,1⟩,⟨155,274,6040,6040,296882408735,1,1⟩],
[⟨34,154,6040,6040,257465258712,1,1⟩,⟨155,274,6040,6040,299579008223,1,1⟩],
[⟨34,154,6040,6040,259964674552,1,1⟩,⟨155,274,6040,6040,302278485442,1,1⟩],
[⟨35,154,6040,6040,262467710070,1,1⟩,⟨155,274,6040,6040,304980854944,1,1⟩],
[⟨35,154,6040,6040,264974367386,1,1⟩,⟨155,274,6040,6040,307686130684,1,1⟩],
[⟨35,274,6040,6040,310394326053,1,1⟩],
[⟨36,274,6040,6040,313105453895,1,1⟩],
[⟨36,274,6040,6040,315819526531,1,1⟩],
[⟨36,274,6040,6040,318536555784,1,1⟩],
[⟨37,274,6040,6040,321256552992,1,1⟩],
[⟨37,274,6040,6040,323979529032,1,1⟩],
[⟨37,274,6040,6040,326705494338,1,1⟩],
[⟨38,274,6040,6040,329434458917,1,1⟩],
[⟨38,274,6040,6040,332166432366,1,1⟩],
[⟨38,274,6040,6040,334901423887,1,1⟩],
[⟨39,274,6040,6040,337639442304,1,1⟩],
[⟨39,274,6040,6040,340380496076,1,1⟩],
[⟨39,274,6040,6040,343124593313,1,1⟩],
[⟨40,274,6040,6040,345871741786,1,1⟩],
[⟨40,274,6040,6040,348621948939,1,1⟩],
[⟨40,274,6040,6040,351375221908,1,1⟩],
[⟨41,274,6040,6040,354131567524,1,1⟩],
[⟨41,274,6040,6040,356890992328,1,1⟩],
[⟨41,274,6040,6040,359653502583,1,1⟩],
[⟨42,274,6040,6040,362419104281,1,1⟩],
[⟨42,274,6040,6040,365187803153,1,1⟩],
[⟨42,274,6040,6040,367959604683,1,1⟩],
[⟨43,274,6040,6040,370734514110,1,1⟩],
[⟨43,274,6040,6040,373512536440,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem reachPriorReady7_18:reachPriorGrid 18 7 25 1350 80 reachPriorRows7_18=true:=
  by decide+kernel

def reachPriorRows7_8:List (List Window):=[
[⟨27,91,6040,6040,193545875603,1,1⟩,⟨92,155,6040,6040,213849359557,1,1⟩,⟨156,220,6040,6040,234405970754,1,1⟩,⟨221,252,6040,6040,244507358765,1,1⟩,⟨253,268,6040,6040,249554068577,1,1⟩,⟨269,276,6040,6040,252076497244,1,1⟩,⟨277,280,6040,6040,253337488087,1,1⟩,⟨281,282,6040,6040,253967928608,1,1⟩,⟨283,284,6040,6040,254598332890,1,1⟩],
[⟨27,91,6040,6040,195936777552,1,1⟩,⟨92,155,6040,6040,216351922195,1,1⟩,⟨156,284,6040,6040,257332810902,1,1⟩],
[⟨28,92,6040,6040,198652758595,1,1⟩,⟨93,156,6040,6040,219178040918,1,1⟩,⟨157,284,6040,6040,260069442454,1,1⟩],
[⟨28,92,6040,6040,201053008327,1,1⟩,⟨93,156,6040,6040,221689032871,1,1⟩,⟨157,284,6040,6040,262808265833,1,1⟩],
[⟨28,156,6040,6040,224203373998,1,1⟩,⟨157,284,6040,6040,265549317694,1,1⟩],
[⟨29,156,6040,6040,226721075237,1,1⟩,⟨157,284,6040,6040,268292633137,1,1⟩],
[⟨29,156,6040,6040,229242146895,1,1⟩,⟨157,284,6040,6040,271038245786,1,1⟩],
[⟨29,156,6040,6040,231766598687,1,1⟩,⟨157,284,6040,6040,273786187859,1,1⟩],
[⟨30,157,6040,6040,234625037017,1,1⟩,⟨158,284,6040,6040,276536490235,1,1⟩],
[⟨30,157,6040,6040,237157981596,1,1⟩,⟨158,284,6040,6040,279289182516,1,1⟩],
[⟨30,157,6040,6040,239694325190,1,1⟩,⟨158,284,6040,6040,282044293091,1,1⟩],
[⟨31,157,6040,6040,242234075560,1,1⟩,⟨158,284,6040,6040,284801849186,1,1⟩],
[⟨31,157,6040,6040,244777239997,1,1⟩,⟨158,284,6040,6040,287561876924,1,1⟩],
[⟨31,157,6040,6040,247323825355,1,1⟩,⟨158,284,6040,6040,290324401370,1,1⟩],
[⟨32,158,6040,6040,250214558686,1,1⟩,⟨159,284,6040,6040,293089446580,1,1⟩],
[⟨32,158,6040,6040,252769670841,1,1⟩,⟨159,284,6040,6040,295857035648,1,1⟩],
[⟨32,158,6040,6040,255328215798,1,1⟩,⟨159,284,6040,6040,298627190748,1,1⟩],
[⟨33,158,6040,6040,257890198962,1,1⟩,⟨159,284,6040,6040,301399933172,1,1⟩],
[⟨33,158,6040,6040,260455625386,1,1⟩,⟨159,284,6040,6040,304175283369,1,1⟩],
[⟨33,158,6040,6040,263024499793,1,1⟩,⟨159,284,6040,6040,306953260986,1,1⟩],
[⟨34,159,6040,6040,265947446050,1,1⟩,⟨160,284,6040,6040,309733884896,1,1⟩],
[⟨34,159,6040,6040,268524859879,1,1⟩,⟨160,284,6040,6040,312517173233,1,1⟩],
[⟨34,284,6040,6040,315303143424,1,1⟩],
[⟨35,284,6040,6040,318091812220,1,1⟩],
[⟨35,284,6040,6040,320883195719,1,1⟩],
[⟨35,284,6040,6040,323677309397,1,1⟩],
[⟨36,284,6040,6040,326474168132,1,1⟩],
[⟨36,284,6040,6040,329273786227,1,1⟩],
[⟨36,284,6040,6040,332076177436,1,1⟩],
[⟨37,284,6040,6040,334881354983,1,1⟩],
[⟨37,284,6040,6040,337689331583,1,1⟩],
[⟨37,284,6040,6040,340500119464,1,1⟩],
[⟨38,284,6040,6040,343313730383,1,1⟩],
[⟨38,284,6040,6040,346130175649,1,1⟩],
[⟨38,284,6040,6040,348949466134,1,1⟩],
[⟨39,284,6040,6040,351771612293,1,1⟩],
[⟨39,284,6040,6040,354596624182,1,1⟩],
[⟨39,284,6040,6040,357424511466,1,1⟩],
[⟨40,284,6040,6040,360255283441,1,1⟩],
[⟨40,284,6040,6040,363088949045,1,1⟩],
[⟨40,284,6040,6040,365925516867,1,1⟩],
[⟨41,284,6040,6040,368764995167,1,1⟩],
[⟨41,284,6040,6040,371607391882,1,1⟩],
[⟨41,284,6040,6040,374452714642,1,1⟩],
[⟨42,284,6040,6040,377300970777,1,1⟩],
[⟨42,284,6040,6040,380152167329,1,1⟩],
[⟨42,284,6040,6040,383006311066,1,1⟩],
[⟨43,284,6040,6040,385863408486,1,1⟩],
[⟨43,284,6040,6040,388723465827,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem reachPriorReady7_8:reachPriorGrid 8 7 25 1510 80 reachPriorRows7_8=true:=
  by decide+kernel
end Aster71.Tests
end
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
theorem no_frobenius_stop(g:MidConcrete k f jets)(hi:T⊆f.labels):
  ReachClear g (toE H) T H.totalDegree (Raw.index H):=by
 intro B l σ hg P ht
 have hs:Speeds B l 302 127:=hg.speed
 have hsub:incident P T jets⊆f.labels:=incident_sub.trans hi
 rcases ht.charge with ⟨hc,ht⟩|⟨hc,_,ht⟩
 · exact Frob.Curve.curve_exit g.supply hsub hc hs Dp Dp ht
 exact Frob.surface_exit g.supply hsub hc Dp hs Dp Dp ht

theorem Leading.off_reach(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hu:95≤Raw.index H):reachTop (Raw.index H)<H.totalDegree:=by
 by_contra! hh
 obtain⟨B,l,σ,P,hg,ht⟩:=a.reach_stop g fit hu hh
 exact no_frobenius_stop (H:=H) g a.incidence.inside hg P ht



def reachLimit(t:ℕ):ℕ:=if t=0 then 102 else if t=3 then 84 else if t≤6 then 94 else 79



end Aster71.Contact.Entry
end
