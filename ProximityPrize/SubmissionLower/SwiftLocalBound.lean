import ProximityPrize.SubmissionLower.EntryPulse
import ProximityPrize.SubmissionLower.EntryMotion
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.EntryCoupled
import ProximityPrize.SubmissionLower.StationaryFast
import ProximityPrize.SubmissionLower.EntryCurve
import ProximityPrize.SubmissionLower.Arc010
import ProximityPrize.SubmissionLower.EntryGate
import ProximityPrize.SubmissionLower.EntryMinorTable
import ProximityPrize.SubmissionLower.EntryMoving
import ProximityPrize.SubmissionLower.EntryAccess
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
namespace Aster71.Trace
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem swift_window{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤2234384)(hm:a≤292*m)
  (hb:40000≤b)(hx:b≤5700*a):
  ∃n c k j:ℕ,2*n≤k*93∧k+j≤79200∧j≤45000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 by_cases hhi:800*a≤b
 · refine⟨3480000,min m 34800,74839,4361,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 34800 with h|h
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
 refine⟨4*t,min m t,34200,45000,?_,by omega,by decide,min_le_left _ _,by omega,?_,?_⟩
 · omega
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]


theorem swift_degree_budget:75334*291≤(79200-75334)*5700:=Dp

theorem swift_toll{a b:ℕ}(ha:3*a≤95)(hb:3*b≤3284):
  a*7652+b*292≤2215*291∧a*3284+b*95≤2215*93:=by omega

theorem swift_charge{x y:ℕ}(hx:x≤117768)(hy:y≤75334)
  (hc:x*y+117768<7729500000):
  79200*y+2215*x+117768≤6300000000:=by
 omega

end Aster71.Trace
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s l:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem tangent_swift[CharP E 2130706433][Infinite E](h:Trace B P T j l s 93 79200)
  (hc:Controlled B D T j s 93)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤292)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤2234384)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤5700*affineDegree I)
  (hs:93≤ s):Tangent D P:=by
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
  swift_window (affineDegree_pos hi.ne_top) ha hbound hz hx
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
 have hcost:Tariff B s 93 L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*93:=hn
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*93 by omega)).substitute (Projection.lower E).toRingHom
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
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
open Trace in
theorem Trace.swift_long[CharP E 2130706433](h:Trace B₀ D T j₀ l 291 93 79200)
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S 291)(h₂:M.Small B₀.T 93)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75334)
  (hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤2234384)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤292)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 have hs:93≤291:=by decide
 have hv:25≤93:=by decide
 have hs':=Trace.swift_degree_budget
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ 291 93 H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 generalize hδ:(18830:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega

 have hlen:(79200-75334)*t<2130706433:=by
  have ht₀:t≤37233:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show 79200-75334≤17000 by omega) ht₀) Dp
 have hw:r.wt b.d≤75334*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D ((79200-75334)*t) H:=
  h.still hfee ht' (by
   have he:75334*t+(79200-75334)*t=t*79200:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75334≤79200 by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.mid_check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 have htotal:0<(79200-75334)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(5700:ℚ)*affineDegree G
 · exact h.tangent_swift hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤(79200-75334)*t*5700:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul_right 291 hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75334 291,Nat.mul_right_comm (79200-75334) (5700)] at hbudget
   exact hbudget))
 calc
  _≤(((79200-75334)*t*5700:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=(((79200-75334)*t:ℕ):ℚ)*((5700:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)


end Aster71
end
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{b w l:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem split_swift[Infinite E][CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=2)(hm:R∈P)(hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l 291 93)
  (hq:Prime Q)(ha:3∈Q.vars)(hl:Law Q 3 b w)
  (hb:b≤292)(hw:w≤95)
  (hF:F∉Ideal.span {Q})(hF':F.totalDegree≤7652)(hfw:WeightCap Fin.val 3284 F)
  (hqp:Q∈P)(hfp:F∈P):
  ∃L∉P,Tariff B 291 93 L 2215 ∧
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
 have hfull:Tariff B 291 93 (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 2215:=by
  have ha':3*(roll E 3 Q).natDegree≤95:=by omega
  have hb':3*(roll E 3 F).natDegree≤3284:=by omega
  refine⟨?_,?_⟩
  · rw[he.first]
    exact charge (WeightCap.of_total (hl.ordinary.trans hb)) (WeightCap.of_total hF') hn
     (dvd_refl _) (Trace.swift_toll ha' hb').1
  · rw[he.second]
    exact charge (hq'.mono hw) hfw hn (dvd_refl _) (Trace.swift_toll ha' hb').2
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
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤2215*93:=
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem swift_scale_short(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49000≤r)(hl:0<l)
  (hs:l=3*q)(hv:v=93)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*251*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49000:ℚ)≤r:=by exact_mod_cast hr
 subst v
 have hh:(270000000:ℚ)*251≤(c+1:ℚ)*r*93^2:=
  calc
   _≤(95000:ℚ)*49000*93^2:=by norm_num
   _≤_:=mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only[hc']) hr' (by norm_num) (by positivity)) (by norm_num)
 calc
  _=270000000*251*(L*q^2):=by ring
  _≤((c+1:ℚ)*r*93^2)*(L*q^2):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring

theorem CoupledStable.swift_closed{limit:ℕ}(h:CoupledStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
  (ht:49000≤limit)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:v₀=93)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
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
 apply swift_scale_short _ _ _ q _ _ _ hc ht hl' hq hv hp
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Trace.swift_closed(h:Trace B₀ D T j₀ l s v₀ (79200))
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
 have hpay:77250≤79200:=by decide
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
  exact_mod_cast (show T.card*l≤(79200) from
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
 have hpp:0<79200:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(77250:ℚ)≤79200 by norm_num)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]

end
end Aster71
end
namespace Aster71.Trace
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem swift_costs{r:MidRate}{l:ℕ}(hc:r.c+1≤117768)(hm:r.surface≤75334)
  (hprod:(r.c+1)*r.surface+117768<7729500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤6299882232/(l:ℚ)^2 ∧
  (79200/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*(2215/l)≤6299882232/(l:ℚ)^2 ∧
  6299882232/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤6300000000/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
 have hv:79200*(r.surface:ℚ)+2215*(r.c+1:ℚ)+117768≤6300000000:=by
  exact_mod_cast swift_charge hc hm hprod
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · linarith only[hh]
 · linarith only[hv]
 · linarith only[hh]

end Aster71.Trace
noncomputable section
namespace Aster71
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Trace.swift_cap[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 93)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*93≤B₀.a)
  (h₀:M.value=0)
  (hπ:Parallel d G M (scalarMotion d R))
  (hD:M.differential d M.D-M.D*M.R∈G)
  (hsmall:(scalarMotion d R).Small B₀.T 251)
  (hregS:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤2234384)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S 291)(h₂:M.Small B₀.T 93)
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
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 (79200/(l:ℚ)):=by
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l 291 93 79200:=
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
 obtain⟨hc,hc'⟩:=h.swift_long hj h₀ hreg' h₁ h₂ hr (by omega) hmax hl hp hd hgd hle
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
 refine h.swift_closed hj (hle hR) hrd (fun z hz=>hregS z (hY hz)) hsmall htS hsC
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
section
theorem Trace.swift_trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 93)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*93≤B₀.a)
  (h₀:M.value=0)
  (h₁:M.Small B₀.S 291)(h₂:M.Small B₀.T 93)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hh:Heavy B₀ G T j₀ 291 93 l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤292)(hw:w₀≤95)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤251)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((6299882232/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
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
  have hstable:CoupledStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l 291 93 R 49000:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,htS,h'⟩
  exact hstable.swift_closed Dp hι hd' hchar hr hn hn' rfl hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨hb₁,hx,_⟩:=hr.bounds
 have hcheckM:M.mid_check d b ι (ν Polynomial.X) n r.x∉G:=fun hz=>hcheck
  ((hπ.coupled_check hh.prime (le_refl G) hdm hds ht hD (Aster71.scalar_rate d R)
   h₀ (fun i hi=>hchar i (by omega:i+1<2130706433)) b ι (ν Polynomial.X)
   (y:=r.x) (n:=n) (by omega) (by omega)).mp hz)
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.split_swift hh.prime hh.dim_eq hR hR' htS he
  hU hi hu hb' hw hV hVd hVw hU' hmem
 have hgd:affineDegree G≤2234384:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:292*7652≤2234384)
 have hpd:=active_partial (hdeg.trans_lt (by decide:292<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hm z (hy hz)
 have hyc:=Trace.swift_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha
  h₀ hπ hD hs₂ (fun z hz=>hreg' z (hy hz)) hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd hdeg hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheckM hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (swift_costs (l:=l) hc hmax hr.charges.2.2.1).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hheavy:Heavy B₀ G Y₀ j₀ 291 93 l (79200/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheckM (hheavy.mid_singular hr (by omega) hj hreg₁ h₀ h₁ h₂)

end
section
theorem JetData.swift_reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 93)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*93≤B₀.a)
  (h₀:M.value=0)
  (hsmall₁:M.Small (fun _=>1) 291)(hsmall₂:M.Small Fin.val 93)
  (hMotion:∀z∈T,M.Regular d (j₀ z))
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤95)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6300000000/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.swift_costs (l:=l) hc hmax hr.charges.2.2.1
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
 have h₁:M.Small B₀.S 291:=by rw[he.first];exact hsmall₁
 have h₂:M.Small B₀.T 93:=by rw[he.second];exact hsmall₂
 have hon:=M.onCurve (fun z hz=>hMotion z (hW hz))
  (by rw[h₀];exact hj.init) hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj he.pos
  h₁ h₂ he.horizontal he.vertical
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=by
  refine(hon.mid_all hr (by omega) (by omega) ?_).mono ?_
  · simpa only[Motion.flow,eval_X,h₀] using hj.values
  · exact div_le_div_of_nonneg_right (by linarith:(r.c:ℚ)≤r.c+1) (by positivity)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6299882232/(l:ℚ)^2≤6300000000/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ 291 93 l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤251:=by omega
 have hallow:Allowed (B₀.chart E) (pderiv 3 R) (1/(l:ℚ)):=by
  have hl':=he.pos
  refine⟨l,1,hl',B₀.power (a:=291) (b:=93) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
  · rw[he.second,one_mul]
    exact(hf.index.pd 3).mono (by omega)
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk hallow ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ 291 93 l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.swift_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha h₀ h₁ h₂ (fun z hz=>hMotion z (hW (hS hz)))
  hh₁ hq hbase hi hu hb' hw' hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.coupled_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.coupled_short hu' (hu.ordinary.trans hb')) hVk

end
end
end Aster71
end
namespace Aster71.Trace
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem swift_local_costs{r:MidRate}{l:ℕ}(hc:r.c+1≤117768)(hm:r.surface≤75334)
  (hprod:(r.c+1)*r.surface+117768<7729500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤6299764464/(l:ℚ)^2 ∧
  (79200/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*(2215/l)≤6299764464/(l:ℚ)^2 ∧
  6299764464/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤6299882232/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
 have hv:79200*(r.surface:ℚ)+2215*(r.c+1:ℚ)+117768≤6299882232:=by
  have hx:(r.surface:ℚ)≤75334:=by exact_mod_cast hm
  linarith only[hx,hh]
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · linarith only[hh]
 · linarith only[hv]
 · linarith only[hh]

end Aster71.Trace
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
section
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
variable{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
section
theorem Trace.swift_local_trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 93)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*93≤B₀.a)
  (h₀:M.value=0)
  (h₁:M.Small B₀.S 291)(h₂:M.Small B₀.T 93)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hh:Heavy B₀ G T j₀ 291 93 l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤292)(hw:w₀≤95)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤251)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((6299764464/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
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
  have hstable:CoupledStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l 291 93 R 49000:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,htS,h'⟩
  exact hstable.swift_closed Dp hι hd' hchar hr hn hn' rfl hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨hb₁,hx,_⟩:=hr.bounds
 have hcheckM:M.mid_check d b ι (ν Polynomial.X) n r.x∉G:=fun hz=>hcheck
  ((hπ.coupled_check hh.prime (le_refl G) hdm hds ht hD (Aster71.scalar_rate d R)
   h₀ (fun i hi=>hchar i (by omega:i+1<2130706433)) b ι (ν Polynomial.X)
   (y:=r.x) (n:=n) (by omega) (by omega)).mp hz)
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.split_swift hh.prime hh.dim_eq hR hR' htS he
  hU hi hu hb' hw hV hVd hVw hU' hmem
 have hgd:affineDegree G≤2234384:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:292*7652≤2234384)
 have hpd:=active_partial (hdeg.trans_lt (by decide:292<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hm z (hy hz)
 have hyc:=Trace.swift_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha
  h₀ hπ hD hs₂ (fun z hz=>hreg' z (hy hz)) hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd hdeg hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheckM hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (swift_local_costs (l:=l) hc hmax hr.charges.2.2.1).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hheavy:Heavy B₀ G Y₀ j₀ 291 93 l (79200/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheckM (hheavy.mid_singular hr (by omega) hj hreg₁ h₀ h₁ h₂)

end
section
theorem JetData.swift_local_reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 93)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*93≤B₀.a)
  (h₀:M.value=0)
  (hsmall₁:M.Small (fun _=>1) 291)(hsmall₂:M.Small Fin.val 93)
  (hMotion:∀z∈T,M.Regular d (j₀ z))
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤95)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6299882232/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.swift_local_costs (l:=l) hc hmax hr.charges.2.2.1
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
 have h₁:M.Small B₀.S 291:=by rw[he.first];exact hsmall₁
 have h₂:M.Small B₀.T 93:=by rw[he.second];exact hsmall₂
 have hon:=M.onCurve (fun z hz=>hMotion z (hW hz))
  (by rw[h₀];exact hj.init) hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj he.pos
  h₁ h₂ he.horizontal he.vertical
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=by
  refine(hon.mid_all hr (by omega) (by omega) ?_).mono ?_
  · simpa only[Motion.flow,eval_X,h₀] using hj.values
  · exact div_le_div_of_nonneg_right (by linarith:(r.c:ℚ)≤r.c+1) (by positivity)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6299764464/(l:ℚ)^2≤6299882232/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ 291 93 l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤251:=by omega
 have hallow:Allowed (B₀.chart E) (pderiv 3 R) (1/(l:ℚ)):=by
  have hl':=he.pos
  refine⟨l,1,hl',B₀.power (a:=291) (b:=93) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
  · rw[he.second,one_mul]
    exact(hf.index.pd 3).mono (by omega)
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk hallow ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ 291 93 l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.swift_local_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha h₀ h₁ h₂ (fun z hz=>hMotion z (hW (hS hz)))
  hh₁ hq hbase hi hu hb' hw' hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.coupled_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.coupled_short hu' (hu.ordinary.trans hb')) hVk

end
end
section
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n l:ℕ}{H:MvPolynomial Coord E}
 {f:Family}{ι:K →+* E}{u:E}{j₀:K→ Coord→E}
 {T:Finset K}{B₀:Box Coord}{r:MidRate}{b:f.MidBasis}
set_option maxHeartbeats 1450000
set_option maxRecDepth 18000
/-- A short equation on the samples need not be the equation defining the
ambient variety. A component off the equation is bounded by cutting once.
On a component in the equation, use the last variable locally. -/
theorem JetData.swift_small_curve[CharP E 2130706433]
  (hjet:JetData f ι u d j₀ T 3 n)(he:Speeds B₀ l 291 93)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (hH:H≠0)(ha:H.totalDegree≤146)(hw:WeightCap Fin.val 46 H)
  (hv:∀z∈T,eval (j₀ z) H=0):
  RateCap (B₀.chart E) ⊥ T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 by_cases hh:H∈P
 · let i:=H.vars.max' (has_variable hp.ne_top hh hH)
   have hi:i∈H.vars:=max'_mem _ _
   have hq:Law H i 146 46:=⟨ha,hw,fun _ hz=>le_max' _ _ hz⟩
   have hj:=hjet.sub (show T⊆T from fun _ hz=>hz) (show i≤3 by omega)
   exact hj.mid_curve hq hi (by decide:146<2130706433) he Dp
    (by omega) hr hn hl P ((Ideal.span_singleton_le_iff_mem _).mpr hh) hp hd
 have hallow:Allowed (B₀.chart E) H (1/(l:ℚ)):=by
  have hpos:=he.pos
  refine⟨l,1,hpos,B₀.power (a:=291) (b:=93) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact(WeightCap.of_total ha).mono Dp
  · rw[he.second,one_mul]
    exact hw.mono Dp
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 have hcut:=curve_cut (v:=fun _=>1) hjet.inj hp hd hh hallow (fun z hz=>by
  apply Ideal.mem_sup_right
  rw[thick_one,aeval_eq_eval]
  exact hv z hz)
 refine cap_mono hcut (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ?_ (coeff_nonneg hd.le))
 exact div_le_div_of_nonneg_right (by linarith [show(0:ℚ)≤r.c by positivity]:(1:ℚ)≤r.c+1) (by positivity)

end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Contact.JointSeed
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n l w:ℕ}{H Q:MvPolynomial Coord E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T:Finset K}{B:Box Coord}{r:MidRate}{b:f.MidBasis}
set_option maxHeartbeats 1550000
set_option maxRecDepth 19000
/-- Prolong an equation from an earlier jet through the third jet. The last
prolongation is linear in the new variable, preserving the rate exactly. -/
theorem JetData.swift_linear_law(hj:JetData f ι u d j T 3 n)
  (hQ:Law Q i 292 w)(hi:i<3)(hw:w-i.val≤92)
  (hv:∀z∈T,eval (j z) Q=0):
  ∃F:MvPolynomial Coord E,F.totalDegree≤292∧WeightCap Fin.val 95 F ∧
   pderiv 3 F=pderiv i Q∧pderiv 3 (pderiv 3 F)=0 ∧
   ∀z∈T,eval (j z) F=0:=by
 generalize he:3-i.val=k
 induction k using Nat.strong_induction_on generalizing i w Q with
 | ind k ih=>
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  let F:=dr d 1 (after a) Q
  have hF:Law F a 292 (w+1):=hQ.next (follows ha)
  have hF':pderiv a F=pderiv i Q:=prolong_pd d hQ.upper ha
  have hz (z:K) (hz:z∈T):eval (j z) F=0:=
   prolong_value hQ.upper (follows ha) ((hj.aligned z hz).sub (by omega)) (hv z hz)
  by_cases e:a=3
  · rw[e] at hF'
    exact⟨F,hF.ordinary,hF.index.mono (by omega),hF',
     by rw[hF'];exact(active_pd (j:=i) hQ.upper).silent hi,hz⟩
  obtain⟨G,hg,hw',hs,hs',hv'⟩:=
   ih (3-a.val) (by omega) hF (by omega) (by omega) hz rfl
  exact⟨G,hg,hw',hs.trans hF',hs',hv'⟩

theorem JetData.swift_plane_curve[CharP E 2130706433]
  (hj:JetData f ι u d j T 3 n)(he:Speeds B l 291 93)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (hH:H≠0)(ha:H.totalDegree≤292)(hw:WeightCap Fin.val 92 H)
  (hi:3∉H.vars)(hv:∀z∈T,eval (j z) H=0):
  RateCap (B.chart E) ⊥ T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 by_cases hh:H∈P
 · let i:=H.vars.max' (has_variable hp.ne_top hh hH)
   have hmem:i∈H.vars:=max'_mem _ _
   have hi':i<3:=by
    have:i≠3:=fun hx=>hi (hx ▸ hmem)
    omega
   have hq:Law H i 292 92:=⟨ha,hw,fun _ hz=>le_max' _ _ hz⟩
   obtain⟨Q,k,t,hQ,hk,ht,hP,hsep⟩:=hq.descend hmem (by decide:292<2130706433)
    hp.ne_top hh
   let A:=incident P T j
   have hs:A⊆T:=incident_sub
   have hj':=hj.sub hs (le_refl 3)
   have hQz (z:K) (hz:z∈A):eval (j z) Q=0:=by
    rw[←aeval_eq_eval]
    exact(mem_incident.mp hz).2 Q hP
   obtain⟨F,hf,hw',hs',hz,hv'⟩:=hj'.swift_linear_law hQ (by omega) (by omega) hQz
   have hsep':pderiv 3 F∉P:=by rwa[hs']
   have hallow:Allowed (B.chart E) (pderiv 3 F) (1/(l:ℚ)):=by
    have hpos:=he.pos
    refine⟨l,1,hpos,B.power (a:=291) (b:=93) ?_ ?_ he.horizontal he.vertical,?_⟩
    · rw[he.first,one_mul]
      exact(WeightCap.of_total hf).pd 3
    · rw[he.second,one_mul]
      exact(hw'.pd 3).mono Dp
    rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
   rw[←load_incident,add_div]
   apply discard_one hj'.inj hp hd hsep' hallow
   let S:=A.filter fun z=>eval (j z) (pderiv 3 F)≠0
   have hs'':S⊆A:=filter_subset _ _
   have hS:=hj'.sub hs'' (le_refl 3)
   have hon:=Stationary.fast_stream hS he hf hw' Dp Dp
    (fun _ h=>hv' _ (hs'' h)) (fun _ h=>(mem_filter.mp h).2)
    (fun _ _=>by rw[hz,map_zero])
   refine hon.mid_onPrime hr hn hl ?_ hp hd (fun _ h=>(mem_incident.mp (hs'' h)).2)
   simpa only[Motion.flow,eval_X,Stationary.fast] using hS.values
 have hallow:Allowed (B.chart E) H (2/(l:ℚ)):=by
  have hpos:=he.pos
  refine⟨l,2,hpos,B.power (a:=291) (b:=93) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first]
    exact(WeightCap.of_total ha).mono Dp
  · rw[he.second]
    exact hw.mono Dp
  rw[Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]
 have hcut:=curve_cut (v:=fun _=>1) hj.inj hp hd hh hallow (fun z hz=>by
  apply Ideal.mem_sup_right
  rw[thick_one,aeval_eq_eval]
  exact hv z hz)
 refine cap_mono hcut (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ?_ (coeff_nonneg hd.le))
 have hc:(1:ℚ)≤r.c:=by exact_mod_cast (he.pos.trans_le hl:1≤r.c)
 exact div_le_div_of_nonneg_right (by linarith:(2:ℚ)≤r.c+1) (by positivity)

end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
section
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
variable{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem JetData.swift_small_surface[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 93)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*93≤B₀.a)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)
  (hdQ:Q.totalDegree≤146)(hwQ:WeightCap Fin.val 46 Q)
  (heQ:∀z∈T,eval (j₀ z) Q=0)
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤95)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6300000000/(l:ℚ)^2):=by
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.swift_costs (l:=l) hc hmax hr.charges.2.2.1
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
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=
  (hj.swift_small_curve he hr (by omega) (by omega) hQ hdQ hwQ
   (fun z hz=>heQ z (hW hz))).restrict bot_le
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6299882232/(l:ℚ)^2≤6300000000/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ 291 93 l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩

 have hpQ:Q∈P:=hh₀.contains (he.ordinary_charge _) (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact heQ z (hW hz)))
 let i:=Q.vars.max' (has_variable hprime.ne_top hpQ hQ)
 have hiQ:i∈Q.vars:=max'_mem _ _
 have hL:Law Q i 146 46:=⟨hdQ,hwQ,fun _ hs=>le_max' _ _ hs⟩
 obtain⟨F,i',t,hF,_,hwF,hdF,hpF,hf⟩:=
  hL.trace hiQ (Derived.base (d:=d) (H:=Q)) (by decide:146<2130706433)
   hprime.ne_top hpQ
 obtain⟨G,w,hG,hwG,_,hpG,hg⟩:=hh₀.prolonged he hj.aligned Dp hF hdF hpF hf
 have hw:2*(w-3)+1≤93:=by omega
 let S:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 G)≠0)
 have hs:S⊆W₀:=filter_subset _ _
 have hrG (z:K) (hz:z∈S):(scalarMotion d G).Regular d (j₀ z):=
  (hj.aligned z (hs hz)).full_regular
   (by rw[←aeval_eq_eval];exact hh₀.sites z (hs hz) G hpG) (mem_filter.mp hz).2
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hg (hG.allowed he Dp hw) ?_
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 exact(hj.sub hs (le_refl 3)).swift_local_reduced (M:=scalarMotion d G) he hι hd' hchar hr hn hn'
  hmax hl h3 ha rfl (hG.first Dp Dp) (hG.second hw) hrG
  hu hi hb' hw' hq hU hu'
  ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hprime hdim

end
section
open Contact.JointSeed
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
variable{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem JetData.swift_plane_surface[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 93)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*93≤B₀.a)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)
  (hdQ:Q.totalDegree≤292)(hwQ:WeightCap Fin.val 92 Q)(hpQ₀:3∉Q.vars)
  (heQ:∀z∈T,eval (j₀ z) Q=0)
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤95)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6300000000/(l:ℚ)^2):=by
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.swift_costs (l:=l) hc hmax hr.charges.2.2.1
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
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=
  (hj.swift_plane_curve he hr (by omega) (by omega) hQ hdQ hwQ hpQ₀
   (fun z hz=>heQ z (hW hz))).restrict bot_le
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6299882232/(l:ℚ)^2≤6300000000/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ 291 93 l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩

 have hpQ:Q∈P:=hh₀.contains (he.ordinary_charge _) (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact heQ z (hW hz)))
 let i:=Q.vars.max' (has_variable hprime.ne_top hpQ hQ)
 have hiQ:i∈Q.vars:=max'_mem _ _
 have hL:Law Q i 292 92:=⟨hdQ,hwQ,fun _ hs=>le_max' _ _ hs⟩
 obtain⟨F,i',t,hF,hiF,hwF,hdF,hpF,hf⟩:=
  hL.trace hiQ (Derived.base (d:=d) (H:=Q)) (by decide:292<2130706433)
   hprime.ne_top hpQ
 have hneq:i≠3:=fun h=>hpQ₀ (h ▸ hiQ)
 obtain⟨G,hGd,hGw,hge,hee,hgz⟩:=hj.swift_linear_law hF (by omega) (by omega)
  (fun z hz=>by rw[←aeval_eq_eval];exact hh₀.sites z hz F hpF)
 have hg:pderiv 3 G∉P:=by rwa[hge]
 have hall:Allowed (B₀.chart E) (pderiv 3 G) (1/(l:ℚ)):=by
  rw[hge]
  have hpos:=he.pos
  refine⟨l,1,hpos,B₀.power (a:=291) (b:=93) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact((WeightCap.of_total hF.ordinary).pd i').mono Dp
  · rw[he.second,one_mul]
    exact(hF.index.pd i').mono (by omega)
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 let S:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 G)≠0)
 have hs:S⊆W₀:=filter_subset _ _
 have hrG (z:K) (hz:z∈S):(Stationary.fast d G).Regular d (j₀ z):=
  Stationary.regular (hj.aligned z (hs hz)) (hgz z (hs hz)) (mem_filter.mp hz).2
   (by rw[hee,map_zero])
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hg hall ?_
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 exact(hj.sub hs (le_refl 3)).swift_local_reduced (M:=Stationary.fast d G) he hι hd' hchar hr hn hn'
  hmax hl h3 ha rfl (Stationary.ordinary d hGd Dp Dp)
  (Stationary.index d hGw Dp) hrG hu hi hb' hw' hq hU hu'
  ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hprime hdim

end
end
end Aster71
end
noncomputable section
namespace Aster71.Layers
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
section
variable{s:ℚ}{l:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
def SwiftvRate(_:ℕ):=93
def SwiftsRate(_ _:ℕ):=291

def SwiftcostH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=SwiftvRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2

def SwiftcostM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=SwiftvRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure SwiftGauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (SwiftsRate b u) (SwiftvRate u)
 scale:l≤49584
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*SwiftvRate u
 low:3≤u
 high:b≤292

namespace SwiftGauge
variable(h:SwiftGauge B b u l s)
include h

theorem volume_eq:strength B l b u=SwiftcostH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume SwiftcostH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

theorem mixed_eq(a w:ℕ):charge B l b u a w=SwiftcostM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed SwiftcostM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

end SwiftGauge

theorem Swiftgauge{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hv:33*(SwiftvRate u:ℚ)≤ s)(hs:5820≤ s)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,SwiftGauge B b u l s:=by
 have h₁:33*(l*SwiftvRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*SwiftvRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:5820*l≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 5820*(l:ℚ)≤(j:ℚ) by linarith only[hh,he])
 have hv':0<SwiftvRate u:=by unfold SwiftvRate;omega
 have hp:0<l*SwiftvRate u:=by positivity
 have hm:120*l*SwiftvRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*SwiftvRate u)=120*l*SwiftvRate u:=by ring
 have hd:6*(20*l*SwiftvRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*SwiftsRate b u≤6*j:=by
  unfold SwiftsRate
  omega
 have h₀:=standard (show 0<20*l*SwiftvRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold SwiftsRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)

include hs hb he


theorem SwiftcostH_blend(u:ℕ):
  SwiftcostH b u s=p₀*SwiftcostH l u s₁+q₀*SwiftcostH v u s₂:=by
 unfold SwiftcostH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(SwiftvRate u:ℚ)^3*hs.symm

theorem SwiftcostM_blend(u a w:ℕ):
  SwiftcostM b u s a w=p₀*SwiftcostM l u s₁ a w+q₀*SwiftcostM v u s₂ a w:=by
 unfold SwiftcostM
 rw[hb,he]
 linear_combination 20*(SwiftvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Swiftself_blend(u:ℕ):
  SwiftcostM b u s b u=p₀*SwiftcostM l u s₁ l u+q₀*SwiftcostM v u s₂ v u:=by
 unfold SwiftcostM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(SwiftvRate u:ℚ)^2*hs.symm

theorem Swiftcenter_blend(u a w r t z:ℕ)(ε:ℚ):
  SwiftcostM b u s (a+3) (w+3)+ε+z*SwiftcostM b u s r t =
   p₀*(SwiftcostM l u s₁ (a+3) (w+3)+ε+z*SwiftcostM l u s₁ r t)+
   q₀*(SwiftcostM v u s₂ (a+3) (w+3)+ε+z*SwiftcostM v u s₂ r t):=by
 rw[SwiftcostM_blend hs hb he,SwiftcostM_blend hs hb he]
 linear_combination ε*hs.symm

end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
structure SwiftGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(SwiftvRate u:ℚ)≤ s
 second:5820≤ s
 pos:0<SwiftcostH b u s
 cap:SwiftcostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*SwiftvRate u
 margin:117768*SwiftcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (SwiftcostH b u s) (SwiftcostM b u s b u) (SwiftcostM b u s r t)
  (SwiftcostM b u s (a+3) (w+3)+ε+z*SwiftcostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500

namespace SwiftGate

theorem blend(h₁:SwiftGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:SwiftGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  SwiftGate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=SwiftcostH_blend hs hb he u
 have hk:=Swiftself_blend hs hb he u
 have hm:=SwiftcostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (SwiftcostM_blend hs hb he ..) (Swiftcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring

variable(h:SwiftGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,SwiftGauge B b u l s:=by
 exact Swiftgauge hu hb h.first h.second hl hl' he

theorem fit(hg:SwiftGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  CoupledMargin B b u l a w n f κ ε:=by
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

end SwiftGate

end
section
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem swift_bracket{s₁ s₂:ℕ}(hl:l≤b)(hv:b≤v)(hc:v≤292):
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


def SwiftLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧SwiftGauge B b u l s∧SwiftGate a w b u r t z n m L₀ s f κ ε τ σ
theorem SwiftLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:SwiftGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:SwiftGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤292)(hl:l≤b)(hv:b≤v):
  SwiftLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=swift_bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=SwiftGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end
section
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem SwiftGate.deny{L₀:ℕ}(h:SwiftGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:SwiftGauge B b u l s)
  (ht:CoupledTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.coupled_account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁

theorem SwiftLicensed.deny(h:SwiftLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},SwiftGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117768/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:CoupledTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Incidence.swift_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤95)
  (hx:M.value=0)(h₁:M.Small (fun _=>1) 291)(h₂:M.Small Fin.val 93)
  (hreg:∀x∈T,M.Regular g.d (y x))
  (haux:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0)
  (he:SwiftLicensed 144500 63000 b u r t z n 6300000000 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=haux
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine SwiftLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hg e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 291 93:=hg.speed
 have hs₁:M.Small B.S 291:=by rw[hspeed.first];exact h₁
 have hs₂:M.Small B.T 93:=by rw[hspeed.second];exact h₂
 have hsr:=fun x hx=>hreg x (hS hx)
 have hM:=M.onCurve hsr (by rw[hx];exact hj.init) hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hspeed.pos hs₁ hs₂ hspeed.horizontal hspeed.vertical
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.swift_reduced hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) hx h₁ h₂ hsr hmodel.law hi hb hu h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,fun x hx=>hv x (hS hx)⟩
 · refine(hM.mid_all g.rates (by omega) (by omega) ?_).mono ?_
   · simpa only[Motion.flow,eval_X,hx] using hj.values
   · exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show g.rate.c≤117768 by have:=g.rates.tight;omega)) (by positivity)

theorem Incidence.swift(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤95)
  (hx:M.value=0)(h₁:M.Small (fun _=>1) 291)(h₂:M.Small Fin.val 93)
  (hreg:∀x∈T,M.Regular g.d (y x))
  (hs:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (he:SwiftLicensed 144500 63000 b u r t z n 6300000000 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have hh:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hp' (h.coprime hd) Dp hs
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hh.subset h.inside
 exact h.swift_aux g hp hd ha hR hm h₀ hi hb hu hx h₁ h₂ hreg
  ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩ he

end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
def Swifthv(b u s:ℕ):=
 let v:=SwiftvRate u
 (120*b*v+18*u*s-220*u*v)*v^2

def Swiftmv(b u s a w:ℕ):=
 let v:=SwiftvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Swifthv_eq(hs:33*SwiftvRate u≤ s)(b:ℕ):(Swifthv b u s:ℚ)=SwiftcostH b u s:=by
 have he:220*u*SwiftvRate u≤120*b*SwiftvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*SwiftvRate u),Nat.zero_le (b*SwiftvRate u)]
 unfold Swifthv SwiftcostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring

theorem Swiftmv_eq(hs:33*SwiftvRate u≤ s)(b a w:ℕ):
  (Swiftmv b u s a w:ℚ)=SwiftcostM b u s a w:=by
 have he:220*u*w*SwiftvRate u≤20*SwiftvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*SwiftvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*SwiftvRate u)]
 unfold Swiftmv SwiftcostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def swiftGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Swiftmv b u s b u
 let c:=Swiftmv b u s r t
 let y:=Swiftmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*SwiftvRate u≤ s∧5820≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*SwiftvRate u ∧
  117768*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  coupledValidI (occI 144500 63000 b u r t z) (Swifthv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (swiftGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold swiftGateI;dsimp only;infer_instance

theorem swiftGateI.sound(hg:swiftGateI b u r t z n m L₀ s f κ ε p q j):
  SwiftGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) midLongSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Swifthv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Swiftmv_eq hs]
   exact_mod_cast hk
 · rw[←Swiftmv_eq hs]
   exact coupledMargin hg'.2.2.2.1 hq he
 rw[←Swifthv_eq hs,←Swiftmv_eq hs,←Swiftmv_eq hs,←Swiftmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Swifthv b u s) (Swiftmv b u s b u) (Swiftmv b u s r t)
   (↑(Swiftmv b u s 144503 63003+ε+z*Swiftmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ midLongSum:=coupledValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def swiftWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Swiftmv D.lo u D.left D.lo u) (Swiftmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=SwiftvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  swiftGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  swiftGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (swiftWindowI D u r t z n f):=by
 unfold swiftWindowI;dsimp only;infer_instance

theorem swiftWindowI.sound(h:swiftWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Swifthv:b≤D.hi):
  SwiftLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact SwiftLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Swifthv

def swiftAllowance(u:ℕ):=1900*u*1000000000000

def swiftScan:ℕ→ List Window→Bool
 | i,[]=>decide (95< i)
 | i,D::Ds=>decide (D.lo=(i+2)/3∧292≤D.hi∧coupledLight D.lo i 0 0 0 ∧
   swiftWindowI D i 0 0 0 (swiftAllowance i) 6300000000) && swiftScan (i+1) Ds

def SwiftPrice(b u:ℕ):=
 (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
 SwiftLicensed 144500 63000 b u 0 0 0 (swiftAllowance u) 6300000000 midLongSum

theorem swiftScan.sound{L:List Window}(hs:swiftScan i L=true)(hl:i≤u)
  (hu:65≤u)(hu':u≤95)(hb:b≤292)(hx:u≤3*b):SwiftPrice b u:=by
 induction L generalizing i with
 | nil=>rw[swiftScan,decide_eq_true_eq] at hs;omega
 | cons d ds ih=>
  rw[swiftScan,Bool.and_eq_true,decide_eq_true_eq] at hs
  rcases eq_or_lt_of_le hl with rfl|hlt
  · obtain⟨h₁,h₂,h₃,h₄⟩:=hs.1
    exact⟨h₃.sound (by omega),h₄.sound (by omega) (by omega) (by omega)⟩
  exact ih hs.2 hlt


def swiftRows:List Window:=[
 ⟨22,292,5820,5820,151482998235,1,1⟩,
 ⟨22,292,5820,5820,153446129310,1,1⟩,
 ⟨23,292,5820,5820,155410240843,1,1⟩,
 ⟨23,292,5820,5820,157375377296,1,1⟩,
 ⟨23,292,5820,5820,159341580917,1,1⟩,
 ⟨24,292,5820,5820,161308891876,1,1⟩,
 ⟨24,292,5820,5820,163277348381,1,1⟩,
 ⟨24,292,5820,5820,165246986801,1,1⟩,
 ⟨25,292,5820,5820,167217841763,1,1⟩,
 ⟨25,292,5820,5820,169189946257,1,1⟩,
 ⟨25,292,5820,5820,171163331724,1,1⟩,
 ⟨26,292,5820,5820,173138028146,1,1⟩,
 ⟨26,292,5820,5820,175114064121,1,1⟩,
 ⟨26,292,5820,5820,177091466942,1,1⟩,
 ⟨27,292,5820,5820,179070262665,1,1⟩,
 ⟨27,292,5820,5820,181050476176,1,1⟩,
 ⟨27,292,5820,5820,183032131251,1,1⟩,
 ⟨28,292,5820,5820,185015250613,1,1⟩,
 ⟨28,292,5820,5820,186999855990,1,1⟩,
 ⟨28,292,5820,5820,188985968159,1,1⟩,
 ⟨29,292,5820,5820,190973606999,1,1⟩,
 ⟨29,292,5820,5820,192962791535,1,1⟩,
 ⟨29,292,5820,5820,194953539977,1,1⟩,
 ⟨30,292,5820,5820,196945869763,1,1⟩,
 ⟨30,292,5820,5820,198939797595,1,1⟩,
 ⟨30,292,5820,5820,200935339475,1,1⟩,
 ⟨31,292,5820,5820,202932510734,1,1⟩,
 ⟨31,292,5820,5820,204931326071,1,1⟩,
 ⟨31,292,5820,5820,206931799576,1,1⟩,
 ⟨32,292,5820,5820,208933944759,1,1⟩,
 ⟨32,292,5820,5820,210937774580,1,1⟩]
set_option maxHeartbeats 48000000 in
theorem swiftReady:swiftScan 65 swiftRows=true:=by decide+kernel

theorem swiftTable(hu:65≤u)(hu':u≤95)(hb:b≤292)(hx:u≤3*b):
  SwiftPrice b u:=
 swiftScan.sound swiftReady hu hu hu' hb hx

end Aster71.Tests
end
noncomputable section
namespace Aster71.Layers
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
section
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
open Aster71.Tests
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Incidence.swift_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:65≤u)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤95)
  (hx:M.value=0)(h₁:M.Small (fun _=>1) 291)(h₂:M.Small Fin.val 93)
  (hreg:∀x∈T,M.Regular g.d (y x))

  : T.card<swiftAllowance u:=by
 have hindex:=h.index_le
 obtain⟨hs,he⟩:=swiftTable h₀ hu hb hindex
 have hn:0<swiftAllowance u:=by
  unfold swiftAllowance
  omega
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=by
  exact Prior.none _ _ _ _ _
 exact h.swift g prior (by simp) ha hR hm hn hi hb hu hx h₁ h₂ hreg hs he

end
section
open Aster71.Tests Aster71.Contact Aster71.Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H D Q:MvPolynomial Coord E}{b u m:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}
 {d:Derivation ℤ E E}{U:K→E}{B:Box Coord}{l:ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
def SwiftMove(U:K→E)(y:K→ Coord→E)(T:Finset K)
  (D:MvPolynomial Coord E):Prop:=
 D∈flat.frame E 291 92 ∧
 ∃A∈flat.frame E 292 96, ∃B∈flat.frame E 291 93,
  ∀z∈T,eval (y z) A=eval (y z) D*U z ∧
   eval (y z) B=eval (y z) (pderiv 3 D)*U z

def swiftAt(U:K→E)(y:K→ Coord→E)(T:Finset K)(z:K):Prop:=
 ∃D,SwiftMove U y T D∧eval (y z) D≠0

/-- On each component we may use a low equation or one motion which is
regular at some incident point. It may be singular at all the other points. -/
def SwiftMobile(U:K→E)(y:K→ Coord→E)(T:Finset K):Prop:=
 ∀S⊆T,
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤146∧WeightCap Fin.val 46 Q ∧
   ∀z∈S,eval (y z) Q=0) ∨
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤292∧WeightCap Fin.val 92 Q ∧
   3∉Q.vars∧ ∀z∈S,eval (y z) Q=0) ∨
  (∃z∈S,swiftAt U y S z)

theorem SwiftMobile.sub(h:SwiftMobile U y T)(hs:S⊆T):SwiftMobile U y S:=
 fun S' hs'=>h S' (hs'.trans hs)

theorem SwiftMobile.layer(h:SwiftMove U y T D)
  (ht:SwiftMobile U y (T.filter (fun z=>eval (y z) D=0))):SwiftMobile U y T:=by
 intro S hs
 by_cases hn:∀z∈S,eval (y z) D=0
 · exact ht S (fun z hz=>mem_filter.mpr ⟨hs hz,hn z hz⟩)
 push_neg at hn
 obtain⟨z,hz,he⟩:=hn
 obtain⟨hd,A,ha,B,hb,hab⟩:=h
 exact Or.inr (Or.inr ⟨z,hz,D,⟨hd,A,ha,B,hb,fun i hi=>hab i (hs hi)⟩,he⟩)

theorem SwiftMobile.terminal(h:SwiftMove U y T D)(hn:D≠0)(hd:3∉D.vars):
  SwiftMobile U y T:=by
 apply SwiftMobile.layer h
 intro S hs
 have hb:=(flat_mem.mp h.1).1
 have hw:=(flat.mem_frame.mp h.1).2
 rw[flat_standard.second] at hw
 exact Or.inr (Or.inl ⟨D,hn,hb.trans Dp,hw,hd,fun z hz=>(mem_filter.mp (hs hz)).2⟩)

theorem SwiftMove.allowed(h:SwiftMove U y T D)(he:Speeds B l 291 93):
  Allowed (B.chart E) D (1/(l:ℚ)):=by
 have hd:=h.1
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hd
 have hp:=he.pos
 refine⟨l,1,hp,B.power (a:=291) (b:=93) ?_ ?_ he.horizontal he.vertical,?_⟩
 · rw[he.first,one_mul]
   exact hd.1
 · rw[he.second,one_mul]
   exact hd.2.mono Dp
 rw[Nat.cast_one,mul_one_div,div_self (by positivity)]

variable[CharP E 2130706433]

theorem SwiftMove.regular(h:SwiftMove (fun z=>d (y z 3)) y T D)
  (hj:∀z∈T,Aligned d (y z) 3):
  ∃M:Motion E Coord,M.value=0∧M.Small (fun _=>1) 291∧M.Small Fin.val 93 ∧
   ∀z∈T.filter (fun i=>eval (y i) D≠0),M.Regular d (y z):=by
 obtain⟨hd,A,hA,B,hB,he⟩:=h
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hd hA hB
 let c:=(24:E)⁻¹
 have hc:(24:E)*c=1:=by
  have hp:(24:E)≠0:=by
   simpa using (show((24:ℕ):E)≠0 by
    rw[Ne,CharP.cast_eq_zero_iff E 2130706433]
    decide)
  exact mul_inv_cancel₀ hp
 refine⟨Coupled.run d (MvPolynomial.C c*A) D (MvPolynomial.C c*B),rfl,?_,?_,?_⟩
 · exact Coupled.small d (a:=291) (b:=291) hd.1 (hA.1.scal c) (hB.1.scal c)
    le_rfl le_rfl Dp (after_one 3)
 · exact Coupled.small d (a:=92) (b:=93) hd.2 (hA.2.scal c) (hB.2.scal c)
    Dp le_rfl Dp (after_index 3)
 intro z hz
 obtain⟨hz,hn⟩:=mem_filter.mp hz
 refine Coupled.regular (hj z hz) hn ?_ ?_
 · rw[eval_mul,eval_C,←mul_assoc,hc,one_mul]
   exact(he z hz).1
 rw[eval_mul,eval_C,←mul_assoc,hc,one_mul]
 exact(he z hz).2


theorem SwiftMobile.affine(hd:Q.totalDegree≤292)(hw:WeightCap Fin.val 95 Q)
  (hi:3∈Q.vars)(h₀:pderiv 3 (pderiv 3 Q)=0)
  (hj:∀z∈T,Aligned d (y z) 3)(hv:∀z∈T,eval (y z) Q=0):
  SwiftMobile (fun z=>d (y z 3)) y T:=by
 have hm:SwiftMove (fun z=>d (y z 3)) y T (pderiv 3 Q):=by
  refine⟨?_, -dr d 1 (after 3) Q, ?_,0,Submodule.zero_mem _, ?_⟩
  · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
    exact⟨(WeightCap.of_total hd).pd 3,hw.pd 3⟩
  · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
    exact⟨(dr_cap d 1 (after 3) WeightCap.one (after_one 3) (WeightCap.of_total hd)).neg,
     (dr_cap d 1 (after 3) (WeightCap.one.mono (by decide:0≤1)) (after_index 3) hw).neg⟩
  intro z hz
  have hsub (i:Coord) (hi':i≠3):eval (y z) (after 3 i)=d (y z i):=by
   have hh:=(hj z hz).trimmed i hi'
   rw[freeze_full] at hh
   exact hh
  have hc:=Implicit.correction d (after 3) Q 3 (y z) hsub (hv z hz)
  have hzero:eval (y z) (after 3 3)=0:=by simp[after]
  simp only[map_neg,hc,hzero,h₀,map_zero,zero_mul,and_true]
  ring
 have hn:pderiv 3 Q≠0:=active_partial
  (hd.trans_lt (by decide:292<2130706433)) hi
 refine SwiftMobile.terminal hm hn (fun hv=> ?_)
 have hh:=(flat_mem.mp hm.1).1
 exact active_partial (hh.trans_lt (by decide:291<2130706433)) hv h₀

end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Aster71.Tests Aster71.Contact Aster71.Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]
 {Q:MvPolynomial Coord E}{T S:Finset K}{y:K→ Coord→E}
 {d:Derivation ℤ E E}{U:K→E}
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
structure SwiftRigid(d:Derivation ℤ E E) (y:K→ Coord→E) (S:Finset K):Prop where
 small:∀Q:MvPolynomial Coord E,Q.totalDegree≤146→ WeightCap Fin.val 49 Q →
  (∀z∈S,eval (y z) Q=0)→Q=0
 plane:∀Q:MvPolynomial Coord E,Q.totalDegree≤292→ WeightCap Fin.val 92 Q →
  3∉Q.vars→(∀z∈S,eval (y z) Q=0)→Q=0
 affine:∀Q:MvPolynomial Coord E,Q.totalDegree≤292→ WeightCap Fin.val 95 Q →
  3∈Q.vars→(∀z∈S,eval (y z) Q=0)→pderiv 3 (pderiv 3 Q)≠0
 fixed:∀z∈S, ¬ swiftAt (fun i=>d (y i 3)) y S z


theorem SwiftMove.square(hd:Q.totalDegree≤146)(hw:WeightCap Fin.val 49 Q)
  (hj:∀z∈T,Aligned d (y z) 3)(hv:∀z∈T,eval (y z) Q=0):
  SwiftMove (fun z=>d (y z 3)) y T (pderiv 3 Q*pderiv 3 Q):=by
 let B:= -dr d 1 (after 3) Q
 have h₀:=WeightCap.of_total hd
 have h₁:WeightCap (fun _=>1) 146 B:=
  (dr_cap d 1 (after 3) WeightCap.one (after_one 3) h₀).neg
 have h₂:WeightCap Fin.val 50 B:=
  (dr_cap d 1 (after 3) (WeightCap.one.mono (by decide:0≤1)) (after_index 3) hw).neg
 let P:=B*pderiv 3 (pderiv 3 Q)
 have hp₁:WeightCap (fun _=>1) 291 P:=
  (h₁.mul ((h₀.pd 3).pd 3)).mono Dp
 have hp₂:WeightCap Fin.val 93 P:=
  (h₂.mul ((hw.pd 3).pd 3)).mono Dp
 refine⟨?_,B*pderiv 3 Q,?_,P+P,?_,?_⟩
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨((h₀.pd 3).mul (h₀.pd 3)).mono Dp,((hw.pd 3).mul (hw.pd 3)).mono Dp⟩
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨(h₁.mul (h₀.pd 3)).mono Dp,(h₂.mul (hw.pd 3)).mono Dp⟩
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨hp₁.add hp₁,hp₂.add hp₂⟩
 intro z hz
 have hsub (i:Coord) (hi':i≠3):eval (y z) (after 3 i)=d (y z i):=by
  have hh:=(hj z hz).trimmed i hi'
  rw[freeze_full] at hh
  exact hh
 have hc:=Implicit.correction d (after 3) Q 3 (y z) hsub (hv z hz)
 have hzero:eval (y z) (after 3 3)=0:=by simp[after]
 simp only[P,B,pderiv_mul,eval_add,eval_mul,map_neg,hc,hzero]
 constructor<;>ring

variable[CharP E 2130706433]

theorem SwiftMobile.square(hn:Q≠0)(hd:Q.totalDegree≤146)
  (hw:WeightCap Fin.val 49 Q)
  (hj:∀z∈T,Aligned d (y z) 3)(hv:∀z∈T,eval (y z) Q=0):
  SwiftMobile (fun z=>d (y z 3)) y T:=by
 by_cases hi:3∈Q.vars
 · have hne:=active_partial (hd.trans_lt (by decide:146<2130706433)) hi
   have hb:=partial_degree _ hne
   apply SwiftMobile.layer (SwiftMove.square hd hw hj hv)
   intro S hs
   refine Or.inl ⟨_,hne,by omega,hw.pd 3,?_⟩
   intro z hz
   have hm:=(mem_filter.mp (hs hz)).2
   rw[eval_mul] at hm
   exact(mul_self_eq_zero.mp hm)
 intro S hs
 exact Or.inr (Or.inl ⟨Q,hn,hd.trans Dp,hw.mono Dp,hi,
  fun i h=>hv i (hs h)⟩)


end
end Aster71.Layers
end
noncomputable section
namespace Aster71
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
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
/-- A prime component on which all local motions vanish. In the surface
case every curve still satisfies its bound, so Heavy.contains applies. -/
structure SwiftBottleneck(H:MvPolynomial Coord E) (d:Derivation ℤ E E)
  (T:Finset K)(y:K→ Coord→E)(B:Box Coord)(l c:ℕ)
  (P:Ideal (MvPolynomial Coord E)):Prop where
 contains:H∈P
 prime:P.IsPrime
 rigid:SwiftRigid d y (incident P T y)
 charge:
  (dim P=1∧ ¬ Cap (load P T y (fun _=>1)) 1 (((c+1:ℚ)/l)*coeff (B.chart E) P 1)) ∨
  (Heavy B P (incident P T y) y 291 93 l ((c+1:ℚ)/l) 49000 ∧
   ¬ Cap (load P T y (fun _=>1)) 2 ((6300000000/(l:ℚ)^2)*coeff (B.chart E) P 2))

theorem swift_step(hj:∀z∈T,Aligned d (j₀ z) 3)(ht:¬ SwiftRigid d j₀ T):
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤146∧WeightCap Fin.val 46 Q ∧
   ∀z∈T,eval (j₀ z) Q=0) ∨
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤292∧WeightCap Fin.val 92 Q ∧
   3∉Q.vars∧ ∀z∈T,eval (j₀ z) Q=0) ∨
  (∃z∈T,swiftAt (fun i=>d (j₀ i 3)) j₀ T z):=by
 by_contra hn
 apply ht
 constructor
 · intro Q hd hw hv
   by_contra hh
   exact hn (SwiftMobile.square hh hd hw hj hv T (Finset.Subset.refl _))
 · intro Q hd hw hi hv
   by_contra hh
   exact hn (Or.inr (Or.inl ⟨Q,hh,hd,hw,hi,hv⟩))
 · intro Q hd hw hi hv he
   exact hn (SwiftMobile.affine hd hw hi he hj hv T (Finset.Subset.refl _))
 exact fun z hz h=>hn (Or.inr (Or.inr ⟨z,hz,h⟩))


theorem JetData.rigid_swift_curve
  (hjet:JetData f ι u d j₀ T 3 n)(he:Speeds B₀ l 291 93)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (ht:∀P, ¬ SwiftBottleneck U d T j₀ B₀ l r.c P):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P hP hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 by_cases hres:SwiftRigid d j₀ W
 · by_contra hn'
   exact ht P ⟨hP (Ideal.mem_span_singleton_self U),hp,hres,Or.inl ⟨hd,hn'⟩⟩
 rw[←load_incident]
 rcases swift_step hj.aligned hres with ⟨Q,hq,ha,hw,hv⟩ | ⟨Q,hq,ha,hw,h₃,hv⟩ | ⟨z,hz,D,hm,hdz⟩
 · exact hj.swift_small_curve he hr hn hl hq ha hw hv P bot_le hp hd
 · exact hj.swift_plane_curve he hr hn hl hq ha hw h₃ hv P bot_le hp hd
 have hD:D∉P:=fun h=>hdz (by rw[←aeval_eq_eval];exact(mem_incident.mp hz).2 D h)
 rw[add_div]
 apply discard_one hj.inj hp hd hD (hm.allowed he)
 let S:=W.filter fun z=>eval (j₀ z) D≠0
 have hs:S⊆W:=filter_subset _ _
 obtain⟨M,h₀,h₁,h₂,hrM⟩:=hm.regular hj.aligned
 have hj':=hj.sub hs (le_refl 3)
 have h₁':M.Small B₀.S 291:=by rw[he.first];exact h₁
 have h₂':M.Small B₀.T 93:=by rw[he.second];exact h₂
 have hon:=M.onCurve hrM (by rw[h₀];exact hj'.init)
  hj'.constant hj'.unit hj'.char hj'.fresh hj'.inside hj'.inj he.pos
  h₁' h₂' he.horizontal he.vertical
 refine hon.mid_onPrime hr hn hl ?_ hp hd (fun _ h=>(mem_incident.mp (hs h)).2)
 simpa only[Motion.flow,eval_X,h₀] using hj'.values

theorem JetData.rigid_swift_surface
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 93)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*93≤B₀.a)
  (ht:∀P, ¬ SwiftBottleneck U d T j₀ B₀ l r.c P)
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤95)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6300000000/(l:ℚ)^2):=by
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.swift_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hcur:=((hjet.rigid_swift_curve he hr (by omega) (by omega) ht).sub hW).restrict hP
 by_cases hres:SwiftRigid d j₀ W
 · by_contra hbad
   apply ht P
   refine⟨hP (Ideal.mem_span_singleton_self U),hp,hres,Or.inr ⟨?_,hbad⟩⟩
   refine⟨hp,hd,fun _ hz=>(mem_incident.mp hz).2,he.pos,he.horizontal,
    he.vertical,by positivity,hcur,?_⟩
   intro hgood
   apply hbad
   rw[←load_incident]
   have hfee:6299882232/(l:ℚ)^2≤6300000000/(l:ℚ)^2:=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
   exact cap_mono hgood (fun _=>le_rfl)
    (mul_le_mul_of_nonneg_right (hcost.trans hfee) (coeff_nonneg hd.le))
 rw[←load_incident]
 rcases swift_step hj.aligned hres with ⟨Q,hQ,hQd,hQw,hQv⟩ | ⟨Q,hQ,hQd,hQw,hQ₃,hQv⟩ | ⟨z,hz,D,hm,hdz⟩
 · exact hj.swift_small_surface he hι hd' hchar hr hn hn' hmax hl h3 ha
    hQ hQd hQw hQv hu hi hb' hw' hq hU hu'
    ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW hz)⟩ P hP hp hd
 · exact hj.swift_plane_surface he hι hd' hchar hr hn hn' hmax hl h3 ha
    hQ hQd hQw hQ₃ hQv hu hi hb' hw' hq hU hu'
    ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW hz)⟩ P hP hp hd
 have hD:D∉P:=fun h=>hdz (by rw[←aeval_eq_eval];exact(mem_incident.mp hz).2 D h)
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend (coeff_nonneg hd.le))
 refine hcur.discard (d:=2) (by positivity) Dp le_rfl hp hd hD (hm.allowed he) ?_
 let S:=W.filter fun z=>eval (j₀ z) D≠0
 have hs:S⊆W:=filter_subset _ _
 obtain⟨M,h₀,h₁,h₂,hrM⟩:=hm.regular hj.aligned
 exact(hj.sub hs (le_refl 3)).swift_local_reduced (M:=M) he hι hd' hchar hr hn hn' hmax hl h3 ha
  h₀ h₁ h₂ hrM hu hi hb' hw' hq hU hu'
  ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hp hd

end Aster71
end
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000


noncomputable section
namespace Aster71.Layers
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
def SwiftCleared(g:MidConcrete k f y)(H:MvPolynomial Coord E)(T:Finset K)
  (b u:ℕ):Prop:=
 ∀{B:Box Coord} {l:ℕ} {s:ℚ},SwiftGauge B b u l s →
  ∀P, ¬ SwiftBottleneck H g.d T y B l g.rate.c P

theorem Incidence.swift_clear_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤95)
  (ht:SwiftCleared g H T b u)
  (haux:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0)
  (he:SwiftLicensed 144500 63000 b u r t z n 6300000000 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=haux
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine SwiftLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hg e ho hw
 have hj:=g.jets_at h.inside
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 291 93:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact(hj.rigid_swift_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) (ht hg) hmodel.law hi hb hu h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,hv⟩).sub hS
 · refine(hj.rigid_swift_curve hspeed g.rates (by omega) (by omega) (ht hg) |>.sub hS |>.mono ?_)
   exact div_le_div_of_nonneg_right
    (by have:=g.rates.tight;exact_mod_cast (show g.rate.c+1≤117768 by omega)) (by positivity)

theorem Incidence.swift_clear(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤95)
  (ht:SwiftCleared g H T b u)
  (hs:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (he:SwiftLicensed 144500 63000 b u r t z n 6300000000 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have hh:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hp' (h.coprime hd) Dp hs
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hh.subset h.inside
 exact h.swift_clear_aux g hp hd ha hR hm h₀ hi hb hu ht
  ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩ he

end
section
open Aster71.Tests
theorem Incidence.swift_clear_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:65≤u)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤95)
  (ht:SwiftCleared g H T b u)

  : T.card<swiftAllowance u:=by
 have hindex:=h.index_le
 obtain⟨hs,he⟩:=swiftTable h₀ hu hb hindex
 have hn:0<swiftAllowance u:=by
  unfold swiftAllowance
  omega
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=by
  exact Prior.none _ _ _ _ _
 exact h.swift_clear g prior (by simp) ha hR hm hn hi hb hu ht hs he

end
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
theorem Leading.swift_block(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hu:65≤Raw.index H)(hv:Raw.index H≤95):
  ∃(B:Box Coord) (l:ℕ) (s:ℚ) (P:Ideal (MvPolynomial Coord E)),
   SwiftGauge B H.totalDegree (Raw.index H) l s ∧
    SwiftBottleneck (toE H) g.d (hits f jets H) jets B l g.rate.c P:=by
 by_contra hn
 have ht:SwiftCleared g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=
  fun {B l s} hg P hp=>hn ⟨B,l,s,P,hg,hp⟩
 have hc:=a.incidence.swift_clear_table g (a.access_all g fit) a.box le_rfl hu
  a.active a.degree hv ht
 apply a.many.not_ge
 refine hc.le.trans ?_
 unfold swiftAllowance
 omega

end Aster71.Contact.Entry
end
