import ProximityPrize.SubmissionLower.LegacyPart132
import ProximityPrize.SubmissionLower.LegacyPart104
import ProximityPrize.SubmissionLower.LegacyPart136
import ProximityPrize.SubmissionLower.LegacyPart144
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
section GroupLegacyPart133
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
abbrev J:=Fin 3
abbrev Space(E:Type) [CommRing E]:=MvPolynomial J E
abbrev Series:=Space (Polynomial K)
abbrev Forms:=Space Generic
abbrev gen:=MvPolynomial.map (σ:=J) toGeneric
def jet(g:Decoders)(z:K)(j:J):=Polynomial.hasseDeriv j.val (g z)
def atJet(g:Decoders)(z:K):=toGeneric ∘ jet g z
theorem jet0(g:Decoders)(z:K):jet g z 0=g z:=by
 change Polynomial.hasseDeriv 0 _=_
 simp
theorem to_curve(g:Decoders)(z:K)(p:Series):
  eval (atJet g z) (gen p)=toGeneric (eval (jet g z) p):=by
 rw[atJet,gen,eval_map,eval₂_comp]
def wt:J→ℕ:= ![55,178,356]
def group(j:J):Fin 2:=if j=0 then 0 else 1
def cost(k:Fin 2):J→ℕ:=fun j=>wt j*colour group k j
def Bound{E:Type} [CommRing E](n:ℕ)(p:Space E):Prop:=
 ∀k:Fin 2,WeightCap (cost k) n p
def send:DifferentialPolynomial K 2 →+* Series:=
 eval₂Hom (C.comp Polynomial.C) (fun j=>j.elim (C Polynomial.X) (fun i=>MvPolynomial.X i))
def back:Series →+* DifferentialPolynomial K 2:=
 eval₂Hom (Polynomial.eval₂RingHom C (MvPolynomial.X none))
  (fun i=>MvPolynomial.X (some i))
theorem rewind(p:DifferentialPolynomial K 2):back (send p)=p:=by
 suffices back.comp send=RingHom.id _ from DFunLike.congr_fun this p
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[back,send,Polynomial.eval₂RingHom]
 rintro (_|j)<;>simp[back,send,Polynomial.eval₂RingHom]
theorem sent(p:DifferentialPolynomial K 2)(g:Decoders)(z:K):
  eval (jet g z) (send p)=differentialSpecialization p (g z):=by
 suffices (eval (jet g z)).comp send =
  (differentialSpecializationHom (d:=2) (g z)).toRingHom from DFunLike.congr_fun this p
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[send,differentialSpecializationHom]
 rintro (_|j)<;>simp[send,jet,differentialSpecializationHom]
theorem sent_cap{u:InExp 2}(hu:totalJetDegree u≤178)
  (hv:fullDerivativeJetWeight u≤55)(c:K):
  Bound 9790 (send (monomial u c)):=by
 intro k
 fin_cases k
 · apply WeightCap.mono (m:=0+Finsupp.weight (Geometry.fee 2 0 55 0) u)
   · apply WeightCap.term
     · rw[send,eval₂Hom_C,RingHom.comp_apply]
       exact WeightCap.const _
     rintro (_|j)<;>rw[send,eval₂Hom_X']
     · exact WeightCap.const _
     apply(WeightCap.var _).mono
     fin_cases j<;>simp[cost,group,colour,wt,Geometry.fee,Fin.ext_iff]
   rw[Geometry.fee_eval]
   omega
 · apply WeightCap.mono (m:=0+Finsupp.weight (Geometry.fee 2 0 0 178) u)
   · apply WeightCap.term
     · rw[send,eval₂Hom_C,RingHom.comp_apply]
       exact WeightCap.const _
     rintro (_|j)<;>rw[send,eval₂Hom_X']
     · exact WeightCap.const _
     apply(WeightCap.var _).mono
     fin_cases j<;>simp[cost,group,colour,wt,Geometry.fee,Fin.ext_iff]
   rw[Geometry.fee_eval]
   omega
end Koala73.Slices.Orbit.Rect
end
end
section
set_option maxHeartbeats 350000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
attribute [local irreducible] source
theorem support_fee{L D:ℕ}{p:DifferentialPolynomial K 2}
  (h:∀e∈p.support,e∈source 2 55 178 L D):Bound 9790 (send p):=by
 intro k
 rw[as_sum p,map_sum]
 refine WeightCap.sum fun u hu=> ?_
 have hv:=Koala73.source_bounds (d:=2) (W:=55) (B:=178) (L:=L) (K:=D) (h u hu)
 exact sent_cap hv.1 hv.2.1 _ k
theorem generic_eq{H:ℕ}(h:Packet r g t a)(hd:a≤d)
  (hm:0< m)(cut:ℕ→ℕ)(hs:262144*billShift 2 55 178 m H cut <
  srcShift 2 55 178 (m*176547) d H):
  ∃p:Series,p≠0∧Bound 9790 p∧ ∀z∈t,eval (jet g z) p=0:=by
 have hu: ∑_:I,billShift 2 55 178 m H cut <
   srcShift 2 55 178 (m*176547) d H:=by
  rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  exact hs
 let w:I→ Polynomial K:=fun i=>Polynomial.C (r i)
 have hw:∀i,(w i).natDegree≤1:=by intro i;simp[w]
 obtain⟨L,_,hc⟩:=nonuniform P1.node w hw (fun _=>m) (fun _=>cut) hu
 let q:=MvPolynomial.map (Polynomial.evalRingHom (0:K)) L.Q
 refine⟨send q,fun he=>L.unit 0 ((rewind q).symm.trans (by rw[he,map_zero])),?_,?_⟩
 · refine support_fee (p:=q) (L:=m*176547) (D:=d) (fun u hu=>L.support u ?_)
   exact support_map_subset (Polynomial.evalRingHom (0:K)) L.Q hu
 intro z hz
 rw[sent]
 apply apply_orders P1.node w L (fun _=>m) hc (Nat.mul_pos hm Dp) 0 (g z)
  ((h.degree z hz).trans hd) (marks r (g z))
 · rw[sum_const,smul_eq_mul,mul_comm m]
   exact Nat.mul_le_mul_right m (h.mass z hz)
 intro i hi
 rw[show w i=Polynomial.C (r i) from rfl,Polynomial.eval_C]
 exact(mem_filter.mp hi).2
theorem equation(h:Packet r g t a)(hd:a≤127606):
  ∃p:Series,p≠0∧Bound 9790 p∧ ∀z∈t,eval (jet g z) p=0:=
 generic_eq h hd (m:=129) Dp _ RectNum73.shifted
theorem injective (h : Packet r g t a) : Set.InjOn (atJet g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x 0) = toGeneric (jet g y 0) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
theorem wpos(i:J):0<wt i:=by fin_cases i<;>decide
theorem wsz(i:J):wt i≤356:=by fin_cases i<;>decide
theorem wchar(i:J):(wt i:Generic)≠0:=by
 have hk:(wt i:K)≠0:=fun hz=>Nat.not_dvd_of_pos_of_lt (wpos i)
  ((wsz i).trans_lt (by decide:356<2130706433))
  ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
 simpa using (map_ne_zero_iff (toGeneric.comp Polynomial.C)
  (toGeneric.comp Polynomial.C).injective).mpr hk
end Koala73.Slices.Orbit.Rect
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
section
abbrev At:=J→Generic
abbrev Seg:=Blocks group
abbrev ProductRing:=MvPolynomial Seg Generic
abbrev budget:ℕ:=380000*9790
def rateD(j:ℕ):=if j=3 then 9792 else budget
theorem min_rate(j:ℕ):9792≤rateD j:=by
 rw[rateD];split<;>decide
theorem axis_size:Nat.card J=3:=by simp[J]
theorem bill:GraphBill group 3:=by
 intro n
 let b:Fin 2→ℕ:=fun i=>if i=0 then 1 else 2
 have he:(∏i,(n+Fintype.card (Block group i)).choose (Fintype.card (Block group i))) =
   ∏i,(n+b i).choose (b i):=by
  apply prod_congr rfl
  intro i _
  have h:Fintype.card (Block group i)=b i:=by fin_cases i<;>decide+kernel
  rw[h]
 rw[axis_size]
 refine le_trans (le_of_eq ?_) (show(∏i,(n+b i).choose (b i))≤_ from ?_)
 · convert he using 1
   simp only[←Nat.card_eq_fintype_card]
 rw[Fin.prod_univ_succ,Fin.prod_univ_succ]
 norm_num[b]
 have ht:=Nat.add_one_mul_choose_eq (n+2) 2
 rw[show n+3=n+2+1 by omega,mul_comm 3]
 exact(Nat.mul_le_mul_right _ (show n+1≤n+2+1 by omega)).trans_eq ht
theorem lift_cost{p:Forms}(h:Bound n p)(c:At):
  ∃Q:ProductRing,Q.totalDegree≤n∧seg group Q=pull wt c p:=by
 exact seg_lift (b:=group) (fun i=>WeightCap.power (h i) c)
structure Grid(g:Decoders) (t:Finset K) (L:ℕ) where
 c:At
 T:Finset At
 P:Ideal ProductRing
 dense:Concentrated L (T.image (segPoint group)) P
 projected:∀x∈T, ∃z∈t,project wt c x=atJet g z
theorem price(h:Packet r g t a):
  allowance rateD (Nat.card J)*3<t.card * ∏i,wt i:=by
 rw[axis_size]
 refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h.large)
 rw[show(∏i:J,wt i)=55*178*356 by norm_num[wt,Fin.prod_univ_succ,J]]
 decide+kernel
end
section
theorem Grid.lower_dimension(V:Grid g t (9792)){p:Forms}
  (hne:p≠0)(hp:Bound 9790 p)(hz:∀z∈t,eval (atJet g z) p=0):
  dim V.P≤2:=by
 obtain⟨Q,hQ,heq⟩:=lift_cost hp V.c
 have hc:1<((9792:ℕ):ℚ):=by exact_mod_cast (show 1<9792 by omega)
 have hd:(Fintype.card (Fin 2):ℚ)<((9792:ℕ):ℚ):=by
  rw[Fintype.card_fin];exact_mod_cast (show 2<9792 by omega)
 have hm:Q∈V.P:=by
  refine V.dense.impose (by linarith) (by decide:0<1) ?_ ?_
  · intro x hx
    obtain⟨y,hy,rfl⟩:=mem_image.mp (mem_filter.mp hx).1
    obtain⟨z,hz',hproj⟩:=V.projected y hy
    rw[thick_one,aeval_eq_eval,seg_eval,heq,eval_pull,hproj,hz z hz']
  · rw[Nat.cast_one,mul_one]
    exact_mod_cast (hQ.trans_lt (show 9790<9792 by omega))
 have hP:(graph group Generic).IsPrime:=RingHom.ker_isPrime _
 have hn:Q∉graph group Generic:=by
  rw[graph,RingHom.mem_ker,heq]
  exact(map_ne_zero_iff _ (pull_injective _ wpos _)).mpr hne
 have hu:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hP (f:=Q) hn le_rfl).1
 have hr:dim V.P≤dim (graph group Generic⊔Ideal.span {Q}):=
  natDegree_affineHilbertPolynomial_le_of_le
   (sup_le (V.dense.graph_le hc hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
 exact(hr.trans hu).trans_eq (congrArg (· - 1) ((graph_dim _).trans axis_size))
abbrev Cloud(g:Decoders) (t:Finset K):=Grid g t budget
theorem choose(h:Packet r g t a){p:Forms}
  (hne:p≠0)(hp:Bound 9790 p)(hz:∀z∈t,eval (atJet g z) p=0):
  Nonempty (Cloud g t):=by
 have hcard:=price h
 rw[←Finset.card_image_of_injOn (injective h)] at hcard
 obtain⟨c,T,hT,hproj⟩:=full_fibres wpos wchar (t.image (atJet g))
 rw[←hT] at hcard
 let R':=rateD
 let y:ℕ→ℚ:=fun i=>(allowance R' i:ℚ)
 have hpos (i:ℕ):0<y i:=by
  unfold y
  exact_mod_cast (allowance_pos R' (fun j=>lt_of_lt_of_le Dp (min_rate j)) i)
 obtain⟨P,hcl,hu⟩:=bill.choose (T:=T) (p:=y) (by simp[y,allowance]) hpos
  (by unfold y;exact_mod_cast hcard)
 have hv:Concentrated (R' (dim P)) (T.image (segPoint group)) P:=by
  refine⟨y,hpos,?_,hcl⟩
  change (allowance R' (dim P-1):ℚ)*R' (dim P)≤allowance R' (dim P)
  suffices hh:allowance R' (dim P-1)*R' (dim P)=allowance R' (dim P) by
   exact_mod_cast hh.le
  conv=>rhs;rw[←Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
 have hm:∀x∈T, ∃z∈t,project wt c x=atJet g z:=by
  intro x hx
  obtain⟨z,hz,hv⟩:=mem_image.mp (hproj x hx)
  exact⟨z,hz,hv.symm⟩
 by_cases hd:dim P=3
 · have hr:R' (dim P)=9792:=by simp[R',rateD,hd]
   rw[hr] at hv
   let V:Grid g t (9792):=⟨c,T,P,hv,hm⟩
   have hh:dim P≤2:=V.lower_dimension hne hp hz
   omega
 · have hr:R' (dim P)=budget:=by simp[R',rateD,hd]
   rw[hr] at hv
   exact⟨⟨c,T,P,hv,hm⟩⟩
theorem Bound.mapped{p:Series}(hp:Bound n p)(φ:Polynomial K →+* Generic):
  Bound n (MvPolynomial.map φ p):=fun k=>(hp k).mapped _
theorem sample(h:Packet r g t a){p:Series}(hn:p≠0)(hc:Bound 9790 p)
  (hv:∀z∈t,eval (jet g z) p=0):Nonempty (Cloud g t):=by
 refine choose h ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
  (hc.mapped toGeneric) (fun z hz=> ?_)
 rw[to_curve,hv z hz,map_zero]
end
section
namespace Grid
variable(V:Cloud g t)
abbrev population:=V.T.image (segPoint group)
abbrev sample:=sites V.population V.P
def labels:Finset K:=t.filter fun z=>
 ∃x,segPoint group x∈V.sample∧project wt V.c x=atJet g z
theorem sub:V.labels⊆t:=filter_subset _ _
theorem labelled(y:Seg→Generic)(hy:y∈V.sample):
  ∃z∈V.labels, ∃x,y=segPoint group x∧project wt V.c x=atJet g z:=by
 obtain⟨x,hx,rfl⟩:=mem_image.mp (mem_filter.mp hy).1
 obtain⟨z,hz,hp⟩:=V.projected x hx
 exact⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
set_option linter.unusedSectionVars false in
include V in
theorem large:(Fintype.card (Fin 2):ℚ)<budget:=by
 rw[Fintype.card_fin]
 exact_mod_cast (show 2<budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem one_lt:1<(budget:ℚ):=by
 exact_mod_cast (show 1<budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem pay_pos:0<(budget:ℚ):=by linarith [V.one_lt]
def floor:Ideal (Forms):=V.P.comap (lineLift group)
def locus:Ideal (Forms):=downstairs wt V.c V.floor
theorem prime:V.locus.IsPrime:=prime_down (V.dense.prime.comap _)
variable{p:Forms}
theorem on{z:K}(hp:p∈V.locus)(hz:z∈V.labels):
  eval (atJet g z) p=0:=by
 obtain⟨x,hx,he⟩:=(mem_filter.mp hz).2
 have hv:=(mem_filter.mp hx).2 _ (show lineLift group (pull wt V.c p)∈V.P from hp)
 rwa[aeval_eq_eval,seg_back,eval_pull,he] at hv
theorem identity(h:Bound n p)(he:n<budget)(hv:∀z∈V.labels,eval (atJet g z) p=0):p∈V.locus:=by
 obtain⟨Q,hQ,hq⟩:=lift_cost h V.c
 have hm:Q∈V.P:=by
  refine V.dense.impose V.pay_pos (by decide:0<1) ?_ ?_
  · intro y hy
    obtain⟨z,hz,x,rfl,hx⟩:=V.labelled y hy
    rw[thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
  · rw[Nat.cast_one,mul_one];exact_mod_cast hQ.trans_lt he
 have hm':=V.dense.graph_mod V.one_lt V.large Q
 rw[hq] at hm'
 change lineLift group (pull wt V.c p)∈V.P
 simpa only[sub_sub_cancel] using V.P.sub_mem hm hm'
end Grid
end
section
variable{V:Cloud g t}{i:J}{p:Series}
section
structure Regular(V:Cloud g t) (i:J) (p:Series):Prop where
 zero:gen p∈V.locus
 cap:Bound 9790 p
 last:∀j∈p.vars,j.val≤ i.val
 diff:gen (pderiv i p)∉V.locus
theorem low_total{q:Forms}(hp:Bound 9790 q):q.totalDegree≤19580:=by
 apply Finset.sup_le
 intro e he
 have h₀:=hp 0 e he
 have h₁:=hp 1 e he
 change Finsupp.degree e≤19580
 rw[Finsupp.degree_eq_weight_one]
 refine le_trans ?_ (Nat.add_le_add h₀ h₁)
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,←sum_add_distrib]
 apply sum_le_sum
 intro j _
 simp only[smul_eq_mul,←mul_add]
 apply Nat.mul_le_mul_left
 have hh:=wpos j
 unfold cost colour
 rcases show group j=0∨group j=1 from by omega with h | h<;>simp[h]<;>omega
theorem reduce(V:Cloud g t)(hn:gen p≠0)(hv:gen p∈V.locus)
  (hp:Bound 9790 p)(m:ℕ)(hm:(gen p).totalDegree≤ m):
  ∃i q,Regular V i q:=by
 induction m using Nat.strong_induction_on generalizing p with
 | ind m ih=>
  have hu:(gen p).vars.Nonempty:=by
   by_contra hx
   have he:=vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hx)
   have hc:(gen p).coeff 0≠0:=fun hz=>hn (by rw[he,hz,map_zero])
   have hunit:IsUnit (gen p):=he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
   exact V.prime.ne_top (Ideal.eq_top_of_isUnit_mem V.locus hv hunit)
  let i:=(gen p).vars.max' hu
  have hi:i∈(gen p).vars:=max'_mem _ _
  let q:=pderiv i p
  by_cases hq:gen q∈V.locus
  · have hd:(gen p).totalDegree<2130706433:=(low_total (hp.mapped toGeneric)).trans_lt (by decide:19580<2130706433)
    have he:gen q=pderiv i (gen p):=by rw[gen,←pderiv_map]
    have ha:=active_partial hd hi
    have hb:=partial_degree _ ha
    exact ih (gen q).totalDegree (by rw[he];omega) (by rwa[he]) hq
     (fun k=>((hp k).pd _).mono (Nat.sub_le ..)) le_rfl
  refine⟨i,p,hv,hp,fun j hj=> ?_,hq⟩
  have hh:j∈(gen p).vars:=by rwa[gen,vars_map_of_injective _ injGeneric]
  exact show j≤ i from le_max' _ _ hh
theorem regular(h:Packet r g t a)(hd:a≤127606):
  ∃(V:Cloud g t), ∃i p,Regular V i p:=by
 obtain⟨p,hn,hc,hv⟩:=equation h hd
 obtain⟨V⟩:=sample h hn hc hv
 have he:gen p∈V.locus:=by
  apply V.identity (hc.mapped toGeneric) Dp
  intro z hz
  rw[to_curve,hv z (V.sub hz),map_zero]
 exact⟨V,reduce V ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
  he hc _ le_rfl⟩
end
section
def curve(i:J)(g:Decoders)(z:K)(j:J):=if j.val≤ i.val then jet g z j else 0
def stride(i j:J):Series:=
 if h:j.val< i.val then
  C ((j.val+1:ℕ):Polynomial K)*MvPolynomial.X (⟨j.val+1,by unfold J at *;omega⟩:J)
 else 0
theorem stride_zero(i:J):stride i i=0:=by simp[stride]
theorem stride_eval(i:J)(g:Decoders)(z:K)(j:J)(ht:j≠i):
  eval (curve i g z) (stride i j)=Polynomial.derivative (curve i g z j):=by
 by_cases he:j.val< i.val
 · simp only[stride,he,dite_true,map_mul,eval_C,eval_X,curve,jet,
    show j.val+1≤ i.val by omega,he.le,ite_true]
   have hg:=DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 j.val) (g z)
   rw[Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at hg
   rw[LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at hg
   exact hg.symm
 have hh:¬ j.val≤ i.val:=fun hu=>ht (Fin.ext (Nat.le_antisymm hu (by omega)))
 simp[stride,he,curve,hh]
theorem curve_eq{q:Series}(h:∀j∈q.vars,j.val≤ i.val)
  (g:Decoders)(z:K):eval (curve i g z) q=eval (jet g z) q:=by
 refine hom_congr_vars ?_ ?_ rfl
 · apply RingHom.ext;intro r;simp
 intro j hj _
 simp[curve,h j hj]
theorem curve_zero(h:Regular V i p)(hz:z∈V.labels):eval (curve i g z) p=0:=by
 rw[curve_eq h.last]
 have hv:=V.on h.zero hz
 rw[to_curve] at hv
 exact(map_eq_zero_iff _ injGeneric).mp hv
theorem stride_cost(k:Fin 2)(i j:J):WeightCap (cost k) (cost k j+cost k i) (stride i j):=by
 rw[stride]
 split
 · refine((WeightCap.var _).scal _).mono ?_
   rename_i he
   fin_cases k<;>fin_cases i<;>fin_cases j <;>
    first | exact absurd he Dp | norm_num[cost,wt,group,colour,Fin.ext_iff]
 exact WeightCap.zero
def drive(h:Regular V i p)(k:Fin 2):Motion (cost k) 9790 K where
 base:=pderiv i p
 drift:=0
 vector:=Motion.topStep i (stride i) p
 low:=((h.cap k).pd i).mono (Nat.sub_le ..)
 low':=WeightCap.zero
 steps:=by
  intro j
  rw[Motion.topStep]
  split
  next he=>
   subst j
   have ha:WeightCap (cost k) (9790+cost k i) (along (stride i) p):=by
    apply(((h.cap k).via (dotC_support p)).mono (Nat.le_add_right ..)).add
    exact WeightCap.sum fun q _=>(h.cap k).pd_mul q (stride_cost k i q)
   exact ha.neg.mono (add_comm ..).le
  · have hw:cost k i≤356:=by
     unfold cost colour
     split<;>simp[wsz]
    exact((stride_cost k i j).mul ((h.cap k).pd i)).mono (by omega)
end
end
end Koala73.Slices.Orbit.Rect
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:Cloud g t}{i:J}{p:Series}
open Motion
theorem square_path(h:Regular V i p)(ht:z∈V.labels):
  (drive h 0).square.Path (curve i g z):=by
 let x:=curve i g z
 let v:=stride i
 have hi:v i=0:=stride_zero i
 have hs:∀j,j≠i→eval x (v j)=Polynomial.derivative (x j):=stride_eval i g z
 have hz:eval x p=0:=curve_zero h ht
 apply on_square
 intro j
 change eval x (topStep i v p j)=eval x (pderiv i p)*_
 rw[topStep]
 split
 next hu=>
  subst j
  let u:=fun t=>(C (Polynomial.derivative (x t)):Series)
  have he:=along_eval u x (by simp[u]) p
  rw[hz,map_zero,along,map_add,map_sum] at he
  rw[map_neg,along,map_add,map_sum]
  rw[←Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
  have hsum:(∑j∈univ.erase i,eval x (pderiv j p*v j)) =
    ∑j∈univ.erase i,eval x (pderiv j p*u j):=by
   refine sum_congr rfl fun j hj=> ?_
   rw[map_mul,map_mul,hs _ (mem_erase.mp hj).1]
   simp[u]
  rw[hi,mul_zero,map_zero,zero_add,hsum]
  rw[map_mul,show eval x (u i)=Polynomial.derivative (x i) by simp[u]] at he
  linear_combination -he
 next hn=>rw[map_mul,hs _ hn,mul_comm]
def clamp(i:J):Forms →ₐ[Generic] Forms:=
 aeval fun j=>if j.val≤ i.val then MvPolynomial.X j else 0
theorem clamp_price(i:J){w:J→ℕ}{m:ℕ}{q:Forms}
  (h:WeightCap w m q):WeightCap w m (clamp i q):=by
 refine h.substitute (clamp i).toRingHom ?_ ?_
 · intro c;change WeightCap w 0 (clamp i (C c))
   rw[clamp,aeval_C];exact WeightCap.const _
 · intro j;change WeightCap w (w j) (clamp i (MvPolynomial.X j))
   rw[clamp,aeval_X];split
   · exact WeightCap.var _
   · exact WeightCap.zero
theorem clamp_apply(i:J)(z:K)(f:Decoders)(q:Series):
  eval (atJet f z) (clamp i (gen q))=toGeneric (eval (curve i f z) q):=by
 induction q using MvPolynomial.induction_on with
 | C c=>simp[clamp,gen]
 | add q r hq hr=>rw[map_add,map_add,map_add,hq,hr,map_add,map_add]
 | mul_X q j hq=>
  rw[map_mul,map_mul,map_mul,hq,map_mul,map_mul,eval_X,gen,map_X,clamp,aeval_X]
  have h:atJet f z j=toGeneric (jet f z j):=by rfl
  unfold curve
  split<;>simp[h]
def gate(i:J)(p:Series):=gen ((pderiv i p)^2)
def factor(i:J)(p:Series)(g:Decoders)(z:K):=eval (atJet g z) (gate i p)
theorem gate_cost(h:Regular V i p):Bound 19580 (gate i p):=
 fun k=>((((h.cap k).pd i).mono (Nat.sub_le ..)).pow 2).mapped toGeneric
theorem gate_active(h:Regular V i p):gate i p∉V.locus:=by
 intro hm
 rw[gate,map_pow,pow_two] at hm
 exact h.diff ((V.prime.mem_or_mem hm).elim id id)
theorem factor_eq(h:Regular V i p)(z:K):
  toGeneric (eval (curve i g z) (drive h 0).square.base)=factor i p g z:=by
 change toGeneric (eval (curve i g z) ((pderiv i p)^2))=_
 rw[factor,gate,to_curve,map_pow,map_pow,map_pow,map_pow]
 have hv:∀j∈(pderiv i p).vars,j.val≤ i.val:=by
  intro j hj
  apply h.last
  rw[←vars_map_of_injective _ injGeneric] at hj ⊢
  rw[←pderiv_map] at hj
  exact partial_vars hj
 rw[curve_eq hv]
end Koala73.Slices.Orbit.Rect
end
end
section
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:Cloud g t}{i:J}{p:Series}
def traceJet(h:Regular V i p)(j:ℕ):Series:=
 (drive h 0).square.follow (MvPolynomial.X 0) j
theorem trace_cost(h:Regular V i p)(j:ℕ):
  Bound (9790+j*19580) (traceJet h j):=
 by
  intro k
  have he:traceJet h j=(drive h k).square.follow (MvPolynomial.X 0) j:=by
   unfold traceJet
   induction j with
   | zero=>rfl
   | succ j ih=>rw[Motion.follow,Motion.follow,ih];rfl
  rw[he]
  exact(drive h k).square.follow_bound (m:=9790) ((WeightCap.var 0).mono (by
   unfold cost colour;split<;>simp[wt])) j
theorem trace_value(h:Regular V i p)(j:ℕ)(hz:z∈V.labels):
  toGeneric (eval (curve i g z) (traceJet h j)) =
   factor i p g z^j*toGeneric (Polynomial.derivative^[j] (g z)):=by
 have he:curve i g z 0=g z:=by simp[curve,jet0]
 rw[traceJet,Motion.follow_apply _ (square_path h hz),eval_X,he,map_mul,map_pow,factor_eq]
def reader(h:Regular V i p)(m j:ℕ):Forms:=
 C (toGeneric (Polynomial.C (j.factorial:K)⁻¹)) *
  (gate i p^(m-j)*clamp i (gen (traceJet h j)))
theorem reader_cost(h:Regular V i p){j:ℕ}(hj:j≤ m):
  Bound (9790+m*19580) (reader h m j):=by
 intro k
 have hc:=(trace_cost h j k).mapped toGeneric
 refine((((gate_cost h k).pow (m-j)).mul (clamp_price i hc)).mono ?_).scal _
 omega
theorem reader_apply(h:Regular V i p){j:ℕ}(hj:j≤ m)
  (hm:m<2130706433)(hz:z∈V.labels):
  eval (atJet g z) (reader h m j) =
   factor i p g z^m*toGeneric (Polynomial.hasseDeriv j (g z)):=by
 rw[reader,map_mul,eval_C,map_mul,map_pow,clamp_apply,trace_value h j hz,
  ←hasse_from_iterate (Early.fac7 (hj.trans_lt hm)),map_mul]
 have he:=Nat.sub_add_cancel hj
 conv_rhs=>lhs;rw[←he,pow_add]
 unfold factor
 ring
end Koala73.Slices.Orbit.Rect
end
end
end
end GroupLegacyPart133
section GroupLegacyPart134
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 890000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:Cloud g t}{i:J}{p:Series}
namespace Grid
variable(V:Cloud g t)
theorem dim_locus:dim V.locus=dim V.P:=by
 rw[locus,down_dim _ wpos]
 let g:Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P:=
  Ideal.quotientMapₐ V.P (lineLift group) le_rfl
 have hg (p:Forms):g (Ideal.Quotient.mk V.floor p) =
   Ideal.Quotient.mk V.P (lineLift group p):=rfl
 apply(natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
 · apply RingHom.Finite.of_surjective
   intro a
   obtain⟨P,rfl⟩:=Ideal.Quotient.mk_surjective a
   refine⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
   exact(Ideal.Quotient.eq.mpr (V.dense.graph_mod V.one_lt V.large P)).symm
 · intro a b hab
   obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
   obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
   rw[hg,hg,Ideal.Quotient.eq] at hab
   rw[Ideal.Quotient.eq]
   change lineLift group (u-v)∈V.P
   rwa[map_sub]
end Grid
def live(V:Cloud g t)(i:J)(p:Series):=
 V.labels.filter (fun z=>factor i p g z≠0)
def shared(V:Cloud g t)(i:J)(p:Series)(r:I→K):=univ.filter fun k:I=>
 ∀z∈live V i p,Polynomial.eval (P1.node k) (g z)=r k
theorem has_live(h:Regular V i p):(live V i p).Nonempty:=by
 by_contra hn
 refine gate_active h (V.identity (gate_cost h) Dp (fun z hz=> ?_))
 by_contra he
 exact hn ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
theorem varied(h:Regular V i p)(a₀:K):
  ∃y∈live V i p,g y≠g a₀:=by
 by_contra! hn
 have hp (j:J):MvPolynomial.X j-C (atJet g a₀ j)∈V.locus:=by
  let q:Forms:=MvPolynomial.X j-C (atJet g a₀ j)
  have hc:Bound 356 q:=fun k=>
   ((WeightCap.var _).mono (by unfold cost colour;split<;>simp[wsz])).sub ((WeightCap.const _).mono Dp)
  have he:gate i p*q∈V.locus:=by
   apply V.identity (n:=19580+356) (fun k=>(gate_cost h k).mul (hc k)) Dp
   intro y hy
   rw[map_mul]
   by_cases hf:factor i p g y=0
   · exact mul_eq_zero_of_left hf _
   have hh:=hn y (mem_filter.mpr ⟨hy,hf⟩)
   have hx:atJet g y=atJet g a₀:=by funext l;simp[atJet,jet,hh]
   unfold q
   rw[map_sub,eval_X,eval_C,hx,sub_self,mul_zero]
  exact(V.prime.mem_or_mem he).resolve_left (gate_active h)
 have hs:zeroLocus Generic V.locus⊆{atJet g a₀}:=by
  intro x hx
  apply Set.mem_singleton_iff.mpr
  funext j
  simpa[sub_eq_zero] using hx _ (hp j)
 have he:=(finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero V.locus).mp
  ((Set.finite_singleton _).subset hs)
 exact V.dense.positive.ne' (V.dim_locus.symm.trans he)
theorem shared_lt(h:Regular V i p)(hg:Packet r g t a)(hd:a≤127606):
  (shared V i p r).card<127607:=by
 obtain⟨x,hx⟩:=has_live h
 obtain⟨y,hy,hn⟩:=varied h x
 have hq:(shared V i p r).card≤(g y-g x).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hn)
   P1.node.injective.injOn
  intro k hk
  rw[Polynomial.eval_sub,(mem_filter.mp hk).2 y hy,(mem_filter.mp hk).2 x hx,sub_self]
 exact Nat.lt_succ_of_le (hq.trans ((Polynomial.natDegree_sub_le ..).trans
  ((max_le (hg.degree y (V.sub (mem_filter.mp hy).1))
   (hg.degree x (V.sub (mem_filter.mp hx).1))).trans hd)))
end Koala73.Slices.Orbit.Rect
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:Cloud g t}{i:J}{p:Series}
abbrev baseK:K →+* Generic:=toGeneric.comp Polynomial.C
abbrev window(J:Finset I):=127607-J.card
theorem side_data(J:Finset I)(t:I):
  ∃(α:Fin (window J)→Generic) (β: ↥J→Generic),
   ∀q:Polynomial K,q.natDegree≤127606 →
    baseK (q.eval (P1.node t)) =
     (∑j,α j*toGeneric (Polynomial.hasseDeriv j.val q)) +
      ∑j,β j*baseK (q.eval (P1.node j.val)):=by
 let x: ↥J→Generic:=fun j=>baseK (P1.node j.val)
 have hi:Function.Injective x:=fun i j he=>
  Subtype.ext (P1.node.injective (baseK.injective he))
 have hd (j: ↥J):x j≠toGeneric Polynomial.X:=fun he=>
  Polynomial.X_ne_C (P1.node j.val) (injGeneric he.symm)
 have hm:127606<window J+Fintype.card ↥J:=by
  rw[Fintype.card_coe];unfold window;omega
 obtain⟨α,β,he⟩:=mixed_read hi hd hm (baseK (P1.node t))
 refine⟨α,β,fun q hq=> ?_⟩
 have h:=he (q.map baseK) (Polynomial.natDegree_map_le.trans hq)
 simp only[x,Polynomial.eval_map_apply,Polynomial.hasseDeriv_map] at h
 simp only[baseK,centre_eval] at h
 exact h
theorem tests(h:Regular V i p)(hg:Packet r g t a)(hd:a≤127606)
  (k:I)(hk:k∉shared V i p r):
  ∃q:Forms,Bound (9790+window (shared V i p r)*19580) q∧q∉V.locus ∧
   ∀z∈V.labels,k∈marks r (g z)→eval (atJet g z) q=0:=by
 let S:=shared V i p r
 let m:=window S
 have hm:m<2130706433:=by unfold m window;omega
 have hn:m≠0:=Nat.ne_of_gt (Nat.sub_pos_of_lt (shared_lt h hg hd))
 obtain⟨α,β,he⟩:=side_data S k
 let c:=(∑j: ↥S,β j*baseK (r j.val))-baseK (r k)
 let q₁:= ∑j:Fin m,C (α j)*reader h m j.val
 let q:=q₁+C c*gate i p^m
 have hc:Bound (9790+m*19580) q₁:=fun l=>WeightCap.sum fun j _=>
  (reader_cost h j.isLt.le l).scal _
 have hx (z:K) (hz:z∈V.labels):eval (atJet g z) q =
   factor i p g z^m*baseK (Polynomial.eval (P1.node k) (g z)-r k):=by
  have hf:eval (atJet g z) q₁ =
    factor i p g z^m*(∑j:Fin m,α j *
     toGeneric (Polynomial.hasseDeriv j.val (g z))):=by
   unfold q₁
   rw[map_sum,Finset.mul_sum]
   refine sum_congr rfl (fun j _=> ?_)
   rw[map_mul,eval_C,reader_apply h j.isLt.le hm hz,mul_left_comm]
  unfold q
  rw[map_add,hf,map_mul,eval_C,map_pow]
  change _+c*factor i p g z^m=_
  by_cases hn':factor i p g z=0
  · rw[hn',zero_pow hn,zero_mul,mul_zero,zero_mul,add_zero]
  have hs:z∈live V i p:=mem_filter.mpr ⟨hz,hn'⟩
  have hβ (j: ↥S):Polynomial.eval (P1.node j.val) (g z)=r j.val:=
   (mem_filter.mp j.property).2 z hs
  rw[map_sub,he (g z) ((hg.degree z (V.sub hz)).trans hd)]
  simp_rw [hβ]
  unfold c
  rw[mul_comm _ (factor i p g z^m),←mul_add,add_sub_assoc]
 refine⟨q,(fun l=>(hc l).add ((((gate_cost h l).pow m).scal _).mono (Nat.le_add_left ..))),?_,?_⟩
 · intro hq
   apply hk
   refine mem_filter.mpr ⟨mem_univ _,fun z hz=> ?_⟩
   obtain⟨hz',hne⟩:=mem_filter.mp hz
   have hz₁:=V.on hq hz'
   rw[hx z hz'] at hz₁
   exact sub_eq_zero.mp ((map_eq_zero_iff baseK baseK.injective).mp
    ((mul_eq_zero.mp hz₁).resolve_left (pow_ne_zero _ hne)))
 intro z hz hz'
 rw[hx z hz,(mem_filter.mp hz').2,sub_self,map_zero,mul_zero]
end Koala73.Slices.Orbit.Rect
end
end
section
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:Cloud g t}{i:J}{p:Series}
theorem contact{J₀ H:Finset I}{Q:I→ ProductRing}{x:Seg→Generic}(hh:176547≤H.card)
  (hv:∀k∉J₀,k∈H→eval x (Q k)=0):
  ∏k∈univ \ J₀,Q k∈thick x (176547-J₀.card):=by
 let hitSet:=H \ J₀
 have hs:hitSet⊆univ \ J₀:=sdiff_subset_sdiff (subset_univ _) le_rfl
 have ha:176547-J₀.card≤hitSet.card:=
  (Nat.sub_le_sub_right hh _).trans (le_card_sdiff ..)
 have hi: ∏k∈hitSet,Q k∈ ∏_k∈hitSet,thick x 1:=by
  apply Ideal.prod_mem_prod
  intro k hk
  rw[thick_one,aeval_eq_eval]
  exact hv k (mem_sdiff.mp hk).2 (mem_sdiff.mp hk).1
 rw[prod_const] at hi
 rw[thick_eq_pow,←prod_sdiff hs]
 exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ha hi)
theorem across(S:Finset I)(Q:I→ ProductRing)
  (hg:Packet r g t a)(V:Cloud g t)
  (hv:∀k∉S, ∀z∈V.labels, ∀y:At,project wt V.c y=atJet g z→k∈marks r (g z)→eval (segPoint group y) (Q k)=0):
  ∀x∈V.sample, ∏k∈univ \ S,Q k∈thick x (176547-S.card):=by
 intro x hx
 obtain⟨z,hz,y,rfl,he⟩:=V.labelled x hx
 exact contact (Q:=Q) (J₀:=S) (hg.mass z (V.sub hz)) (fun k hk=>hv k hk z hz y he)
theorem test_price(c:ℕ)(hc:c<127607):
  (262144-c)*(9790+(127607-c)*19580)<budget*(176547-c):=by
 have h₁:c≤262144:=by omega
 have h₂:c≤176547:=by omega
 unfold budget
 zify [h₁,h₂,hc.le]
 nlinarith [mul_nonneg (Int.natCast_nonneg c)
  (show 0≤127607-(c:ℤ) by omega)]
theorem finish(S:Finset I)(q:I→ ProductRing)(hg:Packet r g t a)(V:Cloud g t)
  (hc:S.card<127607)
  (hx:(∏k∈univ \ S,q k).totalDegree<budget*(176547-S.card))
  (hn:∀k∉S,q k∉V.P)
  (hv:∀k∉S, ∀z∈V.labels, ∀y:At,project wt V.c y=atJet g z→k∈marks r (g z)→eval (segPoint group y) (q k)=0):
  False:=by
 have hs:=across S q hg V hv
 have he:=V.dense.impose V.pay_pos (by omega:0<176547-S.card) hs
  (by exact_mod_cast hx)
 have:=V.dense.prime
 obtain⟨k,hk,hk'⟩:=Ideal.IsPrime.prod_mem_iff.mp he
 exact hn k (mem_sdiff.mp hk).2 hk'
theorem proper(h:Regular V i p)(hg:Packet r g t a)(hd:a≤127606)
  (k:I)(hk:k∉shared V i p r):
  ∃Q:ProductRing,Q.totalDegree≤9790+window (shared V i p r)*19580 ∧
   Q∉V.P∧ ∀z∈V.labels, ∀y:At,project wt V.c y=atJet g z →
    k∈marks r (g z)→eval (segPoint group y) Q=0:=by
 obtain⟨q,hq,hn,hv⟩:=tests h hg hd k hk
 obtain⟨Q,hQ,he⟩:=lift_cost hq V.c
 refine⟨Q,hQ,fun hm=>hn ?_,fun z hz y hy hk=> ?_⟩
 · have hh:=V.dense.graph_mod V.one_lt V.large Q
   rw[he] at hh
   change lineLift group (pull wt V.c q)∈V.P
   simpa only[sub_sub_cancel] using V.P.sub_mem hm hh
 rw[seg_eval,he,eval_pull,hy,hv z hz hk]
theorem exclude(h:Regular V i p)(hg:Packet r g t a)(hd:a≤127606):False:=by
 let S:=shared V i p r
 have hc:S.card<127607:=shared_lt h hg hd
 choose! Q hq hn hv using proper h hg hd
 have hx:(∏k∈univ \ S,Q k).totalDegree<budget*(176547-S.card):=by
  refine(totalDegree_finsetProd _ _).trans_lt ?_
  refine(sum_le_sum fun k hk=>(hq k (mem_sdiff.mp hk).2)).trans_lt ?_
  rw[sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  exact test_price S.card hc
 exact finish S Q hg V hc hx hn hv
theorem cutoff2(hg:Packet r g t a):127607≤a:=by
 by_contra! hn
 obtain⟨V,i,p,h⟩:=regular hg (Nat.le_of_lt_succ hn)
 exact exclude h hg (by omega)
end Koala73.Slices.Orbit.Rect
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
variable{w y c:K}{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
section
def factor:=C.H*G.M
theorem factor_ne:G.factor≠0:=mul_ne_zero C.h_ne G.m_ne
theorem factor_times:value w P=G.factor*G.B:=by
 rw[C.nr,G.prod,factor,mul_assoc]
def ratio:=C.U*turn G.M
theorem ratio_ne:G.ratio≠0:=mul_ne_zero C.u_ne (Polynomial.map_ne_zero G.m_ne)
theorem ratio_degree:G.ratio.natDegree=G.fee:=by
 rw[ratio,Polynomial.natDegree_mul C.u_ne (show turn G.M≠0 from Polynomial.map_ne_zero G.m_ne),
  turn_degree,fee]
theorem ratio_prime:IsCoprime G.B G.ratio:=by
 have hd:G.B∣C.L:=⟨G.M,G.prod.trans (mul_comm ..)⟩
 have hm:G.M∣C.L:=⟨G.B,G.prod⟩
 exact(C.rel.of_isCoprime_of_dvd_left hd).mul_right
  ((C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd turn hm))
theorem ratio_eq:turn G.B*(C.H*G.ratio)= -value w Q*turn C.U:=by
 rw[←C.eqn,G.prod,map_mul,ratio]
 ring
theorem adjust(c:K):value w Q∣value c Q*G.ratio:=by
 obtain⟨d,hd⟩:=G.fixed c
 obtain⟨v,hv⟩:=C.h_dvd
 have ha:=G.ratio_eq
 rw[hv] at ha
 refine⟨-(d*v),mul_left_cancel₀ C.h_ne ?_⟩
 rw[hd]
 linear_combination d*ha
def scale(c:K):=(G.adjust c).choose
theorem scale_eq(c:K):value c Q*G.ratio=value w Q*G.scale c:=(G.adjust c).choose_spec
theorem scale_degree(hz:z∈t):(G.scale z).natDegree=G.fee:=by
 have hx:=congrArg Polynomial.natDegree (G.scale_eq z)
 have hn:G.scale z≠0:=right_ne_zero_of_mul
  ((G.scale_eq z) ▸ mul_ne_zero (T.good z hz).right.1 G.ratio_ne:value w Q*G.scale z≠0)
 rw[Polynomial.natDegree_mul (T.good z hz).right.1 G.ratio_ne,
  Polynomial.natDegree_mul (T.good w T.center).right.1 hn,
  (T.good z hz).right.2,(T.good w T.center).right.2,G.ratio_degree] at hx
 omega
end
section
theorem clean_gap(hz:z∈t)(hy:y∈t){L:Polynomial K}
  (hl:T.g z-T.g y=G.loss*L)(c:K):
  (T.W z hz).read c-(T.W y hy).read c=G.factor*(G.scale c*L):=by
 apply mul_left_cancel₀ (T.good w T.center).right.1
 rw[T.gap hz hy c,hl,C.dr,loss,factor]
 have hs:=G.scale_eq c
 rw[ratio] at hs
 linear_combination (C.H*G.M*L)*hs
theorem divides_read(hy:y∈t)(hz:z∈t):
  G.factor∣(T.W y hy).read z:=by
 obtain⟨a,ha⟩:=G.loss_gap hy
 obtain⟨b,hb⟩:=G.loss_gap hz
 have hc:T.g y-T.g z=G.loss*(a-b):=by
  rw[mul_sub,←ha,←hb,sub_sub_sub_cancel_right]
 have hd:=G.clean_gap hy hz hc z
 rw[(T.W z hz).self T.h.family (T.sub hz) (smallP T.h w)] at hd
 exact⟨G.scale z*(a-b)+G.B*f z,by linear_combination hd+f z*G.factor_times⟩
theorem divides_pair(hy:y∈t):
  G.factor∣(T.W y hy).U∧G.factor∣(T.W y hy).V:=by
 obtain⟨c,hc,d,hd,hne⟩:=one_lt_card.mp (lt_of_lt_of_le Dp T.mass)
 have ha:=G.divides_read hy hc
 have hb:=G.divides_read hy hd
 rw[Lift.read] at ha hb
 have hV:G.factor∣(T.W y hy).V:=by
  have hx:=dvd_sub ha hb
  rw[add_sub_add_left_eq_sub,←sub_mul,←map_sub] at hx
  have hu:=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
  obtain⟨j,hj⟩:=(hu.dvd:Polynomial.C (c-d)∣1)
  have hv:=dvd_mul_of_dvd_left hx j
  rwa[mul_right_comm,←hj,one_mul] at hv
 refine⟨?_,hV⟩
 have hv:=dvd_sub ha (dvd_mul_of_dvd_right hV (Polynomial.C c))
 rwa[add_sub_cancel_right] at hv
end
section
theorem factor_sites:NoSites G.factor:=by
 intro i
 have hi:=((T.good w T.center).nonvanishing i).1
 rw[G.factor_times,Polynomial.eval_mul] at hi
 exact left_ne_zero_of_mul hi
theorem left_cancel{L D:Polynomial K}(v:I→K)
  (hd:D.natDegree≤131071+(value w P).natDegree)
  (he:∀i∈zeros u f z,Polynomial.eval (P1.node i) D =
   Polynomial.eval (P1.node i) (value w P)*v i)
  (heq:D=G.factor*L):L.natDegree≤131071+G.B.natDegree ∧
   ∀i∈zeros u f z,Polynomial.eval (P1.node i) L =
    Polynomial.eval (P1.node i) G.B*v i:=by
 constructor
 · by_cases hL:L=0
   · simp[hL]
   rw[heq,G.factor_times,Polynomial.natDegree_mul G.factor_ne G.b_ne,
    Polynomial.natDegree_mul G.factor_ne hL] at hd
   omega
 intro i hi
 apply mul_left_cancel₀ (G.factor_sites i)
 rw[←Polynomial.eval_mul,←heq,he i hi,G.factor_times,Polynomial.eval_mul,mul_assoc]
theorem reduced_lift(hz:z∈t):
  ∃V:Lift u f z G.B, ∀c,(T.W z hz).read c=G.factor*V.read c:=by
 obtain⟨⟨U,hu⟩,⟨V,hv⟩⟩:=G.divides_pair hz
 obtain⟨hU,hx⟩:=G.left_cancel (u 0) (T.W z hz).left (T.W z hz).x hu
 obtain⟨hV,hy⟩:=G.left_cancel (u 1) (T.W z hz).right (T.W z hz).y hv
 refine⟨⟨U,V,hU,hV,hx,hy⟩,fun c=> ?_⟩
 change (T.W z hz).U+Polynomial.C c*(T.W z hz).V=G.factor*(U+Polynomial.C c*V)
 rw[hu,hv,mul_add,mul_left_comm (Polynomial.C c)]
def reduced(z:K)(hz:z∈t):=(G.reduced_lift hz).choose
theorem restore(hz:z∈t)(c:K):
  (T.W z hz).read c=G.factor*(G.reduced z hz).read c:=
 (G.reduced_lift hz).choose_spec c
theorem compare_read(hz:z∈t)(hy:y∈t){L:Polynomial K}
  (hl:T.g z-T.g y=G.loss*L)(c:K):
  (G.reduced z hz).read c-(G.reduced y hy).read c=G.scale c*L:=by
 apply mul_left_cancel₀ G.factor_ne
 rw[mul_sub,←G.restore hz,←G.restore hy,G.clean_gap hz hy hl c]
end
section
theorem read_residue(hz:z∈t)(hy:y∈t){L:Polynomial K}
  (hl:T.g z-T.g y=G.loss*L):
  G.B∣Polynomial.C (z-y)*(G.reduced y hy).V+G.scale z*L:=by
 have ha:=G.compare_read hz hy hl z
 have hv:=(G.reduced y hy).self T.h.family (T.sub hy) G.bdegree
 rw[(G.reduced z hz).self T.h.family (T.sub hz) G.bdegree,Lift.read] at ha
 rw[Lift.read] at hv
 refine⟨f z-f y,?_⟩
 rw[map_sub]
 linear_combination -ha-hv
theorem scale_prime(hz:z∈t)(hb:G.B∣value z P):
  IsCoprime G.B (G.scale z):=by
 have ha:=(T.good z hz).rel.of_isCoprime_of_dvd_left hb
 have hh:=ha.mul_right G.ratio_prime
 rw[G.scale_eq] at hh
 exact hh.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
theorem ratio_sites:NoSites G.ratio:=by
 intro i
 have h:=T.initial.sites i
 rw[C.dr,Polynomial.eval_mul] at h
 rw[ratio,Polynomial.eval_mul,eval_turn]
 exact mul_ne_zero (right_ne_zero_of_mul h) ((map_ne_zero σ).mpr (G.sites i))
theorem scale_sites(hz:z∈t):NoSites (G.scale z):=by
 intro i
 have hc:=(T.good z hz).nonvanishing i
 have hh:=mul_ne_zero hc.2 (G.ratio_sites i)
 rw[←Polynomial.eval_mul,G.scale_eq,Polynomial.eval_mul] at hh
 exact right_ne_zero_of_mul hh
end
section
structure Minimal:Prop where
 common:∀c:K,G.B∣value c P
 minimal:∀J:Kernel C,(∀c:K,J.B∣value c P)→G.B.natDegree≤J.B.natDegree
theorem minimum(C:Conductor T):∃G:Kernel C,Minimal G:=by
 have hx:∃n:ℕ, ∃J:Kernel C,
   (∀c:K,J.B∣value c P)∧J.B.natDegree=n:=by
  obtain⟨J,h⟩:=C.both
  exact⟨_,J,h,rfl⟩
 obtain⟨J,h,hj⟩:=Nat.find_spec hx
 exact⟨J,h,fun V hv=>hj.le.trans (Nat.find_min' hx ⟨V,hv,rfl⟩)⟩
variable{G:Kernel C}
theorem Minimal.unit(H:Minimal G){N:Polynomial K}(hd:N∣G.B)
  (hg:∀z∈t,G.M*N∣T.g z-T.g w):IsUnit N:=by
 obtain⟨V,hv⟩:=hd
 have hm:V∣G.B:=⟨N,hv.trans (mul_comm ..)⟩
 have hx:N*V≠0:=hv ▸ G.b_ne
 let J:Kernel C:=⟨G.M*N,V,by rw[G.prod,hv,mul_assoc],hg,
  fun c=>(map_dvd turn hm).trans (G.fixed c)⟩
 have hh:G.B.natDegree≤V.natDegree:=
  H.minimal J (fun c=>hm.trans (H.common c))
 rw[hv,Polynomial.natDegree_mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)] at hh
 rw[Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree (left_ne_zero_of_mul hx),
  show N.natDegree=0 by omega]
 rfl
theorem Minimal.coprime(H:Minimal G)(hz:z∈t):
  IsCoprime G.B (G.scale z):=
 G.scale_prime hz (H.common z)
theorem Minimal.remove(H:Minimal G){N:Polynomial K}(hd:N∣G.B)
  (hz:z∈t){L:Polynomial K}(hl:T.g z-T.g w=G.loss*L)
  (hv:N∣(G.reduced w T.center).V):N∣L:=by
 have hx:=hd.trans (G.read_residue hz T.center hl)
 have ha:=dvd_sub hx (dvd_mul_of_dvd_right hv (Polynomial.C (z-w)))
 rw[add_sub_cancel_left] at ha
 exact((H.coprime hz).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left ha
theorem Minimal.slope(H:Minimal G):
  IsCoprime G.B (G.reduced w T.center).V:=by
 apply EuclideanDomain.gcd_isUnit_iff.mp
 refine H.unit (EuclideanDomain.gcd_dvd_left _ _) (fun z hz=> ?_)
 obtain⟨q,hq⟩:=G.loss_gap hz
 have hh:=H.remove (EuclideanDomain.gcd_dvd_left _ _) hz hq
  (EuclideanDomain.gcd_dvd_right _ _)
 rw[hq,loss,mul_assoc]
 exact mul_dvd_mul (dvd_refl G.M) (dvd_mul_of_dvd_right hh _)
end
section
theorem delta(hz:z∈t)(hy:y∈t):G.loss∣T.g z-T.g y:=by
 rw[←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w)]
 exact dvd_sub (G.loss_gap hz) (G.loss_gap hy)
variable{G:Kernel C}{N L:Polynomial K}
namespace Minimal
theorem vary(H:Minimal G)(hd:N∣G.B)
  (hy:y∈t)(hv:N∣(G.reduced y hy).V)
  (hz:z∈t):G.M*N∣T.g z-T.g y:=by
 obtain⟨q,hq⟩:=G.delta hz hy
 have hx:=hd.trans (G.read_residue hz hy hq)
 have ha:=dvd_sub hx (dvd_mul_of_dvd_right hv (Polynomial.C (z-y)))
 rw[add_sub_cancel_left] at ha
 have hh:=((H.coprime hz).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left ha
 rw[hq,loss,mul_assoc]
 exact mul_dvd_mul (dvd_refl G.M) (dvd_mul_of_dvd_right hh _)
theorem vary_unit(H:Minimal G)(hd:N∣G.B)
  (hy:y∈t)(hv:N∣(G.reduced y hy).V):IsUnit N:=by
 refine H.unit hd (fun z hz=> ?_)
 rw[←sub_sub_sub_cancel_right (T.g z) (T.g w) (T.g y)]
 exact dvd_sub (H.vary hd hy hv hz) (H.vary hd hy hv T.center)
theorem residue_unit(H:Minimal G)(hz:z∈t)(hy:y∈t)(hne:z≠y)
  (hl:T.g z-T.g y=G.loss*L)(hd:N∣G.B)(hn:N∣L):IsUnit N:=by
 have hx:=hd.trans (G.read_residue hz hy hl)
 have ha:=dvd_sub hx (dvd_mul_of_dvd_right hn (G.scale z))
 rw[add_sub_cancel_right] at ha
 have hu:=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
 obtain⟨j,hj⟩:=(hu.dvd:Polynomial.C (z-y)∣1)
 have hv:=dvd_mul_of_dvd_left ha j
 rw[mul_right_comm,←hj,one_mul] at hv
 exact H.vary_unit hd hy hv
theorem residue_prime(H:Minimal G)(hz:z∈t)(hy:y∈t)(hne:z≠y)
  (hl:T.g z-T.g y=G.loss*L):IsCoprime G.B L:=by
 apply EuclideanDomain.gcd_isUnit_iff.mp
 exact H.residue_unit hz hy hne hl (EuclideanDomain.gcd_dvd_left _ _)
  (EuclideanDomain.gcd_dvd_right _ _)
end Minimal
end
end Kernel
end Koala73.Slices.Orbit
end
end
end
end GroupLegacyPart134
section GroupLegacyPart135
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
section
variable{w y c:K}{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
section
theorem loss_fixed{L:Polynomial K}(hz:z∈t)
  (hl:T.g z-T.g w=G.loss*L):
  G.loss*L=turn G.loss*turn L:=by
 rw[←map_mul,←hl,map_sub,T.fixed z hz,T.fixed w T.center]
theorem basis:∃D,Generator G.loss (turn G.loss) D:=by
 obtain⟨z,hz,hne⟩:=exists_mem_ne (lt_of_lt_of_le Dp T.mass) w
 obtain⟨q,hq⟩:=G.loss_gap hz
 have hn:q≠0:=by
  intro h
  rw[h,mul_zero] at hq
  exact hne (T.inj hz T.center (sub_eq_zero.mp hq))
 exact generator G.loss_ne hn (G.loss_fixed hz hq)
theorem length{D:Polynomial K}(hD:Generator G.loss (turn G.loss) D):
  ∀z∈t,G.loss*D∣T.g z-T.g w:=by
 intro z hz
 obtain⟨q,hq⟩:=G.loss_gap hz
 obtain⟨v,_,hv⟩:=hD.span (G.loss_fixed hz hq)
 exact⟨v,by rw[hq,hv,mul_assoc]⟩
def toll(D:Polynomial K):=G.fee+D.natDegree
theorem fixed_list{D:Polynomial K}(hD:Generator G.loss (turn G.loss) D):
  ∃r' g',Scalar r' g' t (131071+G.B.natDegree-G.toll D) ∧
   ∀z∈t,T.g z-T.g w=(G.loss*D)*g' z:=by
 have hn:=mul_ne_zero G.loss_ne hD.nonzero
 have hi:NoSites (G.loss*D):=by
  intro i
  rw[Polynomial.eval_mul]
  exact mul_ne_zero (G.loss_sites i) (hD.sites i)
 have hf:turn (G.loss*D)=G.loss*D:=(map_mul turn _ _).trans hD.acts.symm
 choose! g' hg using G.length hD
 let r':=fun i=>(T.word i-Polynomial.eval (P1.node i) (T.g w)) /
  Polynomial.eval (P1.node i) (G.loss*D)
 refine⟨r',g',⟨⟨?_,?_,?_,T.mass⟩,?_,?_⟩,hg⟩
 · intro z hz y hy he
   apply T.inj hz hy
   suffices T.g z-T.g w=T.g y-T.g w from sub_left_inj.mp this
   rw[hg z hz,hg y hy,he]
 · intro z hz
   by_cases ha:g' z=0
   · simp[ha]
   have hx:=(Polynomial.natDegree_sub_le (T.g z) (T.g w)).trans
    (max_le (T.degree hz) (T.degree T.center))
   rw[hg z hz,Polynomial.natDegree_mul hn ha,
    Polynomial.natDegree_mul G.loss_ne hD.nonzero,G.loss_degree] at hx
   obtain⟨ha',hb'⟩:=C.size
   have hc:=G.splitL
   unfold toll fee
   omega
 · intro z hz
   apply(T.scalar.mass z hz).trans
   apply card_le_card
   intro i hi'
   refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
   rw[mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
 · intro i
   dsimp only[r']
   rw[map_div₀,map_sub,T.prime,←eval_turn,←eval_turn,hf,T.fixed w T.center]
 · intro z hz
   apply mul_left_cancel₀ hn
   have hx:=congrArg turn (hg z hz)
   rw[map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
   exact hx.symm.trans (hg z hz)
end
section
theorem scale_linear(c:K):
  G.scale c=G.scale 0+Polynomial.C c*(G.scale 1-G.scale 0):=by
 obtain⟨z,hz,hn⟩:=exists_mem_ne (lt_of_lt_of_le Dp T.mass) w
 obtain⟨q,hq⟩:=G.loss_gap hz
 have hne:q≠0:=by
  intro h
  rw[h,mul_zero] at hq
  exact hn (T.inj hz T.center (sub_eq_zero.mp hq))
 apply mul_right_cancel₀ hne
 rw[add_mul,mul_assoc,sub_mul,←G.compare_read hz T.center hq,
  ←G.compare_read hz T.center hq,←G.compare_read hz T.center hq]
 simp only[Lift.read,map_zero,map_one,zero_mul,one_mul,add_zero]
 ring
theorem one_gap{D:Polynomial K}
  (he:∀z∈t,T.g z-T.g w=(G.loss*D)*g z)
  (hz:z∈t)(hy:y∈t):
  T.g z-T.g y=G.loss*(D*(g z-g y)):=by
 rw[←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w),he z hz,he y hy,←mul_sub,mul_assoc]
theorem remap(H:Minimal G){D:Polynomial K}
  (he:∀z∈t,T.g z-T.g w=(G.loss*D)*g z)
  (hz:z∈t)(hy:y∈t)(hn:z≠y):
  IsCoprime G.B D∧IsCoprime G.B (g z-g y):=by
 have hh:T.g z-T.g y=G.loss*(D*(g z-g y)):=G.one_gap he hz hy
 have ha:=H.residue_prime hz hy hn hh
 exact⟨ha.of_isCoprime_of_dvd_right (dvd_mul_right _ _),
  ha.of_isCoprime_of_dvd_right (dvd_mul_left _ _)⟩
theorem toll_limit{D:Polynomial K}(hD:Generator G.loss (turn G.loss) D):
  G.toll D≤G.B.natDegree+3464:=by
 obtain⟨_,_,hs,_⟩:=G.fixed_list hD
 have hh:=Rect.cutoff2 hs.toPacket
 omega
theorem toll_floor(D:Polynomial K):degreeOf 0 P≤G.B.natDegree+G.toll D:=by
 have hh:=C.heightH
 have hs:=C.size.1
 have hx:=G.splitL
 unfold toll fee
 omega
end
end Kernel
end
section
variable{w y c:K}{B V:Polynomial K}{r:I→K}{F:Decoders}
structure Chord(r:I→K) (g:Decoders) (t:Finset K)
  (B V:Polynomial K)(F:Decoders)(a:ℕ)(w:K):Prop
  extends Scalar r g t (131071+B.natDegree-a) where
 anchor:w∈t
 zero:g w=0
 nonzero:B≠0
 sites:NoSites B
 sep:IsCoprime B (turn B)
 width:1≤B.natDegree
 cap:B.natDegree≤21100
 price:a≤B.natDegree+3464
 slope:IsCoprime B V
 affine:∀c,F c=F 0+Polynomial.C c*(F 1-F 0)
 safe:∀z∈t,NoSites (F z)
 height:∀z∈t,(F z).natDegree=a
 clean:∀z∈t,IsCoprime B (F z)
 apart:∀z∈t, ∀y∈t,z≠y→IsCoprime B (g z-g y)
 residue:∀z∈t,B∣Polynomial.C (z-w)*V+F z*g z
variable{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
theorem fine_bdegree:G.B.natDegree≤21100:=by
 have he:=G.splitL
 have hs:=C.size.1
 have hh:=(le_max_left ..).trans (Cut.Further.fine_width T.h)
 omega
theorem chord(H:Minimal G){D:Polynomial K}(hD:Generator G.loss (turn G.loss) D)
  (hp:Scalar r g t (131071+G.B.natDegree-G.toll D))
  (he:∀z∈t,T.g z-T.g w=(G.loss*D)*g z):
  Chord r g t G.B (G.reduced w T.center).V (fun c=>G.scale c*D) (G.toll D) w:=by
 have hw:g w=0:=by
  have ha:=he w T.center
  rw[sub_self] at ha
  exact(mul_eq_zero.mp ha.symm).resolve_left (mul_ne_zero G.loss_ne hD.nonzero)
 obtain⟨z,hz,hn⟩:=exists_mem_ne (lt_of_lt_of_le Dp T.mass) w
 have hc:=(G.remap H he hz T.center hn).1
 refine⟨hp,T.center,hw,G.b_ne,G.b_sites,G.b_sep,G.degreeB,G.fine_bdegree,
  G.toll_limit hD,H.slope,?_,?_,?_,?_,?_,?_⟩
 · intro c
   rw[G.scale_linear c,add_mul,mul_assoc,sub_mul]
 · intro x hx i
   rw[Polynomial.eval_mul]
   exact mul_ne_zero (G.scale_sites hx i) (hD.sites i)
 · intro x hx
   have hne:G.scale x≠0:=fun h=>G.scale_sites hx (Classical.arbitrary I)
    (by rw[h,Polynomial.eval_zero])
   rw[Polynomial.natDegree_mul hne hD.nonzero,G.scale_degree hx,toll]
 · exact fun x hx=>(H.coprime hx).mul_right hc
 · exact fun x hx y hy hne=>(G.remap H he hx hy hne).2
 intro x hx
 have hh:=G.one_gap he hx T.center
 rw[hw,sub_zero] at hh
 rw[mul_assoc (G.scale x)]
 exact G.read_residue hx T.center hh
end Kernel
end
end Koala73.Slices.Orbit
end
end
end GroupLegacyPart135
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
open Koala73.Square
theorem precise_site(h:Marked u f s P Q R)(i:I)(j:Fin 2):
  degreeOf j (defect u P Q R i)≤1:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=affine h
 have hp:∀j,degreeOf j P≤bd3 40121 0 (0+1) j:=by
  intro j
  fin_cases j
  · exact h.red.ca 0
  · exact h₁.le
  · exact h₂
 have hq:∀j,degreeOf j Q≤bd3 40121 (0+1) 0 j:=by
  intro j
  fin_cases j
  · exact h.red.cb 0
  · exact h₃
  · exact h₄.le
 have hr:∀j,degreeOf j R≤bd3 176546 (0+1) (0+1) j:=by
  intro j
  fin_cases j
  · exact h.red.cr 0
  · exact h₅
  · exact h₆
 let r:Data 40121 40121 0 0:=
  (⟨P,(in_space _).mpr hp⟩,⟨Q,(in_space _).mpr hq⟩,⟨R,(in_space _).mpr hr⟩)
 have ht:=(in_space _).mp (fits u i r) j
 have hx:bd2 (0+1) (0+1) j=1:=by fin_cases j<;>rfl
 exact ht.trans_eq hx
theorem precise_cost(h:Marked u f t P Q R)(i:I)(s:Finset K):
  (s.filter fun z=>point z (defect u P Q R i)=0∧defect u P Q R i≠0).card≤1+p*1:=by
 let V:=defect u P Q R i
 by_cases hv:V=0
 · simp[show defect u P Q R i=0 from hv]
 have hx:encode V≠0:=fun he=>hv (encode_zero V ((precise_site h i 0).trans_lt (by decide)) he)
 apply le_trans _ ((encode_degree V).trans
  (Nat.add_le_add (precise_site h i 0) (Nat.mul_le_mul_left p (precise_site h i 1))))
 apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hx Function.injective_id.injOn
 intro z hz
 change ((Polynomial.evalRingHom z).comp encode) V=0
 rw[point_eq]
 exact(mem_filter.mp hz).2.1
end Koala73.Slices.Orbit
end
end
section
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Screen
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
abbrev Forms(J:Type):=MvPolynomial J Generic
variable{B:Forms J}{G:ℕ→Forms J}
abbrev baseF:K →+* Generic:=toGeneric.comp Polynomial.C
def shift(i:I):Generic:=baseF (P1.node i)-toGeneric Polynomial.X
theorem shift_inj:Function.Injective shift:=
 fun _ _ he↦P1.node.injective (baseF.injective (sub_left_inj.mp he))
theorem shift_ne(i:I):shift i≠0:=
 sub_ne_zero.mpr (fun h↦Polynomial.X_ne_C _ (injGeneric h.symm))
def OnCurve(x:K→J→Generic)(g:Decoders)(u:Finset K)
  (B:Forms J)(G:ℕ→Forms J)(d:ℕ):=
 ∀z∈u, ∀l≤d,eval (x z) (G l) =
  eval (x z) B^l*toGeneric (Polynomial.hasseDeriv l (g z))
def sees(x:K→J→Generic)(B:Forms J)(u:Finset K):=
 u.filter fun z↦eval (x z) B≠0
def readErrors(d:ℕ)(r:I→K)(B:Forms J)(G:ℕ→Forms J):=
 tests d shift (baseF ∘ r) B G
theorem value(h:OnCurve x g u B G d)(hz:z∈u)(hd:(g z).natDegree≤d)(i:I):
  eval (x z) (readErrors d r B G i) =
   eval (x z) B^d*baseF (Polynomial.eval (P1.node i) (g z)-r i):=by
 have hh:=congrArg toGeneric (read_taylor (g z) (P1.node i) d hd)
 simp only[map_sum,map_mul,map_pow,map_sub] at hh
 rw[readErrors,tests,map_sub,map_sum,map_mul,eval_C,map_pow,Function.comp_apply,map_sub,mul_sub]
 congr 1
 · change _=_*toGeneric _
   rw[hh,Finset.mul_sum]
   refine sum_congr rfl fun l hl↦ ?_
   have hj:=Nat.le_of_lt_succ (mem_range.mp hl)
   rw[map_mul,eval_C,map_mul,map_pow,h z hz l hj,←mul_assoc _ _ (toGeneric _)]
   let b:=eval (x z) B
   have ht:b^(d-l)*b^l=b^d:=by rw[←pow_add,Nat.sub_add_cancel hj]
   rw[ht]
   unfold shift baseF
   simp only[RingHom.comp_apply]
   ring
 · rw[mul_comm]
end Koala73.Slices.Orbit.Screen
end
end
section
set_option maxHeartbeats 220000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{A B:Type*} [CommRing A][CommRing B]{c:A}
  {E d m:ℕ}{f g:A[X]}{q r:Polynomial (Polynomial A)}
theorem transposed(q:Polynomial (Polynomial A))(i j:ℕ):
  ((Bivariate.swap q).coeff j).coeff i=(q.coeff i).coeff j:=by
 induction q using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
 | monomial n f=>
  rw[Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow]
  by_cases h:i=n
  · simp[h]
  · simp[h]
theorem axis_bound:
  (Bivariate.swap q).natDegree≤E↔ ∀i,(q.coeff i).natDegree≤E:=by
 simp only[natDegree_le_iff_coeff_eq_zero]
 constructor
 · intro h i j hj
   rw[←transposed,h j hj,coeff_zero]
 intro h j hj
 ext i:2
 rw[transposed,h i j hj,coeff_zero]
section
variable[IsDomain A]
def scaled(d:ℕ)(q:Polynomial (Polynomial A)):=
 q.comp (C ((Polynomial.X:A[X])^d)*Polynomial.X)
theorem scaled_ne(hq:q≠0):scaled d q≠0:=
 fun h=>hq ((comp_C_mul_X_eq_zero_iff
  (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero))).mp h)
theorem weight_iff:
  Fit q E d↔(Bivariate.swap (scaled d q)).natDegree≤E:=by
 rw[axis_bound]
 simp only[scaled,comp_C_mul_X_coeff]
 have ht (i:ℕ) (hi:q.coeff i≠0):
   (q.coeff i*((Polynomial.X:A[X])^d)^i).natDegree=(q.coeff i).natDegree+i*d:=by
  rw[natDegree_mul hi (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)),
   natDegree_pow,natDegree_X_pow]
 constructor
 · intro h i
   by_cases hi:q.coeff i=0
   · simp[hi]
   rw[ht i hi]
   exact h i hi
 intro h i hi
 rw[←ht i hi]
 exact h i
theorem Fit.factor(h:Fit q E d)(hn:q≠0)(hr:r∣q):Fit r E d:=by
 rw[weight_iff] at h ⊢
 apply le_trans _ h
 have hd:scaled d r∣scaled d q:=by
  obtain⟨b,rfl⟩:=hr
  exact⟨scaled d b,by rw[scaled,scaled,scaled,mul_comp]⟩
 exact natDegree_le_of_dvd (_root_.map_dvd Bivariate.swap hd)
  ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (scaled_ne hn))
end
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
def zroll(P:Aj):=
 Bivariate.swap (P.map (Bivariate.swap (R:=F)).toRingEquiv.toRingHom)
def highZ(P:Aj):=(zroll P).natDegree
theorem zroll_ne(hp:P≠0):zroll P≠0:=
 (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr
  ((Polynomial.map_ne_zero_iff (Bivariate.swap (R:=F)).injective).mpr hp)
theorem highZ_mul{T:Aj}(hp:P≠0)(ht:T≠0):
  highZ (P*T)=highZ P+highZ T:=by
 rw[highZ,highZ,highZ,show zroll (P*T)=zroll P*zroll T by
  rw[zroll,zroll,zroll,Polynomial.map_mul,map_mul]]
 exact natDegree_mul (zroll_ne hp) (zroll_ne ht)
theorem highZ_le:highZ P≤H↔ ∀i,narrow (P.coeff i) H:=by
 rw[highZ,zroll,axis_bound]
 simp only[coeff_map,narrow_iff]
 rfl
end Koala73.Polar
end
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace K1_14_2_3
noncomputable section
section
open K1 K1_14 K1_14_2 MvPolynomial
open scoped Polynomial
open scoped BigOperators
private theorem constantCoefficients_apply(a:L):
  constantCoefficients a=algebraMap L FX a:=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 rfl
theorem constant_map_degree(Q:MvPolynomial (Fin 2) L):
  (MvPolynomial.map constantCoefficients Q).totalDegree=Q.totalDegree:=by
 unfold totalDegree
 rw[support_map_of_injective Q (fun a b hab=>(algebraMap L FX).injective
  (by simpa only[constantCoefficients_apply] using hab))]
private theorem constant_equation(C:Seeds)(hC:C≠0):
  ∃Q:MvPolynomial (Fin 2) L,Q≠0∧Q.totalDegree≤C.totalDegree ∧
   ∀x:Fin 2→ L,MvPolynomial.eval (constantCoefficients ∘ x) C=0 →
    MvPolynomial.eval x Q=0:=by
 classical
 let b:=Module.Free.chooseBasis L FX
 obtain⟨e,he⟩:=support_nonempty.mpr hC
 have he':C.coeff e≠0:=mem_support_iff.mp he
 have hrepr:b.repr (C.coeff e)≠0:=fun hz=>he' (b.repr.injective
  (hz.trans (map_zero b.repr).symm))
 obtain⟨j,hj⟩:=Finsupp.support_nonempty_iff.mpr hrepr
 let ℓ:=b.coord j
 have hℓ:ℓ (C.coeff e)≠0:=Finsupp.mem_support_iff.mp hj
 let Q:MvPolynomial (Fin 2) L:= ∑m∈C.support,monomial m (ℓ (C.coeff m))
 have hcoeff (m:Fin 2 →₀ ℕ):Q.coeff m=ℓ (C.coeff m):=by
  by_cases hm:m∈C.support
  · rw[show Q= ∑n∈C.support,monomial n (ℓ (C.coeff n)) from rfl,coeff_sum,
     Finset.sum_eq_single_of_mem m hm]
    · simp
    · intro n _ hnm
      simp[coeff_monomial,Finsupp.single_apply,hnm]
  · rw[notMem_support_iff.mp hm,map_zero]
    change (∑n∈C.support,monomial n (ℓ (C.coeff n))).coeff m=0
    rw[coeff_sum]
    apply Finset.sum_eq_zero
    intro n hn
    have hnm:n≠m:=fun h=>hm (h ▸ hn)
    simp[coeff_monomial,Finsupp.single_apply,hnm]
 refine⟨Q,fun hz=>hℓ (by simpa[hz] using (hcoeff e).symm), ?_, ?_⟩
 · apply Finset.sup_le
   intro m hm
   apply Finset.le_sup (f:=fun m:Fin 2 →₀ ℕ=>m.degree)
   apply mem_support_iff.mpr
   intro hz
   exact(mem_support_iff.mp hm) (by rw[hcoeff,hz,map_zero])
 · intro x hx
   have hx':MvPolynomial.eval (constantCoefficients ∘ x) C =
     ∑m∈C.support,C.coeff m*constantCoefficients (m.prod fun i k=>x i^k):=by
    conv_lhs=>rw[C.as_sum]
    simp only[map_sum,eval_monomial,Finsupp.prod,map_prod,map_pow,Function.comp_apply]
   have heval:MvPolynomial.eval x Q=ℓ (MvPolynomial.eval (constantCoefficients ∘ x) C):=by
    simp only[Q,hx',map_sum]
    refine Finset.sum_congr rfl fun m _=> ?_
    rw[eval_monomial,constantCoefficients_apply,mul_comm (C.coeff m), ←Algebra.smul_def,
     map_smul,smul_eq_mul,mul_comm]
   rw[heval,hx,map_zero]
private theorem plane_intersection{k:Type} [Field k]
  (A B:MvPolynomial (Fin 2) k)(hA:Irreducible A)
  (hB:B∉Ideal.span {A})(S:Finset (Fin 2→k))
  (hzero:∀x∈S,MvPolynomial.eval x A=0∧MvPolynomial.eval x B=0):
  S.card≤A.totalDegree*B.totalDegree:=by
 let P:Ideal (MvPolynomial (Fin 2) k):=Ideal.span {A}
 let J:=P⊔Ideal.span {B}
 have:UniqueFactorizationMonoid k:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 have:UniqueFactorizationMonoid (MvPolynomial (Fin 2) k):=
  MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 have hprime:Prime A:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hA
 have hp:P.IsPrime:=(Ideal.span_singleton_prime hA.ne_zero).mpr hprime
 have hdim:(affineHilbertPolynomial P).natDegree=1:=by
  have h:=natDegree_affineHilbertPolynomial_span_singleton_add_one hA.ne_zero hp.ne_top
  change (affineHilbertPolynomial P).natDegree+1=Nat.card (Fin 2) at h
  simpa[Nat.card_eq_fintype_card] using h
 have hcut:=principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hp hB (b:=B.totalDegree) le_rfl
 have hjdim:(affineHilbertPolynomial J).natDegree=0:=
  Nat.eq_zero_of_le_zero (by simpa only[hdim,Nat.sub_self] using hcut.1)
 have hlead:(affineHilbertPolynomial P).leadingCoeff=(A.totalDegree:ℚ):=by
  have h:=affineDegree_span_singleton hA.ne_zero
  change affineDegree P=_ at h
  simpa[affineDegree,hdim] using h
 have hcoeff:(affineHilbertPolynomial J).coeff 0≤(B.totalDegree:ℚ)*(A.totalDegree:ℚ):=by
  simpa only[hdim,Nat.sub_self,Nat.cast_one,mul_one,hlead] using hcut.2
 have hsub:(S:Set (Fin 2→k))⊆zeroLocus k J:=by
  intro x hx
  apply mem_zeroLocus_iff_le_ker_aeval.mpr
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hzero x hx).1))
   ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hzero x hx).2))
 have hf:=finite_zeroLocus_and_ncard_le_affineDegree (K:=k) J hjdim
 have hs:=Set.ncard_le_ncard hsub hf.1
 rw[Set.ncard_coe_finset] at hs
 have hs':(S.card:ℚ)≤((zeroLocus k J).ncard:ℚ):=by exact_mod_cast hs
 have hout:=hs'.trans (hf.2.trans ((affineDegree_of_natDegree_eq_zero hjdim).le.trans hcoeff))
 rw[mul_comm] at hout
 exact_mod_cast hout
theorem moving_count(C:Seeds)(hC:Irreducible C)
  (hmoving:¬ DefinedOverConstants (Ideal.span {C}))(marks:Finset (Fin 2→ L))
  (hmarks:∀x∈marks,MvPolynomial.eval (constantCoefficients ∘ x) C=0):
  marks.card≤C.totalDegree^2:=by
 classical
 obtain⟨Q,hQ,hdeg,hprotect⟩:=constant_equation C hC.ne_zero
 let B:=MvPolynomial.map constantCoefficients Q
 have hBno:B≠0:=by
  intro hz
  apply hQ
  have hinj:Function.Injective (MvPolynomial.map (σ:=Fin 2) constantCoefficients):=
   MvPolynomial.map_injective _ (fun a b h=>(algebraMap L FX).injective
    (by simpa only[constantCoefficients_apply] using h))
  exact hinj (by simpa[B] using hz)
 have hBdeg:B.totalDegree≤C.totalDegree:=(constant_map_degree Q).trans_le hdeg
 have hB:B∉(Ideal.span {C}:Ideal Seeds):=by
  intro hin
  obtain⟨r,hr⟩:=Ideal.mem_span_singleton.mp hin
  have hrne:r≠0:=fun hz=>hBno (by simp[hr,hz])
  have hdeg':r.totalDegree=0:=by
   rw[hr,totalDegree_mul_of_isDomain hC.ne_zero hrne] at hBdeg
   omega
  have hunit:IsUnit r:=by
   rw[totalDegree_eq_zero_iff_eq_C.mp hdeg']
   refine(isUnit_iff_ne_zero.mpr ?_).map MvPolynomial.C
   intro hz
   exact hrne (by rw[totalDegree_eq_zero_iff_eq_C.mp hdeg',hz,map_zero])
  have hAssoc:Associated C B:=by
   obtain⟨v,hv⟩:=hunit
   exact⟨v,by simpa only[hv] using hr.symm⟩
  have hirrB:Irreducible B:=hAssoc.irreducible hC
  have hirrQ:Irreducible Q:=by
   refine⟨fun h=>hirrB.not_isUnit (h.map (MvPolynomial.map constantCoefficients)), ?_⟩
   intro u v huv
   have hcases:=hirrB.isUnit_or_isUnit (show B=MvPolynomial.map constantCoefficients u *
     MvPolynomial.map constantCoefficients v by simp[B,huv])
   refine hcases.imp (fun hu=> ?_) (fun hv=> ?_)
   · rw[isUnit_iff_totalDegree_of_isReduced] at hu
     rw[constant_map_degree] at hu
     rw[totalDegree_eq_zero_iff_eq_C.mp hu.2]
     refine(isUnit_iff_ne_zero.mpr fun hz=>hu.1.ne_zero ?_).map MvPolynomial.C
     simp[coeff_map,hz]
   · rw[isUnit_iff_totalDegree_of_isReduced] at hv
     rw[constant_map_degree] at hv
     rw[totalDegree_eq_zero_iff_eq_C.mp hv.2]
     refine(isUnit_iff_ne_zero.mpr fun hz=>hv.1.ne_zero ?_).map MvPolynomial.C
     simp[coeff_map,hz]
  exact hmoving ⟨Q,hirrQ,Ideal.span_singleton_eq_span_singleton.mpr hAssoc⟩
 let embed (x:Fin 2→ L):Fin 2→FX:=constantCoefficients ∘ x
 have hinj:Function.Injective embed:=by
  intro a b hab
  funext i
  apply(algebraMap L FX).injective
  simpa only[embed,Function.comp_apply,constantCoefficients_apply] using congrFun hab i
 have hcount:=plane_intersection C B hC hB (marks.image embed) (by
  intro v hv
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
  refine⟨hmarks x hx, ?_⟩
  have hzQ:=hprotect x (hmarks x hx)
  change MvPolynomial.eval (constantCoefficients ∘ x) (MvPolynomial.map constantCoefficients Q)=0
  rw[eval_map, ←eval₂_comp,hzQ,map_zero])
 rw[Finset.card_image_of_injective _ hinj] at hcount
 exact hcount.trans (by rw[pow_two];exact Nat.mul_le_mul_left _ hBdeg)
end
section
open K1 K1_14 K1_14_2
open scoped BigOperators Classical
def c1:Prop:=
 ∀I:Ideal Ambient,SeedSlice I →
  ∃C:Seeds,Irreducible C∧seedImage I=Ideal.span {C} ∧
   0<C.totalDegree∧C.totalDegree≤ seedLength I
def c2:Prop:=
 ∀(I:Ideal Ambient) (C:MvPolynomial (Fin 2) L),SeedSlice I →
  Module.Finite SeedField (JetYSection I)→Irreducible C →
  seedImage I=Ideal.span {MvPolynomial.map constantCoefficients C} →
  ∃g:ℕ,0<g∧SmallRootCurve (rootImage I) g (yLength I) ∧
   C.totalDegree*g≤ seedLength I
private theorem eval_root_image(a b y v:FX)(q:RootAmbient):
  MvPolynomial.eval ![a,b,y,v] (rootIncl q)=MvPolynomial.eval ![a,b,y] q:=by
 change MvPolynomial.eval ![a,b,y,v] (MvPolynomial.rename (Fin.castLE (by decide:3≤4)) q)=_
 rw[MvPolynomial.eval_rename]
 have hv: ![a,b,y,v] ∘ Fin.castLE (by decide:3≤4)= ![a,b,y]:=by
  funext i
  fin_cases i<;>rfl
 rw[hv]
private theorem eval_seed_image(a b y:FX)(C:Seeds):
  MvPolynomial.eval ![a,b,y] (rootSeeds C)=MvPolynomial.eval ![a,b] C:=by
 change MvPolynomial.eval ![a,b,y] (MvPolynomial.rename (Fin.castLE (by decide:2≤3)) C)=_
 rw[MvPolynomial.eval_rename]
 have hv: ![a,b,y] ∘ Fin.castLE (by decide:2≤3)= ![a,b]:=by
  funext i
  fin_cases i<;>rfl
 rw[hv]
theorem on_root{I:Ideal Ambient}{z:K}{S:Polynomial K}
  (h:OnJet I z S):OnRoot (rootImage I) z S:=by
 intro q hq
 have heval:jetMarkHom z S (rootIncl q)=rootMarkHom z S q:=
  eval_root_image (seedEmbedding z) (seedEmbedding z^p) (atX S) (atX S.derivative) q
 exact RingHom.mem_ker.mpr (heval.symm.trans (RingHom.mem_ker.mp (h hq)))
theorem on_seed{I:Ideal Ambient}{z:K}{S:Polynomial K}
  (h:OnJet I z S){C:Seeds}(hC:C∈seedImage I):graphEval z C=0:=by
 have heval:rootMarkHom z S (rootSeeds C)=graphEval z C:=
  eval_seed_image (seedEmbedding z) (seedEmbedding z^p) (atX S) C
 exact heval.symm.trans (RingHom.mem_ker.mp (on_root h hC))
theorem moving_graph_count(n:ℕ)(C:Seeds)(hC:Irreducible C)
  (hmoving:¬ DefinedOverConstants (Ideal.span {C}))(labels:Finset K)
  (hlabels:∀z∈labels,MvPolynomial.eval ![seedEmbedding z,(seedEmbedding z)^n] C=0):
  labels.card≤C.totalDegree^2:=by
 let point (z:K):Fin 2→ L:= ![algebraMap K L z,(algebraMap K L z)^n]
 have hinj:Function.Injective point:=by
  intro a b hab
  exact(algebraMap K L).injective (congrFun hab 0)
 have hgraph (z:K):constantCoefficients ∘ point z =
   ![seedEmbedding z,(seedEmbedding z)^n]:=by
  funext i
  fin_cases i
  · rfl
  · change constantCoefficients ((algebraMap K L z)^n)=(seedEmbedding z)^n
    exact map_pow constantCoefficients _ n
 have hc:=moving_count C hC hmoving (labels.image point) (by
  intro x hx
  obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
  rw[hgraph]
  exact hlabels z hz)
 simpa only[Finset.card_image_of_injective _ hinj] using hc
theorem seed_graph_count(C:Seeds)(hC:C≠0)(hdeg:C.totalDegree<p)
  (labels:Finset K)(hlabels:∀z∈labels,graphEval z C=0):
  labels.card≤(p+1)*C.totalDegree:=by
 classical
 have hc:=frobenius_coefficient_exception_count p C.totalDegree C.totalDegree (by decide)
  C hC (C.degreeOf_le_totalDegree 0) hdeg (C.degreeOf_le_totalDegree 1)
  (labels.image seedEmbedding) (by
   intro a ha
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
   exact hlabels z hz)
 simpa only[Finset.card_image_of_injective _ seedEmbedding.injective,Nat.add_mul,Nat.one_mul,
  Nat.add_comm C.totalDegree] using hc
theorem equal_image_degree(C:Seeds)(hC:C≠0)(Q:MvPolynomial (Fin 2) L)
  (h:Ideal.span {C}=Ideal.span {MvPolynomial.map constantCoefficients Q}):
  C.totalDegree=Q.totalDegree:=by
 have ha:=Ideal.span_singleton_eq_span_singleton.mp h
 have hQ:MvPolynomial.map constantCoefficients Q≠0:=by
  obtain⟨v,hv⟩:=ha
  exact fun hz=>mul_ne_zero hC (Units.ne_zero v) (hv.trans hz)
 rw[←constant_map_degree Q]
 exact(MvPolynomial.totalDegree_le_of_dvd_of_isDomain ha.dvd_dvd.1 hQ).antisymm
  (MvPolynomial.totalDegree_le_of_dvd_of_isDomain ha.dvd_dvd.2 hC)
theorem union_card_le{ι:Type*}(s:Finset ι)(W:ι→Finset K):
  ((s.biUnion W).card:ℚ)≤ ∑i∈s,((W i).card:ℚ):=by
 exact_mod_cast (Finset.card_biUnion_le (s:=s) (t:=W))
end
end
end K1_14_2_3
end
section
set_option maxHeartbeats 1000000
namespace K1_14_2_3_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3 Polynomial
open scoped Polynomial BigOperators
def lineValues{R:Type} [CommRing R](s t:R):Fin 2→(Polynomial R):=
 ![Polynomial.C t-Polynomial.C s*(Polynomial.X:(Polynomial R)),Polynomial.X]
def eliminate:MvPolynomial (Fin 2) SeedField →ₐ[SeedField] (Polynomial SeedField):=
 MvPolynomial.aeval (lineValues (generic 0) (generic 1))
def lineRestriction:Seeds →+* (Polynomial SeedField):=
 eliminate.toRingHom.comp (MvPolynomial.map (algebraMap FX SeedField))
private theorem fin_two_sum(e:Fin 2 →₀ ℕ):e.sum (fun _ m=>m)=e 0+e 1:=by
 simp[Finsupp.sum_of_support_subset e (Finset.subset_univ e.support)]
private def integralRestriction:Seeds →+* (Polynomial Seeds):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C:FX →+* Seeds))
  (lineValues (MvPolynomial.X 0) (MvPolynomial.X 1))
private theorem restriction_map:
  (mapRingHom (algebraMap Seeds SeedField)).comp integralRestriction=lineRestriction:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[integralRestriction,lineRestriction,eliminate,Polynomial.algebraMap_eq,RingHom.comp_apply]
   rfl
 · intro k
   fin_cases k <;>
    simp[integralRestriction,lineRestriction,eliminate,lineValues,RingHom.comp_apply,generic]
private theorem lineValue_natDegree{R:Type} [CommRing R](s t:R):
  (lineValues s t 0).natDegree≤1:=by
 change (Polynomial.C t-Polynomial.C s*(Polynomial.X:(Polynomial R))).natDegree≤1
 have hs:(Polynomial.C s*(Polynomial.X:(Polynomial R))).natDegree≤1:=by
  simpa only[pow_one] using natDegree_C_mul_X_pow_le s 1
 exact(natDegree_sub_le _ _).trans (max_le (by simp) hs)
private theorem coeff_integralRestriction_monomial(e:Fin 2 →₀ ℕ)(a:FX)(d:ℕ)
  (he:e 0+e 1≤d):
  (integralRestriction (MvPolynomial.monomial e a)).coeff d =
   if e 0+e 1=d then MvPolynomial.C a*(-MvPolynomial.X 0)^e 0 else 0:=by
 let q:(Polynomial Seeds):=lineValues (MvPolynomial.X 0) (MvPolynomial.X 1) 0
 have hq:q.natDegree≤1:=lineValue_natDegree _ _
 have hcoeff:q.coeff 1= -(MvPolynomial.X 0:Seeds):=by simp[q,lineValues,coeff_sub]
 have hpow:(q^e 0).natDegree≤e 0:=by simpa using natDegree_pow_le_of_le (e 0) hq
 have hXpow:((Polynomial.X:(Polynomial Seeds))^e 1).natDegree≤e 1:=by simp
 have hqpow:(q^e 0).coeff (e 0)=(-(MvPolynomial.X 0:Seeds))^e 0:=by
  simpa[hcoeff] using (coeff_pow_of_natDegree_le (m:=e 0) hq)
 rw[MvPolynomial.monomial_fin_two,map_mul,map_mul,map_pow,map_pow]
 simp only[integralRestriction,lineValues,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
  RingHom.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
 change ((Polynomial.C (MvPolynomial.C a)*q^e 0)*Polynomial.X^e 1).coeff d=_
 rw[mul_assoc,coeff_C_mul]
 split_ifs with heq
 · rw[←heq,coeff_mul_add_eq_of_natDegree_le hpow hXpow,hqpow,coeff_X_pow_self]
   simp
 · rw[coeff_eq_zero_of_natDegree_lt,mul_zero]
   exact(natDegree_mul_le_of_le hpow hXpow).trans_lt (lt_of_le_of_ne he heq)
theorem totalDegree_lineRestriction(F:Seeds):(lineRestriction F).natDegree=F.totalDegree:=by
 classical
 have hu:(lineRestriction F).natDegree≤F.totalDegree:=by
  change (eliminate (MvPolynomial.map (algebraMap FX SeedField) F)).natDegree≤F.totalDegree
  have hvar (i:Fin 2):(lineValues (generic 0) (generic 1) i).natDegree≤1:=by
   fin_cases i
   · exact lineValue_natDegree _ _
   · simp[lineValues]
  have h:=MvPolynomial.natDegree_aeval_le_weightedTotalDegree_of_le (1:Fin 2→ℕ)
   _ (MvPolynomial.map (algebraMap FX SeedField) F) hvar
  simpa[eliminate,MvPolynomial.weightedTotalDegree_one,
   MvPolynomial.support_map_of_injective _ (RingHom.injective (algebraMap FX SeedField)),MvPolynomial.totalDegree]
   using h
 refine hu.antisymm ?_
 by_cases hF:F=0
 · simp[hF]
 let d:=F.totalDegree
 obtain⟨e,he,hde⟩:=Finset.exists_mem_eq_sup F.support
  (MvPolynomial.support_nonempty.mpr hF) (fun e=>e.sum (fun _ m=>m))
 change d=e.sum (fun _ m=>m) at hde
 rw[fin_two_sum] at hde
 have htop:(integralRestriction F).coeff d≠0:=by
  have hh (e':Fin 2 →₀ ℕ) (he':e'∈F.support):e' 0+e' 1≤d:=by
   rw[←fin_two_sum]
   exact MvPolynomial.le_totalDegree he'
  have hexp:
    (integralRestriction F).coeff d =
     ∑e'∈F.support with e' 0+e' 1=d,
      MvPolynomial.C (F.coeff e')*(-MvPolynomial.X 0)^e' 0:=by
   conv_lhs=>rw[F.as_sum]
   rw[map_sum,finsetSum_coeff,Finset.sum_filter]
   exact Finset.sum_congr rfl (fun e' he'=>
    coeff_integralRestriction_monomial e' (F.coeff e') d (hh e' he'))
  have hcoef (a:FX) (k m:ℕ):
    (MvPolynomial.C a*(-(MvPolynomial.X 0:Seeds))^k).coeff (Finsupp.single 0 m)
     = if k=m then a*(-1)^k else 0:=by
   have hneg:(MvPolynomial.C (-1:FX):Seeds)= -1:=
    (map_neg (MvPolynomial.C:FX →+* Seeds) 1).trans
     (congrArg Neg.neg (map_one (MvPolynomial.C:FX →+* Seeds)))
   have hn: -(MvPolynomial.X 0:Seeds)=MvPolynomial.C (-1:FX)*MvPolynomial.X 0:=
    (neg_one_mul (MvPolynomial.X 0:Seeds)).symm.trans
     (congrArg (fun z=>z*(MvPolynomial.X 0:Seeds)) hneg.symm)
   rw[hn,mul_pow, ←map_pow, ←mul_assoc, ←map_mul,MvPolynomial.coeff_C_mul,
    MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_monomial]
   by_cases hk:k=m
   · simp[hk]
   · have hs:Finsupp.single (0:Fin 2) k≠Finsupp.single 0 m:=by
      intro h
      exact hk (by simpa using DFunLike.congr_fun h 0)
     simp[hk,hs]
  intro ht
  have hz:=congrArg (fun f:Seeds=>f.coeff (Finsupp.single 0 (e 0))) ht
  rw[hexp] at hz
  simp only[MvPolynomial.coeff_sum,AddMonoidAlgebra.coeff_zero,hcoef] at hz
  rw[Finset.sum_eq_single e] at hz
  · have hz':F.coeff e*(-1:FX)^e 0=0:=by simpa using hz
    exact(mul_ne_zero (MvPolynomial.mem_support_iff.mp he)
     (pow_ne_zero (e 0) (neg_ne_zero.mpr one_ne_zero))) hz'
  · intro e' he' hne
    have hdiff:e' 0≠e 0:=by
     intro h0
     have h1:e' 1=e 1:=by
      have:=(Finset.mem_filter.mp he').2
      omega
     exact hne (Finsupp.ext (by intro i;fin_cases i<;>assumption))
    simp[hdiff]
  · exact fun h=>False.elim (h (Finset.mem_filter.mpr ⟨he,hde.symm⟩))
 apply le_natDegree_of_ne_zero
 have hr:lineRestriction F=(integralRestriction F).map (algebraMap Seeds SeedField):=
  (RingHom.congr_fun restriction_map F).symm
 rw[hr,coeff_map]
 exact fun h=>htop (IsFractionRing.injective Seeds SeedField (h.trans (map_zero _).symm))
end
end K1_14_2_3_1
end
end
section
namespace K1_14_2_2_2_6
noncomputable section
open K1_14 K1_14_2 K1_14_2_2
def seedParameters:SeedField →+* SectionField:=
 let indices:Fin 2→Fin 4:= ![0,2]
 let rename:Seeds →+* MvPolynomial (Fin 4) FX:=
  (MvPolynomial.rename indices).toRingHom
 let g:Seeds →+* SectionField:=
  (algebraMap (MvPolynomial (Fin 4) FX) SectionField).comp rename
 have hi:Function.Injective indices:=by
  intro i j h
  fin_cases i<;>fin_cases j<;>simp_all[indices]
 IsFractionRing.lift (K:=SeedField) (g:=g)
  ((IsFractionRing.injective (MvPolynomial (Fin 4) FX) SectionField).comp
   (MvPolynomial.rename_injective indices hi))
def mixedSeedRestriction(f:Seeds):Polynomial SectionField:=
 (K1_14_2_3_1.lineRestriction f).map seedParameters
end
end K1_14_2_2_2_6
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_2_6
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_3
def c1:Prop:=
 ∀I:Ideal Ambient,I.IsPrime→ ringKrullDim (CoordinateRing I)=2 →
  Module.Finite SectionField (OverMixed I) →
  ∀f:Seeds,f≠0→seedImage I=Ideal.span {f} →
   ∃e:(Polynomial SectionField ⧸ Ideal.span {mixedSeedRestriction f}) →ₐ[SectionField]
     OverMixed I,Function.Injective e
def c2:Prop:=
 ∀I:Ideal Ambient,I.IsPrime→ ringKrullDim (CoordinateRing I)=2 →
  (seedImage I).IsMaximal→Module.Finite SeedField (OverJets I) →
  (∃(z:K)(R:Polynomial K),OnJet I z R)→0<sectionDegree I 3
private abbrev seedIncl:Seeds →+* Ambient:=rootIncl.comp rootSeeds
private theorem seedImage_prime(I:Ideal Ambient)[I.IsPrime]:(seedImage I).IsPrime:=
 (inferInstance:I.IsPrime).comap seedIncl
private theorem eval_seed_rename{k:Type} [CommRing k](a b y v:k)
  (f:MvPolynomial (Fin 2) k):
  MvPolynomial.eval ![a,b,y,v]
   (MvPolynomial.rename (Fin.castLE (by decide:3≤4))
    (MvPolynomial.rename (Fin.castLE (by decide:2≤3)) f)) =
   MvPolynomial.eval ![a,b] f:=by
 let cast34:=Fin.castLE (by decide:3≤4)
 let cast23:=Fin.castLE (by decide:2≤3)
 rw[MvPolynomial.eval_rename,MvPolynomial.eval_rename]
 have he:(![a,b,y,v] ∘ cast34) ∘ cast23= ![a,b]:=by
  funext i
  fin_cases i<;>rfl
 rw[he]
private theorem seed_image_eval{I:Ideal Ambient}{z:K}{R:Polynomial K}
  (h:OnJet I z R):seedImage I≤RingHom.ker (graphEval z):=by
 intro f hf
 have hmem:seedIncl f∈I:=hf
 have he:jetMarkHom z R (seedIncl f)=graphEval z f:=
  eval_seed_rename (seedEmbedding z) (seedEmbedding z^p) (atX R) (atX R.derivative) f
 exact RingHom.mem_ker.mpr (he.symm.trans (RingHom.mem_ker.mp (h hmem)))
private abbrev SurfaceField(I:Ideal Ambient):=FractionRing (Ambient ⧸ I)
private def surfaceFractionMap(I:Ideal Ambient):Ambient →+* SurfaceField I:=by
 let q:Ambient →+* (Ambient ⧸ I):=Ideal.Quotient.mk I
 let ι:(Ambient ⧸ I) →+* SurfaceField I:=algebraMap _ _
 exact ι.comp q
private theorem seedImage_ne_bot(I:Ideal Ambient)[I.IsPrime]
  [Module.Finite SeedField (OverSeeds I)](hz:sectionDegree I 0=0):
  seedImage I≠ ⊥ := by
 intro hI
 let F:=SurfaceField I
 let π:=surfaceFractionMap I
 have hker:RingHom.ker π=I:=by
  change RingHom.ker ((algebraMap (Ambient ⧸ I) (SurfaceField I)).comp
   (Ideal.Quotient.mk I))=I
  rw[RingHom.ker_comp_of_injective _ (IsFractionRing.injective (Ambient ⧸ I) (SurfaceField I)),
   Ideal.mk_ker]
 have hseed:Function.Injective (π.comp seedIncl):=by
  rw[RingHom.injective_iff_ker_eq_bot, ←RingHom.comap_ker,hker]
  exact hI
 let ρ:SeedField →+* F:=IsFractionRing.lift hseed
 have hρ (f:Seeds):ρ (algebraMap Seeds SeedField f)=π (seedIncl f):=
  IsFractionRing.lift_algebraMap hseed f
 let e:FibreRing →+* F:=MvPolynomial.eval₂Hom ρ
  ![π (MvPolynomial.X 2),π (MvPolynomial.X 3)]
 have hcomp:e.comp mapGenericSeed=π:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,mapGenericSeed,MvPolynomial.eval₂Hom_C,e]
    have hC:seedIncl (MvPolynomial.C a)=MvPolynomial.C a:=by
     change MvPolynomial.rename _ (MvPolynomial.rename _ (MvPolynomial.C a))=_
     rw[MvPolynomial.rename_C,MvPolynomial.rename_C]
    rw[IsScalarTower.algebraMap_apply FX Seeds SeedField,MvPolynomial.algebraMap_eq]
    exact(hρ _).trans (congrArg π hC)
  · intro i
    fin_cases i
    · simpa[RingHom.comp_apply,e,mapGenericSeed,generic,seedIncl,rootSeeds,rootIncl]
       using hρ (MvPolynomial.X 0)
    · simpa[RingHom.comp_apply,e,mapGenericSeed,generic,seedIncl,rootSeeds,rootIncl]
       using hρ (MvPolynomial.X 1)
    · simp[e,mapGenericSeed];rfl
    · simp[e,mapGenericSeed];rfl
 have hmap:I.map mapGenericSeed≤RingHom.ker e:=by
  rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,hcomp,hker]
 have htop:I.map mapGenericSeed= ⊤ :=
  Ideal.Quotient.subsingleton_iff.mp
   ((Module.finrank_eq_zero_iff_of_free SeedField (OverSeeds I)).mp hz)
 exact RingHom.ker_ne_top e (top_unique (htop ▸ hmap))
private theorem seedImage_principal(I:Ideal Ambient)[I.IsPrime]
  (hn:seedImage I≠ ⊥)(hm:¬ (seedImage I).IsMaximal):
  ∃f:Seeds,f≠0∧seedImage I=Ideal.span {f}:=by
 let P:=seedImage I
 let:P.IsPrime:=seedImage_prime I
 have hlo:1≤P.height:=by
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hn)
 obtain⟨M,hM,hPM⟩:=P.exists_le_maximal (Ideal.IsPrime.ne_top ‹P.IsPrime›)
 let:M.IsPrime:=hM.isPrime
 have hlt:P<M:=lt_of_le_of_ne hPM fun h=>by
  have he:seedImage I=M:=h
  exact hm (he.symm ▸ hM)
 have hdim:ringKrullDim Seeds=2:=by
  rw[MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  norm_num[Nat.card_eq_fintype_card]
 have hMheight:M.height≤2:=by
  have h:=Ideal.height_le_ringKrullDim_of_isPrime (I:=M)
  rw[hdim] at h
  exact WithBot.coe_le_coe.mp h
 have hle:P.height≤1:=
  (ENat.add_le_add_iff_right (by simp:(1:ℕ∞)≠ ⊤)).mp
   ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hMheight)
 have:UniqueFactorizationMonoid FX:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 have:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 obtain⟨f,hmem,hf⟩:=Ideal.IsPrime.exists_mem_prime_of_ne_bot (seedImage_prime I) hn
 exact⟨f,hf.ne_zero,Ideal.eq_span_singleton_of_height_eq_one (hle.antisymm hlo) hmem hf⟩
private theorem same_seed{I:Ideal Ambient}(hI:(seedImage I).IsMaximal)
  {z w:K}{R S:Polynomial K}(hz:OnJet I z R)(hw:OnJet I w S):
  (seedEmbedding z,seedEmbedding z^p)=(seedEmbedding w,seedEmbedding w^p):=by
 have hker:=hI.eq_of_le (RingHom.ker_ne_top (graphEval z)) (seed_image_eval hz)
 have hx:(MvPolynomial.X 0-MvPolynomial.C (seedEmbedding z):Seeds)∈seedImage I:=by
  rw[hker]
  apply RingHom.mem_ker.mpr
  simp[graphEval]
 have he:=RingHom.mem_ker.mp (seed_image_eval hw hx)
 have he':seedEmbedding w=seedEmbedding z:=by
  simpa[graphEval,sub_eq_zero] using he
 rw[he']
theorem of_children(h1:c1)(h2:c2):K1_14_2_2_2.c6:=by
 classical
 intro I hI hdim hfinite hz
 let:I.IsPrime:=hI
 let:Module.Finite SeedField (OverSeeds I):=hfinite.seeds
 let:Module.Finite SectionField (OverMixed I):=hfinite.mixed
 by_cases hm:(seedImage I).IsMaximal
 · by_cases hmark:∃(z:K) (R:Polynomial K),OnJet I z R
   · obtain⟨z,R,hon⟩:=hmark
     refine⟨⟨1,one_ne_zero,{(seedEmbedding z,seedEmbedding z^p)}⟩,by simp,
      ?_, ?_⟩
     · simp only[Finset.card_singleton]
       exact Nat.succ_le_of_lt (h2 I hI hdim hm hfinite.jets ⟨z,R,hon⟩)
     · intro w S hw
       exact Or.inr (Finset.mem_singleton.mpr (same_seed hm hw hon))
   · exact⟨⟨1,one_ne_zero, ∅⟩,by simp,by simp,fun w S hw=>(hmark ⟨w,S,hw⟩).elim⟩
 · obtain⟨f,hf,hgen⟩:=seedImage_principal I (seedImage_ne_bot I hz) hm
   obtain⟨e,he⟩:=h1 I hI hdim hfinite.mixed f hf hgen
   have hdegree:(mixedSeedRestriction f).natDegree=f.totalDegree:=by
    rw[mixedSeedRestriction,Polynomial.natDegree_map_eq_of_injective seedParameters.injective,
     K1_14_2_3_1.totalDegree_lineRestriction]
   have hbound:=LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) he
   rw[finrank_quotient_span_eq_natDegree,hdegree] at hbound
   refine⟨⟨f,hf, ∅⟩,hbound,by simp, ?_⟩
   intro z R hon
   have hmem:f∈seedImage I:=by
    rw[hgen]
    exact Ideal.subset_span (Set.mem_singleton f)
   exact Or.inl (RingHom.mem_ker.mp (seed_image_eval hon hmem))
end
end K1_14_2_2_2_6
end
section
set_option maxHeartbeats 1000000
section
namespace K1_14_2_3_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3
open scoped Polynomial
abbrev Raw(n:ℕ):=MvPolynomial (Fin n) FX
abbrev Over(n:ℕ):=MvPolynomial (Fin n) SeedField
local instance (n:ℕ) (I:Ideal (Raw n)):CommRing (Polynomial (CoordinateRing I)):=
 @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
abbrev sectionIdeal{n:ℕ} (I:Ideal (Raw n)) (i j:Fin n):Ideal (Over n):=
 I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {seedLine i j}
abbrev Slice{n:ℕ} (I:Ideal (Raw n)) (i j:Fin n):=Over n ⧸ sectionIdeal I i j
abbrev coord{n:ℕ} (I:Ideal (Raw n)) (k:Fin n):CoordinateRing I:=
 Ideal.Quotient.mk I (MvPolynomial.X k)
def parameterMap{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):
  Seeds →+* (Polynomial (CoordinateRing I)):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX (CoordinateRing I)))
  ![Polynomial.X,Polynomial.C (coord I i)+Polynomial.X*Polynomial.C (coord I j)]
def toSlice{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):CoordinateRing I →+* Slice I i j:=
 Ideal.quotientMap (sectionIdeal I i j) (MvPolynomial.map (algebraMap FX SeedField))
  (Ideal.map_le_iff_le_comap.mp le_sup_left)
def slopeToSlice{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):
  (Polynomial (CoordinateRing I)) →+* Slice I i j:=
 Polynomial.eval₂RingHom (toSlice I i j) (algebraMap SeedField (Slice I i j) (generic 0))
theorem sliceLine{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):
  toSlice I i j (coord I i) +
   algebraMap SeedField (Slice I i j) (generic 0)*toSlice I i j (coord I j) =
   algebraMap SeedField (Slice I i j) (generic 1):=by
 have h:Ideal.Quotient.mk (sectionIdeal I i j) (seedLine i j)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr
   ((show Ideal.span {seedLine i j}≤ sectionIdeal I i j from le_sup_right)
    (Ideal.mem_span_singleton_self _))
 apply sub_eq_zero.mp
 simpa only[seedLine,map_sub,map_add,map_mul, ←MvPolynomial.algebraMap_eq,
  Ideal.Quotient.mk_algebraMap,toSlice,coord,Ideal.quotientMap_mk,MvPolynomial.map_X] using h
theorem parameter_commutes{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):
  (slopeToSlice I i j).comp (parameterMap I i j) =
   (algebraMap SeedField (Slice I i j)).comp (algebraMap Seeds SeedField):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[parameterMap,slopeToSlice,RingHom.comp_apply,toSlice,MvPolynomial.algebraMap_eq]
   rfl
 · intro k
   fin_cases k
   · simp[parameterMap,slopeToSlice,RingHom.comp_apply,generic]
   · have h:=sliceLine I i j
     rw[mul_comm (algebraMap SeedField (Slice I i j) (generic 0)) (toSlice I i j (coord I j))] at h
     simpa[parameterMap,slopeToSlice,RingHom.comp_apply,generic] using h
theorem parameter_injective{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [Nontrivial (Slice I i j)]:Function.Injective (parameterMap I i j):=by
 have h:=(RingHom.injective (algebraMap SeedField (Slice I i j))).comp
  (IsFractionRing.injective Seeds SeedField)
 have hf:Function.Injective ((slopeToSlice I i j).comp (parameterMap I i j)):=by
  rw[parameter_commutes]
  exact h
 exact Function.Injective.of_comp (f:=slopeToSlice I i j) (by rwa[←RingHom.coe_comp])
private abbrev FunctionField{n:ℕ}(I:Ideal (Raw n)):=
 FractionRing ((Polynomial (CoordinateRing I)))
private def coefficientToFrac{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)[I.IsPrime]
  [Nontrivial (Slice I i j)]:SeedField →+* FunctionField I:=
 IsFractionRing.lift (K:=SeedField)
  (g:=(algebraMap (Polynomial (CoordinateRing I)) (FunctionField I)).comp (parameterMap I i j))
  ((IsFractionRing.injective (Polynomial (CoordinateRing I)) (FunctionField I)).comp
   (parameter_injective I i j))
private theorem coefficientToFrac_base{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)](d:Seeds):
  coefficientToFrac I i j (algebraMap Seeds SeedField d) =
   algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) (parameterMap I i j d):=
 IsFractionRing.lift_algebraMap _ d
private theorem coefficientToFrac_generic{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)](k:Fin 2):
  coefficientToFrac I i j (generic k) =
   algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) (parameterMap I i j (MvPolynomial.X k)):=
 coefficientToFrac_base I i j _
private def polynomialToFrac{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:Over n →+* FunctionField I:=
 MvPolynomial.eval₂Hom (coefficientToFrac I i j)
  (fun k=>algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) (Polynomial.C (coord I k)))
private theorem originalToFrac{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:
  (polynomialToFrac I i j).comp (MvPolynomial.map (algebraMap FX SeedField)) =
   ((algebraMap (Polynomial (CoordinateRing I)) (FunctionField I)).comp Polynomial.C).comp
    (Ideal.Quotient.mk I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,MvPolynomial.map_C,polynomialToFrac,MvPolynomial.eval₂Hom_C]
   have ha:algebraMap FX SeedField a=algebraMap Seeds SeedField (MvPolynomial.C a):=rfl
   rw[ha,coefficientToFrac_base]
   simp only[parameterMap,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
   rfl
 · intro k
   simp[polynomialToFrac,RingHom.comp_apply]
private theorem map_seedLine{n:ℕ}{B:Type} [CommRing B](f:Over n →+* B)
  (i j:Fin n):f (seedLine i j) =
   f (MvPolynomial.X i)+f (MvPolynomial.C (generic 0))*f (MvPolynomial.X j) -
    f (MvPolynomial.C (generic 1)):=by
 simp only[seedLine,map_sub,map_add,map_mul]
private theorem map_affine_relation{A B:Type} [CommRing A][CommRing B](f:A →+* B)
  (a b s:A):f a+f s*f b-f (a+s*b)=0:=by
 rw[f.map_add,f.map_mul,sub_self]
set_option maxHeartbeats 1500000 in
private def sliceToFrac{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:Slice I i j →+* FunctionField I:=
 Ideal.Quotient.lift (sectionIdeal I i j) (polynomialToFrac I i j) <| by
  change sectionIdeal I i j≤RingHom.ker (polynomialToFrac I i j)
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro x hx
    change ((polynomialToFrac I i j).comp (MvPolynomial.map (algebraMap FX SeedField))) x=0
    rw[originalToFrac]
    simp[Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  · intro x hx
    obtain rfl:=Set.mem_singleton_iff.mp hx
    apply RingHom.mem_ker.mpr
    let f:=polynomialToFrac I i j
    let m:(Polynomial (CoordinateRing I)) →+* FunctionField I:=
     algebraMap (Polynomial (CoordinateRing I)) (FunctionField I)
    have hX (k:Fin n):f (MvPolynomial.X k)=m (Polynomial.C (coord I k)):=
     MvPolynomial.eval₂Hom_X' (coefficientToFrac I i j)
      (fun k=>m (Polynomial.C (coord I k))) k
    have hC (k:Fin 2):f (MvPolynomial.C (generic k)) =
      m (parameterMap I i j (MvPolynomial.X k)):=
     (MvPolynomial.eval₂Hom_C (coefficientToFrac I i j)
      (fun k=>m (Polynomial.C (coord I k))) (generic k)).trans
       (coefficientToFrac_generic I i j k)
    have hs:parameterMap I i j (MvPolynomial.X 0)=Polynomial.X:=by
     simp only[parameterMap,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero]
    have ht:parameterMap I i j (MvPolynomial.X 1) =
      Polynomial.C (coord I i)+Polynomial.X*Polynomial.C (coord I j):=by
     simp only[parameterMap,MvPolynomial.eval₂Hom_X',Matrix.cons_val_one,Matrix.cons_val_zero]
    have h:=map_seedLine f i j
    rw[hX i,hX j,hC 0,hC 1,hs,ht] at h
    exact h.trans (map_affine_relation m _ _ _)
private theorem sliceToFrac_slope{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:
  (sliceToFrac I i j).comp (slopeToSlice I i j) =
   algebraMap (Polynomial (CoordinateRing I)) (FunctionField I):=by
 apply Polynomial.ringHom_ext
 · intro a
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
   simpa[sliceToFrac,slopeToSlice,toSlice,RingHom.comp_apply] using
    RingHom.congr_fun (originalToFrac I i j) a
 · simp only[RingHom.comp_apply,slopeToSlice,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
   change sliceToFrac I i j (Ideal.Quotient.mk (sectionIdeal I i j) (MvPolynomial.C (generic 0)))=_
   simp only[sliceToFrac,Ideal.Quotient.lift_mk,polynomialToFrac,MvPolynomial.eval₂Hom_C,
    coefficientToFrac_generic,parameterMap,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero]
theorem slope_injective{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:Function.Injective (slopeToSlice I i j):=by
 have hf:Function.Injective ((sliceToFrac I i j).comp (slopeToSlice I i j)):=by
  rw[sliceToFrac_slope]
  exact IsFractionRing.injective (Polynomial (CoordinateRing I)) (FunctionField I)
 exact Function.Injective.of_comp hf
private theorem clear_denominator{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  (x:Slice I i j):
  ∃(q:(Polynomial (CoordinateRing I))) (d:Seeds),d≠0 ∧
   x*algebraMap SeedField (Slice I i j) (algebraMap Seeds SeedField d) =
    slopeToSlice I i j q:=by
 let:Algebra (MvPolynomial (Fin n) Seeds) (Over n):=MvPolynomial.algebraMvPolynomial
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨⟨g,m⟩,hgm⟩:=IsLocalization.surj
  (M:=(nonZeroDivisors Seeds).map (MvPolynomial.C (σ:=Fin n))) f
 obtain⟨d,hd,hdm⟩:=m.property
 let lift:MvPolynomial (Fin n) Seeds →+* (Polynomial (CoordinateRing I)):=
  MvPolynomial.eval₂Hom (parameterMap I i j) (fun k=>Polynomial.C (coord I k))
 have hcomp:(slopeToSlice I i j).comp lift =
   (Ideal.Quotient.mk (sectionIdeal I i j)).comp
    (MvPolynomial.map (algebraMap Seeds SeedField)):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lift,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
    rw[←MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap]
    exact RingHom.congr_fun (parameter_commutes I i j) a
  · intro k
    simp[lift,slopeToSlice,toSlice,RingHom.comp_apply]
 refine⟨lift g,d,mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
 have hgm':f*MvPolynomial.C (algebraMap Seeds SeedField d) =
   MvPolynomial.map (algebraMap Seeds SeedField) g:=by
  simpa only[MvPolynomial.algebraMap_def, ←hdm,MvPolynomial.map_C] using hgm
 calc
  _=Ideal.Quotient.mk (sectionIdeal I i j) (f*MvPolynomial.C (algebraMap Seeds SeedField d)):=
   (map_mul _ _ _).symm
  _=_:=(congrArg (Ideal.Quotient.mk (sectionIdeal I i j)) hgm').trans
   (RingHom.congr_fun hcomp g).symm
abbrev PlaneSlice(P:Ideal Seeds):=Slice P 0 1
private abbrev seedIncl:=rootIncl.comp rootSeeds
private abbrev seedInclOver:Over 2 →ₐ[SeedField] Over 4:=
 MvPolynomial.rename (Fin.castLE (by decide:2≤4))
theorem seedImage_prime(I:Ideal Ambient)[I.IsPrime]:(seedImage I).IsPrime:=
 (inferInstance:I.IsPrime).comap seedIncl
private def seedToJet(I:Ideal Ambient):CoordinateRing (seedImage I) →+* CoordinateRing I:=
 Ideal.quotientMap I seedIncl le_rfl
private theorem seedToJet_injective(I:Ideal Ambient):Function.Injective (seedToJet I):=
 Ideal.quotientMap_injective
theorem plane_parameter_injective(I:Ideal Ambient)[Nontrivial (JetSeedSection I)]:
  Function.Injective (parameterMap (seedImage I) 0 1):=by
 have h:(Polynomial.mapRingHom (seedToJet I)).comp (parameterMap (seedImage I) 0 1) =
   parameterMap I 0 1:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,parameterMap,MvPolynomial.eval₂Hom_C,
     Polynomial.coe_mapRingHom,Polynomial.map_C,seedToJet]
    change Polynomial.C ((Ideal.Quotient.mk I)
     (seedIncl (MvPolynomial.C a)))=Polynomial.C (algebraMap FX (CoordinateRing I) a)
    rw[show seedIncl (MvPolynomial.C a)=MvPolynomial.C a by simp[rootIncl,rootSeeds]]
    rfl
  · intro k
    fin_cases k
    · simp[parameterMap]
    · simp[parameterMap,seedToJet,rootIncl,rootSeeds,coord,RingHom.comp_apply]
 have hinj:Function.Injective ((Polynomial.mapRingHom (seedToJet I)).comp
   (parameterMap (seedImage I) 0 1)):=by
  rw[h]
  exact parameter_injective I 0 1
 exact Function.Injective.of_comp (f:=Polynomial.mapRingHom (seedToJet I)) (by rwa[←RingHom.coe_comp])
private theorem seedIncl_square:
  (seedInclOver.toRingHom).comp (MvPolynomial.map (algebraMap FX SeedField)) =
   (MvPolynomial.map (algebraMap FX SeedField)).comp seedIncl:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[rootIncl,rootSeeds,RingHom.comp_apply]
 · intro k
   simp[rootIncl,rootSeeds,RingHom.comp_apply]
private theorem seedLine_map:seedInclOver (seedLine 0 1)=seedLine 0 1:=by
 simp[seedLine]
private theorem plane_le(I:Ideal Ambient):
  sectionIdeal (seedImage I) 0 1≤(sectionIdeal I 0 1).comap seedInclOver:=by
 refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
 · intro p hp
   change (seedInclOver.toRingHom.comp (MvPolynomial.map (algebraMap FX SeedField))) p ∈
    sectionIdeal I 0 1
   rw[seedIncl_square]
   exact(show I.map (MvPolynomial.map (algebraMap FX SeedField)) ≤
    sectionIdeal I 0 1 from le_sup_left) (Ideal.mem_map_of_mem _ hp)
 · intro p hp
   obtain rfl:=Set.mem_singleton_iff.mp hp
   change seedInclOver (seedLine 0 1)∈sectionIdeal I 0 1
   rw[seedLine_map]
   exact(show Ideal.span {seedLine 0 1}≤ sectionIdeal I 0 1 from le_sup_right)
    (Ideal.mem_span_singleton_self _)
def planeToJet(I:Ideal Ambient):PlaneSlice (seedImage I) →ₐ[SeedField] JetSeedSection I:=
 Ideal.quotientMapₐ (sectionIdeal I 0 1) seedInclOver (plane_le I)
private theorem plane_slope_commutes(I:Ideal Ambient):
  (planeToJet I).toRingHom.comp (slopeToSlice (seedImage I) 0 1) =
   (slopeToSlice I 0 1).comp (Polynomial.mapRingHom (seedToJet I)):=by
 apply Polynomial.ringHom_ext
 · intro a
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
   change planeToJet I (slopeToSlice (seedImage I) 0 1
     (Polynomial.C (Ideal.Quotient.mk (seedImage I) a))) =
    slopeToSlice I 0 1 (Polynomial.map (seedToJet I)
     (Polynomial.C (Ideal.Quotient.mk (seedImage I) a)))
   simp only[slopeToSlice,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    Polynomial.map_C,toSlice,seedToJet,Ideal.quotientMap_mk,
    planeToJet,Ideal.quotient_map_mkₐ,Ideal.Quotient.mkₐ_eq_mk]
   have h:=RingHom.congr_fun seedIncl_square a
   change seedInclOver (MvPolynomial.map (algebraMap FX SeedField) a) =
    MvPolynomial.map (algebraMap FX SeedField) (seedIncl a) at h
   exact congrArg (Ideal.Quotient.mk (sectionIdeal I 0 1)) h
 · simp[slopeToSlice,RingHom.comp_apply]
theorem planeToJet_injective(I:Ideal Ambient)[I.IsPrime][Nontrivial (JetSeedSection I)]:
  Function.Injective (planeToJet I):=by
 apply(injective_iff_map_eq_zero (planeToJet I)).mpr
 intro x hx
 obtain⟨q,d,hd,hq⟩:=clear_denominator (seedImage I) 0 1 x
 have hq':=congrArg (planeToJet I) hq
 rw[map_mul,hx,zero_mul] at hq'
 have hzero:slopeToSlice I 0 1 (Polynomial.map (seedToJet I) q)=0:=by
  exact(RingHom.congr_fun (plane_slope_commutes I) q).symm.trans hq'.symm
 have hq0:q=0:=(Polynomial.map_eq_zero_iff (seedToJet_injective I)).mp
  ((injective_iff_map_eq_zero _).mp (slope_injective I 0 1) _ hzero)
 rw[hq0,map_zero] at hq
 have hd':algebraMap Seeds SeedField d≠0:=
  fun h=>hd (IsFractionRing.injective Seeds SeedField (h.trans (map_zero _).symm))
 exact((isUnit_iff_ne_zero.mpr hd').map (algebraMap SeedField (PlaneSlice (seedImage I)))).mul_right_cancel
  (hq.trans (zero_mul _).symm)
end
end K1_14_2_3_1
end
section
set_option linter.style.haveILetI false
namespace K1_14_2_2_2_6_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_3 Polynomial Algebra AlgebraicIndependent
open scoped Polynomial
abbrev Surface(I:Ideal Ambient):=CoordinateRing I
abbrev Image(I:Ideal Ambient):=CoordinateRing (seedImage I)
abbrev coord(I:Ideal Ambient) (i:Fin 4):Surface I:=
 Ideal.Quotient.mk I (MvPolynomial.X i)
abbrev seedIncl:Seeds →+* Ambient:=rootIncl.comp rootSeeds
def imageToSurface(I:Ideal Ambient):Image I →+* Surface I:=
 Ideal.quotientMap I seedIncl le_rfl
theorem imageToSurface_injective(I:Ideal Ambient):
  Function.Injective (imageToSurface I):=
 Ideal.quotientMap_injective
private theorem finiteType_dimension(k R:Type)[Field k][CommRing R][IsDomain R]
  [Algebra k R][Algebra.FiniteType k R]:
  ∃n:ℕ,ringKrullDim R=n∧trdeg k R=n:=by
 obtain⟨n,g,hg,hint⟩:=exists_integral_inj_algHom_of_fg k R
 let N:=MvPolynomial (Fin n) k
 letI:Algebra N R:=g.toRingHom.toAlgebra
 letI:IsScalarTower k N R:=IsScalarTower.of_algebraMap_eq fun a=>(g.commutes a).symm
 letI:FaithfulSMul N R:=(faithfulSMul_iff_algebraMap_injective N R).mpr hg
 letI:Algebra.IsIntegral N R:=⟨hint⟩
 let h:=PrimeSpectrum.comap (algebraMap N R)
 have hmono:StrictMono h:=by
  intro a b hab
  letI:a.asIdeal.IsPrime:=a.2
  exact Ideal.IsIntegral.under_lt_under (R:=N) hab
 have hsurj:Function.Surjective h:=Algebra.IsIntegral.comap_surjective N R
 have hdim:ringKrullDim R=ringKrullDim N:=by
  refine(Order.krullDim_le_of_strictMono h hmono).antisymm ?_
  rw[Order.krullDim_eq_iSup_length,Order.krullDim_eq_iSup_length]
  apply WithBot.coe_le_coe.mpr
  apply iSup_le
  intro l
  obtain⟨P,hP⟩:=hsurj l.head
  letI:P.asIdeal.IsPrime:=P.2
  letI:P.asIdeal.LiesOver l.head.asIdeal:=⟨(congrArg PrimeSpectrum.asIdeal hP).symm⟩
  obtain⟨L,hL,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  exact hL ▸ le_iSup (fun L:LTSeries (PrimeSpectrum R)=>(L.length:ℕ∞)) L
 refine⟨n, ?_, ?_⟩
 · rw[hdim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card,Fintype.card_fin]
 · have halg:Algebra.IsAlgebraic N R:=
    ⟨fun x=>(show IsIntegral N x from hint x).isAlgebraic⟩
   have hzero:trdeg N R=0:= @trdeg_eq_zero N R _ _ _ halg
   have hN:trdeg k N=n:=by
    dsimp only[N]
    simp[MvPolynomial.trdeg_of_isDomain]
   calc
    trdeg k R=trdeg k N+trdeg N R:=(trdeg_add_eq k N (A:=R)).symm
    _=n:=by rw[hN,hzero,add_zero]
private theorem algebraic_polynomial_eval{k B A:Type} [CommRing k][CommRing B]
  [IsDomain B][CommRing A][Algebra B A]{n:ℕ}(q:MvPolynomial (Fin n) k →+* A)
  (hC:∀a,IsAlgebraic B (q (MvPolynomial.C a)))
  (hX:∀i,IsAlgebraic B (q (MvPolynomial.X i)))
  (p:MvPolynomial (Fin n) k):IsAlgebraic B (q p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>exact hC a
 | add p r hp hr=>
  rw[map_add]
  exact hp.add hr
 | mul_X p i hp=>
  rw[map_mul]
  exact hp.mul (hX i)
@[instance_reducible] local instance (priority:=high) surfaceCommRing (I:Ideal Ambient):
  CommRing (Surface I):=Ideal.Quotient.commRing I
@[instance_reducible] local instance (priority:=high) imageCommRing (I:Ideal Ambient):
  CommRing (Image I):=Ideal.Quotient.commRing (seedImage I)
private theorem relative_not_algebraic(I:Ideal Ambient)[I.IsPrime]
  (hdim:ringKrullDim (Surface I)=2)(f:Seeds)(hf:f≠0)
  (hgen:seedImage I=Ideal.span {f}):
  letI:Algebra (Image I) (Surface I):=
   RingHom.toAlgebra (R:=Image I) (S:=Surface I) (imageToSurface I)
  ¬ (IsAlgebraic (Image I) (coord I 2)∧IsAlgebraic (Image I) (coord I 3)):=by
 let B:=Image I
 let A:=Surface I
 letI:(seedImage I).IsPrime:=
  (inferInstance:I.IsPrime).comap seedIncl
 letI:Algebra B A:=RingHom.toAlgebra (R:=B) (S:=A) (imageToSurface I)
 letI:FaithfulSMul B A:=
  (faithfulSMul_iff_algebraMap_injective B A).mpr (imageToSurface_injective I)
 letI:IsScalarTower FX B A:=IsScalarTower.of_algebraMap_eq (S:=B) (A:=A) fun a=>by
  change Ideal.Quotient.mk I (MvPolynomial.C a) =
   Ideal.Quotient.mk I (seedIncl (MvPolynomial.C a))
  simp[rootIncl,rootSeeds]
 intro ⟨hy,hv⟩
 have hseed (i:Fin 2):IsAlgebraic B (coord I (Fin.castLE (by decide:2≤4) i)):=by
  convert isAlgebraic_algebraMap (A:=A) (Ideal.Quotient.mk (seedImage I) (MvPolynomial.X i)) using 1
  change coord I _=imageToSurface I (Ideal.Quotient.mk (seedImage I) (MvPolynomial.X i))
  simp[coord,imageToSurface,rootIncl,rootSeeds,RingHom.comp_apply]
 have hcoord (i:Fin 4):IsAlgebraic B (coord I i):=by
  fin_cases i
  · exact hseed 0
  · exact hseed 1
  · exact hy
  · exact hv
 have hC (a:FX):IsAlgebraic B (Ideal.Quotient.mk I (MvPolynomial.C a)):=by
  change IsAlgebraic B (algebraMap FX A a)
  rw[IsScalarTower.algebraMap_apply FX B A]
  exact isAlgebraic_algebraMap _
 letI:Algebra.IsAlgebraic B A:=⟨fun z=>by
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
  exact algebraic_polynomial_eval (B:=B) (A:=A) (Ideal.Quotient.mk I) hC hcoord p⟩
 obtain⟨n,hn,hnt⟩:=finiteType_dimension FX B
 obtain⟨m,hm,hmt⟩:=finiteType_dimension FX A
 have htrdeg:=trdeg_add_eq FX B (A:=A)
 rw[trdeg_eq_zero (R:=B) (A:=A),add_zero,hnt,hmt] at htrdeg
 have hnm:n=m:=by exact_mod_cast htrdeg
 have hBA:ringKrullDim B=ringKrullDim A:=by rw[hn,hm,hnm]
 have hle:=ringKrullDim_quotient_succ_le_of_nonZeroDivisor
  (mem_nonZeroDivisors_of_ne_zero hf)
 change ringKrullDim (CoordinateRing (Ideal.span {f}))+1≤ringKrullDim Seeds at hle
 rw[←hgen,hBA,hdim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
  ringKrullDim_eq_zero_of_field] at hle
 norm_num[Nat.card_eq_fintype_card] at hle
def lineEval{B A:Type} [CommRing B][CommRing A](i:B →+* A)(y v:A):
  (Polynomial (Polynomial B)) →+* (Polynomial A):=
 Polynomial.eval₂RingHom (Polynomial.mapRingHom i) (Polynomial.C y+Polynomial.X*Polynomial.C v)
private theorem lineEval_injective{B A:Type} [CommRing B][IsDomain B][Infinite B]
  [CommRing A][Algebra B A](y v:A)
  (h:¬ (IsAlgebraic B y∧IsAlgebraic B v)):
  Function.Injective (lineEval (algebraMap B A) y v):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro p hp
 by_contra hp0
 have hex:∃j,p.coeff j≠0:=by
  by_contra! h
  exact hp0 (Polynomial.ext fun j=>(h j).trans (Polynomial.coeff_zero _).symm)
 obtain⟨j,hj⟩:=hex
 let bad:={c:B | (p.coeff j).IsRoot c}
 have hbad:bad.Finite:=Polynomial.finite_setOfPred_isRoot hj
 obtain⟨c,hc⟩:=hbad.exists_notMem
 obtain⟨d,hd⟩:=(hbad.insert c).exists_notMem
 have hdc:d≠c:=fun e=>hd (e ▸ Set.mem_insert c bad)
 have hd':d∉bad:=fun hb=>hd (Set.mem_insert_of_mem _ hb)
 have alg (b:B) (hb:b∉bad):IsAlgebraic B (y+b•v):=by
  let q:=p.map (Polynomial.evalRingHom b)
  refine⟨q, ?_, ?_⟩
  · intro hz
    apply hb
    change (p.coeff j).eval b=0
    have h:=congrArg (fun z:(Polynomial B)=>z.coeff j) hz
    change (p.map (Polynomial.evalRingHom b)).coeff j=(0:(Polynomial B)).coeff j at h
    rw[Polynomial.coeff_map,Polynomial.coeff_zero] at h
    exact h
  · let E:=Polynomial.evalRingHom (algebraMap B A b)
    have hcoeff:E.comp (Polynomial.mapRingHom (algebraMap B A)) =
      (algebraMap B A).comp (Polynomial.evalRingHom b):=by
     apply Polynomial.ringHom_ext
     · intro a
       simp[E,RingHom.comp_apply]
     · simp[E,RingHom.comp_apply]
    have hs:E (Polynomial.C y+Polynomial.X*Polynomial.C v)=y+b•v:=by
     change (Polynomial.C y+Polynomial.X*Polynomial.C v).eval
      (algebraMap B A b)=y+b•v
     rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C,Polynomial.eval_C,Algebra.smul_def]
    have H:=congrArg E hp
    change E (p.eval₂ (Polynomial.mapRingHom (algebraMap B A))
     (Polynomial.C y+Polynomial.X*Polynomial.C v))=E 0 at H
    rw[Polynomial.hom_eval₂,hcoeff,hs,map_zero] at H
    rwa[Polynomial.aeval_def,Polynomial.eval₂_map]
 have hvscaled:=(alg d hd').sub (alg c hc)
 have he:(y+d•v)-(y+c•v)=(d-c)•v:=by
  rw[sub_smul]
  abel
 rw[he] at hvscaled
 have hv:=hvscaled.of_smul (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hdc))
 have hy:=(alg c hc).sub (hv.smul c)
 rw[add_sub_cancel_right] at hy
 exact h ⟨hy,hv⟩
theorem jetEval_injective(I:Ideal Ambient)[I.IsPrime]
  (hdim:ringKrullDim (Surface I)=2)(f:Seeds)(hf:f≠0)
  (hgen:seedImage I=Ideal.span {f}):
  Function.Injective (lineEval (B:=Image I) (A:=Surface I) (imageToSurface I) (coord I 2) (coord I 3)):=by
 letI:(seedImage I).IsPrime:=
  (inferInstance:I.IsPrime).comap seedIncl
 letI:Algebra (Image I) (Surface I):=
   RingHom.toAlgebra (R:=Image I) (S:=Surface I) (imageToSurface I)
 letI:Infinite FX:=Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) FX)
 letI:Infinite (Image I):=Infinite.of_injective _ (algebraMap FX (Image I)).injective
 exact lineEval_injective _ _ (relative_not_algebraic I hdim f hf hgen)
end
end K1_14_2_2_2_6_1
end
section
namespace K1_14_2_3_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3 Polynomial
open scoped Polynomial BigOperators
private theorem elimination_line:eliminate (seedLine 0 1)=0:=by
 simp[eliminate,lineValues,seedLine,Polynomial.algebraMap_eq]
private def reconstruct(P:Ideal Seeds):(Polynomial SeedField) →ₐ[SeedField] PlaneSlice P:=
 aeval (Ideal.Quotient.mk (sectionIdeal P 0 1) (MvPolynomial.X 1))
private theorem elimination_reconstruct(P:Ideal Seeds):
  (reconstruct P).comp eliminate=Ideal.Quotient.mkₐ SeedField (sectionIdeal P 0 1):=by
 apply MvPolynomial.algHom_ext
 intro i
 fin_cases i
 · have h:=sliceLine P 0 1
   simp only[toSlice,coord,Ideal.quotientMap_mk,MvPolynomial.map_X] at h
   simpa[eliminate,lineValues,reconstruct,sub_eq_iff_eq_add] using h.symm
 · simp[eliminate,lineValues,reconstruct]
def lineQuotientEquiv(P:Ideal Seeds):
  PlaneSlice P ≃ₐ[SeedField] ((Polynomial SeedField) ⧸ P.map lineRestriction):=by
 let A:=Ideal.Quotient.mkₐ SeedField (sectionIdeal P 0 1)
 let B:=Ideal.Quotient.mkₐ SeedField (P.map lineRestriction)
 let f:=B.comp eliminate
 let g:=reconstruct P
 have hf:sectionIdeal P 0 1≤RingHom.ker f.toRingHom:=by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem lineRestriction hp)
  · intro p hp
    obtain rfl:=Set.mem_singleton_iff.mp hp
    exact show B (eliminate (seedLine 0 1))=0 by rw[elimination_line,map_zero]
 have hg:P.map lineRestriction≤RingHom.ker g.toRingHom:=by
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  have h:=DFunLike.congr_fun (elimination_reconstruct P)
   (MvPolynomial.map (algebraMap FX SeedField) p)
  refine(show g (lineRestriction p)=A _ from h).trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
   ((show P.map _≤ sectionIdeal P 0 1 from le_sup_left) (Ideal.mem_map_of_mem _ hp))
 let f':=Ideal.Quotient.liftₐ (sectionIdeal P 0 1) f (fun _ hx=>hf hx)
 let g':=Ideal.Quotient.liftₐ (P.map lineRestriction) g (fun _ hx=>hg hx)
 refine AlgEquiv.ofAlgHom f' g' ?_ ?_
 · apply AlgHom.ext
   intro z
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
   have hfg:f'.comp g=B:=by
    apply Polynomial.algHom_ext
    simp[f',f,g,reconstruct,eliminate,lineValues,Ideal.Quotient.liftₐ_apply]
   exact DFunLike.congr_fun hfg p
 · apply AlgHom.ext
   intro z
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
   change g' (f' (Ideal.Quotient.mk (sectionIdeal P 0 1) p)) =
    Ideal.Quotient.mk (sectionIdeal P 0 1) p
   rw[show f' (Ideal.Quotient.mk (sectionIdeal P 0 1) p)=B (eliminate p) by rfl]
   change (reconstruct P) (eliminate p)=Ideal.Quotient.mk (sectionIdeal P 0 1) p
   exact DFunLike.congr_fun (elimination_reconstruct P) p
end
end K1_14_2_3_1
end
end
end
end
section
namespace K1_14_2_4_1_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4_1
open scoped Polynomial
def genericSeedMap(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:
  Seeds →+* ConstantSeedX C₀:=
 MvPolynomial.eval₂Hom (extendX C₀) (insertConstant C₀ ∘ seedCoordinate C₀)
def seedCurveMap(C₀:ConstantSeeds)[Fact (Irreducible C₀)]
  (h:RingHom.ker (genericSeedMap C₀)=seedEquation C₀):
  (Seeds ⧸ seedEquation C₀) →+* ConstantSeedX C₀:=
 Ideal.Quotient.lift (seedEquation C₀) (genericSeedMap C₀) fun _ hf=>
  RingHom.mem_ker.mp (h.symm ▸ hf)
structure SeedLocalization(C₀:ConstantSeeds) [Fact (Irreducible C₀)]:Prop where
 kernel:RingHom.ker (genericSeedMap C₀)=seedEquation C₀
 localized:letI:Algebra (Seeds ⧸ seedEquation C₀) (ConstantSeedX C₀):=
  (seedCurveMap C₀ kernel).toAlgebra
  IsFractionRing (Seeds ⧸ seedEquation C₀) (ConstantSeedX C₀)
def rootView:RootAmbient ≃ₐ[FX] (Polynomial Seeds):=
 (MvPolynomial.renameEquiv FX finSuccEquivLast).trans (MvPolynomial.optionEquivLeft FX (Fin 2))
end
end K1_14_2_4_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_4_1_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4_1 K1_14_2_3_1
open scoped Polynomial
section
private theorem root_index_zero:finSuccEquivLast (0:Fin 3)=some 0:=rfl
private theorem root_index_one:finSuccEquivLast (1:Fin 3)=some 1:=rfl
private theorem root_index_two:finSuccEquivLast (2:Fin 3)=none:=finSuccEquivLast_last
theorem rootView_seed:(rootView.toRingEquiv.toRingHom).comp rootSeeds=Polynomial.C:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[rootView,rootSeeds]
 · intro i
   fin_cases i<;>simp[rootView,rootSeeds,root_index_zero,root_index_one]
theorem genericRootMap_eq(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:
  genericRootMap C₀ =
   (Polynomial.mapRingHom (genericSeedMap C₀)).comp rootView.toRingEquiv.toRingHom:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[genericRootMap,genericSeedMap,rootView]
 · intro i
   fin_cases i<;>simp[genericRootMap,genericSeedMap,rootView,root_index_zero,
    root_index_one,root_index_two]
theorem exists_generic_prime(C₀:ConstantSeeds)[Fact (Irreducible C₀)]
  (hC:SeedLocalization C₀)(J:Ideal RootAmbient)(hJ:J.IsPrime)
  (hseed:J.comap rootSeeds=seedEquation C₀):
  ∃P:Ideal (Polynomial (ConstantSeedX C₀)),P.IsPrime∧J=P.comap (genericRootMap C₀):=by
 let A:=Seeds ⧸ seedEquation C₀
 let:CommRing A:=Ideal.Quotient.commRing (seedEquation C₀)
 let:CommRing (Polynomial A):=AddMonoidAlgebra.commRing
 let u:Seeds →+* A:=Ideal.Quotient.mk (seedEquation C₀)
 let φ:A →+* ConstantSeedX C₀:=seedCurveMap C₀ hC.kernel
 have hφ:φ.comp u=genericSeedMap C₀:=RingHom.ext fun _=>rfl
 let:(seedEquation C₀).IsPrime:=hC.kernel ▸ RingHom.ker_isPrime (genericSeedMap C₀)
 let:IsDomain A:=Ideal.Quotient.isDomain (seedEquation C₀)
 let:Algebra A (ConstantSeedX C₀):=φ.toAlgebra
 let:IsFractionRing A (ConstantSeedX C₀):=hC.localized
 let:Algebra (Polynomial A) (Polynomial (ConstantSeedX C₀)):=Polynomial.algebra A (ConstantSeedX C₀)
 let M:Submonoid (Polynomial A):=(nonZeroDivisors A).map Polynomial.C
 let:IsLocalization M (Polynomial (ConstantSeedX C₀)):=
  Polynomial.isLocalization (nonZeroDivisors A) (ConstantSeedX C₀)
 let e:=rootView.toRingEquiv
 let I₀:=J.comap e.symm.toRingHom
 let:I₀.IsPrime:=hJ.comap e.symm.toRingHom
 have hseed':I₀.comap Polynomial.C=seedEquation C₀:=by
  rw[←hseed]
  ext s
  have hcom:e (rootSeeds s)=Polynomial.C s:=DFunLike.congr_fun rootView_seed s
  change e.symm (Polynomial.C s)∈J↔rootSeeds s∈J
  rw[←hcom,e.symm_apply_apply]
 let v:=Polynomial.mapRingHom u
 have hv:Function.Surjective v:=Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
 have hvker:RingHom.ker v≤I₀:=by
  change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (seedEquation C₀)))≤I₀
  rw[Polynomial.ker_mapRingHom,Ideal.mk_ker]
  exact Ideal.map_le_iff_le_comap.mpr hseed'.symm.le
 let I:=I₀.map v
 have hI:I.IsPrime:=Ideal.map_isPrime_of_surjective hv hvker
 have hcomap:I.comap v=I₀:=by
  change (I₀.map v).comap v=I₀
  rw[Ideal.comap_map_of_surjective _ hv, ←RingHom.ker_eq_comap_bot,sup_eq_left.mpr hvker]
 have hdisjoint:Disjoint (M:Set (Polynomial A)) (I:Set (Polynomial A)):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ hmem
  obtain⟨s,rfl⟩:=Ideal.Quotient.mk_surjective a
  have hs:s∈(I.comap v).comap Polynomial.C:=by
   change v (Polynomial.C s)∈I
   simpa only[SetLike.mem_coe,v,u,Polynomial.coe_mapRingHom,Polynomial.map_C] using hmem
  rw[hcomap,hseed'] at hs
  exact(mem_nonZeroDivisors_iff_ne_zero.mp ha) (Ideal.Quotient.eq_zero_iff_mem.mpr hs)
 let P:=I.map (algebraMap (Polynomial A) (Polynomial (ConstantSeedX C₀)))
 have hP:P.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint M _ I hI hdisjoint
 have heq:P.comap (Polynomial.mapRingHom φ)=I:=
  IsLocalization.under_map_of_isPrime_disjoint M _ hI hdisjoint
 refine⟨P,hP, ?_⟩
 rw[genericRootMap_eq, ←hφ, ←Polynomial.mapRingHom_comp,
  ←Ideal.comap_comap, ←Ideal.comap_comap,heq,hcomap]
 ext f
 change f∈J↔e.symm (e f)∈J
 rw[e.symm_apply_apply]
theorem seed_section_rank(C₀:ConstantSeeds):
  Module.finrank SeedField (PlaneSlice (seedEquation C₀))=C₀.totalDegree:=by
 rw[(lineQuotientEquiv (seedEquation C₀)).toLinearEquiv.finrank_eq,
  seedEquation,Ideal.map_span,Set.image_singleton,finrank_quotient_span_eq_natDegree,
  totalDegree_lineRestriction]
 unfold MvPolynomial.totalDegree
 rw[MvPolynomial.support_map_of_injective _ (RingHom.injective _)]
theorem seed_degree_pos(C₀:ConstantSeeds)(hC:Irreducible C₀):0<C₀.totalDegree:=by
 by_contra! hn
 have h:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
 have hc:C₀.coeff 0≠0:=by
  intro hz
  exact hC.ne_zero (by simpa[hz] using h)
 exact hC.not_isUnit (h ▸ hc.isUnit.map MvPolynomial.C)
end
section
def c1:Prop:=
 ∀(C₀:ConstantSeeds) [Fact (Irreducible C₀)],SeedLocalization C₀
def c2:Prop:=
 ∀(C₀:ConstantSeeds) [Fact (Irreducible C₀)] (J:Ideal RootAmbient)
  (P:Ideal (Polynomial (ConstantSeedX C₀))),SeedLocalization C₀ →
  P.IsPrime→J=P.comap (genericRootMap C₀) →
  Module.Finite SeedField (RootSeedSection J) →
  0<Module.finrank SeedField (RootSeedSection J) →
  Module.finrank SeedField (RootSeedSection J) =
   Module.finrank SeedField (PlaneSlice (seedEquation C₀)) *
    Module.finrank (ConstantSeedX C₀) ((Polynomial (ConstantSeedX C₀)) ⧸ P)
theorem primitive_equation(C₀:ConstantSeeds)[Fact (Irreducible C₀)]
  (f:(Polynomial (ConstantSeedX C₀)))(hf:f≠0):
  ∃q:(Polynomial ((Polynomial (ConstantSeedField C₀)))),
   q.IsPrimitive∧q.natDegree=f.natDegree∧Associated (q.map (insertX C₀)) f:=by
 let:EuclideanDomain (Polynomial (ConstantSeedField C₀)):=Polynomial.instEuclideanDomain
 let:IsPrincipalIdealRing (Polynomial (ConstantSeedField C₀)):=EuclideanDomain.instIsPrincipalIdealRing
 let:UniqueFactorizationMonoid (Polynomial (ConstantSeedField C₀)):=
  PrincipalIdealRing.to_uniqueFactorizationMonoid
 let:StrongNormalizationMonoid (Polynomial (ConstantSeedField C₀)):=
  UniqueFactorizationMonoid.strongNormalizationMonoid
 let:NormalizedGCDMonoid (Polynomial (ConstantSeedField C₀)):=
  UniqueFactorizationMonoid.toNormalizedGCDMonoid _
 let D:=IsLocalization.integerNormalization (nonZeroDivisors (Polynomial (ConstantSeedField C₀))) f
 have hinj:=IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)
 obtain⟨b,hb,hbD⟩:=
  IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial (ConstantSeedField C₀))) f
 have he:D.map (insertX C₀)=Polynomial.C (insertX C₀ b)*f:=by
  exact hbD.trans (Algebra.smul_def _ _)
 have hbn:insertX C₀ b≠0:=by
  exact(map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
 have hD:D≠0:=by
  intro hzero
  rw[hzero,Polynomial.map_zero] at he
  exact(mul_ne_zero (Polynomial.C_ne_zero.mpr hbn) hf) he.symm
 have hcontent:insertX C₀ D.content≠0:=
  (map_ne_zero_iff _ hinj).mpr fun hc=>hD (Polynomial.content_eq_zero_iff.mp hc)
 have hg:(D.map (insertX C₀)).natDegree=f.natDegree:=by
  rw[he,Polynomial.natDegree_C_mul hbn]
 have hq:Associated (D.map (insertX C₀)) (D.primPart.map (insertX C₀)):=by
  conv_lhs=>rw[D.eq_C_content_mul_primPart,Polynomial.map_mul,Polynomial.map_C]
  exact associated_unit_mul_left _ _
   ((isUnit_iff_ne_zero.mpr hcontent).map Polynomial.C)
 refine⟨D.primPart,D.isPrimitive_primPart, ?_, ?_⟩
 · rw[Polynomial.natDegree_primPart, ←Polynomial.natDegree_map_eq_of_injective hinj D]
   exact hg
 · apply hq.symm.trans
   rw[he]
   exact associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hbn).map Polynomial.C)
theorem of_children(h1:c1)(h2:c2):K1_14_2_4_1.c1:=by
 intro C₀ hC J g hJ hseed hfinite hrank hg
 have hCdeg:=seed_degree_pos C₀ hC.out
 have hpos:0<Module.finrank SeedField (RootSeedSection J):=by
  rw[hrank]
  exact Nat.mul_pos hCdeg hg
 let hbase:=h1 C₀
 obtain⟨P,hP,hcontract⟩:=exists_generic_prime C₀ hbase J hJ hseed
 let:P.IsPrime:=hP
 let:EuclideanDomain (Polynomial (ConstantSeedX C₀)):=Polynomial.instEuclideanDomain
 let:IsPrincipalIdealRing (Polynomial (ConstantSeedX C₀)):=EuclideanDomain.instIsPrincipalIdealRing
 let:P.IsPrincipal:=IsPrincipalIdealRing.principal P
 let f:=Submodule.IsPrincipal.generator P
 have hfspan:Ideal.span {f}=P:=Ideal.span_singleton_generator P
 have hfdeg:f.natDegree=g:=by
  have hquot:
    Module.finrank (ConstantSeedX C₀) ((Polynomial (ConstantSeedX C₀)) ⧸ P)=f.natDegree:=by
   rw[←hfspan,finrank_quotient_span_eq_natDegree]
  have h:=h2 C₀ J P hbase hP hcontract hfinite hpos
  rw[hrank,seed_section_rank C₀,hquot] at h
  exact Nat.mul_left_cancel hCdeg h.symm
 have hPne:P≠ ⊥ := by
  intro hzero
  have hfzero:f=0:=(Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero P).mp hzero
  rw[hfzero,Polynomial.natDegree_zero] at hfdeg
  exact(Nat.ne_of_gt hg) hfdeg.symm
 have hfi:Irreducible f:=(Submodule.IsPrincipal.prime_generator_of_isPrime P hPne).irreducible
 obtain⟨q,hq,hqdeg,hassoc⟩:=primitive_equation C₀ f hfi.ne_zero
 exact⟨{
  equation:=q
  primitive:=hq
  degree:=hqdeg.trans hfdeg
  irreducible:=hassoc.symm.irreducible hfi
  contraction:=hcontract.trans (congrArg (fun I=>I.comap (genericRootMap C₀))
   (hfspan.symm.trans (Ideal.span_singleton_eq_span_singleton.mpr hassoc).symm)) }⟩
end
end
end K1_14_2_4_1_1
section
set_option maxHeartbeats 1200000
namespace K1_14_2_2_2_6_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_3 K1_14_2_2_2_6 Polynomial
open scoped Polynomial
abbrev Params:=MvPolynomial (Fin 4) FX
abbrev Double(R:Type) [CommRing R]:=(Polynomial (Polynomial R))
private abbrev Triple(R:Type)[CommRing R]:=(Polynomial (Polynomial (Polynomial R)))
private def constants{R:Type} [CommRing R]:R →+* Triple R:=
 Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
def integralRestriction:Seeds →+* (Polynomial Params):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
  (K1_14_2_3_1.lineValues (MvPolynomial.X 0) (MvPolynomial.X 2))
private def parameterToTriple:Params →+* Triple Seeds:=
 let x:Fin 4→Triple Seeds:=
  ![Polynomial.X,Polynomial.C (Polynomial.C Polynomial.X),
   constants (MvPolynomial.X (0:Fin 2):Seeds) +
    Polynomial.X*constants (MvPolynomial.X (1:Fin 2):Seeds),
   Polynomial.C Polynomial.X]
 MvPolynomial.eval₂Hom ((constants (R:=Seeds)).comp (MvPolynomial.C:FX →+* Seeds)) x
private def toTriple:(Polynomial Params) →+* Triple Seeds:=
 Polynomial.eval₂RingHom parameterToTriple (constants (MvPolynomial.X 1))
private def fromTriple:Triple Seeds →+* (Polynomial Params):=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom integralRestriction (Polynomial.C (MvPolynomial.X 1)))
   (Polynomial.C (MvPolynomial.X 3)))
  (Polynomial.C (MvPolynomial.X 0))
private theorem fromTriple_constants(f:Seeds):
  fromTriple (constants f)=integralRestriction f:=by
 simp[fromTriple,constants,RingHom.comp_apply]
private theorem fromTriple_left:fromTriple.comp toTriple=RingHom.id _:=by
 have h:fromTriple.comp parameterToTriple=Polynomial.C:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[RingHom.comp_apply,parameterToTriple,fromTriple_constants,integralRestriction]
  · intro i
    fin_cases i <;>
     simp[RingHom.comp_apply,parameterToTriple,fromTriple,constants,
      integralRestriction,K1_14_2_3_1.lineValues]
    all_goals ring
 apply Polynomial.ringHom_ext
 · intro a
   simpa[RingHom.comp_apply,toTriple] using RingHom.congr_fun h a
 · simp[RingHom.comp_apply,toTriple,fromTriple_constants,integralRestriction,
    K1_14_2_3_1.lineValues]
private theorem toTriple_restriction(f:Seeds):
  toTriple (integralRestriction f)=constants f:=by
 suffices toTriple.comp integralRestriction=constants by
  exact RingHom.congr_fun this f
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[RingHom.comp_apply,toTriple,parameterToTriple,integralRestriction]
 · intro i
   fin_cases i
   · have h0:integralRestriction (MvPolynomial.X (0:Fin 2)) =
       Polynomial.C (MvPolynomial.X 2)-Polynomial.C (MvPolynomial.X 0)*Polynomial.X:=by
      simp[integralRestriction,K1_14_2_3_1.lineValues]
     change toTriple (integralRestriction (MvPolynomial.X (0:Fin 2)))=_
     rw[h0,map_sub toTriple,map_mul toTriple]
     simp[toTriple,parameterToTriple]
     exact add_sub_cancel_right (constants (MvPolynomial.X (0:Fin 2):Seeds)) _
   · simp[toTriple,integralRestriction,K1_14_2_3_1.lineValues]
abbrev coords(I:Ideal Ambient) (i:Fin 4):Double (Surface I):=
 Polynomial.C (Polynomial.C (coord I i))
def rawParameters(I:Ideal Ambient):Params →+* Double (Surface I):=
 MvPolynomial.eval₂Hom
  (Polynomial.C.comp (Polynomial.C.comp (algebraMap FX (Surface I))))
  ![Polynomial.X,Polynomial.C Polynomial.X,
   coords I 0+Polynomial.X*coords I 1,
   coords I 2+Polynomial.C Polynomial.X*coords I 3]
def rawEval(I:Ideal Ambient):(Polynomial Params) →+* Double (Surface I):=
 Polynomial.eval₂RingHom (rawParameters I) (coords I 1)
private def tripleQuotient(I:Ideal Ambient):Triple Seeds →+* Triple (Image I):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Ideal.Quotient.mk (seedImage I))))
private def tripleJet(I:Ideal Ambient):Triple (Image I) →+* Double (Surface I):=
 Polynomial.mapRingHom
  (lineEval (B:=Image I) (A:=Surface I) (imageToSurface I) (coord I 2) (coord I 3))
private theorem rawEval_factor(I:Ideal Ambient):
  rawEval I=(tripleJet I).comp ((tripleQuotient I).comp toTriple):=by
 have h:rawParameters I=(tripleJet I).comp ((tripleQuotient I).comp parameterToTriple):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[RingHom.comp_apply,rawParameters,parameterToTriple,constants,tripleQuotient,
     tripleJet,lineEval,imageToSurface,rootIncl,rootSeeds]
    all_goals rfl
  · intro i
    fin_cases i <;>
     simp[RingHom.comp_apply,rawParameters,parameterToTriple,constants,tripleQuotient,
      tripleJet,lineEval,coords,coord,imageToSurface,rootIncl,rootSeeds]
    all_goals ring
 apply Polynomial.ringHom_ext
 · intro a
   simpa[rawEval,RingHom.comp_apply,toTriple] using RingHom.congr_fun h a
 · simp[rawEval,RingHom.comp_apply,toTriple,constants,tripleQuotient,
    tripleJet,lineEval,coords,coord,imageToSurface,rootIncl,rootSeeds]
theorem rawEval_eq_zero_iff(I:Ideal Ambient)[I.IsPrime]
  (hdim:ringKrullDim (Surface I)=2)(f:Seeds)(hf:f≠0)
  (hgen:seedImage I=Ideal.span {f})(q:(Polynomial Params)):
  rawEval I q=0↔integralRestriction f∣q:=by
 have hinj:Function.Injective (tripleJet I):=
  Polynomial.map_injective _ (jetEval_injective I hdim f hf hgen)
 have hzero (x:Triple (Image I)):tripleJet I x=0↔x=0:=
  ⟨(injective_iff_map_eq_zero _).mp hinj x,fun h=>h.symm ▸ map_zero _⟩
 simp only[rawEval_factor,RingHom.comp_apply,hzero]
 rw[←(RingHom.mem_ker:toTriple q∈RingHom.ker (tripleQuotient I)↔
  tripleQuotient I (toTriple q)=0)]
 rw[tripleQuotient,Polynomial.ker_mapRingHom,Polynomial.ker_mapRingHom,
  Polynomial.ker_mapRingHom,Ideal.mk_ker,hgen,Ideal.map_span,Set.image_singleton,
  Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]
 change toTriple q∈(Ideal.span {constants f}:Ideal (Triple Seeds))↔integralRestriction f∣q
 rw[Ideal.mem_span_singleton']
 constructor
 · rintro ⟨a,ha⟩
   have h:=congrArg fromTriple ha
   rw[map_mul,fromTriple_constants,show fromTriple (toTriple q)=q from
    RingHom.congr_fun fromTriple_left q] at h
   exact⟨fromTriple a,h.symm.trans (mul_comm _ _)⟩
 · rintro ⟨a,ha⟩
   refine⟨toTriple a, ?_⟩
   rw[ha,map_mul,toTriple_restriction]
   exact mul_comm (toTriple a) (constants f)
theorem seedParameters_generic(i:Fin 2):
  seedParameters (generic i)=sliceParameter (![0,2] i):=by
 unfold generic seedParameters
 rw[IsFractionRing.lift_algebraMap]
 simp[sliceParameter]
theorem seedParameters_base(a:FX):
  seedParameters (algebraMap FX SeedField a)=algebraMap FX SectionField a:=by
 change seedParameters (algebraMap Seeds SeedField (MvPolynomial.C a)) =
  algebraMap Params SectionField (MvPolynomial.C a)
 unfold seedParameters
 rw[IsFractionRing.lift_algebraMap]
 simp
theorem restriction_eval(f:Seeds):
  mixedSeedRestriction f =
   MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX SectionField))
    (K1_14_2_3_1.lineValues (sliceParameter 0) (sliceParameter 2)) f:=by
 suffices (Polynomial.mapRingHom seedParameters).comp K1_14_2_3_1.lineRestriction =
   MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX SectionField))
    (K1_14_2_3_1.lineValues (sliceParameter 0) (sliceParameter 2)) from
  RingHom.congr_fun this f
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[RingHom.comp_apply,K1_14_2_3_1.lineRestriction,K1_14_2_3_1.eliminate,
    Polynomial.algebraMap_eq,seedParameters_base]
 · intro i
   fin_cases i <;>
    simp[RingHom.comp_apply,K1_14_2_3_1.lineRestriction,K1_14_2_3_1.eliminate,
     K1_14_2_3_1.lineValues,seedParameters_generic]
theorem restriction_map(f:Seeds):
  (integralRestriction f).map (algebraMap Params SectionField)=mixedSeedRestriction f:=by
 rw[restriction_eval]
 suffices (Polynomial.mapRingHom (algebraMap Params SectionField)).comp integralRestriction =
   MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX SectionField))
    (K1_14_2_3_1.lineValues (sliceParameter 0) (sliceParameter 2)) from
  RingHom.congr_fun this f
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[RingHom.comp_apply,integralRestriction]
   all_goals rfl
 · intro i
   fin_cases i<;>simp[integralRestriction,K1_14_2_3_1.lineValues,
    sliceParameter]
theorem rawParameters_injective(I:Ideal Ambient)[I.IsPrime]
  (hdim:ringKrullDim (Surface I)=2)(f:Seeds)(hf:f≠0)
  (hgen:seedImage I=Ideal.span {f}):
  Function.Injective (rawParameters I):=by
 have hp:0<(integralRestriction f).natDegree:=by
  rw[←Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective Params SectionField),
   restriction_map,mixedSeedRestriction,
   Polynomial.natDegree_map_eq_of_injective seedParameters.injective,
   K1_14_2_3_1.totalDegree_lineRestriction]
  by_contra! he
  have he':=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
  have hconst:f.coeff 0≠0:=fun h0=>hf (by simpa[h0] using he')
  have hprime:(seedImage I).IsPrime:=(inferInstance:I.IsPrime).comap K1_14_2_2_2_6_1.seedIncl
  have hu:IsUnit f:=he' ▸ hconst.isUnit.map MvPolynomial.C
  exact hprime.ne_top (hgen.trans (Ideal.span_singleton_eq_top.mpr hu))
 apply(injective_iff_map_eq_zero _).mpr
 intro d hd
 have hz:rawEval I (Polynomial.C d)=0:=by simpa[rawEval] using hd
 have hdiv:=(rawEval_eq_zero_iff I hdim f hf hgen _).mp hz
 by_contra hn
 have:=Polynomial.natDegree_le_of_dvd hdiv (Polynomial.C_ne_zero.mpr hn)
 simp at this
 omega
end
end K1_14_2_2_2_6_1
end
section
namespace K1_14_2_4_1_1_1
noncomputable section
open K1_14 K1_14_2_4_1 K1_14_2_4_1_1
open scoped Polynomial
private abbrev PolynomialSeeds:=MvPolynomial (Fin 2) (Polynomial L)
private def exchangeX:(Polynomial ConstantSeeds) ≃+* PolynomialSeeds:=
 ((MvPolynomial.optionEquivLeft L (Fin 2)).symm.trans
  (MvPolynomial.optionEquivRight L (Fin 2))).toRingEquiv
private theorem exchange_constant(a:ConstantSeeds):
  exchangeX (Polynomial.C a)=MvPolynomial.map Polynomial.C a:=by
 have h:exchangeX.toRingHom.comp Polynomial.C=MvPolynomial.map Polynomial.C:=by
  apply MvPolynomial.ringHom_ext
  · intro r
    change MvPolynomial.optionEquivRight L (Fin 2)
     ((MvPolynomial.optionEquivLeft L (Fin 2)).symm (Polynomial.C (MvPolynomial.C r)))=_
    simp
  · intro i
    change MvPolynomial.optionEquivRight L (Fin 2)
     ((MvPolynomial.optionEquivLeft L (Fin 2)).symm (Polynomial.C (MvPolynomial.X i)))=_
    simp
 exact DFunLike.congr_fun h a
private theorem exchange_indeterminate:
  exchangeX Polynomial.X=MvPolynomial.C Polynomial.X:=by
 change MvPolynomial.optionEquivRight L (Fin 2)
  ((MvPolynomial.optionEquivLeft L (Fin 2)).symm Polynomial.X)=_
 simp
private def baseChange:PolynomialSeeds →+* Seeds:=
 MvPolynomial.map (algebraMap (Polynomial L) FX)
private def quotientPolynomial(C₀:ConstantSeeds):
  (Polynomial ConstantSeeds) →+* (Polynomial (ConstantSeedRing C₀)):=
 Polynomial.mapRingHom (Ideal.Quotient.mk (constantIdeal C₀))
private def intoFunctionField(C₀:ConstantSeeds):
  (Polynomial (ConstantSeedRing C₀)) →+* ConstantSeedX C₀:=
 (insertX C₀).comp (Polynomial.mapRingHom
  (algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)))
private theorem intoFunctionField_injective(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:
  Function.Injective (intoFunctionField C₀):=
 (IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)).comp
  (Polynomial.map_injective _ (IsFractionRing.injective
   (ConstantSeedRing C₀) (ConstantSeedField C₀)))
private theorem extend_on_polynomial(C₀:ConstantSeeds)[Fact (Irreducible C₀)](p:(Polynomial L)):
  extendX C₀ (algebraMap (Polynomial L) FX p)=insertX C₀ (p.map (constToSeed C₀)):=by
 unfold extendX IsFractionRing.map
 rw[IsLocalization.map_eq]
 rfl
private theorem generic_comp(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:
  (genericSeedMap C₀).comp (baseChange.comp exchangeX.toRingHom) =
   (intoFunctionField C₀).comp (quotientPolynomial C₀):=by
 apply Polynomial.ringHom_ext'
 · apply MvPolynomial.ringHom_ext
   · intro r
     change genericSeedMap C₀ (baseChange (exchangeX (Polynomial.C (MvPolynomial.C r)))) =
      intoFunctionField C₀ (quotientPolynomial C₀ (Polynomial.C (MvPolynomial.C r)))
     simp[exchange_constant,baseChange,genericSeedMap,intoFunctionField,quotientPolynomial,
      extend_on_polynomial,constToSeed]
   · intro i
     change genericSeedMap C₀ (baseChange (exchangeX (Polynomial.C (MvPolynomial.X i)))) =
      intoFunctionField C₀ (quotientPolynomial C₀ (Polynomial.C (MvPolynomial.X i)))
     simp[exchange_constant,baseChange,genericSeedMap,intoFunctionField,quotientPolynomial,
      insertConstant,seedCoordinate]
 · change genericSeedMap C₀ (baseChange (exchangeX Polynomial.X)) =
    intoFunctionField C₀ (quotientPolynomial C₀ Polynomial.X)
   simp[exchange_indeterminate,baseChange,genericSeedMap,intoFunctionField,
    quotientPolynomial,extend_on_polynomial]
private theorem generic_kernel(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:
  RingHom.ker (genericSeedMap C₀)=seedEquation C₀:=by
 let:Algebra PolynomialSeeds Seeds:=MvPolynomial.algebraMvPolynomial
 let M:Submonoid PolynomialSeeds:=(nonZeroDivisors (Polynomial L)).map MvPolynomial.C
 let:IsLocalization M Seeds:=MvPolynomial.isLocalization (nonZeroDivisors (Polynomial L)) FX
 have hk:(RingHom.ker (genericSeedMap C₀)).comap baseChange =
   (Ideal.span {Polynomial.C C₀}).map exchangeX.toRingHom:=by
  have h:((RingHom.ker (genericSeedMap C₀)).comap baseChange).comap exchangeX.toRingHom =
    Ideal.span {Polynomial.C C₀}:=by
   rw[RingHom.comap_ker,RingHom.comap_ker,RingHom.comp_assoc,generic_comp,
    RingHom.ker_comp_of_injective _ (intoFunctionField_injective C₀),
    quotientPolynomial,Polynomial.ker_mapRingHom,Ideal.mk_ker,Ideal.map_span,
    Set.image_singleton]
  rw[←h,Ideal.map_comap_of_surjective exchangeX.toRingHom exchangeX.surjective]
 have hlocal:=IsLocalization.map_under M Seeds (RingHom.ker (genericSeedMap C₀))
 change ((RingHom.ker (genericSeedMap C₀)).comap baseChange).map baseChange =
  RingHom.ker (genericSeedMap C₀) at hlocal
 rw[←hlocal,hk,Ideal.map_map,Ideal.map_span,Set.image_singleton]
 change Ideal.span {baseChange (exchangeX (Polynomial.C C₀))}=seedEquation C₀
 rw[exchange_constant]
 simp only[baseChange,seedEquation,MvPolynomial.map_map]
attribute [local instance] Polynomial.algebra in
private theorem polynomial_fractions(R F E:Type*)[CommRing R][Field F][Field E]
  [Algebra R F][IsFractionRing R F][Algebra (Polynomial F) E][IsFractionRing (Polynomial F) E]
  (z:E):
  ∃a b:(Polynomial R),
   z=algebraMap (Polynomial F) E (a.map (algebraMap R F)) /
    algebraMap (Polynomial F) E (b.map (algebraMap R F)):=by
 let M:Submonoid (Polynomial R):=(nonZeroDivisors R).map Polynomial.C
 let:IsLocalization M (Polynomial F):=Polynomial.isLocalization (nonZeroDivisors R) F
 obtain⟨r,s, -,hz⟩:=IsFractionRing.div_surjective (Polynomial F) z
 obtain⟨a,b,d,ha,hb⟩:=IsLocalization.surj₂ M (Polynomial F) r s
 let j:=algebraMap (Polynomial F) E
 let t:=algebraMap (Polynomial R) (Polynomial F) (d:(Polynomial R))
 have ht:j t≠0:=((IsLocalization.map_units (Polynomial F) d).map j).ne_zero
 have ha':j r*j t=j (a.map (algebraMap R F)):=by
  rw[←map_mul]
  exact congrArg j ha
 have hb':j s*j t=j (b.map (algebraMap R F)):=by
  rw[←map_mul]
  exact congrArg j hb
 refine⟨a,b, ?_⟩
 rw[←ha', ←hb',mul_div_mul_right _ _ ht]
 exact hz.symm
private theorem quotient_isFractionRing{R F:Type*} [CommRing R][Field F]
  (f:R →+* F)(I:Ideal R)(h:RingHom.ker f=I)
  (hfractions:∀z:F, ∃a b:R,z=f a/f b):
  letI:Algebra (R ⧸ I) F:=
   (Ideal.Quotient.lift I f fun _ hr=>RingHom.mem_ker.mp (h.symm ▸ hr)).toAlgebra
  IsFractionRing (R ⧸ I) F:=by
 let φ:=Ideal.Quotient.lift I f fun _ hr=>RingHom.mem_ker.mp (h.symm ▸ hr)
 let:Algebra (R ⧸ I) F:=φ.toAlgebra
 have hinj:Function.Injective φ:=RingHom.lift_injective_of_ker_le_ideal I _ h.le
 let:FaithfulSMul (R ⧸ I) F:=
  (faithfulSMul_iff_algebraMap_injective (R ⧸ I) F).mpr hinj
 change IsFractionRing (R ⧸ I) F
 apply IsFractionRing.of_field
 intro z
 obtain⟨a,b,hz⟩:=hfractions z
 exact⟨Ideal.Quotient.mk I a,Ideal.Quotient.mk I b,hz⟩
theorem proof:K1_14_2_4_1_1.c1:=by
 intro C₀ hC
 let k:=generic_kernel C₀
 refine⟨k,quotient_isFractionRing (genericSeedMap C₀) (seedEquation C₀) k ?_⟩
 intro z
 obtain⟨a,b,hz⟩:=polynomial_fractions (ConstantSeedRing C₀) (ConstantSeedField C₀)
  (ConstantSeedX C₀) z
 have hsurj:Function.Surjective (quotientPolynomial C₀):=
  Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
 obtain⟨a',rfl⟩:=hsurj a
 obtain⟨b',rfl⟩:=hsurj b
 refine⟨baseChange (exchangeX a'),baseChange (exchangeX b'), ?_⟩
 change z=((genericSeedMap C₀).comp (baseChange.comp exchangeX.toRingHom)) a' /
  ((genericSeedMap C₀).comp (baseChange.comp exchangeX.toRingHom)) b'
 rw[generic_comp]
 exact hz
end
end K1_14_2_4_1_1_1
end
section
set_option maxHeartbeats 1200000
namespace K1_14_2_2_2_6_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_3 K1_14_2_2_2_6 Polynomial
open scoped Polynomial
private abbrev mixedIdeal(I:Ideal Ambient):=
 I.map sectionBase⊔Ideal.span {sectionSeedLine,sectionJetLine}
private abbrev FieldOf(I:Ideal Ambient)[I.IsPrime]:=
 FractionRing (Double (Surface I))
private abbrev embed(I:Ideal Ambient)[I.IsPrime]:
  Double (Surface I) →+* FieldOf I:=algebraMap _ _
private def coefficients(I:Ideal Ambient)[I.IsPrime]
  (h:Function.Injective (rawParameters I)):SectionField →+* FieldOf I:=
 IsFractionRing.lift (g:=(embed I).comp (rawParameters I))
  ((IsFractionRing.injective (Double (Surface I)) (FieldOf I)).comp h)
private theorem coefficients_apply(I:Ideal Ambient)[I.IsPrime]
  (h:Function.Injective (rawParameters I))(d:Params):
  coefficients I h (algebraMap Params SectionField d)=embed I (rawParameters I d):=
 IsFractionRing.lift_algebraMap _ d
private def evalInField(I:Ideal Ambient)[I.IsPrime]
  (h:Function.Injective (rawParameters I)):SectionAmbient →+* FieldOf I:=
 MvPolynomial.eval₂Hom (coefficients I h) (fun i=>embed I (coords I i))
private theorem evalInField_base(I:Ideal Ambient)[I.IsPrime]
  (h:Function.Injective (rawParameters I)):
  (evalInField I h).comp sectionBase =
   ((embed I).comp (Polynomial.C.comp Polynomial.C)).comp (Ideal.Quotient.mk I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   have ha:algebraMap FX SectionField a=algebraMap Params SectionField (MvPolynomial.C a):=rfl
   simp only[RingHom.comp_apply,evalInField,sectionBase,MvPolynomial.map_C,
    MvPolynomial.eval₂Hom_C,ha,coefficients_apply,rawParameters]
   rfl
 · intro i
   simp[evalInField,sectionBase,RingHom.comp_apply]
private def mixedToField(I:Ideal Ambient)[I.IsPrime]
  (h:Function.Injective (rawParameters I)):OverMixed I →+* FieldOf I:=
 Ideal.Quotient.lift (mixedIdeal I) (evalInField I h) <| by
  change mixedIdeal I≤RingHom.ker (evalInField I h)
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro a ha
    change ((evalInField I h).comp sectionBase) a=0
    simp[evalInField_base,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · intro a ha
    rcases (show a=sectionSeedLine∨a=sectionJetLine by simpa using ha) with rfl | rfl
    all_goals
     simp[RingHom.mem_ker,sectionSeedLine,sectionJetLine,evalInField,
      sliceParameter,coefficients_apply,rawParameters,coords]
    all_goals ring
private theorem mixed_scalar(I:Ideal Ambient)(a:SectionField):
  Ideal.Quotient.mk (mixedIdeal I) (MvPolynomial.C a)=algebraMap SectionField (OverMixed I) a:=by
 simpa only[MvPolynomial.algebraMap_eq] using
  (Ideal.Quotient.mk_algebraMap (R₁:=SectionField) (mixedIdeal I) a)
private def seedEval(I:Ideal Ambient):(Polynomial SectionField) →ₐ[SectionField] OverMixed I:=
 Polynomial.aeval (Ideal.Quotient.mk (mixedIdeal I) (MvPolynomial.X 1))
private theorem seedEval_restriction(I:Ideal Ambient)(f:Seeds)
  (hf:f∈seedImage I):seedEval I (mixedSeedRestriction f)=0:=by
 let π:=Ideal.Quotient.mk (mixedIdeal I)
 have hline:π sectionSeedLine=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr
   ((show Ideal.span {sectionSeedLine,sectionJetLine}≤ mixedIdeal I from le_sup_right)
    (Ideal.subset_span (by simp)))
 have hcoord:π (MvPolynomial.X 0) =
   algebraMap SectionField (OverMixed I) (sliceParameter 2) -
    algebraMap SectionField (OverMixed I) (sliceParameter 0)*π (MvPolynomial.X 1):=by
  apply eq_sub_of_add_eq
  apply sub_eq_zero.mp
  simpa only[sectionSeedLine,map_sub,map_add,map_mul,π,mixed_scalar] using hline
 have he:(seedEval I).toRingHom.comp (MvPolynomial.eval₂Hom
   (Polynomial.C.comp (algebraMap FX SectionField))
   (K1_14_2_3_1.lineValues (sliceParameter 0) (sliceParameter 2))) =
    (π.comp sectionBase).comp K1_14_2_2_2_6_1.seedIncl:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[RingHom.comp_apply,sectionBase,seedEval,rootIncl,rootSeeds,mixed_scalar,π]
  · intro i
    fin_cases i
    · simpa[RingHom.comp_apply,sectionBase,seedEval,rootIncl,rootSeeds,
       K1_14_2_3_1.lineValues] using hcoord.symm
    · simp[RingHom.comp_apply,sectionBase,seedEval,rootIncl,rootSeeds,
       K1_14_2_3_1.lineValues,π]
 rw[restriction_eval]
 exact(RingHom.congr_fun he f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
  ((show I.map sectionBase≤ mixedIdeal I from le_sup_left)
   (Ideal.mem_map_of_mem sectionBase (show K1_14_2_2_2_6_1.seedIncl f∈I from hf))))
private theorem seedEval_toField(I:Ideal Ambient)[I.IsPrime]
  (h:Function.Injective (rawParameters I)):
  (mixedToField I h).comp (seedEval I).toRingHom =
   Polynomial.eval₂RingHom (coefficients I h) (embed I (coords I 1)):=by
 apply Polynomial.ringHom_ext
 · intro a
   change mixedToField I h (seedEval I (Polynomial.C a))=_
   have ha:seedEval I (Polynomial.C a)=algebraMap SectionField (OverMixed I) a:=by
    simp[seedEval]
   rw[ha, ←mixed_scalar I a]
   simp[mixedToField,evalInField]
 · simp[mixedToField,evalInField,seedEval,RingHom.comp_apply]
theorem proof:K1_14_2_2_2_6.c1:=by
 intro I hI hdim _ f hf hgen
 let:I.IsPrime:=hI
 have hparam:=rawParameters_injective I hdim f hf hgen
 have hzF:seedEval I (mixedSeedRestriction f)=0:=
  seedEval_restriction I f (hgen.symm ▸ Ideal.mem_span_singleton_self f)
 let P:Ideal (Polynomial SectionField):=Ideal.span {mixedSeedRestriction f}
 let e:=Ideal.Quotient.liftₐ P (seedEval I) (by
  intro p hp
  exact(Ideal.span_le.mpr (by simpa[RingHom.mem_ker] using hzF):
   P≤RingHom.ker (seedEval I).toRingHom) hp)
 refine⟨e,(injective_iff_map_eq_zero e).mpr ?_⟩
 intro z hz
 obtain⟨q,rfl⟩:=Ideal.Quotient.mk_surjective z
 have hz':seedEval I q=0:=hz
 have hzero:q.eval₂ (coefficients I hparam) (embed I (coords I 1))=0:=calc
  _=mixedToField I hparam (seedEval I q):=
   (RingHom.congr_fun (seedEval_toField I hparam) q).symm
  _=0:=by rw[hz',map_zero]
 let n:=IsLocalization.integerNormalization (nonZeroDivisors Params) q
 have hnorm:=IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors Params)
  (coefficients I hparam) q hzero
 have hraw:rawEval I n=0:=by
  apply(IsFractionRing.injective (Double (Surface I)) (FieldOf I))
  rw[map_zero]
  have hcomp:(embed I).comp (rawEval I) =
    Polynomial.eval₂RingHom ((coefficients I hparam).comp (algebraMap Params SectionField))
     (embed I (coords I 1)):=by
   apply Polynomial.ringHom_ext
   · intro a
     simp[RingHom.comp_apply,rawEval,coefficients_apply]
   · simp[RingHom.comp_apply,rawEval]
  exact(RingHom.congr_fun hcomp n).trans hnorm
 have hdiv:=map_dvd (Polynomial.mapRingHom (algebraMap Params SectionField))
  ((rawEval_eq_zero_iff I hdim f hf hgen n).mp hraw)
 change (integralRestriction f).map (algebraMap Params SectionField) ∣
  n.map (algebraMap Params SectionField) at hdiv
 obtain⟨d,hd,he⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors Params) q
 change n.map (algebraMap Params SectionField)=d•q at he
 rw[restriction_map,he,Algebra.smul_def,IsScalarTower.algebraMap_apply Params SectionField,
  Polynomial.algebraMap_eq] at hdiv
 have hdunit:IsUnit (algebraMap Params SectionField d):=isUnit_iff_ne_zero.mpr (by
  simpa only[map_zero] using (IsFractionRing.injective Params SectionField).ne
   (mem_nonZeroDivisors_iff_ne_zero.mp hd))
 exact Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.mem_span_singleton.mpr ((hdunit.map Polynomial.C).dvd_mul_left.mp hdiv))
end
end K1_14_2_2_2_6_1
end
section
set_option maxHeartbeats 1000000
namespace K1_14_2_4_1_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3_1 K1_14_2_4_1 K1_14_2_4_1_1
open scoped Polynomial
local instance (I:Ideal Seeds):CommRing (Polynomial (CoordinateRing I)):=
 @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private theorem plane_denominator(I:Ideal Seeds)(x:PlaneSlice I):
  ∃(q:(Polynomial (CoordinateRing I))) (d:Seeds),d∈nonZeroDivisors Seeds ∧
   x*algebraMap SeedField (PlaneSlice I) (algebraMap Seeds SeedField d) =
    slopeToSlice I 0 1 q:=by
 let:Algebra (MvPolynomial (Fin 2) Seeds) (Over 2):=MvPolynomial.algebraMvPolynomial
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨⟨g,m⟩,hgm⟩:=IsLocalization.surj
  (M:=(nonZeroDivisors Seeds).map (MvPolynomial.C (σ:=Fin 2))) f
 obtain⟨d,hd,hdm⟩:=m.property
 let lift:MvPolynomial (Fin 2) Seeds →+* (Polynomial (CoordinateRing I)):=
  MvPolynomial.eval₂Hom (parameterMap I 0 1) (fun k=>Polynomial.C (coord I k))
 have hcomp:(slopeToSlice I 0 1).comp lift =
   (Ideal.Quotient.mk (sectionIdeal I 0 1)).comp
    (MvPolynomial.map (algebraMap Seeds SeedField)):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lift,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
    rw[←MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap]
    exact RingHom.congr_fun (parameter_commutes I 0 1) a
  · intro k
    simp[lift,slopeToSlice,toSlice,RingHom.comp_apply]
 have hgm':f*MvPolynomial.C (algebraMap Seeds SeedField d) =
   MvPolynomial.map (algebraMap Seeds SeedField) g:=by
  simpa only[MvPolynomial.algebraMap_def, ←hdm,MvPolynomial.map_C] using hgm
 refine⟨lift g,d,hd, ?_⟩
 calc
  _=Ideal.Quotient.mk (sectionIdeal I 0 1) (f*MvPolynomial.C (algebraMap Seeds SeedField d)):=
   (map_mul _ _ _).symm
  _=_:=(congrArg (Ideal.Quotient.mk (sectionIdeal I 0 1)) hgm').trans
   (RingHom.congr_fun hcomp g).symm
private theorem plane_domain(I:Ideal Seeds)[I.IsPrime][Nontrivial (PlaneSlice I)]:
  IsDomain (PlaneSlice I):=by
 let:IsDomain (CoordinateRing I):=Ideal.Quotient.isDomain I
 let scale:Seeds →+* PlaneSlice I:=
  (algebraMap SeedField (PlaneSlice I)).comp (algebraMap Seeds SeedField)
 have numerator_ne (x:PlaneSlice I) (hx:x≠0) (q:(Polynomial (CoordinateRing I))) (d:Seeds)
   (hd:d∈nonZeroDivisors Seeds)(he:x*scale d=slopeToSlice I 0 1 q):
   q≠0:=by
  intro hq
  rw[hq,map_zero] at he
  have hd':algebraMap Seeds SeedField d≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective Seeds SeedField)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have hu:IsUnit (scale d):=
   ((isUnit_iff_ne_zero.mpr hd').map (algebraMap SeedField (PlaneSlice I)))
  exact hx (hu.mul_right_cancel (he.trans (zero_mul _).symm))
 let:NoZeroDivisors (PlaneSlice I):=⟨by
  intro x y h
  by_contra! hne
  obtain⟨q,d,hd,hq⟩:=plane_denominator I x
  obtain⟨r,e,he,hr⟩:=plane_denominator I y
  have hprod:slopeToSlice I 0 1 (q*r)=0:=by
   calc
    _=(x*scale d)*(y*scale e):=by
     rw[map_mul, ←hq, ←hr]
     rfl
    _=(x*y)*(scale d*scale e):=mul_mul_mul_comm x (scale d) y (scale e)
    _=0:=by rw[h,zero_mul]
  exact(mul_ne_zero (numerator_ne x hne.1 q d hd hq) (numerator_ne y hne.2 r e he hr))
   ((injective_iff_map_eq_zero _).mp (slope_injective I 0 1) _ hprod)⟩
 exact NoZeroDivisors.to_isDomain _
theorem plane_field(C₀:ConstantSeeds) [h:Fact (Irreducible C₀)](hC:SeedLocalization C₀):
  IsField (PlaneSlice (seedEquation C₀)):=by
 have hpos:0<Module.finrank SeedField (PlaneSlice (seedEquation C₀)):=by
  rw[seed_section_rank]
  exact seed_degree_pos C₀ h.out
 let:(seedEquation C₀).IsPrime:=hC.kernel ▸ RingHom.ker_isPrime (genericSeedMap C₀)
 let:Nontrivial (PlaneSlice (seedEquation C₀)):=Module.nontrivial_of_finrank_pos hpos
 let:IsDomain (PlaneSlice (seedEquation C₀)):=plane_domain (seedEquation C₀)
 let:Module.Finite SeedField (PlaneSlice (seedEquation C₀)):=Module.finite_of_finrank_pos hpos
 exact isField_of_isIntegral_of_isField' (S:=PlaneSlice (seedEquation C₀))
  (Field.toIsField SeedField)
theorem toPlane_injective(I:Ideal Seeds)[I.IsPrime][Nontrivial (PlaneSlice I)]:
  Function.Injective (toSlice I 0 1):=by
 intro a b hab
 apply Polynomial.C_injective
 apply slope_injective I 0 1
 simpa[slopeToSlice] using hab
end
end K1_14_2_4_1_1_2
end
section
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace K1_14_2_2_2_6_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_3
open scoped nonZeroDivisors
private abbrev JetPlane(k:Type)[CommRing k]:=MvPolynomial (Fin 2) k
private theorem eval_seed_inclusion{k:Type} [CommRing k](a b y v:k)
  (f:MvPolynomial (Fin 2) k):
  MvPolynomial.eval ![a,b,y,v]
   (MvPolynomial.rename (Fin.castLE (by decide:3≤4))
    (MvPolynomial.rename (Fin.castLE (by decide:2≤3)) f)) =
   MvPolynomial.eval ![a,b] f:=by
 let cast34:=Fin.castLE (by decide:3≤4)
 let cast23:=Fin.castLE (by decide:2≤3)
 rw[MvPolynomial.eval_rename,MvPolynomial.eval_rename]
 have hvec:(![a,b,y,v] ∘ cast34) ∘ cast23= ![a,b]:=by
  funext i
  fin_cases i<;>rfl
 rw[hvec]
private theorem seedImage_eq_ker{I:Ideal Ambient}{z:K}{R:Polynomial K}
  (hm:(seedImage I).IsMaximal)(hmark:OnJet I z R):
  seedImage I=RingHom.ker (graphEval z):=by
 apply hm.eq_of_le (RingHom.ker_ne_top (graphEval z))
 intro f hf
 have hmem:(rootIncl.comp rootSeeds) f∈I:=hf
 have he:jetMarkHom z R ((rootIncl.comp rootSeeds) f)=graphEval z f:=
  eval_seed_inclusion (seedEmbedding z) (seedEmbedding z^p) (atX R) (atX R.derivative) f
 exact RingHom.mem_ker.mpr (he.symm.trans (RingHom.mem_ker.mp (hmark hmem)))
private theorem seedRelations{I:Ideal Ambient}{z:K}{R:Polynomial K}
  (hm:(seedImage I).IsMaximal)(hmark:OnJet I z R):
  (MvPolynomial.X 0-MvPolynomial.C (seedEmbedding z):Ambient)∈I ∧
  (MvPolynomial.X 1-MvPolynomial.C (seedEmbedding z^p):Ambient)∈I:=by
 have h₀:(MvPolynomial.X 0-MvPolynomial.C (seedEmbedding z):Seeds)∈seedImage I:=by
  rw[seedImage_eq_ker hm hmark]
  exact RingHom.mem_ker.mpr (by simp[graphEval])
 have h₁:(MvPolynomial.X 1-MvPolynomial.C (seedEmbedding z^p):Seeds)∈seedImage I:=by
  rw[seedImage_eq_ker hm hmark]
  exact RingHom.mem_ker.mpr (by simp[graphEval])
 have lift_mem (f:Seeds) (hf:f∈seedImage I):rootIncl (rootSeeds f)∈I:=hf
 exact⟨by simpa[rootIncl,rootSeeds] using lift_mem _ h₀,
  by simpa[rootIncl,rootSeeds] using lift_mem _ h₁⟩
private def jetIncl{k:Type} [CommRing k]:JetPlane k →+* MvPolynomial (Fin 4) k:=
 MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 2,MvPolynomial.X 3]
private def fixSeed{k:Type} [CommRing k](a b:k):MvPolynomial (Fin 4) k →+* JetPlane k:=
 MvPolynomial.eval₂Hom MvPolynomial.C
  ![MvPolynomial.C a,MvPolynomial.C b,MvPolynomial.X 0,MvPolynomial.X 1]
private theorem fixSeed_kills{k:Type} [Field k]{I:Ideal (MvPolynomial (Fin 4) k)}
  (hdim:ringKrullDim (CoordinateRing I)=2){a b:k}
  (h₀:MvPolynomial.X 0-MvPolynomial.C a∈I)
  (h₁:MvPolynomial.X 1-MvPolynomial.C b∈I):
  I≤RingHom.ker (fixSeed a b):=by
 let q:MvPolynomial (Fin 4) k →+* CoordinateRing I:=Ideal.Quotient.mk I
 let j:JetPlane k →+* CoordinateRing I:=q.comp jetIncl
 have q₀:q (MvPolynomial.X 0)=q (MvPolynomial.C a):=by
  apply sub_eq_zero.mp
  rw[←map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h₀
 have q₁:q (MvPolynomial.X 1)=q (MvPolynomial.C b):=by
  apply sub_eq_zero.mp
  rw[←map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h₁
 have hcomp:j.comp (fixSeed a b)=q:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[j,jetIncl,fixSeed]
  · intro i
    fin_cases i
    · simpa[j,jetIncl,fixSeed] using q₀.symm
    · simpa[j,jetIncl,fixSeed] using q₁.symm
    · simp[j,jetIncl,fixSeed]
    · simp[j,jetIncl,fixSeed]
 have hsurj:Function.Surjective j:=by
  intro x
  obtain⟨f,rfl⟩:=(Ideal.Quotient.mk_surjective (I:=I)) x
  exact⟨fixSeed a b f,RingHom.congr_fun hcomp f⟩
 have hplane:ringKrullDim (JetPlane k)=2:=by
  rw[MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  norm_num[Nat.card_eq_fintype_card]
 have hinj:Function.Injective j:=by
  apply(injective_iff_map_eq_zero j).mpr
  intro f hjf
  by_contra hf
  have hreg:f∈(JetPlane k)⁰:=mem_nonZeroDivisors_of_ne_zero hf
  have hle:=ringKrullDim_succ_le_of_surjective j hsurj hreg hjf
  rw[hdim,hplane] at hle
  norm_num at hle
 intro f hf
 apply RingHom.mem_ker.mpr
 apply hinj
 rw[map_zero]
 change (j.comp (fixSeed a b)) f=0
 rw[hcomp]
 exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
private theorem jetSection_pos(I:Ideal Ambient)[Module.Finite SeedField (OverJets I)]
  (a b:FX)(hI:I≤RingHom.ker (fixSeed a b)):0<sectionDegree I 3:=by
 let e:FibreRing →+* SeedField:=
  MvPolynomial.eval ![algebraMap FX SeedField a,algebraMap FX SeedField b]
 have hC (c:FX):
   algebraMap (JetPlane FX) SeedField (MvPolynomial.C c)=algebraMap FX SeedField c:=by
  rw[IsScalarTower.algebraMap_apply FX (JetPlane FX) SeedField,MvPolynomial.algebraMap_eq]
 have hcomp:
   e.comp mapGenericJets=(algebraMap (JetPlane FX) SeedField).comp (fixSeed a b):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply,mapGenericJets,fixSeed,MvPolynomial.eval₂Hom_C,e,
     MvPolynomial.eval_C,hC]
  · intro i
    simp only[RingHom.comp_apply,mapGenericJets,fixSeed,MvPolynomial.eval₂Hom_X']
    fin_cases i
    · change e (MvPolynomial.X 0)=algebraMap (JetPlane FX) SeedField (MvPolynomial.C a)
      rw[hC]
      exact MvPolynomial.eval_X 0
    · change e (MvPolynomial.X 1)=algebraMap (JetPlane FX) SeedField (MvPolynomial.C b)
      rw[hC]
      exact MvPolynomial.eval_X 1
    · change e (MvPolynomial.C (generic 0))=generic 0
      exact MvPolynomial.eval_C (generic 0)
    · change e (MvPolynomial.C (generic 1))=generic 1
      exact MvPolynomial.eval_C (generic 1)
 have hm:I.map mapGenericJets≤RingHom.ker e:=by
  rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,hcomp]
  intro f hf
  apply RingHom.mem_ker.mpr
  change algebraMap (JetPlane FX) SeedField (fixSeed a b f)=0
  rw[RingHom.mem_ker.mp (hI hf),map_zero]
 have hn:I.map mapGenericJets≠ ⊤ := fun ht=>
  RingHom.ker_ne_top e (top_unique (ht ▸ hm))
 let:Nontrivial (OverJets I):=Ideal.Quotient.nontrivial_iff.mpr hn
 change 0<Module.finrank SeedField (OverJets I)
 exact(Module.finrank_pos_iff_of_free SeedField (OverJets I)).mpr inferInstance
theorem proof:K1_14_2_2_2_6.c2:=by
 intro I _ hdim hm hfinite hmark
 let:Module.Finite SeedField (OverJets I):=hfinite
 obtain⟨z,R,hon⟩:=hmark
 obtain⟨h₀,h₁⟩:=seedRelations hm hon
 exact jetSection_pos I _ _ (fixSeed_kills hdim h₀ h₁)
end
end K1_14_2_2_2_6_2
end
section
set_option maxHeartbeats 1000000
namespace K1_14_2_4_1_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3_1 K1_14_2_4_1 K1_14_2_4_1_1
open scoped Polynomial
local instance (I:Ideal Seeds):CommRing (Polynomial (PlaneSlice I)):=
 @AddMonoidAlgebra.commRing (PlaneSlice I) ℕ (Ideal.Quotient.commRing (sectionIdeal I 0 1)) _
private def rootPolynomial(R:Type)[CommRing R]:
  MvPolynomial (Fin 3) R ≃ₐ[R] (Polynomial (MvPolynomial (Fin 2) R)):=
 (MvPolynomial.renameEquiv R finSuccEquivLast).trans (MvPolynomial.optionEquivLeft R (Fin 2))
private theorem root_index_two:finSuccEquivLast (2:Fin 3)=none:=finSuccEquivLast_last
private abbrev incl(R:Type)[CommRing R]:
  MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 3) R:=
 (MvPolynomial.rename (Fin.castLE (by decide:2≤3))).toRingHom
private theorem rootPolynomial_incl(R:Type)[CommRing R]:
  (rootPolynomial R).toRingEquiv.toRingHom.comp (incl R)=Polynomial.C:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[rootPolynomial]
 · intro i
   fin_cases i<;>simp[rootPolynomial,root_index_zero,root_index_one]
private abbrev toOver(n:ℕ):Raw n →+* Over n:=
 MvPolynomial.map (algebraMap FX SeedField)
private theorem incl_coeff:
  (incl SeedField).comp (toOver 2)=(toOver 3).comp rootSeeds:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[rootSeeds]
 · intro i
   simp[rootSeeds]
private theorem incl_line:incl SeedField (seedLine 0 1)=seedLine 0 1:=by
 simp[seedLine]
private theorem root_coeff:
  (rootPolynomial SeedField).toRingEquiv.toRingHom.comp (toOver 3) =
   (Polynomial.mapRingHom (toOver 2)).comp rootView.toRingEquiv.toRingHom:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[rootPolynomial,rootView]
 · intro i
   fin_cases i<;>simp[rootPolynomial,rootView,root_index_zero,root_index_one,root_index_two]
private theorem generic_ideal(C₀:ConstantSeeds)[Fact (Irreducible C₀)]
  (hC:SeedLocalization C₀)(P:Ideal (Polynomial (ConstantSeedX C₀))):
  (P.comap (genericRootMap C₀)).map (genericRootMap C₀)=P:=by
 let A:=Seeds ⧸ seedEquation C₀
 let T:=ConstantSeedX C₀
 let:CommRing A:=Ideal.Quotient.commRing (seedEquation C₀)
 let:CommRing (Polynomial A):=AddMonoidAlgebra.commRing
 let φ:A →+* T:=seedCurveMap C₀ hC.kernel
 let:Algebra A T:=φ.toAlgebra
 let:IsFractionRing A T:=hC.localized
 let:Algebra (Polynomial A) (Polynomial T):=Polynomial.algebra A T
 let M:Submonoid (Polynomial A):=(nonZeroDivisors A).map Polynomial.C
 let:IsLocalization M (Polynomial T):=Polynomial.isLocalization (nonZeroDivisors A) T
 let u:RootAmbient →+* (Polynomial A):=
  (Polynomial.mapRingHom (Ideal.Quotient.mk (seedEquation C₀))).comp
   rootView.toRingEquiv.toRingHom
 have hu:Function.Surjective u:=
  (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp rootView.surjective
 have hφ:φ.comp (Ideal.Quotient.mk (seedEquation C₀))=genericSeedMap C₀:=rfl
 have h:genericRootMap C₀=(algebraMap (Polynomial A) (Polynomial T)).comp u:=by
  rw[genericRootMap_eq, ←hφ, ←Polynomial.mapRingHom_comp]
  rfl
 rw[h, ←Ideal.comap_comap, ←Ideal.map_map,Ideal.map_comap_of_surjective _ hu]
 exact IsLocalization.map_under M (Polynomial T) P
private theorem seed_le(C₀:ConstantSeeds)[Fact (Irreducible C₀)]
  (hC:SeedLocalization C₀)(J:Ideal RootAmbient)(P:Ideal (Polynomial (ConstantSeedX C₀)))
  (hJ:J=P.comap (genericRootMap C₀)):
  (seedEquation C₀).map rootSeeds≤J:=by
 apply Ideal.map_le_iff_le_comap.mpr
 intro s hs
 have hzero:genericSeedMap C₀ s=0:=RingHom.mem_ker.mp (hC.kernel.symm ▸ hs)
 have hsC:rootView.toRingEquiv.toRingHom (rootSeeds s)=Polynomial.C s:=
  DFunLike.congr_fun rootView_seed s
 have h:genericRootMap C₀ (rootSeeds s)=0:=by
  rw[genericRootMap_eq,RingHom.comp_apply,hsC]
  rw[Polynomial.coe_mapRingHom,Polynomial.map_C,hzero,map_zero]
 rw[hJ]
 change genericRootMap C₀ (rootSeeds s)∈P
 rw[h]
 exact P.zero_mem
private def planePolynomial(I:Ideal Seeds):Over 3 →ₐ[SeedField] (Polynomial (PlaneSlice I)):=
 (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ SeedField (sectionIdeal I 0 1))).comp
  (rootPolynomial SeedField).toAlgHom
private theorem planePolynomial_surjective(I:Ideal Seeds):
  Function.Surjective (planePolynomial I):=
 (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp
  (rootPolynomial SeedField).surjective
private theorem planePolynomial_ker(I:Ideal Seeds):
  RingHom.ker (planePolynomial I).toRingHom =
   (sectionIdeal I 0 1).map (incl SeedField):=by
 let e:=(rootPolynomial SeedField).toRingEquiv
 change RingHom.ker ((Polynomial.mapRingHom (Ideal.Quotient.mk (sectionIdeal I 0 1))).comp
  e.toRingHom)=_
 rw[←RingHom.comap_ker,Polynomial.ker_mapRingHom,Ideal.mk_ker,
  ←rootPolynomial_incl SeedField, ←Ideal.map_map]
 exact Ideal.comap_map_of_bijective e.toRingHom e.bijective
private def rootSliceEquiv(I:Ideal Seeds)(J:Ideal RootAmbient)
  (hseed:I.map rootSeeds≤J):
  RootSeedSection J ≃ₐ[SeedField]
   ((Polynomial (PlaneSlice I)) ⧸ (J.map (toOver 3)).map (planePolynomial I).toRingHom):=by
 let W:=J.map (toOver 3)
 let f:=planePolynomial I
 have hker:RingHom.ker f.toRingHom =
   (I.map rootSeeds).map (toOver 3)⊔Ideal.span {seedLine (0:Fin 3) 1}:=by
  rw[planePolynomial_ker]
  change ((I.map (toOver 2)⊔Ideal.span {seedLine (0:Fin 2) 1}).map (incl SeedField))=_
  rw[Ideal.map_sup,Ideal.map_map,incl_coeff, ←Ideal.map_map,Ideal.map_span,
   Set.image_singleton,incl_line]
 have hsmall:(I.map rootSeeds).map (toOver 3)≤W:=
  Ideal.map_mono (f:=toOver 3) hseed
 have hsup:W⊔(I.map rootSeeds).map (toOver 3)=W:=sup_eq_left.mpr hsmall
 have hW:W⊔RingHom.ker f.toRingHom=sectionIdeal J 0 1:=by
  rw[hker, ←sup_assoc,hsup]
 let g:=(Ideal.Quotient.mkₐ SeedField (W.map f.toRingHom)).comp f
 have hf:Function.Surjective f.toRingHom:=planePolynomial_surjective I
 have hg:Function.Surjective g:=Ideal.Quotient.mk_surjective.comp hf
 have hgker:RingHom.ker g.toRingHom=sectionIdeal J 0 1:=by
  change RingHom.ker ((Ideal.Quotient.mk (W.map f.toRingHom)).comp f.toRingHom)=_
  rw[←RingHom.comap_ker,Ideal.mk_ker,
   Ideal.comap_map_of_surjective f.toRingHom hf W,
   ←RingHom.ker_eq_comap_bot,hW]
 exact(Ideal.quotientEquivAlgOfEq SeedField hgker.symm).trans
  (Ideal.quotientKerAlgEquivOfSurjective hg)
private theorem quotient_rank{T B:Type} [Field T][Field B]
  (η:T →+* B)(P:Ideal (Polynomial T)):
  Module.finrank B ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η)) =
   Module.finrank T ((Polynomial T) ⧸ P):=by
 let:EuclideanDomain (Polynomial T):=Polynomial.instEuclideanDomain
 let:IsPrincipalIdealRing (Polynomial T):=EuclideanDomain.instIsPrincipalIdealRing
 let:P.IsPrincipal:=IsPrincipalIdealRing.principal P
 let p:=Submodule.IsPrincipal.generator P
 have hp:Ideal.span {p}=P:=Ideal.span_singleton_generator P
 rw[←hp,Ideal.map_span,Set.image_singleton,finrank_quotient_span_eq_natDegree,
  finrank_quotient_span_eq_natDegree]
 exact Polynomial.natDegree_map_eq_of_injective η.injective p
private theorem section_rank{F T B R:Type} [Field F][Field T][Field B]
  [CommRing R][Algebra F R][Algebra F B](η:T →+* B)(P:Ideal (Polynomial T))
  (e:R ≃ₐ[F] ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η))):
  Module.finrank F R=Module.finrank F B*Module.finrank T ((Polynomial T) ⧸ P):=by
 calc
  Module.finrank F R=Module.finrank F ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η)):=
   e.toLinearEquiv.finrank_eq
  _=Module.finrank F B*Module.finrank B ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η)):=
   (Module.finrank_mul_finrank F B _).symm
  _=_:=congrArg (Module.finrank F B * ·) (quotient_rank η P)
theorem proof:K1_14_2_4_1_1.c2:=by
 intro C₀ hC₀ J P hC _ hJ _ _
 let I:=seedEquation C₀
 let A:=CoordinateRing I
 let B:=PlaneSlice I
 let T:=ConstantSeedX C₀
 let:I.IsPrime:=show(seedEquation C₀).IsPrime from
  hC.kernel ▸ RingHom.ker_isPrime (genericSeedMap C₀)
 let:Field B:=(plane_field C₀ hC).toField
 let:CommRing A:=Ideal.Quotient.commRing I
 let φ:A →+* T:=seedCurveMap C₀ hC.kernel
 let b:A →+* B:=toSlice I 0 1
 let u:Seeds →+* A:=Ideal.Quotient.mk I
 let:Algebra A T:=φ.toAlgebra
 let:IsFractionRing A T:=hC.localized
 have hb:Function.Injective b:=toPlane_injective I
 let η:T →+* B:=IsFractionRing.lift (A:=A) (K:=T) (L:=B) (g:=b) hb
 have hηbase:η.comp φ=b:=by
  apply RingHom.ext
  intro x
  change η (algebraMap A T x)=b x
  exact IsFractionRing.lift_algebraMap (A:=A) (K:=T) (L:=B) (g:=b) hb x
 have hφ:φ.comp u=genericSeedMap C₀:=rfl
 have hbu:b.comp u=(Ideal.Quotient.mk (sectionIdeal I 0 1)).comp (toOver 2):=rfl
 have hη:η.comp (genericSeedMap C₀)=(Ideal.Quotient.mk (sectionIdeal I 0 1)).comp (toOver 2):=by
  rw[←hφ, ←RingHom.comp_assoc,hηbase,hbu]
 have hcomp:(planePolynomial I).toRingHom.comp (toOver 3) =
   (Polynomial.mapRingHom η).comp (genericRootMap C₀):=by
  change (Polynomial.mapRingHom (Ideal.Quotient.mk (sectionIdeal I 0 1))).comp
   ((rootPolynomial SeedField).toRingEquiv.toRingHom.comp (toOver 3))=_
  rw[root_coeff,genericRootMap_eq, ←RingHom.comp_assoc,Polynomial.mapRingHom_comp,
   ←hη, ←Polynomial.mapRingHom_comp,RingHom.comp_assoc]
 have hmap:(J.map (toOver 3)).map (planePolynomial I).toRingHom =
   P.map (Polynomial.mapRingHom η):=by
  rw[Ideal.map_map,hcomp, ←Ideal.map_map,hJ,generic_ideal C₀ hC]
 let e:=(rootSliceEquiv I J (seed_le C₀ hC J P hJ)).trans
  (Ideal.quotientEquivAlgOfEq SeedField hmap)
 exact section_rank η P e
end
end K1_14_2_4_1_1_2
end
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
namespace K1_14_2_2_7_2_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_7_2
open K1_14_2_3_1 (coord parameterMap slopeToSlice toSlice parameter_commutes)
open scoped Polynomial nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev seedIncl:Seeds →+* Ambient:=rootIncl.comp rootSeeds
private theorem seed_dominant{I:Ideal Ambient}(hI:Active I):
  Function.Injective ((Ideal.Quotient.mk I).comp seedIncl):=by
 let q:=(Ideal.Quotient.mk (I.map mapGenericSeed)).comp mapGenericSeed
 let e:SeedField →+* OverSeeds I:=algebraMap SeedField (OverSeeds I)
 have he:q.comp seedIncl=e.comp (algebraMap Seeds SeedField):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply]
    rw[←MvPolynomial.algebraMap_eq, ←IsScalarTower.algebraMap_apply FX Seeds SeedField]
    simp[q,rootIncl,rootSeeds,mapGenericSeed]
    rfl
  · intro i
    fin_cases i<;>simp[q,seedIncl,rootIncl,rootSeeds,mapGenericSeed,e,generic]<;>rfl
 let:Nontrivial (OverSeeds I):=Module.nontrivial_of_finrank_pos hI.seed_size.1
 apply(injective_iff_map_eq_zero ((Ideal.Quotient.mk I).comp seedIncl)).2
 intro f hf
 have hmem:seedIncl f∈I:=Ideal.Quotient.eq_zero_iff_mem.mp hf
 have hz:q (seedIncl f)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem mapGenericSeed hmem)
 have hzero:(e.comp (algebraMap Seeds SeedField)) f=0:=by
  rw[←he]
  exact hz
 have hinj:Function.Injective (e.comp (algebraMap Seeds SeedField)):=
  e.injective.comp (IsFractionRing.injective Seeds SeedField)
 exact hinj (hzero.trans (map_zero (e.comp (algebraMap Seeds SeedField))).symm)
theorem parameter_injective_of_active{I:Ideal Ambient}(hI:Active I):
  Function.Injective (parameterMap I 0 1):=by
 let u:Seeds →+* (Polynomial Seeds):=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
   ![Polynomial.X,Polynomial.C (MvPolynomial.X 0)+Polynomial.X*Polynomial.C (MvPolynomial.X 1)]
 let v:Seeds →+* (Polynomial FX):=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,0]
 let e:=MvPolynomial.finSuccEquiv FX 1
 let w:=MvPolynomial.uniqueAlgEquiv FX (Fin 1)
 have hv:(Polynomial.mapRingHom v).comp u =
   (Polynomial.mapRingHom w.toRingHom).comp e.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[u,v,e,w,MvPolynomial.finSuccEquiv_apply,MvPolynomial.uniqueAlgEquiv_apply,
     RingHom.comp_apply]
  · intro j
    fin_cases j
    · simp[u,e,MvPolynomial.finSuccEquiv_X_zero,RingHom.comp_apply]
    · change Polynomial.mapRingHom v (u (MvPolynomial.X 1)) =
       Polynomial.mapRingHom w.toRingHom (e (MvPolynomial.X (0:Fin 1).succ))
      rw[show e (MvPolynomial.X (0:Fin 1).succ)=Polynomial.C (MvPolynomial.X (0:Fin 1)) from
       MvPolynomial.finSuccEquiv_X_succ (R:=FX) (j:=(0:Fin 1))]
      simp[u,v,w,MvPolynomial.uniqueAlgEquiv_apply]
 have hu:Function.Injective u:=by
  apply Function.Injective.of_comp (f:=Polynomial.mapRingHom v)
  change Function.Injective ((Polynomial.mapRingHom v).comp u)
  rw[hv]
  exact(Polynomial.map_injective w.toRingHom w.injective).comp e.injective
 let g:=(Ideal.Quotient.mk I).comp seedIncl
 have hg:(Polynomial.mapRingHom g).comp u=parameterMap I 0 1:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[g,u,parameterMap,seedIncl,rootIncl,rootSeeds,RingHom.comp_apply]
    rfl
  · intro j
    fin_cases j <;>
     simp[g,u,parameterMap,seedIncl,rootIncl,rootSeeds,coord,RingHom.comp_apply]
 rw[←hg]
 exact(Polynomial.map_injective g (seed_dominant hI)).comp hu
private abbrev BeforeLocalization:=MvPolynomial (Fin 4) Seeds
private abbrev denominators:Submonoid BeforeLocalization:=
 Seeds⁰.map (MvPolynomial.C (σ:=Fin 4))
private def beforeBase:Ambient →+* BeforeLocalization:=MvPolynomial.map MvPolynomial.C
private def beforeLine:BeforeLocalization:=
 MvPolynomial.X 0+MvPolynomial.C (MvPolynomial.X 0)*MvPolynomial.X 1 -
  MvPolynomial.C (MvPolynomial.X 1)
private def beforeEval(I:Ideal Ambient):BeforeLocalization →+* (Polynomial (CoordinateRing I)):=
 MvPolynomial.eval₂Hom (parameterMap I 0 1) (fun i=>Polynomial.C (coord I i))
private theorem beforeEval_comp(I:Ideal Ambient):
  (beforeEval I).comp beforeBase=Polynomial.C.comp (Ideal.Quotient.mk I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[beforeEval,beforeBase,parameterMap]
   rfl
 · intro i
   simp[beforeEval,beforeBase,coord]
private theorem beforeEval_surjective(I:Ideal Ambient):Function.Surjective (beforeEval I):=by
 let u:=Polynomial.eval₂RingHom beforeBase
  (MvPolynomial.C (MvPolynomial.X 0):BeforeLocalization)
 have he:(beforeEval I).comp u=Polynomial.mapRingHom (Ideal.Quotient.mk I):=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,u,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
     Polynomial.coe_mapRingHom,Polynomial.map_C]
    exact RingHom.congr_fun (beforeEval_comp I) a
  · simp[u,beforeEval,parameterMap]
 have hs:Function.Surjective ((beforeEval I).comp u):=by
  rw[he]
  exact Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
 exact Function.Surjective.of_comp (f:=beforeEval I) (g:=u) hs
private theorem localized_beforeBase:
  (algebraMap BeforeLocalization SeedAmbient).comp beforeBase=seedBase:=by
 change (MvPolynomial.map (algebraMap Seeds SeedField)).comp beforeBase=seedBase
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,beforeBase,seedBase,MvPolynomial.map_C]
   rfl
 · intro i
   simp only[RingHom.comp_apply,beforeBase,seedBase,MvPolynomial.map_X]
private theorem localized_beforeLine:
  algebraMap BeforeLocalization SeedAmbient beforeLine=seedLine 0 1:=by
 change MvPolynomial.map (algebraMap Seeds SeedField) beforeLine=seedLine 0 1
 simp only[beforeLine,map_add,map_mul,map_sub,MvPolynomial.map_X,MvPolynomial.map_C,
  seedLine,generic]
private theorem evaluation_square(I:Ideal Ambient):
  (Ideal.Quotient.mk (seedIdeal I)).comp (algebraMap BeforeLocalization SeedAmbient) =
   (slopeToSlice I 0 1).comp (beforeEval I):=by
 change (Ideal.Quotient.mk (seedIdeal I)).comp (MvPolynomial.map (algebraMap Seeds SeedField))=_
 apply MvPolynomial.ringHom_ext
 · intro a
   change Ideal.Quotient.mk (seedIdeal I)
     (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.C a)) =
    slopeToSlice I 0 1 (beforeEval I (MvPolynomial.C a))
   rw[MvPolynomial.map_C,beforeEval,MvPolynomial.eval₂Hom_C]
   have h:=(RingHom.congr_fun (parameter_commutes I 0 1) a).symm
   change Ideal.Quotient.mk (K1_14_2_3_1.sectionIdeal I 0 1)
     (MvPolynomial.C (algebraMap Seeds SeedField a)) =
    slopeToSlice I 0 1 (parameterMap I 0 1 a) at h
   change Ideal.Quotient.mk (K1_14_2_3_1.sectionIdeal I 0 1)
     (MvPolynomial.C (algebraMap Seeds SeedField a)) =
    slopeToSlice I 0 1 (parameterMap I 0 1 a)
   exact h
 · intro i
   change Ideal.Quotient.mk (seedIdeal I)
     (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.X i)) =
    slopeToSlice I 0 1 (beforeEval I (MvPolynomial.X i))
   rw[MvPolynomial.map_X,beforeEval,MvPolynomial.eval₂Hom_X',slopeToSlice,
    Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,toSlice,coord,Ideal.quotientMap_mk,
    MvPolynomial.map_X]
   rfl
abbrev sectionAlgebra(I:Ideal Ambient):
  Algebra ((Polynomial (CoordinateRing I))) (JetSeedSection I):=
 (slopeToSlice I 0 1).toAlgebra
abbrev seedDenominators(I:Ideal Ambient):Submonoid ((Polynomial (CoordinateRing I))):=
 Seeds⁰.map (parameterMap I 0 1)
theorem localization_of_seed_section(I:Ideal Ambient):
  letI:Algebra ((Polynomial (CoordinateRing I))) (JetSeedSection I):=sectionAlgebra I
  IsLocalization (seedDenominators I) (JetSeedSection I):=by
 let:Algebra ((Polynomial (CoordinateRing I))) (JetSeedSection I):=sectionAlgebra I
 have hden:denominators.map (beforeEval I)=seedDenominators I:=by
  change (Seeds⁰.map (MvPolynomial.C (σ:=Fin 4)).toMonoidHom).map
   (beforeEval I).toMonoidHom=Seeds⁰.map (parameterMap I 0 1).toMonoidHom
  rw[Submonoid.map_map]
  congr 1
  apply MonoidHom.ext
  intro a
  exact MvPolynomial.eval₂Hom_C _ _ _
 rw[←hden]
 apply IsLocalization.of_surjective (S':=JetSeedSection I) denominators SeedAmbient
  (beforeEval I) (beforeEval_surjective I) (Ideal.Quotient.mk (seedIdeal I))
  Ideal.Quotient.mk_surjective (evaluation_square I)
 rw[Ideal.mk_ker,seedIdeal]
 apply sup_le
 · rw[←localized_beforeBase, ←Ideal.map_map]
   apply Ideal.map_mono
   rw[Ideal.map_le_iff_le_comap]
   intro a ha
   change beforeEval I (beforeBase a)=0
   rw[show beforeEval I (beforeBase a)=Polynomial.C (Ideal.Quotient.mk I a)
     from RingHom.congr_fun (beforeEval_comp I) a,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
 · rw[←localized_beforeLine,Ideal.span_singleton_le_iff_mem]
   apply Ideal.mem_map_of_mem
   change beforeEval I beforeLine=0
   simp[beforeEval,beforeLine,parameterMap]
private theorem affine_dimension(k A:Type)[Field k][CommRing A][IsDomain A]
  [Algebra k A][Algebra.FiniteType k A]:
  ∃d:ℕ,ringKrullDim A=(d:WithBot ℕ∞)∧Algebra.trdeg k A=(d:Cardinal):=by
 obtain⟨d,g,hg,hfin⟩:=exists_finite_inj_algHom_of_fg k A
 let R:=MvPolynomial (Fin d) k
 let:Algebra R A:=g.toRingHom.toAlgebra
 let:Module.Finite R A:=hfin
 let:Algebra.IsIntegral R A:=Algebra.IsIntegral.of_finite R A
 let:FaithfulSMul R A:=(faithfulSMul_iff_algebraMap_injective R A).mpr hg
 let:IsScalarTower k R A:=IsScalarTower.of_algHom g
 have hdim:ringKrullDim R=(d:WithBot ℕ∞):=by
  simp[R,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
 refine⟨d, ?_, ?_⟩
 · rw[←hdim]
   apply le_antisymm
   · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
     intro a b hab
     exact Ideal.IsIntegral.under_lt_under (R:=R) (show a.asIdeal<b.asIdeal from hab)
   · rw[hdim]
     obtain⟨l,hl⟩:=Order.le_krullDim_iff.mp hdim.ge
     let:l.head.asIdeal.IsPrime:=l.head.isPrime
     have hbot:(⊥ : Ideal A).under R≤l.head.asIdeal:=by
      change Ideal.comap (algebraMap R A) ⊥ ≤ l.head.asIdeal
      rw[←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp
       (FaithfulSMul.algebraMap_injective R A)]
      exact bot_le
     obtain⟨P,_,hP,hhead⟩:=
      Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal A) hbot
     let:P.IsPrime:=hP
     let:P.LiesOver l.head.asIdeal:=⟨hhead.symm⟩
     obtain⟨L,hL,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp l P
     exact Order.le_krullDim_iff.mpr ⟨L,hL.trans hl⟩
 · let:Algebra.IsAlgebraic R A:=Algebra.IsAlgebraic.of_finite R A
   simpa[R,trdeg_eq_zero (R:=R) (A:=A),Cardinal.mk_fin] using
    (trdeg_add_eq (A:=A) k R).symm
private theorem trdeg_seedField:Algebra.trdeg FX SeedField=2:=by
 have:FaithfulSMul Seeds SeedField:=(faithfulSMul_iff_algebraMap_injective Seeds SeedField).mpr (IsFractionRing.injective Seeds SeedField)
 let:Algebra.IsAlgebraic Seeds SeedField:=IsLocalization.isAlgebraic SeedField Seeds⁰
 simpa[Seeds,trdeg_eq_zero (R:=Seeds) (A:=SeedField),Cardinal.mk_fin] using
  (trdeg_add_eq (A:=SeedField) FX Seeds).symm
private theorem regular_denominators{I:Ideal Ambient} [I.IsPrime](hI:Active I):
  seedDenominators I≤(Polynomial (CoordinateRing I))⁰:=
 map_le_nonZeroDivisors_of_injective (parameterMap I 0 1) (parameter_injective_of_active hI) le_rfl
private theorem seed_section_domain{I:Ideal Ambient} [I.IsPrime](hI:Active I):
  IsDomain (JetSeedSection I):=by
 let:Algebra ((Polynomial (CoordinateRing I))) (JetSeedSection I):=sectionAlgebra I
 let:IsLocalization (seedDenominators I) (JetSeedSection I):=localization_of_seed_section I
 exact IsLocalization.isDomain_of_le_nonZeroDivisors (JetSeedSection I) (regular_denominators hI)
private theorem section_constants(I:Ideal Ambient)(a:FX):
  algebraMap FX (JetSeedSection I) a =
   slopeToSlice I 0 1 (algebraMap FX (Polynomial (CoordinateRing I)) a):=by
 change Ideal.Quotient.mk (seedIdeal I) (MvPolynomial.C (algebraMap FX SeedField a)) =
  slopeToSlice I 0 1 (Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.C a)))
 rw[slopeToSlice,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,toSlice,
  Ideal.quotientMap_mk,MvPolynomial.map_C]
 rfl
private theorem trdeg_of_localization(k R S:Type)[Field k][CommRing R][CommRing S]
  [IsDomain R][IsDomain S][Algebra k R][Algebra k S] [hAlg:Algebra R S]
  [FaithfulSMul k R](M:Submonoid R) [hLoc:IsLocalization M S]
  (hM:M≤R⁰)
  (hcomp:∀x:k,algebraMap k S x=algebraMap R S (algebraMap k R x)):
  Algebra.trdeg k S=Algebra.trdeg k R:=by
 let:IsScalarTower k R S:=IsScalarTower.of_algebraMap_eq hcomp
 let:FaithfulSMul R S:=(faithfulSMul_iff_algebraMap_injective R S).mpr
  (IsLocalization.injective S hM)
 let:Algebra.IsAlgebraic R S:=IsLocalization.isAlgebraic S M
 simpa only[trdeg_eq_zero (R:=R) (A:=S),add_zero] using
  (trdeg_add_eq (A:=S) k R).symm
private theorem trdeg_polynomial(k R:Type)[Field k][CommRing R][IsDomain R]
  [Algebra k R][FaithfulSMul k R]:
  Algebra.trdeg k (Polynomial R)=Algebra.trdeg k R+1:=by
 let:FaithfulSMul R (Polynomial R):=(faithfulSMul_iff_algebraMap_injective R (Polynomial R)).mpr
  Polynomial.C_injective
 simpa only[Polynomial.trdeg_of_isDomain] using (trdeg_add_eq (A:=(Polynomial R)) k R).symm
private theorem trdeg_section_over_constants{I:Ideal Ambient} [I.IsPrime]
  [IsDomain (JetSeedSection I)](hI:Active I):
  Algebra.trdeg FX (JetSeedSection I)=Algebra.trdeg FX (CoordinateRing I)+1:=by
 let R:=CoordinateRing I
 let S:=JetSeedSection I
 let:FaithfulSMul FX R:=
  (faithfulSMul_iff_algebraMap_injective FX R).mpr (algebraMap FX R).injective
 let:FaithfulSMul FX (Polynomial R):=
  (faithfulSMul_iff_algebraMap_injective FX (Polynomial R)).mpr (algebraMap FX (Polynomial R)).injective
 have hloc:=trdeg_of_localization FX (Polynomial R) S (hAlg:=sectionAlgebra I)
  (seedDenominators I) (hLoc:=localization_of_seed_section I)
  (regular_denominators hI) (section_constants I)
 exact hloc.trans (trdeg_polynomial FX R)
theorem proof:K1_14_2_2_7_2.c1:=by
 intro I hI
 let S:=JetSeedSection I
 let:I.IsPrime:=hI.prime
 let:IsDomain S:=seed_section_domain hI
 refine⟨?_, ?_⟩
 · intro htop
   have hsub:Subsingleton S:=Ideal.Quotient.subsingleton_iff.mpr htop
   exact zero_ne_one (hsub.elim (0:S) 1)
 obtain⟨d,hd,ht⟩:=affine_dimension FX (CoordinateRing I)
 have hd':d=2:=by
  rw[hI.dimension] at hd
  exact_mod_cast hd.symm
 have htotal:Algebra.trdeg FX S=3:=by
  rw[trdeg_section_over_constants hI,ht,hd']
  norm_num
 let:FaithfulSMul SeedField S:=
  (faithfulSMul_iff_algebraMap_injective SeedField S).mpr (algebraMap SeedField S).injective
 have htower:=trdeg_add_eq (A:=S) FX SeedField
 rw[trdeg_seedField,htotal] at htower
 have hrel:Algebra.trdeg SeedField S=1:=by
  apply Cardinal.eq_of_add_eq_add_left (a:=2)
  · exact htower.trans (by norm_num)
  · simp
 obtain⟨e,he,hte⟩:=affine_dimension SeedField S
 have he':e=1:=by
  rw[hrel] at hte
  exact_mod_cast hte.symm
 simpa[he'] using he
end
end K1_14_2_2_7_2_1
end
section
set_option maxHeartbeats 1000000
namespace K1_14_2_3_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3
open scoped Polynomial
private theorem seedImage_ne_bot(I:Ideal Ambient)[I.IsPrime][Nontrivial (JetSeedSection I)]
  [Module.Finite SeedField (JetSeedSection I)]:seedImage I≠ ⊥ := by
 have hf:=Module.Finite.of_injective (planeToJet I).toLinearMap (planeToJet_injective I)
 intro h
 rw[h] at hf
 let e:=lineQuotientEquiv (⊥ : Ideal Seeds)
 have he:(⊥ : Ideal Seeds).map lineRestriction= ⊥ := Ideal.map_bot
 have e':PlaneSlice (⊥ : Ideal Seeds) ≃ₐ[SeedField]
   ((Polynomial SeedField) ⧸ (⊥ : Ideal (Polynomial SeedField))):=he ▸ e
 exact Polynomial.not_finite
  (Module.Finite.equiv (e'.trans (AlgEquiv.quotientBot SeedField (Polynomial SeedField))).toLinearEquiv)
private theorem seedImage_not_maximal(I:Ideal Ambient)[Nontrivial (JetSeedSection I)]:
  ¬ (seedImage I).IsMaximal:=by
 intro hM
 let P:=seedImage I
 let B:=CoordinateRing P
 let:P.IsMaximal:=hM
 let:Field B:=Ideal.Quotient.field P
 let:Module.Finite FX B:=finite_of_finite_type_of_isJacobsonRing FX B
 let f:Seeds →ₐ[FX] (Polynomial B):=
  ⟨parameterMap P 0 1,by
   intro a
   change parameterMap P 0 1 (MvPolynomial.C a)=Polynomial.C (algebraMap FX B a)
   simp[parameterMap]
   rfl⟩
 have hdim:=trdeg_le_of_injective f (plane_parameter_injective I)
 rw[MvPolynomial.trdeg_of_isDomain, ←trdeg_add_eq FX B (A:=(Polynomial B)),
  trdeg_eq_zero (R:=FX) (A:=B),Polynomial.trdeg_of_isDomain,zero_add] at hdim
 have hbad:(2:Cardinal.{0})≤1:=by
  simpa only[Cardinal.lift_id,Cardinal.mk_fin,Nat.cast_ofNat] using hdim
 have hn:(2:ℕ)≤1:=by exact_mod_cast hbad
 omega
private theorem seedImage_height(I:Ideal Ambient)[I.IsPrime][Nontrivial (JetSeedSection I)]
  [Module.Finite SeedField (JetSeedSection I)]:(seedImage I).height=1:=by
 let P:=seedImage I
 let:P.IsPrime:=seedImage_prime I
 have hP0:(⊥ : Ideal Seeds)<P:=bot_lt_iff_ne_bot.mpr (seedImage_ne_bot I)
 have hlo:1≤P.height:=by
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime hP0
 obtain⟨M,hM,hPM⟩:=P.exists_le_maximal (Ideal.IsPrime.ne_top ‹P.IsPrime›)
 let:M.IsPrime:=hM.isPrime
 have hlt:P<M:=lt_of_le_of_ne hPM (by
  intro h
  have hmax:P.IsMaximal:=by rw[h];exact hM
  exact seedImage_not_maximal I hmax)
 have hdim:ringKrullDim Seeds=2:=by
  rw[MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  norm_num[Nat.card_eq_fintype_card]
 have hhi:M.height≤2:=by
  have h:=Ideal.height_le_ringKrullDim_of_isPrime (I:=M)
  rw[hdim] at h
  exact WithBot.coe_le_coe.mp h
 have hP:=(Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hhi
 have hle:P.height≤1:=
  (ENat.add_le_add_iff_right (by simp:(1:ℕ∞)≠ ⊤)).mp hP
 exact hle.antisymm hlo
theorem proof:K1_14_2_3.c1:=by
 intro I h
 let:I.IsPrime:=h.1
 let:Module.Finite SeedField (JetSeedSection I):=h.2.2.1
 let:Nontrivial (JetSeedSection I):=Module.nontrivial_of_finrank_pos h.2.2.2
 let P:=seedImage I
 let:P.IsPrime:=seedImage_prime I
 have:UniqueFactorizationMonoid FX:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 have:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 obtain⟨F,hmem,hprime⟩:=Ideal.IsPrime.exists_mem_prime_of_ne_bot
  (seedImage_prime I) (seedImage_ne_bot I)
 have hspan:P=Ideal.span {F}:=
  Ideal.eq_span_singleton_of_height_eq_one (seedImage_height I) hmem hprime
 refine⟨F,hprime.irreducible,hspan, ?_, ?_⟩
 · by_contra! hz
   have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
   have hc:F.coeff 0≠0:=by
    intro h0
    exact hprime.ne_zero (by simpa[h0] using he)
   exact hprime.not_isUnit (he ▸ hc.isUnit.map MvPolynomial.C)
 · have hbound:=LinearMap.finrank_le_finrank_of_injective
    (f:=(planeToJet I).toLinearMap) (planeToJet_injective I)
   have hd:Module.finrank SeedField (PlaneSlice P)=F.totalDegree:=by
    rw[(lineQuotientEquiv P).toLinearEquiv.finrank_eq,hspan,Ideal.map_span,Set.image_singleton,
     finrank_quotient_span_eq_natDegree,totalDegree_lineRestriction]
   exact hd ▸ hbound
end
end K1_14_2_3_1
end
end
end
end
