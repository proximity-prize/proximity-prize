import ProximityPrize.SubmissionLower.LegacyPart132
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
namespace abk.a5m.Orbit.lMK
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:a5j}{t:Finset K}{a d m n:ℕ}{z:K}
abbrev J:=Fin 3
abbrev Space(E:Type) [CommRing E]:=MvPolynomial J E
abbrev Series:=Space (Polynomial K)
abbrev Forms:=Space Generic
abbrev gen:=MvPolynomial.map (σ:=J) toGeneric
def jet(g:a5j)(z:K)(j:J):=Polynomial.hasseDeriv j.val (g z)
def j4k(g:a5j)(z:K):=toGeneric ∘ jet g z
theorem f40(g:a5j)(z:K):jet g z 0=g z:=by
 change Polynomial.hasseDeriv 0 _=_
 simp
theorem j4P(g:a5j)(z:K)(p:Series):
  eval (j4k g z) (gen p)=toGeneric (eval (jet g z) p):=by
 rw[j4k,gen,eval_map,eval₂_comp]
def wt:J→ℕ:= ![55,178,356]
def group(j:J):Fin 2:=if j=0 then 0 else 1
def cost(k:Fin 2):J→ℕ:=fun j=>wt j*j4n group k j
def Bound{E:Type} [CommRing E](n:ℕ)(p:Space E):Prop:=
 ∀k:Fin 2,abo (cost k) n p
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
theorem sent(p:DifferentialPolynomial K 2)(g:a5j)(z:K):
  eval (jet g z) (send p)=differentialSpecialization p (g z):=by
 suffices (eval (jet g z)).comp send =
  (differentialSpecializationHom (d:=2) (g z)).toRingHom from DFunLike.congr_fun this p
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[send,differentialSpecializationHom]
 rintro (_|j)<;>simp[send,jet,differentialSpecializationHom]
theorem lNe{u:kYg 2}(hu:totalJetDegree u≤178)
  (hv:fullDerivativeJetWeight u≤55)(c:K):
  Bound 9790 (send (monomial u c)):=by
 intro k
 fin_cases k
 · apply abo.mono (m:=0+Finsupp.weight (Geometry.fee 2 0 55 0) u)
   · apply abo.term
     · rw[send,eval₂Hom_C,RingHom.comp_apply]
       exact abo.const _
     rintro (_|j)<;>rw[send,eval₂Hom_X']
     · exact abo.const _
     apply(abo.var _).mono
     fin_cases j<;>simp[cost,group,j4n,wt,Geometry.fee,Fin.ext_iff]
   rw[Geometry.kY4]
   omega
 · apply abo.mono (m:=0+Finsupp.weight (Geometry.fee 2 0 0 178) u)
   · apply abo.term
     · rw[send,eval₂Hom_C,RingHom.comp_apply]
       exact abo.const _
     rintro (_|j)<;>rw[send,eval₂Hom_X']
     · exact abo.const _
     apply(abo.var _).mono
     fin_cases j<;>simp[cost,group,j4n,wt,Geometry.fee,Fin.ext_iff]
   rw[Geometry.kY4]
   omega
end abk.a5m.Orbit.lMK
end
end
section
set_option maxHeartbeats 350000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace abk.a5m.Orbit.lMK
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:a5j}{t:Finset K}{a d m n:ℕ}{z:K}
attribute [local irreducible] source
theorem lNj{L D:ℕ}{p:DifferentialPolynomial K 2}
  (h:∀e∈p.support,e∈source 2 55 178 L D):Bound 9790 (send p):=by
 intro k
 rw[as_sum p,map_sum]
 refine abo.sum fun u hu=> ?_
 have hv:=abk.k0s (d:=2) (W:=55) (B:=178) (L:=L) (K:=D) (h u hu)
 exact lNe hv.1 hv.2.1 _ k
theorem dKG{H:ℕ}(h:Packet r g t a)(hd:a≤d)
  (hm:0< m)(cut:ℕ→ℕ)(hs:262144*kYu 2 55 178 m H cut <
  k0v 2 55 178 (m*176547) d H):
  ∃p:Series,p≠0∧Bound 9790 p∧ ∀z∈t,eval (jet g z) p=0:=by
 have hu: ∑_:I,kYu 2 55 178 m H cut <
   k0v 2 55 178 (m*176547) d H:=by
  rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  exact hs
 let w:I→ Polynomial K:=fun i=>Polynomial.C (r i)
 have hw:∀i,(w i).natDegree≤1:=by intro i;simp[w]
 obtain⟨L,_,hc⟩:=kZM P1.node w hw (fun _=>m) (fun _=>cut) hu
 let q:=MvPolynomial.map (Polynomial.evalRingHom (0:K)) L.Q
 refine⟨send q,fun he=>L.unit 0 ((rewind q).symm.trans (by rw[he,map_zero])),?_,?_⟩
 · refine lNj (p:=q) (L:=m*176547) (D:=d) (fun u hu=>L.support u ?_)
   exact support_map_subset (Polynomial.evalRingHom (0:K)) L.Q hu
 intro z hz
 rw[sent]
 apply kYs P1.node w L (fun _=>m) hc (Nat.mul_pos hm Dp) 0 (g z)
  ((h.degree z hz).trans hd) (marks r (g z))
 · rw[sum_const,smul_eq_mul,mul_comm m]
   exact Nat.mul_le_mul_right m (h.mass z hz)
 intro i hi
 rw[show w i=Polynomial.C (r i) from rfl,Polynomial.eval_C]
 exact(mem_filter.mp hi).2
theorem equation(h:Packet r g t a)(hd:a≤127606):
  ∃p:Series,p≠0∧Bound 9790 p∧ ∀z∈t,eval (jet g z) p=0:=
 dKG h hd (m:=129) Dp _ kYi.aef
theorem injective (h : Packet r g t a) : Set.InjOn (j4k g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x 0) = toGeneric (jet g y 0) := congrFun he 0
  rw [f40,f40] at hv
  exact h.inj hx hy (j4w hv)
theorem lNq(i:J):0<wt i:=by fin_cases i<;>decide
theorem wsz(i:J):wt i≤356:=by fin_cases i<;>decide
theorem lNp(i:J):(wt i:Generic)≠0:=by
 have hk:(wt i:K)≠0:=fun hz=>Nat.not_dvd_of_pos_of_lt (lNq i)
  ((wsz i).trans_lt (by decide:356<2130706433))
  ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
 simpa using (map_ne_zero_iff (toGeneric.comp Polynomial.C)
  (toGeneric.comp Polynomial.C).injective).mpr hk
end abk.a5m.Orbit.lMK
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.lMK
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:a5j}{t:Finset K}{a d m n:ℕ}{z:K}
section
abbrev At:=J→Generic
abbrev Seg:=Blocks group
abbrev lI5:=MvPolynomial Seg Generic
abbrev budget:ℕ:=380000*9790
def lM3(j:ℕ):=if j=3 then 9792 else budget
theorem lM1(j:ℕ):9792≤lM3 j:=by
 rw[lM3];split<;>decide
theorem lJk:Nat.card J=3:=by simp[J]
theorem aav:kYe group 3:=by
 intro n
 let b:Fin 2→ℕ:=fun i=>if i=0 then 1 else 2
 have he:(∏i,(n+Fintype.card (Block group i)).choose (Fintype.card (Block group i))) =
   ∏i,(n+b i).choose (b i):=by
  apply prod_congr rfl
  intro i _
  have h:Fintype.card (Block group i)=b i:=by fin_cases i<;>decide+kernel
  rw[h]
 rw[lJk]
 refine le_trans (le_of_eq ?_) (show(∏i,(n+b i).choose (b i))≤_ from ?_)
 · convert he using 1
   simp only[←Nat.card_eq_fintype_card]
 rw[Fin.prod_univ_succ,Fin.prod_univ_succ]
 norm_num[b]
 have ht:=Nat.add_one_mul_choose_eq (n+2) 2
 rw[show n+3=n+2+1 by omega,mul_comm 3]
 exact(Nat.mul_le_mul_right _ (show n+1≤n+2+1 by omega)).trans_eq ht
theorem j4x{p:Forms}(h:Bound n p)(c:At):
  ∃Q:lI5,Q.totalDegree≤n∧seg group Q=pull wt c p:=by
 exact k0k (b:=group) (fun i=>abo.power (h i) c)
structure aAv(g:a5j) (t:Finset K) (L:ℕ) where
 c:At
 T:Finset At
 P:Ideal lI5
 dense:kYc L (T.image (j4G group)) P
 apx:∀x∈T, ∃z∈t,project wt c x=j4k g z
theorem agx(h:Packet r g t a):
  dWr lM3 (Nat.card J)*3<t.card * ∏i,wt i:=by
 rw[lJk]
 refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h.aaS)
 rw[show(∏i:J,wt i)=55*178*356 by norm_num[wt,Fin.prod_univ_succ,J]]
 decide+kernel
end
section
theorem aAv.lKN(V:aAv g t (9792)){p:Forms}
  (hne:p≠0)(hp:Bound 9790 p)(hz:∀z∈t,eval (j4k g z) p=0):
  dim V.P≤2:=by
 obtain⟨Q,hQ,heq⟩:=j4x hp V.c
 have hc:1<((9792:ℕ):ℚ):=by exact_mod_cast (show 1<9792 by omega)
 have hd:(Fintype.card (Fin 2):ℚ)<((9792:ℕ):ℚ):=by
  rw[Fintype.card_fin];exact_mod_cast (show 2<9792 by omega)
 have hm:Q∈V.P:=by
  refine V.dense.avw (by linarith) (by decide:0<1) ?_ ?_
  · intro x hx
    obtain⟨y,hy,rfl⟩:=mem_image.mp (mem_filter.mp hx).1
    obtain⟨z,hz',hproj⟩:=V.apx y hy
    rw[afF,aeval_eq_eval,k0j,heq,kYS,hproj,hz z hz']
  · rw[Nat.cast_one,mul_one]
    exact_mod_cast (hQ.trans_lt (show 9790<9792 by omega))
 have hP:(graph group Generic).IsPrime:=RingHom.ker_isPrime _
 have hn:Q∉graph group Generic:=by
  rw[graph,RingHom.mem_ker,heq]
  exact(map_ne_zero_iff _ (kZW _ lNq _)).mpr hne
 have hu:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hP (f:=Q) hn le_rfl).1
 have hr:dim V.P≤dim (graph group Generic⊔Ideal.span {Q}):=
  natDegree_affineHilbertPolynomial_le_of_le
   (sup_le (V.dense.kZc hc hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
 exact(hr.trans hu).trans_eq (congrArg (· - 1) ((dKI _).trans lJk))
abbrev j4g(g:a5j) (t:Finset K):=aAv g t budget
theorem choose(h:Packet r g t a){p:Forms}
  (hne:p≠0)(hp:Bound 9790 p)(hz:∀z∈t,eval (j4k g z) p=0):
  Nonempty (j4g g t):=by
 have hcard:=agx h
 rw[←Finset.card_image_of_injOn (injective h)] at hcard
 obtain⟨c,T,hT,hproj⟩:=kY9 lNq lNp (t.image (j4k g))
 rw[←hT] at hcard
 let R':=lM3
 let y:ℕ→ℚ:=fun i=>(dWr R' i:ℚ)
 have hpos (i:ℕ):0<y i:=by
  unfold y
  exact_mod_cast (lGP R' (fun j=>lt_of_lt_of_le Dp (lM1 j)) i)
 obtain⟨P,hcl,hu⟩:=aav.choose (T:=T) (p:=y) (by simp[y,dWr]) hpos
  (by unfold y;exact_mod_cast hcard)
 have hv:kYc (R' (dim P)) (T.image (j4G group)) P:=by
  refine⟨y,hpos,?_,hcl⟩
  change (dWr R' (dim P-1):ℚ)*R' (dim P)≤dWr R' (dim P)
  suffices hh:dWr R' (dim P-1)*R' (dim P)=dWr R' (dim P) by
   exact_mod_cast hh.le
  conv=>rhs;rw[←Nat.sub_add_cancel hcl.positive,dWr,Nat.sub_add_cancel hcl.positive]
 have hm:∀x∈T, ∃z∈t,project wt c x=j4k g z:=by
  intro x hx
  obtain⟨z,hz,hv⟩:=mem_image.mp (hproj x hx)
  exact⟨z,hz,hv.symm⟩
 by_cases hd:dim P=3
 · have hr:R' (dim P)=9792:=by simp[R',lM3,hd]
   rw[hr] at hv
   let V:aAv g t (9792):=⟨c,T,P,hv,hm⟩
   have hh:dim P≤2:=V.lKN hne hp hz
   omega
 · have hr:R' (dim P)=budget:=by simp[R',lM3,hd]
   rw[hr] at hv
   exact⟨⟨c,T,P,hv,hm⟩⟩
theorem Bound.auA{p:Series}(hp:Bound n p)(φ:Polynomial K →+* Generic):
  Bound n (MvPolynomial.map φ p):=fun k=>(hp k).auA _
theorem sample(h:Packet r g t a){p:Series}(hn:p≠0)(hc:Bound 9790 p)
  (hv:∀z∈t,eval (jet g z) p=0):Nonempty (j4g g t):=by
 refine choose h ((map_ne_zero_iff _ (MvPolynomial.map_injective _ j4w)).mpr hn)
  (hc.auA toGeneric) (fun z hz=> ?_)
 rw[j4P,hv z hz,map_zero]
end
section
namespace aAv
variable(V:j4g g t)
abbrev lLj:=V.T.image (j4G group)
abbrev sample:=agI V.lLj V.P
def aaR:Finset K:=t.filter fun z=>
 ∃x,j4G group x∈V.sample∧project wt V.c x=j4k g z
theorem sub:V.aaR⊆t:=filter_subset _ _
theorem labelled(y:Seg→Generic)(hy:y∈V.sample):
  ∃z∈V.aaR, ∃x,y=j4G group x∧project wt V.c x=j4k g z:=by
 obtain⟨x,hx,rfl⟩:=mem_image.mp (mem_filter.mp hy).1
 obtain⟨z,hz,hp⟩:=V.apx x hx
 exact⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
set_option linter.unusedSectionVars false in
include V in
theorem aaS:(Fintype.card (Fin 2):ℚ)<budget:=by
 rw[Fintype.card_fin]
 exact_mod_cast (show 2<budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem one_lt:1<(budget:ℚ):=by
 exact_mod_cast (show 1<budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem j4B:0<(budget:ℚ):=by linarith [V.one_lt]
def floor:Ideal (Forms):=V.P.comap (j4y group)
def aPx:Ideal (Forms):=kYP wt V.c V.floor
theorem prime:V.aPx.IsPrime:=kZU (V.dense.prime.comap _)
variable{p:Forms}
theorem on{z:K}(hp:p∈V.aPx)(hz:z∈V.aaR):
  eval (j4k g z) p=0:=by
 obtain⟨x,hx,he⟩:=(mem_filter.mp hz).2
 have hv:=(mem_filter.mp hx).2 _ (show j4y group (pull wt V.c p)∈V.P from hp)
 rwa[aeval_eq_eval,k0h,kYS,he] at hv
theorem identity(h:Bound n p)(he:n<budget)(hv:∀z∈V.aaR,eval (j4k g z) p=0):p∈V.aPx:=by
 obtain⟨Q,hQ,hq⟩:=j4x h V.c
 have hm:Q∈V.P:=by
  refine V.dense.avw V.j4B (by decide:0<1) ?_ ?_
  · intro y hy
    obtain⟨z,hz,x,rfl,hx⟩:=V.labelled y hy
    rw[afF,aeval_eq_eval,k0j,hq,kYS,hx,hv z hz]
  · rw[Nat.cast_one,mul_one];exact_mod_cast hQ.trans_lt he
 have hm':=V.dense.j4t V.one_lt V.aaS Q
 rw[hq] at hm'
 change j4y group (pull wt V.c p)∈V.P
 simpa only[sub_sub_cancel] using V.P.sub_mem hm hm'
end aAv
end
section
variable{V:j4g g t}{i:J}{p:Series}
section
structure Regular(V:j4g g t) (i:J) (p:Series):Prop where
 zero:gen p∈V.aPx
 cap:Bound 9790 p
 last:∀j∈p.vars,j.val≤ i.val
 diff:gen (pderiv i p)∉V.aPx
theorem lM0{q:Forms}(hp:Bound 9790 q):q.totalDegree≤19580:=by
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
 have hh:=lNq j
 unfold cost j4n
 rcases show group j=0∨group j=1 from by omega with h | h<;>simp[h]<;>omega
theorem reduce(V:j4g g t)(hn:gen p≠0)(hv:gen p∈V.aPx)
  (hp:Bound 9790 p)(m:ℕ)(hm:(gen p).totalDegree≤ m):
  ∃i q,Regular V i q:=by
 induction m using Nat.strong_induction_on generalizing p with
 | ind m ih=>
  have hu:(gen p).vars.Nonempty:=by
   by_contra hx
   have he:=vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hx)
   have hc:(gen p).coeff 0≠0:=fun hz=>hn (by rw[he,hz,map_zero])
   have hunit:IsUnit (gen p):=he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
   exact V.prime.ne_top (Ideal.eq_top_of_isUnit_mem V.aPx hv hunit)
  let i:=(gen p).vars.max' hu
  have hi:i∈(gen p).vars:=max'_mem _ _
  let q:=pderiv i p
  by_cases hq:gen q∈V.aPx
  · have hd:(gen p).totalDegree<2130706433:=(lM0 (hp.auA toGeneric)).trans_lt (by decide:19580<2130706433)
    have he:gen q=pderiv i (gen p):=by rw[gen,←pderiv_map]
    have ha:=aoT hd hi
    have hb:=aBF _ ha
    exact ih (gen q).totalDegree (by rw[he];omega) (by rwa[he]) hq
     (fun k=>((hp k).pd _).mono (Nat.sub_le ..)) le_rfl
  refine⟨i,p,hv,hp,fun j hj=> ?_,hq⟩
  have hh:j∈(gen p).vars:=by rwa[gen,vars_map_of_injective _ j4w]
  exact show j≤ i from le_max' _ _ hh
theorem regular(h:Packet r g t a)(hd:a≤127606):
  ∃(V:j4g g t), ∃i p,Regular V i p:=by
 obtain⟨p,hn,hc,hv⟩:=equation h hd
 obtain⟨V⟩:=sample h hn hc hv
 have he:gen p∈V.aPx:=by
  apply V.identity (hc.auA toGeneric) Dp
  intro z hz
  rw[j4P,hv z (V.sub hz),map_zero]
 exact⟨V,reduce V ((map_ne_zero_iff _ (MvPolynomial.map_injective _ j4w)).mpr hn)
  he hc _ le_rfl⟩
end
section
def curve(i:J)(g:a5j)(z:K)(j:J):=if j.val≤ i.val then jet g z j else 0
def abb(i j:J):Series:=
 if h:j.val< i.val then
  C ((j.val+1:ℕ):Polynomial K)*MvPolynomial.X (⟨j.val+1,by unfold J at *;omega⟩:J)
 else 0
theorem lNi(i:J):abb i i=0:=by simp[abb]
theorem lNh(i:J)(g:a5j)(z:K)(j:J)(ht:j≠i):
  eval (curve i g z) (abb i j)=Polynomial.derivative (curve i g z j):=by
 by_cases he:j.val< i.val
 · simp only[abb,he,dite_true,map_mul,eval_C,eval_X,curve,jet,
    show j.val+1≤ i.val by omega,he.le,ite_true]
   have hg:=DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 j.val) (g z)
   rw[Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at hg
   rw[LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at hg
   exact hg.symm
 have hh:¬ j.val≤ i.val:=fun hu=>ht (Fin.ext (Nat.le_antisymm hu (by omega)))
 simp[abb,he,curve,hh]
theorem lMQ{q:Series}(h:∀j∈q.vars,j.val≤ i.val)
  (g:a5j)(z:K):eval (curve i g z) q=eval (jet g z) q:=by
 refine hom_congr_vars ?_ ?_ rfl
 · apply RingHom.ext;intro r;simp
 intro j hj _
 simp[curve,h j hj]
theorem lJL(h:Regular V i p)(hz:z∈V.aaR):eval (curve i g z) p=0:=by
 rw[lMQ h.last]
 have hv:=V.on h.zero hz
 rw[j4P] at hv
 exact(map_eq_zero_iff _ j4w).mp hv
theorem lL6(k:Fin 2)(i j:J):abo (cost k) (cost k j+cost k i) (abb i j):=by
 rw[abb]
 split
 · refine((abo.var _).alo _).mono ?_
   rename_i he
   fin_cases k<;>fin_cases i<;>fin_cases j <;>
    first | exact absurd he Dp | norm_num[cost,wt,group,j4n,Fin.ext_iff]
 exact abo.zero
def kR5(h:Regular V i p)(k:Fin 2):aeH (cost k) 9790 K where
 base:=pderiv i p
 aaE:=0
 vector:=aeH.k0D i (abb i) p
 low:=((h.cap k).pd i).mono (Nat.sub_le ..)
 low':=abo.zero
 steps:=by
  intro j
  rw[aeH.k0D]
  split
  next he=>
   subst j
   have ha:abo (cost k) (9790+cost k i) (a6O (abb i) p):=by
    apply(((h.cap k).via (kYN p)).mono (Nat.le_add_right ..)).add
    exact abo.sum fun q _=>(h.cap k).aor q (lL6 k i q)
   exact ha.neg.mono (add_comm ..).le
  · have hw:cost k i≤356:=by
     unfold cost j4n
     split<;>simp[wsz]
    exact((lL6 k i j).mul ((h.cap k).pd i)).mono (by omega)
end
end
end abk.a5m.Orbit.lMK
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.lMK
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:a5j}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:j4g g t}{i:J}{p:Series}
open aeH
theorem lNg(h:Regular V i p)(ht:z∈V.aaR):
  (kR5 h 0).square.Path (curve i g z):=by
 let x:=curve i g z
 let v:=abb i
 have hi:v i=0:=lNi i
 have hs:∀j,j≠i→eval x (v j)=Polynomial.derivative (x j):=lNh i g z
 have hz:eval x p=0:=lJL h ht
 apply kZN
 intro j
 change eval x (k0D i v p j)=eval x (pderiv i p)*_
 rw[k0D]
 split
 next hu=>
  subst j
  let u:=fun t=>(C (Polynomial.derivative (x t)):Series)
  have he:=kYo u x (by simp[u]) p
  rw[hz,map_zero,a6O,map_add,map_sum] at he
  rw[map_neg,a6O,map_add,map_sum]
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
theorem lMN(i:J){w:J→ℕ}{m:ℕ}{q:Forms}
  (h:abo w m q):abo w m (clamp i q):=by
 refine h.substitute (clamp i).toRingHom ?_ ?_
 · intro c;change abo w 0 (clamp i (C c))
   rw[clamp,aeval_C];exact abo.const _
 · intro j;change abo w (w j) (clamp i (MvPolynomial.X j))
   rw[clamp,aeval_X];split
   · exact abo.var _
   · exact abo.zero
theorem lMM(i:J)(z:K)(f:a5j)(q:Series):
  eval (j4k f z) (clamp i (gen q))=toGeneric (eval (curve i f z) q):=by
 induction q using MvPolynomial.induction_on with
 | C c=>simp[clamp,gen]
 | add q r hq hr=>rw[map_add,map_add,map_add,hq,hr,map_add,map_add]
 | mul_X q j hq=>
  rw[map_mul,map_mul,map_mul,hq,map_mul,map_mul,eval_X,gen,map_X,clamp,aeval_X]
  have h:j4k f z j=toGeneric (jet f z j):=by rfl
  unfold curve
  split<;>simp[h]
def gate(i:J)(p:Series):=gen ((pderiv i p)^2)
def factor(i:J)(p:Series)(g:a5j)(z:K):=eval (j4k g z) (gate i p)
theorem j4s(h:Regular V i p):Bound 19580 (gate i p):=
 fun k=>((((h.cap k).pd i).mono (Nat.sub_le ..)).pow 2).auA toGeneric
theorem lKi(h:Regular V i p):gate i p∉V.aPx:=by
 intro hm
 rw[gate,map_pow,pow_two] at hm
 exact h.diff ((V.prime.mem_or_mem hm).elim id id)
theorem factor_eq(h:Regular V i p)(z:K):
  toGeneric (eval (curve i g z) (kR5 h 0).square.base)=factor i p g z:=by
 change toGeneric (eval (curve i g z) ((pderiv i p)^2))=_
 rw[factor,gate,j4P,map_pow,map_pow,map_pow,map_pow]
 have hv:∀j∈(pderiv i p).vars,j.val≤ i.val:=by
  intro j hj
  apply h.last
  rw[←vars_map_of_injective _ j4w] at hj ⊢
  rw[←pderiv_map] at hj
  exact lH9 hj
 rw[lMQ hv]
end abk.a5m.Orbit.lMK
end
end
section
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.lMK
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:a5j}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:j4g g t}{i:J}{p:Series}
def lMo(h:Regular V i p)(j:ℕ):Series:=
 (kR5 h 0).square.follow (MvPolynomial.X 0) j
theorem lMp(h:Regular V i p)(j:ℕ):
  Bound (9790+j*19580) (lMo h j):=
 by
  intro k
  have he:lMo h j=(kR5 h k).square.follow (MvPolynomial.X 0) j:=by
   unfold lMo
   induction j with
   | zero=>rfl
   | succ j ih=>rw[aeH.follow,aeH.follow,ih];rfl
  rw[he]
  exact(kR5 h k).square.kY8 (m:=9790) ((abo.var 0).mono (by
   unfold cost j4n;split<;>simp[wt])) j
theorem lMq(h:Regular V i p)(j:ℕ)(hz:z∈V.aaR):
  toGeneric (eval (curve i g z) (lMo h j)) =
   factor i p g z^j*toGeneric (Polynomial.derivative^[j] (g z)):=by
 have he:curve i g z 0=g z:=by simp[curve,f40]
 rw[lMo,aeH.kY7 _ (lNg h hz),eval_X,he,map_mul,map_pow,factor_eq]
def reader(h:Regular V i p)(m j:ℕ):Forms:=
 C (toGeneric (Polynomial.C (j.factorial:K)⁻¹)) *
  (gate i p^(m-j)*clamp i (gen (lMo h j)))
theorem j4F(h:Regular V i p){j:ℕ}(hj:j≤ m):
  Bound (9790+m*19580) (reader h m j):=by
 intro k
 have hc:=(lMp h j k).auA toGeneric
 refine((((j4s h k).pow (m-j)).mul (lMN i hc)).mono ?_).alo _
 omega
theorem j4E(h:Regular V i p){j:ℕ}(hj:j≤ m)
  (hm:m<2130706433)(hz:z∈V.aaR):
  eval (j4k g z) (reader h m j) =
   factor i p g z^m*toGeneric (Polynomial.hasseDeriv j (g z)):=by
 rw[reader,map_mul,eval_C,map_mul,map_pow,lMM,lMq h j hz,
  ←kZg (lGN.lHS (hj.trans_lt hm)),map_mul]
 have he:=Nat.sub_add_cancel hj
 conv_rhs=>lhs;rw[←he,pow_add]
 unfold factor
 ring
end abk.a5m.Orbit.lMK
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
namespace abk.a5m.Orbit.lMK
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:a5j}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:j4g g t}{i:J}{p:Series}
namespace aAv
variable(V:j4g g t)
theorem lJV:dim V.aPx=dim V.P:=by
 rw[aPx,kYO _ lNq]
 let g:Forms ⧸ V.floor →ₐ[Generic] lI5 ⧸ V.P:=
  Ideal.quotientMapₐ V.P (j4y group) le_rfl
 have hg (p:Forms):g (Ideal.Quotient.mk V.floor p) =
   Ideal.Quotient.mk V.P (j4y group p):=rfl
 apply(natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
 · apply RingHom.Finite.of_surjective
   intro a
   obtain⟨P,rfl⟩:=Ideal.Quotient.mk_surjective a
   refine⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
   exact(Ideal.Quotient.eq.mpr (V.dense.j4t V.one_lt V.aaS P)).symm
 · intro a b hab
   obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
   obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
   rw[hg,hg,Ideal.Quotient.eq] at hab
   rw[Ideal.Quotient.eq]
   change j4y group (u-v)∈V.P
   rwa[map_sub]
end aAv
def akE(V:j4g g t)(i:J)(p:Series):=
 V.aaR.filter (fun z=>factor i p g z≠0)
def shared(V:j4g g t)(i:J)(p:Series)(r:I→K):=univ.filter fun k:I=>
 ∀z∈akE V i p,Polynomial.eval (P1.node k) (g z)=r k
theorem j4u(h:Regular V i p):(akE V i p).Nonempty:=by
 by_contra hn
 refine lKi h (V.identity (j4s h) Dp (fun z hz=> ?_))
 by_contra he
 exact hn ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
theorem j4Q(h:Regular V i p)(a₀:K):
  ∃y∈akE V i p,g y≠g a₀:=by
 by_contra! hn
 have hp (j:J):MvPolynomial.X j-C (j4k g a₀ j)∈V.aPx:=by
  let q:Forms:=MvPolynomial.X j-C (j4k g a₀ j)
  have hc:Bound 356 q:=fun k=>
   ((abo.var _).mono (by unfold cost j4n;split<;>simp[wsz])).sub ((abo.const _).mono Dp)
  have he:gate i p*q∈V.aPx:=by
   apply V.identity (n:=19580+356) (fun k=>(j4s h k).mul (hc k)) Dp
   intro y hy
   rw[map_mul]
   by_cases hf:factor i p g y=0
   · exact mul_eq_zero_of_left hf _
   have hh:=hn y (mem_filter.mpr ⟨hy,hf⟩)
   have hx:j4k g y=j4k g a₀:=by funext l;simp[j4k,jet,hh]
   unfold q
   rw[map_sub,eval_X,eval_C,hx,sub_self,mul_zero]
  exact(V.prime.mem_or_mem he).resolve_left (lKi h)
 have hs:zeroLocus Generic V.aPx⊆{j4k g a₀}:=by
  intro x hx
  apply Set.mem_singleton_iff.mpr
  funext j
  simpa[sub_eq_zero] using hx _ (hp j)
 have he:=(finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero V.aPx).mp
  ((Set.finite_singleton _).subset hs)
 exact V.dense.positive.ne' (V.lJV.symm.trans he)
theorem lNf(h:Regular V i p)(hg:Packet r g t a)(hd:a≤127606):
  (shared V i p r).card<127607:=by
 obtain⟨x,hx⟩:=j4u h
 obtain⟨y,hy,hn⟩:=j4Q h x
 have hq:(shared V i p r).card≤(g y-g x).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hn)
   P1.node.injective.injOn
  intro k hk
  rw[Polynomial.eval_sub,(mem_filter.mp hk).2 y hy,(mem_filter.mp hk).2 x hx,sub_self]
 exact Nat.lt_succ_of_le (hq.trans ((Polynomial.natDegree_sub_le ..).trans
  ((max_le (hg.degree y (V.sub (mem_filter.mp hy).1))
   (hg.degree x (V.sub (mem_filter.mp hx).1))).trans hd)))
end abk.a5m.Orbit.lMK
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.lMK
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:a5j}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:j4g g t}{i:J}{p:Series}
abbrev baseK:K →+* Generic:=toGeneric.comp Polynomial.C
abbrev aEe(J:Finset I):=127607-J.card
theorem lLU(J:Finset I)(t:I):
  ∃(α:Fin (aEe J)→Generic) (β: ↥J→Generic),
   ∀q:Polynomial K,q.natDegree≤127606 →
    baseK (q.eval (P1.node t)) =
     (∑j,α j*toGeneric (Polynomial.hasseDeriv j.val q)) +
      ∑j,β j*baseK (q.eval (P1.node j.val)):=by
 let x: ↥J→Generic:=fun j=>baseK (P1.node j.val)
 have hi:Function.Injective x:=fun i j he=>
  Subtype.ext (P1.node.injective (baseK.injective he))
 have hd (j: ↥J):x j≠toGeneric Polynomial.X:=fun he=>
  Polynomial.X_ne_C (P1.node j.val) (j4w he.symm)
 have hm:127606<aEe J+Fintype.card ↥J:=by
  rw[Fintype.card_coe];unfold aEe;omega
 obtain⟨α,β,he⟩:=kZJ hi hd hm (baseK (P1.node t))
 refine⟨α,β,fun q hq=> ?_⟩
 have h:=he (q.map baseK) (Polynomial.natDegree_map_le.trans hq)
 simp only[x,Polynomial.eval_map_apply,Polynomial.hasseDeriv_map] at h
 simp only[baseK,kYz] at h
 exact h
theorem lAZ(h:Regular V i p)(hg:Packet r g t a)(hd:a≤127606)
  (k:I)(hk:k∉shared V i p r):
  ∃q:Forms,Bound (9790+aEe (shared V i p r)*19580) q∧q∉V.aPx ∧
   ∀z∈V.aaR,k∈marks r (g z)→eval (j4k g z) q=0:=by
 let S:=shared V i p r
 let m:=aEe S
 have hm:m<2130706433:=by unfold m aEe;omega
 have hn:m≠0:=Nat.ne_of_gt (Nat.sub_pos_of_lt (lNf h hg hd))
 obtain⟨α,β,he⟩:=lLU S k
 let c:=(∑j: ↥S,β j*baseK (r j.val))-baseK (r k)
 let q₁:= ∑j:Fin m,C (α j)*reader h m j.val
 let q:=q₁+C c*gate i p^m
 have hc:Bound (9790+m*19580) q₁:=fun l=>abo.sum fun j _=>
  (j4F h j.isLt.le l).alo _
 have hx (z:K) (hz:z∈V.aaR):eval (j4k g z) q =
   factor i p g z^m*baseK (Polynomial.eval (P1.node k) (g z)-r k):=by
  have hf:eval (j4k g z) q₁ =
    factor i p g z^m*(∑j:Fin m,α j *
     toGeneric (Polynomial.hasseDeriv j.val (g z))):=by
   unfold q₁
   rw[map_sum,Finset.mul_sum]
   refine sum_congr rfl (fun j _=> ?_)
   rw[map_mul,eval_C,j4E h j.isLt.le hm hz,mul_left_comm]
  unfold q
  rw[map_add,hf,map_mul,eval_C,map_pow]
  change _+c*factor i p g z^m=_
  by_cases hn':factor i p g z=0
  · rw[hn',zero_pow hn,zero_mul,mul_zero,zero_mul,add_zero]
  have hs:z∈akE V i p:=mem_filter.mpr ⟨hz,hn'⟩
  have hβ (j: ↥S):Polynomial.eval (P1.node j.val) (g z)=r j.val:=
   (mem_filter.mp j.property).2 z hs
  rw[map_sub,he (g z) ((hg.degree z (V.sub hz)).trans hd)]
  simp_rw [hβ]
  unfold c
  rw[mul_comm _ (factor i p g z^m),←mul_add,add_sub_assoc]
 refine⟨q,(fun l=>(hc l).add ((((j4s h l).pow m).alo _).mono (Nat.le_add_left ..))),?_,?_⟩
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
end abk.a5m.Orbit.lMK
end
end
section
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace abk.a5m.Orbit.lMK
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:a5j}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:j4g g t}{i:J}{p:Series}
theorem adO{J₀ H:Finset I}{Q:I→lI5}{x:Seg→Generic}(hh:176547≤H.card)
  (hv:∀k∉J₀,k∈H→eval x (Q k)=0):
  ∏k∈univ \ J₀,Q k∈afE x (176547-J₀.card):=by
 let hitSet:=H \ J₀
 have hs:hitSet⊆univ \ J₀:=sdiff_subset_sdiff (subset_univ _) le_rfl
 have ha:176547-J₀.card≤hitSet.card:=
  (Nat.sub_le_sub_right hh _).trans (le_card_sdiff ..)
 have hi: ∏k∈hitSet,Q k∈ ∏_k∈hitSet,afE x 1:=by
  apply Ideal.prod_mem_prod
  intro k hk
  rw[afF,aeval_eq_eval]
  exact hv k (mem_sdiff.mp hk).2 (mem_sdiff.mp hk).1
 rw[prod_const] at hi
 rw[anC,←prod_sdiff hs]
 exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ha hi)
theorem lML(S:Finset I)(Q:I→lI5)
  (hg:Packet r g t a)(V:j4g g t)
  (hv:∀k∉S, ∀z∈V.aaR, ∀y:At,project wt V.c y=j4k g z→k∈marks r (g z)→eval (j4G group y) (Q k)=0):
  ∀x∈V.sample, ∏k∈univ \ S,Q k∈afE x (176547-S.card):=by
 intro x hx
 obtain⟨z,hz,y,rfl,he⟩:=V.labelled x hx
 exact adO (Q:=Q) (J₀:=S) (hg.mass z (V.sub hz)) (fun k hk=>hv k hk z hz y he)
theorem lNk(c:ℕ)(hc:c<127607):
  (262144-c)*(9790+(127607-c)*19580)<budget*(176547-c):=by
 have h₁:c≤262144:=by omega
 have h₂:c≤176547:=by omega
 unfold budget
 zify [h₁,h₂,hc.le]
 nlinarith [mul_nonneg (Int.natCast_nonneg c)
  (show 0≤127607-(c:ℤ) by omega)]
theorem finish(S:Finset I)(q:I→lI5)(hg:Packet r g t a)(V:j4g g t)
  (hc:S.card<127607)
  (hx:(∏k∈univ \ S,q k).totalDegree<budget*(176547-S.card))
  (hn:∀k∉S,q k∉V.P)
  (hv:∀k∉S, ∀z∈V.aaR, ∀y:At,project wt V.c y=j4k g z→k∈marks r (g z)→eval (j4G group y) (q k)=0):
  False:=by
 have hs:=lML S q hg V hv
 have he:=V.dense.avw V.j4B (by omega:0<176547-S.card) hs
  (by exact_mod_cast hx)
 have:=V.dense.prime
 obtain⟨k,hk,hk'⟩:=Ideal.IsPrime.prod_mem_iff.mp he
 exact hn k (mem_sdiff.mp hk).2 hk'
theorem proper(h:Regular V i p)(hg:Packet r g t a)(hd:a≤127606)
  (k:I)(hk:k∉shared V i p r):
  ∃Q:lI5,Q.totalDegree≤9790+aEe (shared V i p r)*19580 ∧
   Q∉V.P∧ ∀z∈V.aaR, ∀y:At,project wt V.c y=j4k g z →
    k∈marks r (g z)→eval (j4G group y) Q=0:=by
 obtain⟨q,hq,hn,hv⟩:=lAZ h hg hd k hk
 obtain⟨Q,hQ,he⟩:=j4x hq V.c
 refine⟨Q,hQ,fun hm=>hn ?_,fun z hz y hy hk=> ?_⟩
 · have hh:=V.dense.j4t V.one_lt V.aaS Q
   rw[he] at hh
   change j4y group (pull wt V.c q)∈V.P
   simpa only[sub_sub_cancel] using V.P.sub_mem hm hh
 rw[k0j,he,kYS,hy,hv z hz hk]
theorem j4q(h:Regular V i p)(hg:Packet r g t a)(hd:a≤127606):False:=by
 let S:=shared V i p r
 have hc:S.card<127607:=lNf h hg hd
 choose! Q hq hn hv using proper h hg hd
 have hx:(∏k∈univ \ S,Q k).totalDegree<budget*(176547-S.card):=by
  refine(totalDegree_finsetProd _ _).trans_lt ?_
  refine(sum_le_sum fun k hk=>(hq k (mem_sdiff.mp hk).2)).trans_lt ?_
  rw[sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  exact lNk S.card hc
 exact finish S Q hg V hc hx hn hv
theorem lMR(hg:Packet r g t a):127607≤a:=by
 by_contra! hn
 obtain⟨V,i,p,h⟩:=regular hg (Nat.le_of_lt_succ hn)
 exact j4q h hg (by omega)
end abk.a5m.Orbit.lMK
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
variable{w y c:K}{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
section
def factor:=C.H*G.M
theorem lMU:G.factor≠0:=mul_ne_zero C.lKl G.lKQ
theorem lMW:value w P=G.factor*G.B:=by
 rw[C.nr,G.prod,factor,mul_assoc]
def ratio:=C.U*aNz G.M
theorem dN7:G.ratio≠0:=mul_ne_zero C.lMu (Polynomial.map_ne_zero G.lKQ)
theorem lM4:G.ratio.natDegree=G.fee:=by
 rw[ratio,Polynomial.natDegree_mul C.lMu (show aNz G.M≠0 from Polynomial.map_ne_zero G.lKQ),
  aNB,fee]
theorem lM5:IsCoprime G.B G.ratio:=by
 have hd:G.B∣C.L:=⟨G.M,G.prod.trans (mul_comm ..)⟩
 have hm:G.M∣C.L:=⟨G.B,G.prod⟩
 exact(C.rel.of_isCoprime_of_dvd_left hd).mul_right
  ((C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd aNz hm))
theorem atd:aNz G.B*(C.H*G.ratio)= -value w Q*aNz C.U:=by
 rw[←C.eqn,G.prod,map_mul,ratio]
 ring
theorem aQI(c:K):value w Q∣value c Q*G.ratio:=by
 obtain⟨d,hd⟩:=G.fixed c
 obtain⟨v,hv⟩:=C.lKk
 have ha:=G.atd
 rw[hv] at ha
 refine⟨-(d*v),mul_left_cancel₀ C.lKl ?_⟩
 rw[hd]
 linear_combination d*ha
def scale(c:K):=(G.aQI c).choose
theorem ddP(c:K):value c Q*G.ratio=value w Q*G.scale c:=(G.aQI c).choose_spec
theorem lNb(hz:z∈t):(G.scale z).natDegree=G.fee:=by
 have hx:=congrArg Polynomial.natDegree (G.ddP z)
 have hn:G.scale z≠0:=right_ne_zero_of_mul
  ((G.ddP z) ▸ mul_ne_zero (T.good z hz).right.1 G.dN7:value w Q*G.scale z≠0)
 rw[Polynomial.natDegree_mul (T.good z hz).right.1 G.dN7,
  Polynomial.natDegree_mul (T.good w T.center).right.1 hn,
  (T.good z hz).right.2,(T.good w T.center).right.2,G.lM4] at hx
 omega
end
section
theorem lMO(hz:z∈t)(hy:y∈t){L:Polynomial K}
  (hl:T.g z-T.g y=G.ajE*L)(c:K):
  (T.W z hz).read c-(T.W y hy).read c=G.factor*(G.scale c*L):=by
 apply mul_left_cancel₀ (T.good w T.center).right.1
 rw[T.gap hz hy c,hl,C.dr,ajE,factor]
 have hs:=G.ddP c
 rw[ratio] at hs
 linear_combination (C.H*G.M*L)*hs
theorem lMT(hy:y∈t)(hz:z∈t):
  G.factor∣(T.W y hy).read z:=by
 obtain⟨a,ha⟩:=G.lKJ hy
 obtain⟨b,hb⟩:=G.lKJ hz
 have hc:T.g y-T.g z=G.ajE*(a-b):=by
  rw[mul_sub,←ha,←hb,sub_sub_sub_cancel_right]
 have hd:=G.lMO hy hz hc z
 rw[(T.W z hz).self T.h.family (T.sub hz) (lLZ T.h w)] at hd
 exact⟨G.scale z*(a-b)+G.B*f z,by linear_combination hd+f z*G.lMW⟩
theorem lMS(hy:y∈t):
  G.factor∣(T.W y hy).U∧G.factor∣(T.W y hy).V:=by
 obtain⟨c,hc,d,hd,hne⟩:=one_lt_card.mp (lt_of_lt_of_le Dp T.mass)
 have ha:=G.lMT hy hc
 have hb:=G.lMT hy hd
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
theorem lMV:dNv G.factor:=by
 intro i
 have hi:=((T.good w T.center).lKX i).1
 rw[G.lMW,Polynomial.eval_mul] at hi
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
   rw[heq,G.lMW,Polynomial.natDegree_mul G.lMU G.dNz,
    Polynomial.natDegree_mul G.lMU hL] at hd
   omega
 intro i hi
 apply mul_left_cancel₀ (G.lMV i)
 rw[←Polynomial.eval_mul,←heq,he i hi,G.lMW,Polynomial.eval_mul,mul_assoc]
theorem lM8(hz:z∈t):
  ∃V:Lift u f z G.B, ∀c,(T.W z hz).read c=G.factor*V.read c:=by
 obtain⟨⟨U,hu⟩,⟨V,hv⟩⟩:=G.lMS hz
 obtain⟨hU,hx⟩:=G.left_cancel (u 0) (T.W z hz).left (T.W z hz).x hu
 obtain⟨hV,hy⟩:=G.left_cancel (u 1) (T.W z hz).right (T.W z hz).y hv
 refine⟨⟨U,V,hU,hV,hx,hy⟩,fun c=> ?_⟩
 change (T.W z hz).U+Polynomial.C c*(T.W z hz).V=G.factor*(U+Polynomial.C c*V)
 rw[hu,hv,mul_add,mul_left_comm (Polynomial.C c)]
def reduced(z:K)(hz:z∈t):=(G.lM8 hz).choose
theorem restore(hz:z∈t)(c:K):
  (T.W z hz).read c=G.factor*(G.reduced z hz).read c:=
 (G.lM8 hz).choose_spec c
theorem lMP(hz:z∈t)(hy:y∈t){L:Polynomial K}
  (hl:T.g z-T.g y=G.ajE*L)(c:K):
  (G.reduced z hz).read c-(G.reduced y hy).read c=G.scale c*L:=by
 apply mul_left_cancel₀ G.lMU
 rw[mul_sub,←G.restore hz,←G.restore hy,G.lMO hz hy hl c]
end
section
theorem lM7(hz:z∈t)(hy:y∈t){L:Polynomial K}
  (hl:T.g z-T.g y=G.ajE*L):
  G.B∣Polynomial.C (z-y)*(G.reduced y hy).V+G.scale z*L:=by
 have ha:=G.lMP hz hy hl z
 have hv:=(G.reduced y hy).self T.h.family (T.sub hy) G.lJo
 rw[(G.reduced z hz).self T.h.family (T.sub hz) G.lJo,Lift.read] at ha
 rw[Lift.read] at hv
 refine⟨f z-f y,?_⟩
 rw[map_sub]
 linear_combination -ha-hv
theorem lNc(hz:z∈t)(hb:G.B∣value z P):
  IsCoprime G.B (G.scale z):=by
 have ha:=(T.good z hz).rel.of_isCoprime_of_dvd_left hb
 have hh:=ha.mul_right G.lM5
 rw[G.ddP] at hh
 exact hh.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
theorem lM6:dNv G.ratio:=by
 intro i
 have h:=T.initial.agI i
 rw[C.dr,Polynomial.eval_mul] at h
 rw[ratio,Polynomial.eval_mul,dNP]
 exact mul_ne_zero (right_ne_zero_of_mul h) ((map_ne_zero σ).mpr (G.agI i))
theorem lNd(hz:z∈t):dNv (G.scale z):=by
 intro i
 have hc:=(T.good z hz).lKX i
 have hh:=mul_ne_zero hc.2 (G.lM6 i)
 rw[←Polynomial.eval_mul,G.ddP,Polynomial.eval_mul] at hh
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
 have hx:N*V≠0:=hv ▸ G.dNz
 let J:Kernel C:=⟨G.M*N,V,by rw[G.prod,hv,mul_assoc],hg,
  fun c=>(map_dvd aNz hm).trans (G.fixed c)⟩
 have hh:G.B.natDegree≤V.natDegree:=
  H.minimal J (fun c=>hm.trans (H.common c))
 rw[hv,Polynomial.natDegree_mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)] at hh
 rw[Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree (left_ne_zero_of_mul hx),
  show N.natDegree=0 by omega]
 rfl
theorem Minimal.coprime(H:Minimal G)(hz:z∈t):
  IsCoprime G.B (G.scale z):=
 G.lNc hz (H.common z)
theorem Minimal.remove(H:Minimal G){N:Polynomial K}(hd:N∣G.B)
  (hz:z∈t){L:Polynomial K}(hl:T.g z-T.g w=G.ajE*L)
  (hv:N∣(G.reduced w T.center).V):N∣L:=by
 have hx:=hd.trans (G.lM7 hz T.center hl)
 have ha:=dvd_sub hx (dvd_mul_of_dvd_right hv (Polynomial.C (z-w)))
 rw[add_sub_cancel_left] at ha
 exact((H.coprime hz).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left ha
theorem Minimal.slope(H:Minimal G):
  IsCoprime G.B (G.reduced w T.center).V:=by
 apply EuclideanDomain.gcd_isUnit_iff.mp
 refine H.unit (EuclideanDomain.gcd_dvd_left _ _) (fun z hz=> ?_)
 obtain⟨q,hq⟩:=G.lKJ hz
 have hh:=H.remove (EuclideanDomain.gcd_dvd_left _ _) hz hq
  (EuclideanDomain.gcd_dvd_right _ _)
 rw[hq,ajE,mul_assoc]
 exact mul_dvd_mul (dvd_refl G.M) (dvd_mul_of_dvd_right hh _)
end
section
theorem delta(hz:z∈t)(hy:y∈t):G.ajE∣T.g z-T.g y:=by
 rw[←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w)]
 exact dvd_sub (G.lKJ hz) (G.lKJ hy)
variable{G:Kernel C}{N L:Polynomial K}
namespace Minimal
theorem acw(H:Minimal G)(hd:N∣G.B)
  (hy:y∈t)(hv:N∣(G.reduced y hy).V)
  (hz:z∈t):G.M*N∣T.g z-T.g y:=by
 obtain⟨q,hq⟩:=G.delta hz hy
 have hx:=hd.trans (G.lM7 hz hy hq)
 have ha:=dvd_sub hx (dvd_mul_of_dvd_right hv (Polynomial.C (z-y)))
 rw[add_sub_cancel_left] at ha
 have hh:=((H.coprime hz).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left ha
 rw[hq,ajE,mul_assoc]
 exact mul_dvd_mul (dvd_refl G.M) (dvd_mul_of_dvd_right hh _)
theorem lNo(H:Minimal G)(hd:N∣G.B)
  (hy:y∈t)(hv:N∣(G.reduced y hy).V):IsUnit N:=by
 refine H.unit hd (fun z hz=> ?_)
 rw[←sub_sub_sub_cancel_right (T.g z) (T.g w) (T.g y)]
 exact dvd_sub (H.acw hd hy hv hz) (H.acw hd hy hv T.center)
theorem lNa(H:Minimal G)(hz:z∈t)(hy:y∈t)(hne:z≠y)
  (hl:T.g z-T.g y=G.ajE*L)(hd:N∣G.B)(hn:N∣L):IsUnit N:=by
 have hx:=hd.trans (G.lM7 hz hy hl)
 have ha:=dvd_sub hx (dvd_mul_of_dvd_right hn (G.scale z))
 rw[add_sub_cancel_right] at ha
 have hu:=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
 obtain⟨j,hj⟩:=(hu.dvd:Polynomial.C (z-y)∣1)
 have hv:=dvd_mul_of_dvd_left ha j
 rw[mul_right_comm,←hj,one_mul] at hv
 exact H.lNo hd hy hv
theorem lM9(H:Minimal G)(hz:z∈t)(hy:y∈t)(hne:z≠y)
  (hl:T.g z-T.g y=G.ajE*L):IsCoprime G.B L:=by
 apply EuclideanDomain.gcd_isUnit_iff.mp
 exact H.lNa hz hy hne hl (EuclideanDomain.gcd_dvd_left _ _)
  (EuclideanDomain.gcd_dvd_right _ _)
end Minimal
end
end Kernel
end abk.a5m.Orbit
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
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
section
variable{w y c:K}{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
section
theorem lMZ{L:Polynomial K}(hz:z∈t)
  (hl:T.g z-T.g w=G.ajE*L):
  G.ajE*L=aNz G.ajE*aNz L:=by
 rw[←map_mul,←hl,map_sub,T.fixed z hz,T.fixed w T.center]
theorem basis:∃D,Generator G.ajE (aNz G.ajE) D:=by
 obtain⟨z,hz,hne⟩:=exists_mem_ne (lt_of_lt_of_le Dp T.mass) w
 obtain⟨q,hq⟩:=G.lKJ hz
 have hn:q≠0:=by
  intro h
  rw[h,mul_zero] at hq
  exact hne (T.inj hz T.center (sub_eq_zero.mp hq))
 exact generator G.dNW hn (G.lMZ hz hq)
theorem length{D:Polynomial K}(hD:Generator G.ajE (aNz G.ajE) D):
  ∀z∈t,G.ajE*D∣T.g z-T.g w:=by
 intro z hz
 obtain⟨q,hq⟩:=G.lKJ hz
 obtain⟨v,_,hv⟩:=hD.span (G.lMZ hz hq)
 exact⟨v,by rw[hq,hv,mul_assoc]⟩
def abe(D:Polynomial K):=G.fee+D.natDegree
theorem lMY{D:Polynomial K}(hD:Generator G.ajE (aNz G.ajE) D):
  ∃r' g',Scalar r' g' t (131071+G.B.natDegree-G.abe D) ∧
   ∀z∈t,T.g z-T.g w=(G.ajE*D)*g' z:=by
 have hn:=mul_ne_zero G.dNW hD.nonzero
 have hi:dNv (G.ajE*D):=by
  intro i
  rw[Polynomial.eval_mul]
  exact mul_ne_zero (G.dNX i) (hD.agI i)
 have hf:aNz (G.ajE*D)=G.ajE*D:=(map_mul aNz _ _).trans hD.dNx.symm
 choose! g' hg using G.length hD
 let r':=fun i=>(T.word i-Polynomial.eval (P1.node i) (T.g w)) /
  Polynomial.eval (P1.node i) (G.ajE*D)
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
    Polynomial.natDegree_mul G.dNW hD.nonzero,G.dNV] at hx
   obtain⟨ha',hb'⟩:=C.size
   have hc:=G.alA
   unfold abe fee
   omega
 · intro z hz
   apply(T.scalar.mass z hz).trans
   apply card_le_card
   intro i hi'
   refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
   rw[mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
 · intro i
   dsimp only[r']
   rw[map_div₀,map_sub,T.prime,←dNP,←dNP,hf,T.fixed w T.center]
 · intro z hz
   apply mul_left_cancel₀ hn
   have hx:=congrArg aNz (hg z hz)
   rw[map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
   exact hx.symm.trans (hg z hz)
end
section
theorem dOc(c:K):
  G.scale c=G.scale 0+Polynomial.C c*(G.scale 1-G.scale 0):=by
 obtain⟨z,hz,hn⟩:=exists_mem_ne (lt_of_lt_of_le Dp T.mass) w
 obtain⟨q,hq⟩:=G.lKJ hz
 have hne:q≠0:=by
  intro h
  rw[h,mul_zero] at hq
  exact hn (T.inj hz T.center (sub_eq_zero.mp hq))
 apply mul_right_cancel₀ hne
 rw[add_mul,mul_assoc,sub_mul,←G.lMP hz T.center hq,
  ←G.lMP hz T.center hq,←G.lMP hz T.center hq]
 simp only[Lift.read,map_zero,map_one,zero_mul,one_mul,add_zero]
 ring
theorem lM2{D:Polynomial K}
  (he:∀z∈t,T.g z-T.g w=(G.ajE*D)*g z)
  (hz:z∈t)(hy:y∈t):
  T.g z-T.g y=G.ajE*(D*(g z-g y)):=by
 rw[←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w),he z hz,he y hy,←mul_sub,mul_assoc]
theorem fPO(H:Minimal G){D:Polynomial K}
  (he:∀z∈t,T.g z-T.g w=(G.ajE*D)*g z)
  (hz:z∈t)(hy:y∈t)(hn:z≠y):
  IsCoprime G.B D∧IsCoprime G.B (g z-g y):=by
 have hh:T.g z-T.g y=G.ajE*(D*(g z-g y)):=G.lM2 he hz hy
 have ha:=H.lM9 hz hy hn hh
 exact⟨ha.of_isCoprime_of_dvd_right (dvd_mul_right _ _),
  ha.of_isCoprime_of_dvd_right (dvd_mul_left _ _)⟩
theorem lNn{D:Polynomial K}(hD:Generator G.ajE (aNz G.ajE) D):
  G.abe D≤G.B.natDegree+3464:=by
 obtain⟨_,_,hs,_⟩:=G.lMY hD
 have hh:=lMK.lMR hs.toPacket
 omega
theorem lNm(D:Polynomial K):degreeOf 0 P≤G.B.natDegree+G.abe D:=by
 have hh:=C.lKm
 have hs:=C.size.1
 have hx:=G.alA
 unfold abe fee
 omega
end
end Kernel
end
section
variable{w y c:K}{B V:Polynomial K}{r:I→K}{F:a5j}
structure Chord(r:I→K) (g:a5j) (t:Finset K)
  (B V:Polynomial K)(F:a5j)(a:ℕ)(w:K):Prop
  extends Scalar r g t (131071+B.natDegree-a) where
 anchor:w∈t
 zero:g w=0
 nonzero:B≠0
 agI:dNv B
 sep:IsCoprime B (aNz B)
 width:1≤B.natDegree
 cap:B.natDegree≤21100
 agx:a≤B.natDegree+3464
 slope:IsCoprime B V
 affine:∀c,F c=F 0+Polynomial.C c*(F 1-F 0)
 safe:∀z∈t,dNv (F z)
 height:∀z∈t,(F z).natDegree=a
 clean:∀z∈t,IsCoprime B (F z)
 ku7:∀z∈t, ∀y∈t,z≠y→IsCoprime B (g z-g y)
 residue:∀z∈t,B∣Polynomial.C (z-w)*V+F z*g z
variable{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
theorem lMX:G.B.natDegree≤21100:=by
 have he:=G.alA
 have hs:=C.size.1
 have hh:=(le_max_left ..).trans (Cut.lI1.lKa T.h)
 omega
theorem bGl(H:Minimal G){D:Polynomial K}(hD:Generator G.ajE (aNz G.ajE) D)
  (hp:Scalar r g t (131071+G.B.natDegree-G.abe D))
  (he:∀z∈t,T.g z-T.g w=(G.ajE*D)*g z):
  Chord r g t G.B (G.reduced w T.center).V (fun c=>G.scale c*D) (G.abe D) w:=by
 have hw:g w=0:=by
  have ha:=he w T.center
  rw[sub_self] at ha
  exact(mul_eq_zero.mp ha.symm).resolve_left (mul_ne_zero G.dNW hD.nonzero)
 obtain⟨z,hz,hn⟩:=exists_mem_ne (lt_of_lt_of_le Dp T.mass) w
 have hc:=(G.fPO H he hz T.center hn).1
 refine⟨hp,T.center,hw,G.dNz,G.lJm,G.lJl,G.a7i,G.lMX,
  G.lNn hD,H.slope,?_,?_,?_,?_,?_,?_⟩
 · intro c
   rw[G.dOc c,add_mul,mul_assoc,sub_mul]
 · intro x hx i
   rw[Polynomial.eval_mul]
   exact mul_ne_zero (G.lNd hx i) (hD.agI i)
 · intro x hx
   have hne:G.scale x≠0:=fun h=>G.lNd hx (Classical.arbitrary I)
    (by rw[h,Polynomial.eval_zero])
   rw[Polynomial.natDegree_mul hne hD.nonzero,G.lNb hx,abe]
 · exact fun x hx=>(H.coprime hx).mul_right hc
 · exact fun x hx y hy hne=>(G.fPO H he hx hy hne).2
 intro x hx
 have hh:=G.lM2 he hx T.center
 rw[hw,sub_zero] at hh
 rw[mul_assoc (G.scale x)]
 exact G.lM7 hx T.center hh
end Kernel
end
end abk.a5m.Orbit
end
end
end GroupLegacyPart135
