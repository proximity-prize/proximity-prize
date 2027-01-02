-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart159
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_UpperBranch3
section Merged_UpperBranch3
section Merged_UpperBase
set_option autoImplicit true
namespace mnl
section
open a6C (Shape)
structure mnj where
 shape:Shape
 mnE:ℕ
 mnI:ℕ
structure aCN where
 aK5:ℕ
 free:mnj
 agu:mnj
end
section
noncomputable section
open Polynomial
open P1 (K p node twist)
open a6C (L FX Seeds Equation Shape Jet lEB lE8 a7X lFz atX lFe gbv triangle slots lGd)
open lER (hEX Parent)
open scoped BigOperators
def aDc(h:ℕ)(t:mnj):=
 triangle t.shape.U*t.mnE+2*h*(t.shape.U+1)*t.mnI
end
end
end mnl
end Merged_UpperBase
section Merged_UpperBranch3
set_option autoImplicit true
namespace mnm
noncomputable section
section
open K1 a6C dHs dHt
open dHu
open scoped Polynomial
open dHu (dJ8)
open mlU.Bridge (ml2 ml5 ml8 mmh mml)
private theorem mnt{C₀:dHo} [Fact (Irreducible C₀)] {J g}
  (R:dHG C₀ J g)(hg:0<g)(hgp:g<p):
  (R.equation.map (dIC C₀)).Separable:=by
 let F:=R.equation.map (dIC C₀)
 let:CharP (dHn C₀) p:=
  charP_of_injective_ringHom ((dIi C₀).comp dLt).injective p
 have hdeg:F.natDegree=g:=
  (Polynomial.natDegree_map_eq_of_injective
   (IsFractionRing.injective (Polynomial (dHl C₀)) (dHn C₀)) _).trans R.degree
 have hgc:(g:dHn C₀)≠0:=by
  intro hz
  have hp:=(CharP.cast_eq_zero_iff (dHn C₀) p g).mp hz
  exact(not_le_of_gt hgp) (Nat.le_of_dvd hg hp)
 refine(Polynomial.separable_iff_derivative_ne_zero R.irreducible).mpr ?_
 intro hd
 have hz:=congrArg (fun Q:(Polynomial (dHn C₀))=>Q.coeff (g-1)) hd
 have hsucc:g-1+1=g:=Nat.sub_add_cancel hg
 have hcast:(↑(g-1)+1:dHn C₀)=(g:dHn C₀):=by
  simpa only[Nat.cast_add,Nat.cast_one] using
   congrArg (fun k:ℕ=>(k:dHn C₀)) hsucc
 rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,hcast,hsucc] at hz
 change F.coeff g*(g:dHn C₀)=0 at hz
 rw[show F.coeff g=F.leadingCoeff by rw[←hdeg,Polynomial.coeff_natDegree]] at hz
 exact(mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr R.irreducible.ne_zero) hgc) hz
theorem mnq{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n)(hg:0<g)(hgp:g<p):
  dK5 n (dJ9 A.equation g)∉dHW A:=by
 let ev:=(dHX A).comp (dK5 n)
 let F:=R.equation.map (dIC C₀)
 let a:=dIB C₀ (A.scale:dHl C₀)
 have ha:IsUnit (Polynomial.C a):=
  (show IsUnit (A.scale:dHl C₀) from A.scale.isUnit).map
   (Polynomial.C.comp (dIB C₀))
 have hFdeg:F.natDegree=g:=
  (Polynomial.natDegree_map_eq_of_injective
   (IsFractionRing.injective (Polynomial (dHl C₀)) (dHn C₀)) _).trans R.degree
 have hG:(dKt A.equation).map ev=Polynomial.C a*F:=by
  rw[dKt,Polynomial.map_map,dJ8 A, ←Polynomial.map_map,
   A.dKG,Polynomial.map_mul,Polynomial.map_C]
  rfl
 have hGdeg:(Polynomial.C a*F).natDegree=g:=
  (Polynomial.natDegree_C_mul (isUnit_iff_ne_zero.mp (Polynomial.isUnit_C.mp ha))).trans hFdeg
 have hsep:=(mnt R hg hgp).unit_mul ha
 have hres:=Polynomial.resultant_derivative_ne_zero_of_separable _ hsep
 rw[hGdeg, ←hG,Polynomial.derivative_map,Polynomial.resultant_map_map] at hres
 exact fun h=>hres (RingHom.mem_ker.mp h)
theorem mnK(T:Finset K)(z:K→K)(s:K→(Polynomial K))
  (J:Ideal dHH)(g H:ℕ)(hg:0<g)(hgp:g<p)
  (hcurve:lFc J g H)(hinj:Set.InjOn z (T:Set K))
  (hmark:∀γ∈T,lEW J (z γ) (s γ)):
  ∃U⊆T,(T \ U).card≤dLJ g*H ∧
   ∃n:ℕ,Nonempty (mno U s g H n):=by
 classical
 obtain⟨hJ,C₀,hC₀,hseed,hsf,hs,hyf,hy⟩:=hcurve
 let:Fact (Irreducible C₀):=⟨hC₀⟩
 obtain⟨R⟩:=ml2 C₀ J g hJ hseed hsf hs hg
 obtain⟨n,A,t,hbase,hpoints,hroots⟩:=ml5 C₀ J g R T z s hmark
 have hheight:=ml8 C₀ J g H n R A hg hyf hy
 obtain⟨hdim,hslices⟩:=mmh C₀ J g H n R A hheight hyf hy
 let q:=dJ9 A.equation g
 let point (γ:K):=dJ5 (z γ) (t γ)
 let U:=T.filter fun γ=>MvPolynomial.aeval (point γ) (dK5 n q)≠0
 have hU:U⊆T:=Finset.filter_subset _ _
 have hpt:Set.InjOn point (T:Set K):=by
  intro γ hγ η hη heq
  apply hinj hγ hη
  apply dLt.injective
  exact congrFun heq (Sum.inl 0)
 have hbad_inj:Set.InjOn point ((T \ U:Finset K):Set K):=
  hpt.mono (by
   intro γ hγ
   exact(Finset.mem_sdiff.mp hγ).1)
 have hbudget:=mml n H (dHW A) (RingHom.ker_isPrime (dHX A)) hheight q
  (mnq A hg hgp) (T \ U) point hbad_inj (by
   intro γ hγ
   obtain⟨hγT,hγU⟩:=Finset.mem_sdiff.mp hγ
   refine⟨hbase γ hγT, ?_⟩
   by_contra hn
   exact hγU (Finset.mem_filter.mpr ⟨hγT,hn⟩))
 have hsrc:(dHZ A).IsPrime:=
  ((Ideal.span_singleton_prime R.irreducible.ne_zero).mpr
   (UniqueFactorizationMonoid.irreducible_iff_prime.mp R.irreducible)).comap (dHY A)
 refine⟨U,hU,hbudget.trans (Nat.mul_le_mul_right H (dKa A.degree hg)),
  n,⟨{
   equation:=A.equation
   mns:=A.degree
   parameter:=t
   source:=dHZ A
   mnO:=hsrc
   mnM:=hdim
   a5f:=hslices
   mnA:=fun γ hγ=>hpoints γ (hU hγ)
   root:=fun γ hγ=>hroots γ (hU hγ)
   simple:= ?_ }⟩⟩
 intro γ hγ
 exact dLy A.degree hg (hroots γ (hU hγ)) (Finset.mem_filter.mp hγ).2
end
section
open P1 (K I node)
open a6C (FX L dLt)
open dHt hiding specialize
open Polynomial MvPolynomial Finset ProximityPrize.Benchmark
open scoped BigOperators
open dHt (mnJ)
def mnG(w:I→K)(U:Finset K)(s:K→(Polynomial K)):Finset I:=by
 classical
 exact univ.filter fun i=> ∀γ∈U,(s γ).eval (node i)=w i
theorem mnu{w U s}{γ:K}(hγ:γ∈U){i:I}
  (hi:i∈mnG w U s):(s γ).eval (node i)=w i:=by
 classical
 exact(mem_filter.mp hi).2 γ hγ
theorem mnL{n g H t:ℕ}{U:Finset K}{s:K→(Polynomial K)}{w:I→K}
  (A:mno U s g H n)(ht:0<t)(hdistinct:Set.InjOn s (U:Set K))
  (C:mnp n (mnF t g) (dLJ t))
  (hrec:∀γ∈U,C.mnn (A.parameter γ) (s γ)):
  ∀i:I,(∃γ∈U,(s γ).eval (node i)≠w i) →
   (U.filter fun γ=>(s γ).eval (node i)=w i).card ≤
    dLJ t*(g*H)+mnF t g*H:=by
 classical
 let a:=mnF t g
 let b:=dLJ t
 let D:=b*(g*H)+a*H
 have ha:0<a:=by simp[a,mnF]
 have hb:0<b:=by dsimp[b,dLJ];omega
 let P:=mnB a b A.source
 let M:=bidegreeMap (Fin n) FX a b
 let v (γ:K):=dKR (A.parameter γ) (s γ)
 let point (γ:K):=monomialPoint (bidegreeExponents (Fin n) a b) (v γ)
 have hP:P.IsPrime:=A.mnO.comap M
 let _:P.IsPrime:=hP
 have hdim_eq:(affineHilbertPolynomial P).natDegree =
   (affineHilbertPolynomial A.source).natDegree:=
  natDegree_affineHilbertPolynomial_comap_bidegreeMap ha hb _
 have hdim:=hdim_eq.trans_le A.mnM
 have hdeg (h:(affineHilbertPolynomial P).natDegree=1):affineDegree P≤(D:ℚ):=
  mlU.Bridge.mnb n a b (g*H) H ha hb A.source A.mnO (hdim_eq.symm.trans h) A.a5f
 have eval_linear (γ:K) (F:mnk n a b):
   MvPolynomial.aeval (point γ) F=MvPolynomial.aeval (v γ) (M F):=by
  rw[show M=monomialMap FX (bidegreeExponents (Fin n) a b) from
   bidegreeMap_eq_monomialMap a b]
  exact aeval_monomialPoint _ _
 have hpoints (γ:K) (hγ:γ∈U):point γ∈zeroLocus FX P:=by
  intro F hF
  rw[eval_linear]
  exact A.mnA γ hγ _ hF
 have hinj:Set.InjOn point (U:Set K):=by
  intro γ hγ η hη heq
  have hv:=(monomialPoint_injective (fun i=>
   single_mem_bidegreeExponents ha hb i):Function.Injective
   (monomialPoint (E:=FX) (bidegreeExponents (Fin n) a b))) heq
  exact hdistinct hγ hη (Polynomial.map_injective _ (algebraMap K L).injective
   (IsFractionRing.injective (Polynomial L) FX (congrFun hv none)))
 have hsection (i:I) (hmiss:∃γ∈U,(s γ).eval (node i)≠w i):
   (U.filter fun γ=>(s γ).eval (node i)=w i).card≤D:=by
  let x:=node i
  let y:=w i
  let q:=C.abE x-MvPolynomial.C (dLt y)*C.denominator
  have hq:q∈restrictBidegree (Fin n) FX a b:=by
   refine Submodule.sub_mem _ (C.keY x) ?_
   rw[←MvPolynomial.smul_eq_C_mul]
   exact Submodule.smul_mem _ _ C.mnr
  let Q:=bidegreeLift q hq
  have hcut (γ:K) (hγ:γ∈U):
    MvPolynomial.aeval (point γ) Q=0↔(s γ).eval x=y:=by
   have hr:=hrec γ hγ
   change MvPolynomial.aeval (v γ) C.denominator≠0 ∧
    (∀x,MvPolynomial.aeval (v γ) (C.abE x) =
     MvPolynomial.aeval (v γ) C.denominator*dLt ((s γ).eval x)) at hr
   rw[eval_linear,show M Q=q from bidegreeMap_bidegreeLift q hq]
   dsimp only[q]
   rw[map_sub,map_mul,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply,hr.2 x,
    sub_eq_zero,mul_comm (dLt y),mul_right_inj' hr.1]
   exact dLt.injective.eq_iff
  have hproper:Q∉P:=by
   obtain⟨γ,hγ,hγmiss⟩:=hmiss
   exact fun hQ=>hγmiss ((hcut γ hγ).mp (hpoints γ hγ Q hQ))
  refine mnJ _ point (hinj.mono (filter_subset _ _)) hproper
   (totalDegree_bidegreeLift_le_one q hq) (fun γ hγ=> ?_) hdim hdeg
  obtain⟨hγU,hγhit⟩:=mem_filter.mp hγ
  exact mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hpoints γ hγU,(hcut γ hγU).mpr hγhit⟩
 exact hsection
end
section
open K1 (K I node)
open a6C (FX L dLt)
open dJS (center)
open Polynomial Finset ProximityPrize.Benchmark
open scoped BigOperators
private theorem mnD(x:K):dLt x≠center:=by
 intro h
 exact(Polynomial.X_ne_C (algebraMap K L x))
  ((IsFractionRing.injective (Polynomial L) FX) h.symm)
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem mnC{E:Type} [Field E]
  (nodes:I→E)(hnodesInj:Function.Injective nodes)
  (ξ:E)(hne:∀i,nodes i≠ξ)
  (agI:Finset I)(d t:ℕ)(hdt:d≤agI.card+t)
  (w:I→E)(x:E):
  ∃c:E, ∃a:Fin (t+1)→E, ∀P:(Polynomial E),P.natDegree≤d →
   (∀i∈agI,P.eval (nodes i)=w i) →
   P.eval (x)=c + ∑j,a j*(taylor ξ P).coeff j:=by
 classical
 let V:=degreeLE E (d:WithBot ℕ)
 let evalAtNodes:V →ₗ[E] (agI→E):=LinearMap.pi fun i=>
  (leval (nodes i)).comp V.subtype
 let jets:V →ₗ[E] (Fin (t+1)→E):=LinearMap.pi fun j=>
  ((lcoeff E (j:ℕ)).comp (taylor ξ)).comp V.subtype
 let data:V →ₗ[E] (agI→E)×(Fin (t+1)→E):=evalAtNodes.prod jets
 have hker:LinearMap.ker data= ⊥ := by
  rw[LinearMap.ker_eq_bot']
  intro P hP
  have hn (i:agI):P.1.eval (nodes i)=0:=by
   exact congrFun (congrArg Prod.fst hP) i
  have hj (j:Fin (t+1)):(taylor ξ P.1).coeff j=0:=by
   exact congrFun (congrArg Prod.snd hP) j
  have hdvd:Polynomial.X^(t+1)∣taylor ξ P.1:=
   X_pow_dvd_iff.mpr fun j hj'=>hj ⟨j,hj'⟩
  obtain⟨Q,hQ⟩:=hdvd
  by_cases hQ0:Q=0
  · apply Subtype.ext
    have hz:taylor ξ P.1=0:=by rw[hQ,hQ0,mul_zero]
    rw[←taylor_zero P.1, ←neg_add_cancel ξ, ←taylor_taylor,hz,map_zero]
    rfl
  · have hdeg:t+1+Q.natDegree≤d:=by
     have hd:=natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp P.2)
     rwa[←natDegree_taylor P.1 ξ,hQ,natDegree_mul (pow_ne_zero _ X_ne_zero) hQ0,
      natDegree_X_pow] at hd
    let site (i:I):=nodes i-ξ
    have hinj:Function.Injective site:=fun i j h=>
     hnodesInj (sub_left_inj.mp h)
    have hroots (i:I) (hi:i∈agI):Q.eval (site i)=0:=by
     have h:=hn ⟨i,hi⟩
     rw[←sub_add_cancel (nodes i) ξ, ←taylor_eval,hQ,
      eval_mul,eval_pow,eval_X] at h
     exact(mul_eq_zero.mp h).resolve_left
      (pow_ne_zero _ (sub_ne_zero.mpr (hne i)))
    have hc:=ieG.lEn.lEw site hinj Q hQ0 agI hroots
    omega
 have hleft:∃lift:((agI→E)×(Fin (t+1)→E)) →ₗ[E] V,
   lift.comp data=LinearMap.id:=by
  apply LinearMap.exists_leftInverse_of_injective
  exact hker
 obtain⟨lift,hlift⟩:=hleft
 let value:=((leval (x)).comp V.subtype).comp lift
 let fixed:agI→E:=fun i=>w i
 let unit (j:Fin (t+1)):Fin (t+1)→E:=Pi.single j 1
 refine⟨value (fixed,0),(fun j=>value (0,unit j)), ?_⟩
 intro P hP hnodes
 let P':V:=⟨P,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hP)⟩
 let v:=jets P'
 have hdata:data P'=(fixed,0) + ∑j,v j•((0:agI→E),unit j):=by
  have hsum:(∑j,v j•unit j)=v:=by
   funext i
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw[Finset.sum_eq_single i]
   · simp[unit]
   · intro j _ hji
     simp[unit,Pi.single_eq_of_ne hji.symm]
   · simp
  have hpairs:(∑j,v j•((0:agI→E),unit j))=((0:agI→E),v):=by
   apply Prod.ext
   · change (LinearMap.fst E (agI→E) (Fin (t+1)→E))
       (∑j,v j•((0:agI→E),unit j))=0
     rw[map_sum]
     simp
   · change (LinearMap.snd E (agI→E) (Fin (t+1)→E))
       (∑j,v j•((0:agI→E),unit j))=v
     rw[map_sum]
     exact hsum
  rw[hpairs]
  change (evalAtNodes P',v)=_
  rw[show evalAtNodes P'=fixed from funext fun i=>hnodes i i.property]
  simp
 have hval:value (data P')=P.eval (x):=by
  change (lift (data P')).1.eval (x)=_
  rw[show lift (data P')=P' from DFunLike.congr_fun hlift P']
 rw[hdata,map_add,map_sum] at hval
 rw[←hval]
 congr 1
 apply sum_congr rfl
 intro j _
 rw[map_smul,smul_eq_mul,mul_comm]
 rfl
theorem mnv(agI:Finset I)(d t:ℕ)(hdt:d≤agI.card+t)
  (w:I→K)(x:K):
  ∃c:FX, ∃a:Fin (t+1)→FX, ∀P:(Polynomial FX),P.natDegree≤d →
   (∀i∈agI,P.eval (dLt (node i))=dLt (w i)) →
   P.eval (dLt x)=c + ∑j,a j*(taylor center P).coeff j:=
 mnC (dLt ∘ node)
  (dLt.injective.comp IRSProfile.domain.injective) center
  (fun i=>mnD (node i)) agI d t hdt (dLt ∘ w) (dLt x)
end
section
open K1 (K I node p)
open a6C (L FX dLt a7X atX)
open dHt dJS MvPolynomial
open dJT (dKp)
open scoped Polynomial BigOperators
open dJS (mfL factorial_ne_zero)
private def mnw{n:ℕ}(f:SourceRing n)(t:ℕ):
  Fin (t+1)→ SourceRing n:=
 Fin.cases (separant f^dLJ t*ordinate) fun i=>
  (((i.val+1).factorial:FX)⁻¹) •
   (separant f^(dLJ t-(2*i.val+1))*asp f i.val)
private theorem mnz{t:ℕ}(i:Fin t):
  dLJ t-(2*i.val+1)+(2*i.val+1)=dLJ t:=by
 have hi:=i.isLt
 unfold dLJ
 omega
private theorem mnx{n g t:ℕ}{f:SourceRing n}(hg:0<g)
  (hf:f∈box n g 1)(j:Fin (t+1)):
  mnw f t j∈box n (mnF t g) (dLJ t):=by
 have hsep:=dLx hf
 refine Fin.cases ?_ (fun i=> ?_) j
 · simpa only[mnw,Fin.cases_zero,mnF,Nat.add_comm,Nat.add_zero,Nat.zero_add,
    Nat.mul_one] using
    mul_mem_restrictBidegree (dJ7 hsep (dLJ t)) (dK0 (n:=n))
 · simp only[mnw,Fin.cases_succ]
   apply(box _ _ _).smul_mem
   have hpad:=mnz i
   have h:=mul_mem_restrictBidegree (dJ7 hsep (dLJ t-(2*i.val+1)))
    (dKc hg hf i.val)
   have hy:(dLJ t-(2*i.val+1))*(g-1)+(1+(2*i.val+1)*(g-1)) =
     mnF t g:=by
    calc
     _=1+(dLJ t-(2*i.val+1)+(2*i.val+1))*(g-1):=by ring
     _=_:=by rw[hpad,mnF]
   rwa[hy, ←Nat.add_mul,hpad,Nat.mul_one] at h
private theorem mny{n t:ℕ}(htp:t<p)(f:SourceRing n)
  (v:Fin n→ L)(S:(Polynomial K))(hroot:dKQ v S f=0)(j:Fin (t+1)):
  dKQ v S (mnw f t j) =
   dKQ v S (separant f^dLJ t) *
    (Polynomial.taylor center (S.map dLt)).coeff j:=by
 refine Fin.cases ?_ (fun i=> ?_) j
 · simp only[mnw,Fin.cases_zero,map_mul,Fin.val_zero,
    Polynomial.taylor_coeff_zero,mfL]
   rw[show dKQ v S ordinate=atX S from eval_X _]
 · let a:=dKQ v S (separant f)
   let j':=i.val+1
   have hjp:j'<p:=(Nat.succ_le_of_lt i.isLt).trans_lt htp
   have hfactor:dKp S j' =
     (j'.factorial:FX)*(Polynomial.taylor center (S.map dLt)).coeff j':=by
    rw[Polynomial.taylor_coeff,Polynomial.hasseDeriv_map,mfL]
    have h:=congrFun (Polynomial.factorial_smul_hasseDeriv (R:=K) j') S
    dsimp only[dKp]
    rw[←h,LinearMap.smul_apply]
    simp only[nsmul_eq_mul,atX,a7X,Polynomial.map_mul,
     Polynomial.map_natCast,map_mul,map_natCast]
   simp only[mnw,Fin.cases_succ,MvPolynomial.smul_eq_C_mul,map_mul,map_pow,
    MvPolynomial.eval_C,dKv _ _ _ hroot,Fin.val_succ]
   change (j'.factorial:FX)⁻¹ *
    (a^(dLJ t-(2*i.val+1))*(a^(2*i.val+1)*dKp S j')) =
     a^dLJ t*_
   rw[hfactor]
   calc
    _=((j'.factorial:FX)*(j'.factorial:FX)⁻¹) *
      (a^(dLJ t-(2*i.val+1))*a^(2*i.val+1)) *
      (Polynomial.taylor center (S.map dLt)).coeff j':=by ring
    _=_:=by rw[mul_inv_cancel₀ (factorial_ne_zero hjp),one_mul, ←pow_add,mnz i]
theorem mnH{n d t g:ℕ}(agI:Finset I)(w:I→K)
  (hdt:d≤agI.card+t)(htp:t<p)(hg:0<g)
  (f:dJL n)(hf:dJK f g):
  ∃C:mnp n (mnF t g) (dLJ t),
   ∀(v:Fin n→ L) (S:(Polynomial K)),S.natDegree≤d →
    (∀i∈agI,S.eval (node i)=w i) →
    (specialize f v).eval (a7X S)=0 →
    (specialize f v).derivative.eval (a7X S)≠0→ C.mnn v S:=by
 classical
 choose c a hweights using fun x=>mnv agI d t hdt w x
 let F:=flatten f
 let D:=separant F^dLJ t
 have hF:=dKD hf
 have hD:D∈box n (mnF t g) (dLJ t):=by
  have hb:=dJ7 (dLx hF) (dLJ t)
  rw[Nat.mul_one] at hb
  exact mem_restrictBidegree_mono hb (Nat.le_add_left _ _) le_rfl
 let N (x:K):=c x•D + ∑j,a x j•mnw F t j
 have hN (x:K):N x∈box n (mnF t g) (dLJ t):=by
  apply Submodule.add_mem _ (Submodule.smul_mem _ _ hD)
  exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (mnx hg hF j)
 refine⟨⟨D,N,hD,hN⟩, ?_⟩
 intro v S hS hnodes hroot hsep
 have hroot':dKQ v S F=0:=by rw[dKw,hroot,map_zero]
 constructor
 · change dKQ v S (separant F^dLJ t)≠0
   rw[map_pow,dKy]
   exact pow_ne_zero _ (by
    simpa only[map_zero] using (IsFractionRing.injective (Polynomial L) FX).ne hsep)
 · intro x
   change dKQ v S (N x)=dKQ v S D*dLt (S.eval x)
   have hv:=hweights x (S.map dLt) (Polynomial.natDegree_map_le.trans hS)
    (fun i hi=>by rw[Polynomial.eval_map_apply,hnodes i hi])
   rw[Polynomial.eval_map_apply] at hv
   rw[hv,mul_add,Finset.mul_sum]
   simp only[N,map_add,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,
    MvPolynomial.eval_C,mny htp F v S hroot']
   rw[mul_comm (c x)]
   congr 1
   exact Finset.sum_congr rfl fun j _=>by dsimp only[D];ring
end
end
end mnm
end Merged_UpperBranch3
end Merged_UpperBranch3
end Merged_UpperBranch3
end
