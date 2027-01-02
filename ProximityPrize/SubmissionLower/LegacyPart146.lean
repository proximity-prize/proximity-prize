-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart104
import ProximityPrize.SubmissionLower.LegacyPart135
import ProximityPrize.SubmissionLower.LegacyPart136
import ProximityPrize.SubmissionLower.LegacyPart144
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
namespace dJO
noncomputable section
section
open K1 a6C dHs MvPolynomial
open scoped Polynomial
open scoped BigOperators
private theorem mbl(a:L):
  dKl a=algebraMap L FX a:=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 rfl
theorem mbn(Q:MvPolynomial (Fin 2) L):
  (MvPolynomial.map dKl Q).totalDegree=Q.totalDegree:=by
 unfold totalDegree
 rw[support_map_of_injective Q (fun a b hab=>(algebraMap L FX).injective
  (by simpa only[mbl] using hab))]
private theorem mbm(C:Seeds)(hC:C≠0):
  ∃Q:MvPolynomial (Fin 2) L,Q≠0∧Q.totalDegree≤C.totalDegree ∧
   ∀x:Fin 2→ L,MvPolynomial.eval (dKl ∘ x) C=0 →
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
   have hx':MvPolynomial.eval (dKl ∘ x) C =
     ∑m∈C.support,C.coeff m*dKl (m.prod fun i k=>x i^k):=by
    conv_lhs=>rw[C.as_sum]
    simp only[map_sum,eval_monomial,Finsupp.prod,map_prod,map_pow,Function.comp_apply]
   have heval:MvPolynomial.eval x Q=ℓ (MvPolynomial.eval (dKl ∘ x) C):=by
    simp only[Q,hx',map_sum]
    refine Finset.sum_congr rfl fun m _=> ?_
    rw[eval_monomial,mbl,mul_comm (C.coeff m), ←Algebra.smul_def,
     map_smul,smul_eq_mul,mul_comm]
   rw[heval,hx,map_zero]
private theorem mco{k:Type} [Field k]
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
theorem mca(C:Seeds)(hC:Irreducible C)
  (hmoving:¬ dJD (Ideal.span {C}))(marks:Finset (Fin 2→ L))
  (hmarks:∀x∈marks,MvPolynomial.eval (dKl ∘ x) C=0):
  marks.card≤C.totalDegree^2:=by
 classical
 obtain⟨Q,hQ,hdeg,hprotect⟩:=mbm C hC.ne_zero
 let B:=MvPolynomial.map dKl Q
 have hBno:B≠0:=by
  intro hz
  apply hQ
  have hinj:Function.Injective (MvPolynomial.map (σ:=Fin 2) dKl):=
   MvPolynomial.map_injective _ (fun a b h=>(algebraMap L FX).injective
    (by simpa only[mbl] using h))
  exact hinj (by simpa[B] using hz)
 have hBdeg:B.totalDegree≤C.totalDegree:=(mbn Q).trans_le hdeg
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
   refine⟨fun h=>hirrB.not_isUnit (h.map (MvPolynomial.map dKl)), ?_⟩
   intro u v huv
   have hcases:=hirrB.isUnit_or_isUnit (show B=MvPolynomial.map dKl u *
     MvPolynomial.map dKl v by simp[B,huv])
   refine hcases.imp (fun hu=> ?_) (fun hv=> ?_)
   · rw[isUnit_iff_totalDegree_of_isReduced] at hu
     rw[mbn] at hu
     rw[totalDegree_eq_zero_iff_eq_C.mp hu.2]
     refine(isUnit_iff_ne_zero.mpr fun hz=>hu.1.ne_zero ?_).map MvPolynomial.C
     simp[coeff_map,hz]
   · rw[isUnit_iff_totalDegree_of_isReduced] at hv
     rw[mbn] at hv
     rw[totalDegree_eq_zero_iff_eq_C.mp hv.2]
     refine(isUnit_iff_ne_zero.mpr fun hz=>hv.1.ne_zero ?_).map MvPolynomial.C
     simp[coeff_map,hz]
  exact hmoving ⟨Q,hirrQ,Ideal.span_singleton_eq_span_singleton.mpr hAssoc⟩
 let embed (x:Fin 2→ L):Fin 2→FX:=dKl ∘ x
 have hinj:Function.Injective embed:=by
  intro a b hab
  funext i
  apply(algebraMap L FX).injective
  simpa only[embed,Function.comp_apply,mbl] using congrFun hab i
 have hcount:=mco C B hC hB (marks.image embed) (by
  intro v hv
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
  refine⟨hmarks x hx, ?_⟩
  have hzQ:=hprotect x (hmarks x hx)
  change MvPolynomial.eval (dKl ∘ x) (MvPolynomial.map dKl Q)=0
  rw[eval_map, ←eval₂_comp,hzQ,map_zero])
 rw[Finset.card_image_of_injective _ hinj] at hcount
 exact hcount.trans (by rw[pow_two];exact Nat.mul_le_mul_left _ hBdeg)
end
section
open K1 a6C dHs
open scoped BigOperators Classical
def c1:Prop:=
 ∀I:Ideal dJB,dJZ I →
  ∃C:Seeds,Irreducible C∧dLu I=Ideal.span {C} ∧
   0<C.totalDegree∧C.totalDegree≤dLv I
def c2:Prop:=
 ∀(I:Ideal dJB) (C:MvPolynomial (Fin 2) L),dJZ I →
  Module.Finite SeedField (dJN I)→Irreducible C →
  dLu I=Ideal.span {MvPolynomial.map dKl C} →
  ∃g:ℕ,0<g∧lFc (dLj I) g (dLM I) ∧
   C.totalDegree*g≤dLv I
private theorem mbt(a b y v:FX)(q:dHH):
  MvPolynomial.eval ![a,b,y,v] (dLk q)=MvPolynomial.eval ![a,b,y] q:=by
 change MvPolynomial.eval ![a,b,y,v] (MvPolynomial.rename (Fin.castLE (by decide:3≤4)) q)=_
 rw[MvPolynomial.eval_rename]
 have hv: ![a,b,y,v] ∘ Fin.castLE (by decide:3≤4)= ![a,b,y]:=by
  funext i
  fin_cases i<;>rfl
 rw[hv]
private theorem mbu(a b y:FX)(C:Seeds):
  MvPolynomial.eval ![a,b,y] (dLl C)=MvPolynomial.eval ![a,b] C:=by
 change MvPolynomial.eval ![a,b,y] (MvPolynomial.rename (Fin.castLE (by decide:2≤3)) C)=_
 rw[MvPolynomial.eval_rename]
 have hv: ![a,b,y] ∘ Fin.castLE (by decide:2≤3)= ![a,b]:=by
  funext i
  fin_cases i<;>rfl
 rw[hv]
theorem mcc{I:Ideal dJB}{z:K}{S:Polynomial K}
  (h:lEV I z S):lEW (dLj I) z S:=by
 intro q hq
 have heval:lFC z S (dLk q)=lFZ z S q:=
  mbt (dLt z) (dLt z^p) (atX S) (atX S.derivative) q
 exact RingHom.mem_ker.mpr (heval.symm.trans (RingHom.mem_ker.mp (h hq)))
theorem mcd{I:Ideal dJB}{z:K}{S:Polynomial K}
  (h:lEV I z S){C:Seeds}(hC:C∈dLu I):lFz z C=0:=by
 have heval:lFZ z S (dLl C)=lFz z C:=
  mbu (dLt z) (dLt z^p) (atX S) C
 exact heval.symm.trans (RingHom.mem_ker.mp (mcc h hC))
theorem mcb(n:ℕ)(C:Seeds)(hC:Irreducible C)
  (hmoving:¬ dJD (Ideal.span {C}))(aaR:Finset K)
  (hlabels:∀z∈aaR,MvPolynomial.eval ![dLt z,(dLt z)^n] C=0):
  aaR.card≤C.totalDegree^2:=by
 let point (z:K):Fin 2→ L:= ![algebraMap K L z,(algebraMap K L z)^n]
 have hinj:Function.Injective point:=by
  intro a b hab
  exact(algebraMap K L).injective (congrFun hab 0)
 have hgraph (z:K):dKl ∘ point z =
   ![dLt z,(dLt z)^n]:=by
  funext i
  fin_cases i
  · rfl
  · change dKl ((algebraMap K L z)^n)=(dLt z)^n
    exact map_pow dKl _ n
 have hc:=mca C hC hmoving (aaR.image point) (by
  intro x hx
  obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
  rw[hgraph]
  exact hlabels z hz)
 simpa only[Finset.card_image_of_injective _ hinj] using hc
theorem mdb(C:Seeds)(hC:C≠0)(hdeg:C.totalDegree<p)
  (aaR:Finset K)(hlabels:∀z∈aaR,lFz z C=0):
  aaR.card≤(p+1)*C.totalDegree:=by
 classical
 have hc:=kXA p C.totalDegree C.totalDegree (by decide)
  C hC (C.degreeOf_le_totalDegree 0) hdeg (C.degreeOf_le_totalDegree 1)
  (aaR.image dLt) (by
   intro a ha
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
   exact hlabels z hz)
 simpa only[Finset.card_image_of_injective _ dLt.injective,Nat.add_mul,Nat.one_mul,
  Nat.add_comm C.totalDegree] using hc
theorem mbq(C:Seeds)(hC:C≠0)(Q:MvPolynomial (Fin 2) L)
  (h:Ideal.span {C}=Ideal.span {MvPolynomial.map dKl Q}):
  C.totalDegree=Q.totalDegree:=by
 have ha:=Ideal.span_singleton_eq_span_singleton.mp h
 have hQ:MvPolynomial.map dKl Q≠0:=by
  obtain⟨v,hv⟩:=ha
  exact fun hz=>mul_ne_zero hC (Units.ne_zero v) (hv.trans hz)
 rw[←mbn Q]
 exact(MvPolynomial.totalDegree_le_of_dvd_of_isDomain ha.dvd_dvd.1 hQ).antisymm
  (MvPolynomial.totalDegree_le_of_dvd_of_isDomain ha.dvd_dvd.2 hC)
theorem mdo{ι:Type*}(s:Finset ι)(W:ι→Finset K):
  ((s.biUnion W).card:ℚ)≤ ∑i∈s,((W i).card:ℚ):=by
 exact_mod_cast (Finset.card_biUnion_le (s:=s) (t:=W))
end
end
end dJO
end
section
set_option maxHeartbeats 1000000
namespace ma8
noncomputable section
open K1 a6C dHs dJO Polynomial
open scoped Polynomial BigOperators
def lT4{R:Type} [CommRing R](s t:R):Fin 2→(Polynomial R):=
 ![Polynomial.C t-Polynomial.C s*(Polynomial.X:(Polynomial R)),Polynomial.X]
def ab6:MvPolynomial (Fin 2) SeedField →ₐ[SeedField] (Polynomial SeedField):=
 MvPolynomial.aeval (lT4 (dIt 0) (dIt 1))
def mb1:Seeds →+* (Polynomial SeedField):=
 ab6.toRingHom.comp (MvPolynomial.map (algebraMap FX SeedField))
private theorem mbC(e:Fin 2 →₀ ℕ):e.sum (fun _ m=>m)=e 0+e 1:=by
 simp[Finsupp.sum_of_support_subset e (Finset.subset_univ e.support)]
private def mbT:Seeds →+* (Polynomial Seeds):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C:FX →+* Seeds))
  (lT4 (MvPolynomial.X 0) (MvPolynomial.X 1))
private theorem restriction_map:
  (mapRingHom (algebraMap Seeds SeedField)).comp mbT=mb1:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[mbT,mb1,ab6,Polynomial.algebraMap_eq,RingHom.comp_apply]
   rfl
 · intro k
   fin_cases k <;>
    simp[mbT,mb1,ab6,lT4,RingHom.comp_apply,dIt]
private theorem mb2{R:Type} [CommRing R](s t:R):
  (lT4 s t 0).natDegree≤1:=by
 change (Polynomial.C t-Polynomial.C s*(Polynomial.X:(Polynomial R))).natDegree≤1
 have hs:(Polynomial.C s*(Polynomial.X:(Polynomial R))).natDegree≤1:=by
  simpa only[pow_one] using natDegree_C_mul_X_pow_le s 1
 exact(natDegree_sub_le _ _).trans (max_le (by simp) hs)
private theorem mbi(e:Fin 2 →₀ ℕ)(a:FX)(d:ℕ)
  (he:e 0+e 1≤d):
  (mbT (MvPolynomial.monomial e a)).coeff d =
   if e 0+e 1=d then MvPolynomial.C a*(-MvPolynomial.X 0)^e 0 else 0:=by
 let q:(Polynomial Seeds):=lT4 (MvPolynomial.X 0) (MvPolynomial.X 1) 0
 have hq:q.natDegree≤1:=mb2 _ _
 have hcoeff:q.coeff 1= -(MvPolynomial.X 0:Seeds):=by simp[q,lT4,coeff_sub]
 have hpow:(q^e 0).natDegree≤e 0:=by simpa using natDegree_pow_le_of_le (e 0) hq
 have hXpow:((Polynomial.X:(Polynomial Seeds))^e 1).natDegree≤e 1:=by simp
 have hqpow:(q^e 0).coeff (e 0)=(-(MvPolynomial.X 0:Seeds))^e 0:=by
  simpa[hcoeff] using (coeff_pow_of_natDegree_le (m:=e 0) hq)
 rw[MvPolynomial.monomial_fin_two,map_mul,map_mul,map_pow,map_pow]
 simp only[mbT,lT4,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
  RingHom.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
 change ((Polynomial.C (MvPolynomial.C a)*q^e 0)*Polynomial.X^e 1).coeff d=_
 rw[mul_assoc,coeff_C_mul]
 split_ifs with heq
 · rw[←heq,coeff_mul_add_eq_of_natDegree_le hpow hXpow,hqpow,coeff_X_pow_self]
   simp
 · rw[coeff_eq_zero_of_natDegree_lt,mul_zero]
   exact(natDegree_mul_le_of_le hpow hXpow).trans_lt (lt_of_le_of_ne he heq)
theorem mdl(F:Seeds):(mb1 F).natDegree=F.totalDegree:=by
 classical
 have hu:(mb1 F).natDegree≤F.totalDegree:=by
  change (ab6 (MvPolynomial.map (algebraMap FX SeedField) F)).natDegree≤F.totalDegree
  have hvar (i:Fin 2):(lT4 (dIt 0) (dIt 1) i).natDegree≤1:=by
   fin_cases i
   · exact mb2 _ _
   · simp[lT4]
  have h:=MvPolynomial.natDegree_aeval_le_weightedTotalDegree_of_le (1:Fin 2→ℕ)
   _ (MvPolynomial.map (algebraMap FX SeedField) F) hvar
  simpa[ab6,MvPolynomial.weightedTotalDegree_one,
   MvPolynomial.support_map_of_injective _ (RingHom.injective (algebraMap FX SeedField)),MvPolynomial.totalDegree]
   using h
 refine hu.antisymm ?_
 by_cases hF:F=0
 · simp[hF]
 let d:=F.totalDegree
 obtain⟨e,he,hde⟩:=Finset.exists_mem_eq_sup F.support
  (MvPolynomial.support_nonempty.mpr hF) (fun e=>e.sum (fun _ m=>m))
 change d=e.sum (fun _ m=>m) at hde
 rw[mbC] at hde
 have htop:(mbT F).coeff d≠0:=by
  have hh (e':Fin 2 →₀ ℕ) (he':e'∈F.support):e' 0+e' 1≤d:=by
   rw[←mbC]
   exact MvPolynomial.le_totalDegree he'
  have hexp:
    (mbT F).coeff d =
     ∑e'∈F.support with e' 0+e' 1=d,
      MvPolynomial.C (F.coeff e')*(-MvPolynomial.X 0)^e' 0:=by
   conv_lhs=>rw[F.as_sum]
   rw[map_sum,finsetSum_coeff,Finset.sum_filter]
   exact Finset.sum_congr rfl (fun e' he'=>
    mbi e' (F.coeff e') d (hh e' he'))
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
 have hr:mb1 F=(mbT F).map (algebraMap Seeds SeedField):=
  (RingHom.congr_fun restriction_map F).symm
 rw[hr,coeff_map]
 exact fun h=>htop (IsFractionRing.injective Seeds SeedField (h.trans (map_zero _).symm))
end
end ma8
end
end
section
namespace ma4
noncomputable section
open a6C dHs lEQ
def mc4:SeedField →+* lE7:=
 let indices:Fin 2→Fin 4:= ![0,2]
 let rename:Seeds →+* MvPolynomial (Fin 4) FX:=
  (MvPolynomial.rename indices).toRingHom
 let g:Seeds →+* lE7:=
  (algebraMap (MvPolynomial (Fin 4) FX) lE7).comp rename
 have hi:Function.Injective indices:=by
  intro i j h
  fin_cases i<;>fin_cases j<;>simp_all[indices]
 IsFractionRing.lift (K:=SeedField) (g:=g)
  ((IsFractionRing.injective (MvPolynomial (Fin 4) FX) lE7).comp
   (MvPolynomial.rename_injective indices hi))
def mb7(f:Seeds):Polynomial lE7:=
 (ma8.mb1 f).map mc4
end
end ma4
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 8
namespace ma4
noncomputable section
open K1 a6C dHs lEQ dJO
def c1:Prop:=
 ∀I:Ideal dJB,I.IsPrime→ ringKrullDim (CoordinateRing I)=2 →
  Module.Finite lE7 (lEZ I) →
  ∀f:Seeds,f≠0→dLu I=Ideal.span {f} →
   ∃e:(Polynomial lE7 ⧸ Ideal.span {mb7 f}) →ₐ[lE7]
     lEZ I,Function.Injective e
def c2:Prop:=
 ∀I:Ideal dJB,I.IsPrime→ ringKrullDim (CoordinateRing I)=2 →
  (dLu I).IsMaximal→Module.Finite SeedField (lEY I) →
  (∃(z:K)(R:Polynomial K),lEV I z R)→0<lF2 I 3
private abbrev lWs:Seeds →+* dJB:=dLk.comp dLl
private theorem mcZ(I:Ideal dJB)[I.IsPrime]:(dLu I).IsPrime:=
 (inferInstance:I.IsPrime).comap lWs
private theorem mbw{k:Type} [CommRing k](a b y v:k)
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
private theorem mdc{I:Ideal dJB}{z:K}{R:Polynomial K}
  (h:lEV I z R):dLu I≤RingHom.ker (lFz z):=by
 intro f hf
 have hmem:lWs f∈I:=hf
 have he:lFC z R (lWs f)=lFz z f:=
  mbw (dLt z) (dLt z^p) (atX R) (atX R.derivative) f
 exact RingHom.mem_ker.mpr (he.symm.trans (RingHom.mem_ker.mp (h hmem)))
private abbrev mbf(I:Ideal dJB):=FractionRing (dJB ⧸ I)
private def mdh(I:Ideal dJB):dJB →+* mbf I:=by
 let q:dJB →+* (dJB ⧸ I):=Ideal.Quotient.mk I
 let ι:(dJB ⧸ I) →+* mbf I:=algebraMap _ _
 exact ι.comp q
private theorem mcX(I:Ideal dJB)[I.IsPrime]
  [Module.Finite SeedField (lE1 I)](hz:lF2 I 0=0):
  dLu I≠ ⊥ := by
 intro hI
 let F:=mbf I
 let π:=mdh I
 have hker:RingHom.ker π=I:=by
  change RingHom.ker ((algebraMap (dJB ⧸ I) (mbf I)).comp
   (Ideal.Quotient.mk I))=I
  rw[RingHom.ker_comp_of_injective _ (IsFractionRing.injective (dJB ⧸ I) (mbf I)),
   Ideal.mk_ker]
 have hseed:Function.Injective (π.comp lWs):=by
  rw[RingHom.injective_iff_ker_eq_bot, ←RingHom.comap_ker,hker]
  exact hI
 let ρ:SeedField →+* F:=IsFractionRing.lift hseed
 have hρ (f:Seeds):ρ (algebraMap Seeds SeedField f)=π (lWs f):=
  IsFractionRing.lift_algebraMap hseed f
 let e:lEH →+* F:=MvPolynomial.eval₂Hom ρ
  ![π (MvPolynomial.X 2),π (MvPolynomial.X 3)]
 have hcomp:e.comp lFP=π:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lFP,MvPolynomial.eval₂Hom_C,e]
    have hC:lWs (MvPolynomial.C a)=MvPolynomial.C a:=by
     change MvPolynomial.rename _ (MvPolynomial.rename _ (MvPolynomial.C a))=_
     rw[MvPolynomial.rename_C,MvPolynomial.rename_C]
    rw[IsScalarTower.algebraMap_apply FX Seeds SeedField,MvPolynomial.algebraMap_eq]
    exact(hρ _).trans (congrArg π hC)
  · intro i
    fin_cases i
    · simpa[RingHom.comp_apply,e,lFP,dIt,lWs,dLl,dLk]
       using hρ (MvPolynomial.X 0)
    · simpa[RingHom.comp_apply,e,lFP,dIt,lWs,dLl,dLk]
       using hρ (MvPolynomial.X 1)
    · simp[e,lFP];rfl
    · simp[e,lFP];rfl
 have hmap:I.map lFP≤RingHom.ker e:=by
  rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,hcomp,hker]
 have htop:I.map lFP= ⊤ :=
  Ideal.Quotient.subsingleton_iff.mp
   ((Module.finrank_eq_zero_iff_of_free SeedField (lE1 I)).mp hz)
 exact RingHom.ker_ne_top e (top_unique (htop ▸ hmap))
private theorem mc0(I:Ideal dJB)[I.IsPrime]
  (hn:dLu I≠ ⊥)(hm:¬ (dLu I).IsMaximal):
  ∃f:Seeds,f≠0∧dLu I=Ideal.span {f}:=by
 let P:=dLu I
 let:P.IsPrime:=mcZ I
 have hlo:1≤P.height:=by
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hn)
 obtain⟨M,hM,hPM⟩:=P.exists_le_maximal (Ideal.IsPrime.ne_top ‹P.IsPrime›)
 let:M.IsPrime:=hM.isPrime
 have hlt:P<M:=lt_of_le_of_ne hPM fun h=>by
  have he:dLu I=M:=h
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
 obtain⟨f,hmem,hf⟩:=Ideal.IsPrime.exists_mem_prime_of_ne_bot (mcZ I) hn
 exact⟨f,hf.ne_zero,Ideal.eq_span_singleton_of_height_eq_one (hle.antisymm hlo) hmem hf⟩
private theorem mcN{I:Ideal dJB}(hI:(dLu I).IsMaximal)
  {z w:K}{R S:Polynomial K}(hz:lEV I z R)(hw:lEV I w S):
  (dLt z,dLt z^p)=(dLt w,dLt w^p):=by
 have hker:=hI.eq_of_le (RingHom.ker_ne_top (lFz z)) (mdc hz)
 have hx:(MvPolynomial.X 0-MvPolynomial.C (dLt z):Seeds)∈dLu I:=by
  rw[hker]
  apply RingHom.mem_ker.mpr
  simp[lFz]
 have he:=RingHom.mem_ker.mp (mdc hw hx)
 have he':dLt w=dLt z:=by
  simpa[lFz,sub_eq_zero] using he
 rw[he']
theorem dIQ(h1:c1)(h2:c2):lNL.c6:=by
 classical
 intro I hI hdim hfinite hz
 let:I.IsPrime:=hI
 let:Module.Finite SeedField (lE1 I):=hfinite.dGM
 let:Module.Finite lE7 (lEZ I):=hfinite.mixed
 by_cases hm:(dLu I).IsMaximal
 · by_cases hmark:∃(z:K) (R:Polynomial K),lEV I z R
   · obtain⟨z,R,hon⟩:=hmark
     refine⟨⟨1,one_ne_zero,{(dLt z,dLt z^p)}⟩,by simp,
      ?_, ?_⟩
     · simp only[Finset.card_singleton]
       exact Nat.succ_le_of_lt (h2 I hI hdim hm hfinite.jets ⟨z,R,hon⟩)
     · intro w S hw
       exact Or.inr (Finset.mem_singleton.mpr (mcN hm hw hon))
   · exact⟨⟨1,one_ne_zero, ∅⟩,by simp,by simp,fun w S hw=>(hmark ⟨w,S,hw⟩).elim⟩
 · obtain⟨f,hf,hgen⟩:=mc0 I (mcX I hz) hm
   obtain⟨e,he⟩:=h1 I hI hdim hfinite.mixed f hf hgen
   have hdegree:(mb7 f).natDegree=f.totalDegree:=by
    rw[mb7,Polynomial.natDegree_map_eq_of_injective mc4.injective,
     ma8.mdl]
   have hbound:=LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) he
   rw[finrank_quotient_span_eq_natDegree,hdegree] at hbound
   refine⟨⟨f,hf, ∅⟩,hbound,by simp, ?_⟩
   intro z R hon
   have hmem:f∈dLu I:=by
    rw[hgen]
    exact Ideal.subset_span (Set.mem_singleton f)
   exact Or.inl (RingHom.mem_ker.mp (mdc hon hmem))
end
end ma4
end
section
set_option maxHeartbeats 1000000
section
namespace ma8
noncomputable section
open K1 a6C dHs dJO
open scoped Polynomial
abbrev Raw(n:ℕ):=MvPolynomial (Fin n) FX
abbrev Over(n:ℕ):=MvPolynomial (Fin n) SeedField
local instance (n:ℕ) (I:Ideal (Raw n)):CommRing (Polynomial (CoordinateRing I)):=
 @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
abbrev dLq{n:ℕ} (I:Ideal (Raw n)) (i j:Fin n):Ideal (Over n):=
 I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {lF8 i j}
abbrev Slice{n:ℕ} (I:Ideal (Raw n)) (i j:Fin n):=Over n ⧸ dLq I i j
abbrev coord{n:ℕ} (I:Ideal (Raw n)) (k:Fin n):CoordinateRing I:=
 Ideal.Quotient.mk I (MvPolynomial.X k)
def lUU{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):
  Seeds →+* (Polynomial (CoordinateRing I)):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX (CoordinateRing I)))
  ![Polynomial.X,Polynomial.C (coord I i)+Polynomial.X*Polynomial.C (coord I j)]
def toSlice{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):CoordinateRing I →+* Slice I i j:=
 Ideal.quotientMap (dLq I i j) (MvPolynomial.map (algebraMap FX SeedField))
  (Ideal.map_le_iff_le_comap.mp le_sup_left)
def dLC{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):
  (Polynomial (CoordinateRing I)) →+* Slice I i j:=
 Polynomial.eval₂RingHom (toSlice I i j) (algebraMap SeedField (Slice I i j) (dIt 0))
theorem lWU{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):
  toSlice I i j (coord I i) +
   algebraMap SeedField (Slice I i j) (dIt 0)*toSlice I i j (coord I j) =
   algebraMap SeedField (Slice I i j) (dIt 1):=by
 have h:Ideal.Quotient.mk (dLq I i j) (lF8 i j)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr
   ((show Ideal.span {lF8 i j}≤dLq I i j from le_sup_right)
    (Ideal.mem_span_singleton_self _))
 apply sub_eq_zero.mp
 simpa only[lF8,map_sub,map_add,map_mul, ←MvPolynomial.algebraMap_eq,
  Ideal.Quotient.mk_algebraMap,toSlice,coord,Ideal.quotientMap_mk,MvPolynomial.map_X] using h
theorem lU0{n:ℕ}(I:Ideal (Raw n))(i j:Fin n):
  (dLC I i j).comp (lUU I i j) =
   (algebraMap SeedField (Slice I i j)).comp (algebraMap Seeds SeedField):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[lUU,dLC,RingHom.comp_apply,toSlice,MvPolynomial.algebraMap_eq]
   rfl
 · intro k
   fin_cases k
   · simp[lUU,dLC,RingHom.comp_apply,dIt]
   · have h:=lWU I i j
     rw[mul_comm (algebraMap SeedField (Slice I i j) (dIt 0)) (toSlice I i j (coord I j))] at h
     simpa[lUU,dLC,RingHom.comp_apply,dIt] using h
theorem lU2{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [Nontrivial (Slice I i j)]:Function.Injective (lUU I i j):=by
 have h:=(RingHom.injective (algebraMap SeedField (Slice I i j))).comp
  (IsFractionRing.injective Seeds SeedField)
 have hf:Function.Injective ((dLC I i j).comp (lUU I i j)):=by
  rw[lU0]
  exact h
 exact Function.Injective.of_comp (f:=dLC I i j) (by rwa[←RingHom.coe_comp])
private abbrev FunctionField{n:ℕ}(I:Ideal (Raw n)):=
 FractionRing ((Polynomial (CoordinateRing I)))
private def lRI{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)[I.IsPrime]
  [Nontrivial (Slice I i j)]:SeedField →+* FunctionField I:=
 IsFractionRing.lift (K:=SeedField)
  (g:=(algebraMap (Polynomial (CoordinateRing I)) (FunctionField I)).comp (lUU I i j))
  ((IsFractionRing.injective (Polynomial (CoordinateRing I)) (FunctionField I)).comp
   (lU2 I i j))
private theorem lRJ{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)](d:Seeds):
  lRI I i j (algebraMap Seeds SeedField d) =
   algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) (lUU I i j d):=
 IsFractionRing.lift_algebraMap _ d
private theorem mbj{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)](k:Fin 2):
  lRI I i j (dIt k) =
   algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) (lUU I i j (MvPolynomial.X k)):=
 lRJ I i j _
private def mcs{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:Over n →+* FunctionField I:=
 MvPolynomial.eval₂Hom (lRI I i j)
  (fun k=>algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) (Polynomial.C (coord I k)))
private theorem lUL{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:
  (mcs I i j).comp (MvPolynomial.map (algebraMap FX SeedField)) =
   ((algebraMap (Polynomial (CoordinateRing I)) (FunctionField I)).comp Polynomial.C).comp
    (Ideal.Quotient.mk I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,MvPolynomial.map_C,mcs,MvPolynomial.eval₂Hom_C]
   have ha:algebraMap FX SeedField a=algebraMap Seeds SeedField (MvPolynomial.C a):=rfl
   rw[ha,lRJ]
   simp only[lUU,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
   rfl
 · intro k
   simp[mcs,RingHom.comp_apply]
private theorem mb6{n:ℕ}{B:Type} [CommRing B](f:Over n →+* B)
  (i j:Fin n):f (lF8 i j) =
   f (MvPolynomial.X i)+f (MvPolynomial.C (dIt 0))*f (MvPolynomial.X j) -
    f (MvPolynomial.C (dIt 1)):=by
 simp only[lF8,map_sub,map_add,map_mul]
private theorem mb5{A B:Type} [CommRing A][CommRing B](f:A →+* B)
  (a b s:A):f a+f s*f b-f (a+s*b)=0:=by
 rw[f.map_add,f.map_mul,sub_self]
set_option maxHeartbeats 1500000 in
private def lWW{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:Slice I i j →+* FunctionField I:=
 Ideal.Quotient.lift (dLq I i j) (mcs I i j) <| by
  change dLq I i j≤RingHom.ker (mcs I i j)
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro x hx
    change ((mcs I i j).comp (MvPolynomial.map (algebraMap FX SeedField))) x=0
    rw[lUL]
    simp[Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  · intro x hx
    obtain rfl:=Set.mem_singleton_iff.mp hx
    apply RingHom.mem_ker.mpr
    let f:=mcs I i j
    let m:(Polynomial (CoordinateRing I)) →+* FunctionField I:=
     algebraMap (Polynomial (CoordinateRing I)) (FunctionField I)
    have hX (k:Fin n):f (MvPolynomial.X k)=m (Polynomial.C (coord I k)):=
     MvPolynomial.eval₂Hom_X' (lRI I i j)
      (fun k=>m (Polynomial.C (coord I k))) k
    have hC (k:Fin 2):f (MvPolynomial.C (dIt k)) =
      m (lUU I i j (MvPolynomial.X k)):=
     (MvPolynomial.eval₂Hom_C (lRI I i j)
      (fun k=>m (Polynomial.C (coord I k))) (dIt k)).trans
       (mbj I i j k)
    have hs:lUU I i j (MvPolynomial.X 0)=Polynomial.X:=by
     simp only[lUU,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero]
    have ht:lUU I i j (MvPolynomial.X 1) =
      Polynomial.C (coord I i)+Polynomial.X*Polynomial.C (coord I j):=by
     simp only[lUU,MvPolynomial.eval₂Hom_X',Matrix.cons_val_one,Matrix.cons_val_zero]
    have h:=mb6 f i j
    rw[hX i,hX j,hC 0,hC 1,hs,ht] at h
    exact h.trans (mb5 m _ _ _)
private theorem lWX{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:
  (lWW I i j).comp (dLC I i j) =
   algebraMap (Polynomial (CoordinateRing I)) (FunctionField I):=by
 apply Polynomial.ringHom_ext
 · intro a
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
   simpa[lWW,dLC,toSlice,RingHom.comp_apply] using
    RingHom.congr_fun (lUL I i j) a
 · simp only[RingHom.comp_apply,dLC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
   change lWW I i j (Ideal.Quotient.mk (dLq I i j) (MvPolynomial.C (dIt 0)))=_
   simp only[lWW,Ideal.Quotient.lift_mk,mcs,MvPolynomial.eval₂Hom_C,
    mbj,lUU,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero]
theorem lXe{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:Function.Injective (dLC I i j):=by
 have hf:Function.Injective ((lWW I i j).comp (dLC I i j)):=by
  rw[lWX]
  exact IsFractionRing.injective (Polynomial (CoordinateRing I)) (FunctionField I)
 exact Function.Injective.of_comp hf
private theorem lRA{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  (x:Slice I i j):
  ∃(q:(Polynomial (CoordinateRing I))) (d:Seeds),d≠0 ∧
   x*algebraMap SeedField (Slice I i j) (algebraMap Seeds SeedField d) =
    dLC I i j q:=by
 let:Algebra (MvPolynomial (Fin n) Seeds) (Over n):=MvPolynomial.algebraMvPolynomial
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨⟨g,m⟩,hgm⟩:=IsLocalization.surj
  (M:=(nonZeroDivisors Seeds).map (MvPolynomial.C (σ:=Fin n))) f
 obtain⟨d,hd,hdm⟩:=m.property
 let lift:MvPolynomial (Fin n) Seeds →+* (Polynomial (CoordinateRing I)):=
  MvPolynomial.eval₂Hom (lUU I i j) (fun k=>Polynomial.C (coord I k))
 have hcomp:(dLC I i j).comp lift =
   (Ideal.Quotient.mk (dLq I i j)).comp
    (MvPolynomial.map (algebraMap Seeds SeedField)):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lift,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
    rw[←MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap]
    exact RingHom.congr_fun (lU0 I i j) a
  · intro k
    simp[lift,dLC,toSlice,RingHom.comp_apply]
 refine⟨lift g,d,mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
 have hgm':f*MvPolynomial.C (algebraMap Seeds SeedField d) =
   MvPolynomial.map (algebraMap Seeds SeedField) g:=by
  simpa only[MvPolynomial.algebraMap_def, ←hdm,MvPolynomial.map_C] using hgm
 calc
  _=Ideal.Quotient.mk (dLq I i j) (f*MvPolynomial.C (algebraMap Seeds SeedField d)):=
   (map_mul _ _ _).symm
  _=_:=(congrArg (Ideal.Quotient.mk (dLq I i j)) hgm').trans
   (RingHom.congr_fun hcomp g).symm
abbrev mbc(P:Ideal Seeds):=Slice P 0 1
private abbrev lWs:=dLk.comp dLl
private abbrev mc1:Over 2 →ₐ[SeedField] Over 4:=
 MvPolynomial.rename (Fin.castLE (by decide:2≤4))
theorem mcZ(I:Ideal dJB)[I.IsPrime]:(dLu I).IsPrime:=
 (inferInstance:I.IsPrime).comap lWs
private def mc8(I:Ideal dJB):CoordinateRing (dLu I) →+* CoordinateRing I:=
 Ideal.quotientMap I lWs le_rfl
private theorem mc9(I:Ideal dJB):Function.Injective (mc8 I):=
 Ideal.quotientMap_injective
theorem mcq(I:Ideal dJB)[Nontrivial (dJM I)]:
  Function.Injective (lUU (dLu I) 0 1):=by
 have h:(Polynomial.mapRingHom (mc8 I)).comp (lUU (dLu I) 0 1) =
   lUU I 0 1:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lUU,MvPolynomial.eval₂Hom_C,
     Polynomial.coe_mapRingHom,Polynomial.map_C,mc8]
    change Polynomial.C ((Ideal.Quotient.mk I)
     (lWs (MvPolynomial.C a)))=Polynomial.C (algebraMap FX (CoordinateRing I) a)
    rw[show lWs (MvPolynomial.C a)=MvPolynomial.C a by simp[dLk,dLl]]
    rfl
  · intro k
    fin_cases k
    · simp[lUU]
    · simp[lUU,mc8,dLk,dLl,coord,RingHom.comp_apply]
 have hinj:Function.Injective ((Polynomial.mapRingHom (mc8 I)).comp
   (lUU (dLu I) 0 1)):=by
  rw[h]
  exact lU2 I 0 1
 exact Function.Injective.of_comp (f:=Polynomial.mapRingHom (mc8 I)) (by rwa[←RingHom.coe_comp])
private theorem mc2:
  (mc1.toRingHom).comp (MvPolynomial.map (algebraMap FX SeedField)) =
   (MvPolynomial.map (algebraMap FX SeedField)).comp lWs:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[dLk,dLl,RingHom.comp_apply]
 · intro k
   simp[dLk,dLl,RingHom.comp_apply]
private theorem mc3:mc1 (lF8 0 1)=lF8 0 1:=by
 simp[lF8]
private theorem mcp(I:Ideal dJB):
  dLq (dLu I) 0 1≤(dLq I 0 1).comap mc1:=by
 refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
 · intro p hp
   change (mc1.toRingHom.comp (MvPolynomial.map (algebraMap FX SeedField))) p ∈
    dLq I 0 1
   rw[mc2]
   exact(show I.map (MvPolynomial.map (algebraMap FX SeedField)) ≤
    dLq I 0 1 from le_sup_left) (Ideal.mem_map_of_mem _ hp)
 · intro p hp
   obtain rfl:=Set.mem_singleton_iff.mp hp
   change mc1 (lF8 0 1)∈dLq I 0 1
   rw[mc3]
   exact(show Ideal.span {lF8 0 1}≤dLq I 0 1 from le_sup_right)
    (Ideal.mem_span_singleton_self _)
def mcj(I:Ideal dJB):mbc (dLu I) →ₐ[SeedField] dJM I:=
 Ideal.quotientMapₐ (dLq I 0 1) mc1 (mcp I)
private theorem mcr(I:Ideal dJB):
  (mcj I).toRingHom.comp (dLC (dLu I) 0 1) =
   (dLC I 0 1).comp (Polynomial.mapRingHom (mc8 I)):=by
 apply Polynomial.ringHom_ext
 · intro a
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
   change mcj I (dLC (dLu I) 0 1
     (Polynomial.C (Ideal.Quotient.mk (dLu I) a))) =
    dLC I 0 1 (Polynomial.map (mc8 I)
     (Polynomial.C (Ideal.Quotient.mk (dLu I) a)))
   simp only[dLC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    Polynomial.map_C,toSlice,mc8,Ideal.quotientMap_mk,
    mcj,Ideal.quotient_map_mkₐ,Ideal.Quotient.mkₐ_eq_mk]
   have h:=RingHom.congr_fun mc2 a
   change mc1 (MvPolynomial.map (algebraMap FX SeedField) a) =
    MvPolynomial.map (algebraMap FX SeedField) (lWs a) at h
   exact congrArg (Ideal.Quotient.mk (dLq I 0 1)) h
 · simp[dLC,RingHom.comp_apply]
theorem mck(I:Ideal dJB)[I.IsPrime][Nontrivial (dJM I)]:
  Function.Injective (mcj I):=by
 apply(injective_iff_map_eq_zero (mcj I)).mpr
 intro x hx
 obtain⟨q,d,hd,hq⟩:=lRA (dLu I) 0 1 x
 have hq':=congrArg (mcj I) hq
 rw[map_mul,hx,zero_mul] at hq'
 have hzero:dLC I 0 1 (Polynomial.map (mc8 I) q)=0:=by
  exact(RingHom.congr_fun (mcr I) q).symm.trans hq'.symm
 have hq0:q=0:=(Polynomial.map_eq_zero_iff (mc9 I)).mp
  ((injective_iff_map_eq_zero _).mp (lXe I 0 1) _ hzero)
 rw[hq0,map_zero] at hq
 have hd':algebraMap Seeds SeedField d≠0:=
  fun h=>hd (IsFractionRing.injective Seeds SeedField (h.trans (map_zero _).symm))
 exact((isUnit_iff_ne_zero.mpr hd').map (algebraMap SeedField (mbc (dLu I)))).mul_right_cancel
  (hq.trans (zero_mul _).symm)
end
end ma8
end
section
set_option linter.style.haveILetI false
namespace ma5
noncomputable section
open a6C dHs dJO Polynomial Algebra AlgebraicIndependent
open scoped Polynomial
abbrev hEX(I:Ideal dJB):=CoordinateRing I
abbrev Image(I:Ideal dJB):=CoordinateRing (dLu I)
abbrev coord(I:Ideal dJB) (i:Fin 4):hEX I:=
 Ideal.Quotient.mk I (MvPolynomial.X i)
abbrev lWs:Seeds →+* dJB:=dLk.comp dLl
def mbP(I:Ideal dJB):Image I →+* hEX I:=
 Ideal.quotientMap I lWs le_rfl
theorem mbQ(I:Ideal dJB):
  Function.Injective (mbP I):=
 Ideal.quotientMap_injective
private theorem mbD(k R:Type)[Field k][CommRing R][IsDomain R]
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
private theorem mbg{k B A:Type} [CommRing k][CommRing B]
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
@[instance_reducible] local instance (priority:=high) mdg (I:Ideal dJB):
  CommRing (hEX I):=Ideal.Quotient.commRing I
@[instance_reducible] local instance (priority:=high) mbO (I:Ideal dJB):
  CommRing (Image I):=Ideal.Quotient.commRing (dLu I)
private theorem mcD(I:Ideal dJB)[I.IsPrime]
  (hdim:ringKrullDim (hEX I)=2)(f:Seeds)(hf:f≠0)
  (hgen:dLu I=Ideal.span {f}):
  letI:Algebra (Image I) (hEX I):=
   RingHom.toAlgebra (R:=Image I) (S:=hEX I) (mbP I)
  ¬ (IsAlgebraic (Image I) (coord I 2)∧IsAlgebraic (Image I) (coord I 3)):=by
 let B:=Image I
 let A:=hEX I
 letI:(dLu I).IsPrime:=
  (inferInstance:I.IsPrime).comap lWs
 letI:Algebra B A:=RingHom.toAlgebra (R:=B) (S:=A) (mbP I)
 letI:FaithfulSMul B A:=
  (faithfulSMul_iff_algebraMap_injective B A).mpr (mbQ I)
 letI:IsScalarTower FX B A:=IsScalarTower.of_algebraMap_eq (S:=B) (A:=A) fun a=>by
  change Ideal.Quotient.mk I (MvPolynomial.C a) =
   Ideal.Quotient.mk I (lWs (MvPolynomial.C a))
  simp[dLk,dLl]
 intro ⟨hy,hv⟩
 have hseed (i:Fin 2):IsAlgebraic B (coord I (Fin.castLE (by decide:2≤4) i)):=by
  convert isAlgebraic_algebraMap (A:=A) (Ideal.Quotient.mk (dLu I) (MvPolynomial.X i)) using 1
  change coord I _=mbP I (Ideal.Quotient.mk (dLu I) (MvPolynomial.X i))
  simp[coord,mbP,dLk,dLl,RingHom.comp_apply]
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
  exact mbg (B:=B) (A:=A) (Ideal.Quotient.mk I) hC hcoord p⟩
 obtain⟨n,hn,hnt⟩:=mbD FX B
 obtain⟨m,hm,hmt⟩:=mbD FX A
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
def mbZ{B A:Type} [CommRing B][CommRing A](i:B →+* A)(y v:A):
  (Polynomial (Polynomial B)) →+* (Polynomial A):=
 Polynomial.eval₂RingHom (Polynomial.mapRingHom i) (Polynomial.C y+Polynomial.X*Polynomial.C v)
private theorem mb0{B A:Type} [CommRing B][IsDomain B][Infinite B]
  [CommRing A][Algebra B A](y v:A)
  (h:¬ (IsAlgebraic B y∧IsAlgebraic B v)):
  Function.Injective (mbZ (algebraMap B A) y v):=by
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
theorem mbW(I:Ideal dJB)[I.IsPrime]
  (hdim:ringKrullDim (hEX I)=2)(f:Seeds)(hf:f≠0)
  (hgen:dLu I=Ideal.span {f}):
  Function.Injective (mbZ (B:=Image I) (A:=hEX I) (mbP I) (coord I 2) (coord I 3)):=by
 letI:(dLu I).IsPrime:=
  (inferInstance:I.IsPrime).comap lWs
 letI:Algebra (Image I) (hEX I):=
   RingHom.toAlgebra (R:=Image I) (S:=hEX I) (mbP I)
 letI:Infinite FX:=Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) FX)
 letI:Infinite (Image I):=Infinite.of_injective _ (algebraMap FX (Image I)).injective
 exact mb0 _ _ (mcD I hdim f hf hgen)
end
end ma5
end
section
namespace ma8
noncomputable section
open K1 a6C dHs dJO Polynomial
open scoped Polynomial BigOperators
private theorem mbo:ab6 (lF8 0 1)=0:=by
 simp[ab6,lT4,lF8,Polynomial.algebraMap_eq]
private def agB(P:Ideal Seeds):(Polynomial SeedField) →ₐ[SeedField] mbc P:=
 aeval (Ideal.Quotient.mk (dLq P 0 1) (MvPolynomial.X 1))
private theorem mbp(P:Ideal Seeds):
  (agB P).comp ab6=Ideal.Quotient.mkₐ SeedField (dLq P 0 1):=by
 apply MvPolynomial.algHom_ext
 intro i
 fin_cases i
 · have h:=lWU P 0 1
   simp only[toSlice,coord,Ideal.quotientMap_mk,MvPolynomial.map_X] at h
   simpa[ab6,lT4,agB,sub_eq_iff_eq_add] using h.symm
 · simp[ab6,lT4,agB]
def lO1(P:Ideal Seeds):
  mbc P ≃ₐ[SeedField] ((Polynomial SeedField) ⧸ P.map mb1):=by
 let A:=Ideal.Quotient.mkₐ SeedField (dLq P 0 1)
 let B:=Ideal.Quotient.mkₐ SeedField (P.map mb1)
 let f:=B.comp ab6
 let g:=agB P
 have hf:dLq P 0 1≤RingHom.ker f.toRingHom:=by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem mb1 hp)
  · intro p hp
    obtain rfl:=Set.mem_singleton_iff.mp hp
    exact show B (ab6 (lF8 0 1))=0 by rw[mbo,map_zero]
 have hg:P.map mb1≤RingHom.ker g.toRingHom:=by
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  have h:=DFunLike.congr_fun (mbp P)
   (MvPolynomial.map (algebraMap FX SeedField) p)
  refine(show g (mb1 p)=A _ from h).trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
   ((show P.map _≤dLq P 0 1 from le_sup_left) (Ideal.mem_map_of_mem _ hp))
 let f':=Ideal.Quotient.liftₐ (dLq P 0 1) f (fun _ hx=>hf hx)
 let g':=Ideal.Quotient.liftₐ (P.map mb1) g (fun _ hx=>hg hx)
 refine AlgEquiv.ofAlgHom f' g' ?_ ?_
 · apply AlgHom.ext
   intro z
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
   have hfg:f'.comp g=B:=by
    apply Polynomial.algHom_ext
    simp[f',f,g,agB,ab6,lT4,Ideal.Quotient.liftₐ_apply]
   exact DFunLike.congr_fun hfg p
 · apply AlgHom.ext
   intro z
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
   change g' (f' (Ideal.Quotient.mk (dLq P 0 1) p)) =
    Ideal.Quotient.mk (dLq P 0 1) p
   rw[show f' (Ideal.Quotient.mk (dLq P 0 1) p)=B (ab6 p) by rfl]
   change (agB P) (ab6 p)=Ideal.Quotient.mk (dLq P 0 1) p
   exact DFunLike.congr_fun (mbp P) p
end
end ma8
end
end
end
end
section
namespace ma9
noncomputable section
open K1 a6C dHs dHu
open scoped Polynomial
def mbK(C₀:dHo)[Fact (Irreducible C₀)]:
  Seeds →+* dHn C₀:=
 MvPolynomial.eval₂Hom (dIi C₀) (dIB C₀ ∘ dJq C₀)
def mcQ(C₀:dHo)[Fact (Irreducible C₀)]
  (h:RingHom.ker (mbK C₀)=lPy C₀):
  (Seeds ⧸ lPy C₀) →+* dHn C₀:=
 Ideal.Quotient.lift (lPy C₀) (mbK C₀) fun _ hf=>
  RingHom.mem_ker.mp (h.symm ▸ hf)
structure mbe(C₀:dHo) [Fact (Irreducible C₀)]:Prop where
 kernel:RingHom.ker (mbK C₀)=lPy C₀
 localized:letI:Algebra (Seeds ⧸ lPy C₀) (dHn C₀):=
  (mcQ C₀ kernel).toAlgebra
  IsFractionRing (Seeds ⧸ lPy C₀) (dHn C₀)
def mcH:dHH ≃ₐ[FX] (Polynomial Seeds):=
 (MvPolynomial.renameEquiv FX finSuccEquivLast).trans (MvPolynomial.optionEquivLeft FX (Fin 2))
end
end ma9
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace ma9
noncomputable section
open K1 a6C dHs dHu ma8
open scoped Polynomial
section
private theorem mcM:finSuccEquivLast (0:Fin 3)=some 0:=rfl
private theorem mcK:finSuccEquivLast (1:Fin 3)=some 1:=rfl
private theorem mcL:finSuccEquivLast (2:Fin 3)=none:=finSuccEquivLast_last
theorem mcI:(mcH.toRingEquiv.toRingHom).comp dLl=Polynomial.C:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[mcH,dLl]
 · intro i
   fin_cases i<;>simp[mcH,dLl,mcM,mcK]
theorem mbJ(C₀:dHo)[Fact (Irreducible C₀)]:
  dIu C₀ =
   (Polynomial.mapRingHom (mbK C₀)).comp mcH.toRingEquiv.toRingHom:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[dIu,mbK,mcH]
 · intro i
   fin_cases i<;>simp[dIu,mbK,mcH,mcM,
    mcK,mcL]
theorem mbA(C₀:dHo)[Fact (Irreducible C₀)]
  (hC:mbe C₀)(J:Ideal dHH)(hJ:J.IsPrime)
  (hseed:J.comap dLl=lPy C₀):
  ∃P:Ideal (Polynomial (dHn C₀)),P.IsPrime∧J=P.comap (dIu C₀):=by
 let A:=Seeds ⧸ lPy C₀
 let:CommRing A:=Ideal.Quotient.commRing (lPy C₀)
 let:CommRing (Polynomial A):=AddMonoidAlgebra.commRing
 let u:Seeds →+* A:=Ideal.Quotient.mk (lPy C₀)
 let φ:A →+* dHn C₀:=mcQ C₀ hC.kernel
 have hφ:φ.comp u=mbK C₀:=RingHom.ext fun _=>rfl
 let:(lPy C₀).IsPrime:=hC.kernel ▸ RingHom.ker_isPrime (mbK C₀)
 let:IsDomain A:=Ideal.Quotient.isDomain (lPy C₀)
 let:Algebra A (dHn C₀):=φ.toAlgebra
 let:IsFractionRing A (dHn C₀):=hC.localized
 let:Algebra (Polynomial A) (Polynomial (dHn C₀)):=Polynomial.algebra A (dHn C₀)
 let M:Submonoid (Polynomial A):=(nonZeroDivisors A).map Polynomial.C
 let:IsLocalization M (Polynomial (dHn C₀)):=
  Polynomial.isLocalization (nonZeroDivisors A) (dHn C₀)
 let e:=mcH.toRingEquiv
 let I₀:=J.comap e.symm.toRingHom
 let:I₀.IsPrime:=hJ.comap e.symm.toRingHom
 have hseed':I₀.comap Polynomial.C=lPy C₀:=by
  rw[←hseed]
  ext s
  have hcom:e (dLl s)=Polynomial.C s:=DFunLike.congr_fun mcI s
  change e.symm (Polynomial.C s)∈J↔dLl s∈J
  rw[←hcom,e.symm_apply_apply]
 let v:=Polynomial.mapRingHom u
 have hv:Function.Surjective v:=Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
 have hvker:RingHom.ker v≤I₀:=by
  change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (lPy C₀)))≤I₀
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
 let P:=I.map (algebraMap (Polynomial A) (Polynomial (dHn C₀)))
 have hP:P.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint M _ I hI hdisjoint
 have heq:P.comap (Polynomial.mapRingHom φ)=I:=
  IsLocalization.under_map_of_isPrime_disjoint M _ hI hdisjoint
 refine⟨P,hP, ?_⟩
 rw[mbJ, ←hφ, ←Polynomial.mapRingHom_comp,
  ←Ideal.comap_comap, ←Ideal.comap_comap,heq,hcomap]
 ext f
 change f∈J↔e.symm (e f)∈J
 rw[e.symm_apply_apply]
theorem mdf(C₀:dHo):
  Module.finrank SeedField (mbc (lPy C₀))=C₀.totalDegree:=by
 rw[(lO1 (lPy C₀)).toLinearEquiv.finrank_eq,
  lPy,Ideal.map_span,Set.image_singleton,finrank_quotient_span_eq_natDegree,
  mdl]
 unfold MvPolynomial.totalDegree
 rw[MvPolynomial.support_map_of_injective _ (RingHom.injective _)]
theorem mda(C₀:dHo)(hC:Irreducible C₀):0<C₀.totalDegree:=by
 by_contra! hn
 have h:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
 have hc:C₀.coeff 0≠0:=by
  intro hz
  exact hC.ne_zero (by simpa[hz] using h)
 exact hC.not_isUnit (h ▸ hc.isUnit.map MvPolynomial.C)
end
section
def c1:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)],mbe C₀
def c2:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH)
  (P:Ideal (Polynomial (dHn C₀))),mbe C₀ →
  P.IsPrime→J=P.comap (dIu C₀) →
  Module.Finite SeedField (lE4 J) →
  0<Module.finrank SeedField (lE4 J) →
  Module.finrank SeedField (lE4 J) =
   Module.finrank SeedField (mbc (lPy C₀)) *
    Module.finrank (dHn C₀) ((Polynomial (dHn C₀)) ⧸ P)
theorem mcu(C₀:dHo)[Fact (Irreducible C₀)]
  (f:(Polynomial (dHn C₀)))(hf:f≠0):
  ∃q:(Polynomial ((Polynomial (dHl C₀)))),
   q.IsPrimitive∧q.natDegree=f.natDegree∧Associated (q.map (dIC C₀)) f:=by
 let:EuclideanDomain (Polynomial (dHl C₀)):=Polynomial.instEuclideanDomain
 let:IsPrincipalIdealRing (Polynomial (dHl C₀)):=EuclideanDomain.instIsPrincipalIdealRing
 let:UniqueFactorizationMonoid (Polynomial (dHl C₀)):=
  PrincipalIdealRing.to_uniqueFactorizationMonoid
 let:StrongNormalizationMonoid (Polynomial (dHl C₀)):=
  UniqueFactorizationMonoid.strongNormalizationMonoid
 let:NormalizedGCDMonoid (Polynomial (dHl C₀)):=
  UniqueFactorizationMonoid.toNormalizedGCDMonoid _
 let D:=IsLocalization.integerNormalization (nonZeroDivisors (Polynomial (dHl C₀))) f
 have hinj:=IsFractionRing.injective (Polynomial (dHl C₀)) (dHn C₀)
 obtain⟨b,hb,hbD⟩:=
  IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial (dHl C₀))) f
 have he:D.map (dIC C₀)=Polynomial.C (dIC C₀ b)*f:=by
  exact hbD.trans (Algebra.smul_def _ _)
 have hbn:dIC C₀ b≠0:=by
  exact(map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
 have hD:D≠0:=by
  intro hzero
  rw[hzero,Polynomial.map_zero] at he
  exact(mul_ne_zero (Polynomial.C_ne_zero.mpr hbn) hf) he.symm
 have hcontent:dIC C₀ D.content≠0:=
  (map_ne_zero_iff _ hinj).mpr fun hc=>hD (Polynomial.content_eq_zero_iff.mp hc)
 have hg:(D.map (dIC C₀)).natDegree=f.natDegree:=by
  rw[he,Polynomial.natDegree_C_mul hbn]
 have hq:Associated (D.map (dIC C₀)) (D.primPart.map (dIC C₀)):=by
  conv_lhs=>rw[D.eq_C_content_mul_primPart,Polynomial.map_mul,Polynomial.map_C]
  exact associated_unit_mul_left _ _
   ((isUnit_iff_ne_zero.mpr hcontent).map Polynomial.C)
 refine⟨D.primPart,D.isPrimitive_primPart, ?_, ?_⟩
 · rw[Polynomial.natDegree_primPart, ←Polynomial.natDegree_map_eq_of_injective hinj D]
   exact hg
 · apply hq.symm.trans
   rw[he]
   exact associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hbn).map Polynomial.C)
theorem dIQ(h1:c1)(h2:c2):dHu.c1:=by
 intro C₀ hC J g hJ hseed hfinite hrank hg
 have hCdeg:=mda C₀ hC.out
 have hpos:0<Module.finrank SeedField (lE4 J):=by
  rw[hrank]
  exact Nat.mul_pos hCdeg hg
 let hbase:=h1 C₀
 obtain⟨P,hP,hcontract⟩:=mbA C₀ hbase J hJ hseed
 let:P.IsPrime:=hP
 let:EuclideanDomain (Polynomial (dHn C₀)):=Polynomial.instEuclideanDomain
 let:IsPrincipalIdealRing (Polynomial (dHn C₀)):=EuclideanDomain.instIsPrincipalIdealRing
 let:P.IsPrincipal:=IsPrincipalIdealRing.principal P
 let f:=Submodule.IsPrincipal.generator P
 have hfspan:Ideal.span {f}=P:=Ideal.span_singleton_generator P
 have hfdeg:f.natDegree=g:=by
  have hquot:
    Module.finrank (dHn C₀) ((Polynomial (dHn C₀)) ⧸ P)=f.natDegree:=by
   rw[←hfspan,finrank_quotient_span_eq_natDegree]
  have h:=h2 C₀ J P hbase hP hcontract hfinite hpos
  rw[hrank,mdf C₀,hquot] at h
  exact Nat.mul_left_cancel hCdeg h.symm
 have hPne:P≠ ⊥ := by
  intro hzero
  have hfzero:f=0:=(Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero P).mp hzero
  rw[hfzero,Polynomial.natDegree_zero] at hfdeg
  exact(Nat.ne_of_gt hg) hfdeg.symm
 have hfi:Irreducible f:=(Submodule.IsPrincipal.prime_generator_of_isPrime P hPne).irreducible
 obtain⟨q,hq,hqdeg,hassoc⟩:=mcu C₀ f hfi.ne_zero
 exact⟨{
  equation:=q
  primitive:=hq
  degree:=hqdeg.trans hfdeg
  irreducible:=hassoc.symm.irreducible hfi
  contraction:=hcontract.trans (congrArg (fun I=>I.comap (dIu C₀))
   (hfspan.symm.trans (Ideal.span_singleton_eq_span_singleton.mpr hassoc).symm)) }⟩
end
end
end ma9
section
set_option maxHeartbeats 1200000
namespace ma5
noncomputable section
open K1 a6C dHs lEQ dJO ma4 Polynomial
open scoped Polynomial
abbrev Params:=MvPolynomial (Fin 4) FX
abbrev Double(R:Type) [CommRing R]:=(Polynomial (Polynomial R))
private abbrev Triple(R:Type)[CommRing R]:=(Polynomial (Polynomial (Polynomial R)))
private def constants{R:Type} [CommRing R]:R →+* Triple R:=
 Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
def mbT:Seeds →+* (Polynomial Params):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
  (ma8.lT4 (MvPolynomial.X 0) (MvPolynomial.X 2))
private def mce:Params →+* Triple Seeds:=
 let x:Fin 4→Triple Seeds:=
  ![Polynomial.X,Polynomial.C (Polynomial.C Polynomial.X),
   constants (MvPolynomial.X (0:Fin 2):Seeds) +
    Polynomial.X*constants (MvPolynomial.X (1:Fin 2):Seeds),
   Polynomial.C Polynomial.X]
 MvPolynomial.eval₂Hom ((constants (R:=Seeds)).comp (MvPolynomial.C:FX →+* Seeds)) x
private def toTriple:(Polynomial Params) →+* Triple Seeds:=
 Polynomial.eval₂RingHom mce (constants (MvPolynomial.X 1))
private def mbG:Triple Seeds →+* (Polynomial Params):=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom mbT (Polynomial.C (MvPolynomial.X 1)))
   (Polynomial.C (MvPolynomial.X 3)))
  (Polynomial.C (MvPolynomial.X 0))
private theorem mbH(f:Seeds):
  mbG (constants f)=mbT f:=by
 simp[mbG,constants,RingHom.comp_apply]
private theorem mbI:mbG.comp toTriple=RingHom.id _:=by
 have h:mbG.comp mce=Polynomial.C:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[RingHom.comp_apply,mce,mbH,mbT]
  · intro i
    fin_cases i <;>
     simp[RingHom.comp_apply,mce,mbG,constants,
      mbT,ma8.lT4]
    all_goals ring
 apply Polynomial.ringHom_ext
 · intro a
   simpa[RingHom.comp_apply,toTriple] using RingHom.congr_fun h a
 · simp[RingHom.comp_apply,toTriple,mbH,mbT,
    ma8.lT4]
private theorem toTriple_restriction(f:Seeds):
  toTriple (mbT f)=constants f:=by
 suffices toTriple.comp mbT=constants by
  exact RingHom.congr_fun this f
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[RingHom.comp_apply,toTriple,mce,mbT]
 · intro i
   fin_cases i
   · have h0:mbT (MvPolynomial.X (0:Fin 2)) =
       Polynomial.C (MvPolynomial.X 2)-Polynomial.C (MvPolynomial.X 0)*Polynomial.X:=by
      simp[mbT,ma8.lT4]
     change toTriple (mbT (MvPolynomial.X (0:Fin 2)))=_
     rw[h0,map_sub toTriple,map_mul toTriple]
     simp[toTriple,mce]
     exact add_sub_cancel_right (constants (MvPolynomial.X (0:Fin 2):Seeds)) _
   · simp[toTriple,mbT,ma8.lT4]
abbrev coords(I:Ideal dJB) (i:Fin 4):Double (hEX I):=
 Polynomial.C (Polynomial.C (coord I i))
def mcA(I:Ideal dJB):Params →+* Double (hEX I):=
 MvPolynomial.eval₂Hom
  (Polynomial.C.comp (Polynomial.C.comp (algebraMap FX (hEX I))))
  ![Polynomial.X,Polynomial.C Polynomial.X,
   coords I 0+Polynomial.X*coords I 1,
   coords I 2+Polynomial.C Polynomial.X*coords I 3]
def l6p(I:Ideal dJB):(Polynomial Params) →+* Double (hEX I):=
 Polynomial.eval₂RingHom (mcA I) (coords I 1)
private def mdn(I:Ideal dJB):Triple Seeds →+* Triple (Image I):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Ideal.Quotient.mk (dLu I))))
private def mdm(I:Ideal dJB):Triple (Image I) →+* Double (hEX I):=
 Polynomial.mapRingHom
  (mbZ (B:=Image I) (A:=hEX I) (mbP I) (coord I 2) (coord I 3))
private theorem mcz(I:Ideal dJB):
  l6p I=(mdm I).comp ((mdn I).comp toTriple):=by
 have h:mcA I=(mdm I).comp ((mdn I).comp mce):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[RingHom.comp_apply,mcA,mce,constants,mdn,
     mdm,mbZ,mbP,dLk,dLl]
    all_goals rfl
  · intro i
    fin_cases i <;>
     simp[RingHom.comp_apply,mcA,mce,constants,mdn,
      mdm,mbZ,coords,coord,mbP,dLk,dLl]
    all_goals ring
 apply Polynomial.ringHom_ext
 · intro a
   simpa[l6p,RingHom.comp_apply,toTriple] using RingHom.congr_fun h a
 · simp[l6p,RingHom.comp_apply,toTriple,constants,mdn,
    mdm,mbZ,coords,coord,mbP,dLk,dLl]
theorem mcy(I:Ideal dJB)[I.IsPrime]
  (hdim:ringKrullDim (hEX I)=2)(f:Seeds)(hf:f≠0)
  (hgen:dLu I=Ideal.span {f})(q:(Polynomial Params)):
  l6p I q=0↔mbT f∣q:=by
 have hinj:Function.Injective (mdm I):=
  Polynomial.map_injective _ (mbW I hdim f hf hgen)
 have hzero (x:Triple (Image I)):mdm I x=0↔x=0:=
  ⟨(injective_iff_map_eq_zero _).mp hinj x,fun h=>h.symm ▸ map_zero _⟩
 simp only[mcz,RingHom.comp_apply,hzero]
 rw[←(RingHom.mem_ker:toTriple q∈RingHom.ker (mdn I)↔
  mdn I (toTriple q)=0)]
 rw[mdn,Polynomial.ker_mapRingHom,Polynomial.ker_mapRingHom,
  Polynomial.ker_mapRingHom,Ideal.mk_ker,hgen,Ideal.map_span,Set.image_singleton,
  Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]
 change toTriple q∈(Ideal.span {constants f}:Ideal (Triple Seeds))↔mbT f∣q
 rw[Ideal.mem_span_singleton']
 constructor
 · rintro ⟨a,ha⟩
   have h:=congrArg mbG ha
   rw[map_mul,mbH,show mbG (toTriple q)=q from
    RingHom.congr_fun mbI q] at h
   exact⟨mbG a,h.symm.trans (mul_comm _ _)⟩
 · rintro ⟨a,ha⟩
   refine⟨toTriple a, ?_⟩
   rw[ha,map_mul,toTriple_restriction]
   exact mul_comm (toTriple a) (constants f)
theorem mc6(i:Fin 2):
  mc4 (dIt i)=lGe (![0,2] i):=by
 unfold dIt mc4
 rw[IsFractionRing.lift_algebraMap]
 simp[lGe]
theorem mc5(a:FX):
  mc4 (algebraMap FX SeedField a)=algebraMap FX lE7 a:=by
 change mc4 (algebraMap Seeds SeedField (MvPolynomial.C a)) =
  algebraMap Params lE7 (MvPolynomial.C a)
 unfold mc4
 rw[IsFractionRing.lift_algebraMap]
 simp
theorem mcE(f:Seeds):
  mb7 f =
   MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX lE7))
    (ma8.lT4 (lGe 0) (lGe 2)) f:=by
 suffices (Polynomial.mapRingHom mc4).comp ma8.mb1 =
   MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX lE7))
    (ma8.lT4 (lGe 0) (lGe 2)) from
  RingHom.congr_fun this f
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[RingHom.comp_apply,ma8.mb1,ma8.ab6,
    Polynomial.algebraMap_eq,mc5]
 · intro i
   fin_cases i <;>
    simp[RingHom.comp_apply,ma8.mb1,ma8.ab6,
     ma8.lT4,mc6]
theorem restriction_map(f:Seeds):
  (mbT f).map (algebraMap Params lE7)=mb7 f:=by
 rw[mcE]
 suffices (Polynomial.mapRingHom (algebraMap Params lE7)).comp mbT =
   MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX lE7))
    (ma8.lT4 (lGe 0) (lGe 2)) from
  RingHom.congr_fun this f
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[RingHom.comp_apply,mbT]
   all_goals rfl
 · intro i
   fin_cases i<;>simp[mbT,ma8.lT4,
    lGe]
theorem mcB(I:Ideal dJB)[I.IsPrime]
  (hdim:ringKrullDim (hEX I)=2)(f:Seeds)(hf:f≠0)
  (hgen:dLu I=Ideal.span {f}):
  Function.Injective (mcA I):=by
 have hp:0<(mbT f).natDegree:=by
  rw[←Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective Params lE7),
   restriction_map,mb7,
   Polynomial.natDegree_map_eq_of_injective mc4.injective,
   ma8.mdl]
  by_contra! he
  have he':=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
  have hconst:f.coeff 0≠0:=fun h0=>hf (by simpa[h0] using he')
  have hprime:(dLu I).IsPrime:=(inferInstance:I.IsPrime).comap ma5.lWs
  have hu:IsUnit f:=he' ▸ hconst.isUnit.map MvPolynomial.C
  exact hprime.ne_top (hgen.trans (Ideal.span_singleton_eq_top.mpr hu))
 apply(injective_iff_map_eq_zero _).mpr
 intro d hd
 have hz:l6p I (Polynomial.C d)=0:=by simpa[l6p] using hd
 have hdiv:=(mcy I hdim f hf hgen _).mp hz
 by_contra hn
 have:=Polynomial.natDegree_le_of_dvd hdiv (Polynomial.C_ne_zero.mpr hn)
 simp at this
 omega
end
end ma5
end
section
namespace mba
noncomputable section
open a6C dHu ma9
open scoped Polynomial
private abbrev mbd:=MvPolynomial (Fin 2) (Polynomial L)
private def mbx:(Polynomial dHo) ≃+* mbd:=
 ((MvPolynomial.optionEquivLeft L (Fin 2)).symm.trans
  (MvPolynomial.optionEquivRight L (Fin 2))).toRingEquiv
private theorem mby(a:dHo):
  mbx (Polynomial.C a)=MvPolynomial.map Polynomial.C a:=by
 have h:mbx.toRingHom.comp Polynomial.C=MvPolynomial.map Polynomial.C:=by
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
private theorem mbz:
  mbx Polynomial.X=MvPolynomial.C Polynomial.X:=by
 change MvPolynomial.optionEquivRight L (Fin 2)
  ((MvPolynomial.optionEquivLeft L (Fin 2)).symm Polynomial.X)=_
 simp
private def baseChange:mbd →+* Seeds:=
 MvPolynomial.map (algebraMap (Polynomial L) FX)
private def mcv(C₀:dHo):
  (Polynomial dHo) →+* (Polynomial (dHm C₀)):=
 Polynomial.mapRingHom (Ideal.Quotient.mk (dIa C₀))
private def mbU(C₀:dHo):
  (Polynomial (dHm C₀)) →+* dHn C₀:=
 (dIC C₀).comp (Polynomial.mapRingHom
  (algebraMap (dHm C₀) (dHl C₀)))
private theorem mbV(C₀:dHo)[Fact (Irreducible C₀)]:
  Function.Injective (mbU C₀):=
 (IsFractionRing.injective (Polynomial (dHl C₀)) (dHn C₀)).comp
  (Polynomial.map_injective _ (IsFractionRing.injective
   (dHm C₀) (dHl C₀)))
private theorem mbB(C₀:dHo)[Fact (Irreducible C₀)](p:(Polynomial L)):
  dIi C₀ (algebraMap (Polynomial L) FX p)=dIC C₀ (p.map (dH9 C₀)):=by
 unfold dIi IsFractionRing.map
 rw[IsLocalization.map_eq]
 rfl
private theorem mbL(C₀:dHo)[Fact (Irreducible C₀)]:
  (mbK C₀).comp (baseChange.comp mbx.toRingHom) =
   (mbU C₀).comp (mcv C₀):=by
 apply Polynomial.ringHom_ext'
 · apply MvPolynomial.ringHom_ext
   · intro r
     change mbK C₀ (baseChange (mbx (Polynomial.C (MvPolynomial.C r)))) =
      mbU C₀ (mcv C₀ (Polynomial.C (MvPolynomial.C r)))
     simp[mby,baseChange,mbK,mbU,mcv,
      mbB,dH9]
   · intro i
     change mbK C₀ (baseChange (mbx (Polynomial.C (MvPolynomial.X i)))) =
      mbU C₀ (mcv C₀ (Polynomial.C (MvPolynomial.X i)))
     simp[mby,baseChange,mbK,mbU,mcv,
      dIB,dJq]
 · change mbK C₀ (baseChange (mbx Polynomial.X)) =
    mbU C₀ (mcv C₀ Polynomial.X)
   simp[mbz,baseChange,mbK,mbU,
    mcv,mbB]
private theorem mbN(C₀:dHo)[Fact (Irreducible C₀)]:
  RingHom.ker (mbK C₀)=lPy C₀:=by
 let:Algebra mbd Seeds:=MvPolynomial.algebraMvPolynomial
 let M:Submonoid mbd:=(nonZeroDivisors (Polynomial L)).map MvPolynomial.C
 let:IsLocalization M Seeds:=MvPolynomial.isLocalization (nonZeroDivisors (Polynomial L)) FX
 have hk:(RingHom.ker (mbK C₀)).comap baseChange =
   (Ideal.span {Polynomial.C C₀}).map mbx.toRingHom:=by
  have h:((RingHom.ker (mbK C₀)).comap baseChange).comap mbx.toRingHom =
    Ideal.span {Polynomial.C C₀}:=by
   rw[RingHom.comap_ker,RingHom.comap_ker,RingHom.comp_assoc,mbL,
    RingHom.ker_comp_of_injective _ (mbV C₀),
    mcv,Polynomial.ker_mapRingHom,Ideal.mk_ker,Ideal.map_span,
    Set.image_singleton]
  rw[←h,Ideal.map_comap_of_surjective mbx.toRingHom mbx.surjective]
 have hlocal:=IsLocalization.map_under M Seeds (RingHom.ker (mbK C₀))
 change ((RingHom.ker (mbK C₀)).comap baseChange).map baseChange =
  RingHom.ker (mbK C₀) at hlocal
 rw[←hlocal,hk,Ideal.map_map,Ideal.map_span,Set.image_singleton]
 change Ideal.span {baseChange (mbx (Polynomial.C C₀))}=lPy C₀
 rw[mby]
 simp only[baseChange,lPy,MvPolynomial.map_map]
attribute [local instance] Polynomial.algebra in
private theorem mct(R F E:Type*)[CommRing R][Field F][Field E]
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
private theorem mcw{R F:Type*} [CommRing R][Field F]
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
theorem proof:ma9.c1:=by
 intro C₀ hC
 let k:=mbN C₀
 refine⟨k,mcw (mbK C₀) (lPy C₀) k ?_⟩
 intro z
 obtain⟨a,b,hz⟩:=mct (dHm C₀) (dHl C₀)
  (dHn C₀) z
 have hsurj:Function.Surjective (mcv C₀):=
  Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
 obtain⟨a',rfl⟩:=hsurj a
 obtain⟨b',rfl⟩:=hsurj b
 refine⟨baseChange (mbx a'),baseChange (mbx b'), ?_⟩
 change z=((mbK C₀).comp (baseChange.comp mbx.toRingHom)) a' /
  ((mbK C₀).comp (baseChange.comp mbx.toRingHom)) b'
 rw[mbL]
 exact hz
end
end mba
end
section
set_option maxHeartbeats 1200000
namespace ma5
noncomputable section
open K1 a6C dHs lEQ dJO ma4 Polynomial
open scoped Polynomial
private abbrev l1V(I:Ideal dJB):=
 I.map lF1⊔Ideal.span {lF4,lF3}
private abbrev ma3(I:Ideal dJB)[I.IsPrime]:=
 FractionRing (Double (hEX I))
private abbrev embed(I:Ideal dJB)[I.IsPrime]:
  Double (hEX I) →+* ma3 I:=algebraMap _ _
private def coefficients(I:Ideal dJB)[I.IsPrime]
  (h:Function.Injective (mcA I)):lE7 →+* ma3 I:=
 IsFractionRing.lift (g:=(embed I).comp (mcA I))
  ((IsFractionRing.injective (Double (hEX I)) (ma3 I)).comp h)
private theorem mbk(I:Ideal dJB)[I.IsPrime]
  (h:Function.Injective (mcA I))(d:Params):
  coefficients I h (algebraMap Params lE7 d)=embed I (mcA I d):=
 IsFractionRing.lift_algebraMap _ d
private def mbr(I:Ideal dJB)[I.IsPrime]
  (h:Function.Injective (mcA I)):lE6 →+* ma3 I:=
 MvPolynomial.eval₂Hom (coefficients I h) (fun i=>embed I (coords I i))
private theorem mbs(I:Ideal dJB)[I.IsPrime]
  (h:Function.Injective (mcA I)):
  (mbr I h).comp lF1 =
   ((embed I).comp (Polynomial.C.comp Polynomial.C)).comp (Ideal.Quotient.mk I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   have ha:algebraMap FX lE7 a=algebraMap Params lE7 (MvPolynomial.C a):=rfl
   simp only[RingHom.comp_apply,mbr,lF1,MvPolynomial.map_C,
    MvPolynomial.eval₂Hom_C,ha,mbk,mcA]
   rfl
 · intro i
   simp[mbr,lF1,RingHom.comp_apply]
private def mb8(I:Ideal dJB)[I.IsPrime]
  (h:Function.Injective (mcA I)):lEZ I →+* ma3 I:=
 Ideal.Quotient.lift (l1V I) (mbr I h) <| by
  change l1V I≤RingHom.ker (mbr I h)
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro a ha
    change ((mbr I h).comp lF1) a=0
    simp[mbs,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · intro a ha
    rcases (show a=lF4∨a=lF3 by simpa using ha) with rfl | rfl
    all_goals
     simp[RingHom.mem_ker,lF4,lF3,mbr,
      lGe,mbk,mcA,coords]
    all_goals ring
private theorem mb9(I:Ideal dJB)(a:lE7):
  Ideal.Quotient.mk (l1V I) (MvPolynomial.C a)=algebraMap lE7 (lEZ I) a:=by
 simpa only[MvPolynomial.algebraMap_eq] using
  (Ideal.Quotient.mk_algebraMap (R₁:=lE7) (l1V I) a)
private def mcS(I:Ideal dJB):(Polynomial lE7) →ₐ[lE7] lEZ I:=
 Polynomial.aeval (Ideal.Quotient.mk (l1V I) (MvPolynomial.X 1))
private theorem mcT(I:Ideal dJB)(f:Seeds)
  (hf:f∈dLu I):mcS I (mb7 f)=0:=by
 let π:=Ideal.Quotient.mk (l1V I)
 have hline:π lF4=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr
   ((show Ideal.span {lF4,lF3}≤l1V I from le_sup_right)
    (Ideal.subset_span (by simp)))
 have hcoord:π (MvPolynomial.X 0) =
   algebraMap lE7 (lEZ I) (lGe 2) -
    algebraMap lE7 (lEZ I) (lGe 0)*π (MvPolynomial.X 1):=by
  apply eq_sub_of_add_eq
  apply sub_eq_zero.mp
  simpa only[lF4,map_sub,map_add,map_mul,π,mb9] using hline
 have he:(mcS I).toRingHom.comp (MvPolynomial.eval₂Hom
   (Polynomial.C.comp (algebraMap FX lE7))
   (ma8.lT4 (lGe 0) (lGe 2))) =
    (π.comp lF1).comp ma5.lWs:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[RingHom.comp_apply,lF1,mcS,dLk,dLl,mb9,π]
  · intro i
    fin_cases i
    · simpa[RingHom.comp_apply,lF1,mcS,dLk,dLl,
       ma8.lT4] using hcoord.symm
    · simp[RingHom.comp_apply,lF1,mcS,dLk,dLl,
       ma8.lT4,π]
 rw[mcE]
 exact(RingHom.congr_fun he f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
  ((show I.map lF1≤l1V I from le_sup_left)
   (Ideal.mem_map_of_mem lF1 (show ma5.lWs f∈I from hf))))
private theorem mcU(I:Ideal dJB)[I.IsPrime]
  (h:Function.Injective (mcA I)):
  (mb8 I h).comp (mcS I).toRingHom =
   Polynomial.eval₂RingHom (coefficients I h) (embed I (coords I 1)):=by
 apply Polynomial.ringHom_ext
 · intro a
   change mb8 I h (mcS I (Polynomial.C a))=_
   have ha:mcS I (Polynomial.C a)=algebraMap lE7 (lEZ I) a:=by
    simp[mcS]
   rw[ha, ←mb9 I a]
   simp[mb8,mbr]
 · simp[mb8,mbr,mcS,RingHom.comp_apply]
theorem proof:ma4.c1:=by
 intro I hI hdim _ f hf hgen
 let:I.IsPrime:=hI
 have hparam:=mcB I hdim f hf hgen
 have hzF:mcS I (mb7 f)=0:=
  mcT I f (hgen.symm ▸ Ideal.mem_span_singleton_self f)
 let P:Ideal (Polynomial lE7):=Ideal.span {mb7 f}
 let e:=Ideal.Quotient.liftₐ P (mcS I) (by
  intro p hp
  exact(Ideal.span_le.mpr (by simpa[RingHom.mem_ker] using hzF):
   P≤RingHom.ker (mcS I).toRingHom) hp)
 refine⟨e,(injective_iff_map_eq_zero e).mpr ?_⟩
 intro z hz
 obtain⟨q,rfl⟩:=Ideal.Quotient.mk_surjective z
 have hz':mcS I q=0:=hz
 have hzero:q.eval₂ (coefficients I hparam) (embed I (coords I 1))=0:=calc
  _=mb8 I hparam (mcS I q):=
   (RingHom.congr_fun (mcU I hparam) q).symm
  _=0:=by rw[hz',map_zero]
 let n:=IsLocalization.integerNormalization (nonZeroDivisors Params) q
 have hnorm:=IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors Params)
  (coefficients I hparam) q hzero
 have hraw:l6p I n=0:=by
  apply(IsFractionRing.injective (Double (hEX I)) (ma3 I))
  rw[map_zero]
  have hcomp:(embed I).comp (l6p I) =
    Polynomial.eval₂RingHom ((coefficients I hparam).comp (algebraMap Params lE7))
     (embed I (coords I 1)):=by
   apply Polynomial.ringHom_ext
   · intro a
     simp[RingHom.comp_apply,l6p,mbk]
   · simp[RingHom.comp_apply,l6p]
  exact(RingHom.congr_fun hcomp n).trans hnorm
 have hdiv:=map_dvd (Polynomial.mapRingHom (algebraMap Params lE7))
  ((mcy I hdim f hf hgen n).mp hraw)
 change (mbT f).map (algebraMap Params lE7) ∣
  n.map (algebraMap Params lE7) at hdiv
 obtain⟨d,hd,he⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors Params) q
 change n.map (algebraMap Params lE7)=d•q at he
 rw[restriction_map,he,Algebra.smul_def,IsScalarTower.algebraMap_apply Params lE7,
  Polynomial.algebraMap_eq] at hdiv
 have hdunit:IsUnit (algebraMap Params lE7 d):=isUnit_iff_ne_zero.mpr (by
  simpa only[map_zero] using (IsFractionRing.injective Params lE7).ne
   (mem_nonZeroDivisors_iff_ne_zero.mp hd))
 exact Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.mem_span_singleton.mpr ((hdunit.map Polynomial.C).dvd_mul_left.mp hdiv))
end
end ma5
end
section
set_option maxHeartbeats 1000000
namespace mbb
noncomputable section
open K1 a6C dHs ma8 dHu ma9
open scoped Polynomial
local instance (I:Ideal Seeds):CommRing (Polynomial (CoordinateRing I)):=
 @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private theorem mcl(I:Ideal Seeds)(x:mbc I):
  ∃(q:(Polynomial (CoordinateRing I))) (d:Seeds),d∈nonZeroDivisors Seeds ∧
   x*algebraMap SeedField (mbc I) (algebraMap Seeds SeedField d) =
    dLC I 0 1 q:=by
 let:Algebra (MvPolynomial (Fin 2) Seeds) (Over 2):=MvPolynomial.algebraMvPolynomial
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨⟨g,m⟩,hgm⟩:=IsLocalization.surj
  (M:=(nonZeroDivisors Seeds).map (MvPolynomial.C (σ:=Fin 2))) f
 obtain⟨d,hd,hdm⟩:=m.property
 let lift:MvPolynomial (Fin 2) Seeds →+* (Polynomial (CoordinateRing I)):=
  MvPolynomial.eval₂Hom (lUU I 0 1) (fun k=>Polynomial.C (coord I k))
 have hcomp:(dLC I 0 1).comp lift =
   (Ideal.Quotient.mk (dLq I 0 1)).comp
    (MvPolynomial.map (algebraMap Seeds SeedField)):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lift,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
    rw[←MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap]
    exact RingHom.congr_fun (lU0 I 0 1) a
  · intro k
    simp[lift,dLC,toSlice,RingHom.comp_apply]
 have hgm':f*MvPolynomial.C (algebraMap Seeds SeedField d) =
   MvPolynomial.map (algebraMap Seeds SeedField) g:=by
  simpa only[MvPolynomial.algebraMap_def, ←hdm,MvPolynomial.map_C] using hgm
 refine⟨lift g,d,hd, ?_⟩
 calc
  _=Ideal.Quotient.mk (dLq I 0 1) (f*MvPolynomial.C (algebraMap Seeds SeedField d)):=
   (map_mul _ _ _).symm
  _=_:=(congrArg (Ideal.Quotient.mk (dLq I 0 1)) hgm').trans
   (RingHom.congr_fun hcomp g).symm
private theorem mcm(I:Ideal Seeds)[I.IsPrime][Nontrivial (mbc I)]:
  IsDomain (mbc I):=by
 let:IsDomain (CoordinateRing I):=Ideal.Quotient.isDomain I
 let scale:Seeds →+* mbc I:=
  (algebraMap SeedField (mbc I)).comp (algebraMap Seeds SeedField)
 have numerator_ne (x:mbc I) (hx:x≠0) (q:(Polynomial (CoordinateRing I))) (d:Seeds)
   (hd:d∈nonZeroDivisors Seeds)(he:x*scale d=dLC I 0 1 q):
   q≠0:=by
  intro hq
  rw[hq,map_zero] at he
  have hd':algebraMap Seeds SeedField d≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective Seeds SeedField)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have hu:IsUnit (scale d):=
   ((isUnit_iff_ne_zero.mpr hd').map (algebraMap SeedField (mbc I)))
  exact hx (hu.mul_right_cancel (he.trans (zero_mul _).symm))
 let:NoZeroDivisors (mbc I):=⟨by
  intro x y h
  by_contra! hne
  obtain⟨q,d,hd,hq⟩:=mcl I x
  obtain⟨r,e,he,hr⟩:=mcl I y
  have hprod:dLC I 0 1 (q*r)=0:=by
   calc
    _=(x*scale d)*(y*scale e):=by
     rw[map_mul, ←hq, ←hr]
     rfl
    _=(x*y)*(scale d*scale e):=mul_mul_mul_comm x (scale d) y (scale e)
    _=0:=by rw[h,zero_mul]
  exact(mul_ne_zero (numerator_ne x hne.1 q d hd hq) (numerator_ne y hne.2 r e he hr))
   ((injective_iff_map_eq_zero _).mp (lXe I 0 1) _ hprod)⟩
 exact NoZeroDivisors.to_isDomain _
theorem mcn(C₀:dHo) [h:Fact (Irreducible C₀)](hC:mbe C₀):
  IsField (mbc (lPy C₀)):=by
 have hpos:0<Module.finrank SeedField (mbc (lPy C₀)):=by
  rw[mdf]
  exact mda C₀ h.out
 let:(lPy C₀).IsPrime:=hC.kernel ▸ RingHom.ker_isPrime (mbK C₀)
 let:Nontrivial (mbc (lPy C₀)):=Module.nontrivial_of_finrank_pos hpos
 let:IsDomain (mbc (lPy C₀)):=mcm (lPy C₀)
 let:Module.Finite SeedField (mbc (lPy C₀)):=Module.finite_of_finrank_pos hpos
 exact isField_of_isIntegral_of_isField' (S:=mbc (lPy C₀))
  (Field.toIsField SeedField)
theorem toPlane_injective(I:Ideal Seeds)[I.IsPrime][Nontrivial (mbc I)]:
  Function.Injective (toSlice I 0 1):=by
 intro a b hab
 apply Polynomial.C_injective
 apply lXe I 0 1
 simpa[dLC] using hab
end
end mbb
end
section
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace ma6
noncomputable section
open K1 a6C dHs lEQ dJO
open scoped nonZeroDivisors
private abbrev lEN(k:Type)[CommRing k]:=MvPolynomial (Fin 2) k
private theorem mbv{k:Type} [CommRing k](a b y v:k)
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
private theorem mcV{I:Ideal dJB}{z:K}{R:Polynomial K}
  (hm:(dLu I).IsMaximal)(hmark:lEV I z R):
  dLu I=RingHom.ker (lFz z):=by
 apply hm.eq_of_le (RingHom.ker_ne_top (lFz z))
 intro f hf
 have hmem:(dLk.comp dLl) f∈I:=hf
 have he:lFC z R ((dLk.comp dLl) f)=lFz z f:=
  mbv (dLt z) (dLt z^p) (atX R) (atX R.derivative) f
 exact RingHom.mem_ker.mpr (he.symm.trans (RingHom.mem_ker.mp (hmark hmem)))
private theorem mc7{I:Ideal dJB}{z:K}{R:Polynomial K}
  (hm:(dLu I).IsMaximal)(hmark:lEV I z R):
  (MvPolynomial.X 0-MvPolynomial.C (dLt z):dJB)∈I ∧
  (MvPolynomial.X 1-MvPolynomial.C (dLt z^p):dJB)∈I:=by
 have h₀:(MvPolynomial.X 0-MvPolynomial.C (dLt z):Seeds)∈dLu I:=by
  rw[mcV hm hmark]
  exact RingHom.mem_ker.mpr (by simp[lFz])
 have h₁:(MvPolynomial.X 1-MvPolynomial.C (dLt z^p):Seeds)∈dLu I:=by
  rw[mcV hm hmark]
  exact RingHom.mem_ker.mpr (by simp[lFz])
 have lift_mem (f:Seeds) (hf:f∈dLu I):dLk (dLl f)∈I:=hf
 exact⟨by simpa[dLk,dLl] using lift_mem _ h₀,
  by simpa[dLk,dLl] using lift_mem _ h₁⟩
private def mbX{k:Type} [CommRing k]:lEN k →+* MvPolynomial (Fin 4) k:=
 MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 2,MvPolynomial.X 3]
private def mbE{k:Type} [CommRing k](a b:k):MvPolynomial (Fin 4) k →+* lEN k:=
 MvPolynomial.eval₂Hom MvPolynomial.C
  ![MvPolynomial.C a,MvPolynomial.C b,MvPolynomial.X 0,MvPolynomial.X 1]
private theorem mbF{k:Type} [Field k]{I:Ideal (MvPolynomial (Fin 4) k)}
  (hdim:ringKrullDim (CoordinateRing I)=2){a b:k}
  (h₀:MvPolynomial.X 0-MvPolynomial.C a∈I)
  (h₁:MvPolynomial.X 1-MvPolynomial.C b∈I):
  I≤RingHom.ker (mbE a b):=by
 let q:MvPolynomial (Fin 4) k →+* CoordinateRing I:=Ideal.Quotient.mk I
 let j:lEN k →+* CoordinateRing I:=q.comp mbX
 have q₀:q (MvPolynomial.X 0)=q (MvPolynomial.C a):=by
  apply sub_eq_zero.mp
  rw[←map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h₀
 have q₁:q (MvPolynomial.X 1)=q (MvPolynomial.C b):=by
  apply sub_eq_zero.mp
  rw[←map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h₁
 have hcomp:j.comp (mbE a b)=q:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[j,mbX,mbE]
  · intro i
    fin_cases i
    · simpa[j,mbX,mbE] using q₀.symm
    · simpa[j,mbX,mbE] using q₁.symm
    · simp[j,mbX,mbE]
    · simp[j,mbX,mbE]
 have hsurj:Function.Surjective j:=by
  intro x
  obtain⟨f,rfl⟩:=(Ideal.Quotient.mk_surjective (I:=I)) x
  exact⟨mbE a b f,RingHom.congr_fun hcomp f⟩
 have hplane:ringKrullDim (lEN k)=2:=by
  rw[MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  norm_num[Nat.card_eq_fintype_card]
 have hinj:Function.Injective j:=by
  apply(injective_iff_map_eq_zero j).mpr
  intro f hjf
  by_contra hf
  have hreg:f∈(lEN k)⁰:=mem_nonZeroDivisors_of_ne_zero hf
  have hle:=ringKrullDim_succ_le_of_surjective j hsurj hreg hjf
  rw[hdim,hplane] at hle
  norm_num at hle
 intro f hf
 apply RingHom.mem_ker.mpr
 apply hinj
 rw[map_zero]
 change (j.comp (mbE a b)) f=0
 rw[hcomp]
 exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
private theorem mbY(I:Ideal dJB)[Module.Finite SeedField (lEY I)]
  (a b:FX)(hI:I≤RingHom.ker (mbE a b)):0<lF2 I 3:=by
 let e:lEH →+* SeedField:=
  MvPolynomial.eval ![algebraMap FX SeedField a,algebraMap FX SeedField b]
 have hC (c:FX):
   algebraMap (lEN FX) SeedField (MvPolynomial.C c)=algebraMap FX SeedField c:=by
  rw[IsScalarTower.algebraMap_apply FX (lEN FX) SeedField,MvPolynomial.algebraMap_eq]
 have hcomp:
   e.comp lFO=(algebraMap (lEN FX) SeedField).comp (mbE a b):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply,lFO,mbE,MvPolynomial.eval₂Hom_C,e,
     MvPolynomial.eval_C,hC]
  · intro i
    simp only[RingHom.comp_apply,lFO,mbE,MvPolynomial.eval₂Hom_X']
    fin_cases i
    · change e (MvPolynomial.X 0)=algebraMap (lEN FX) SeedField (MvPolynomial.C a)
      rw[hC]
      exact MvPolynomial.eval_X 0
    · change e (MvPolynomial.X 1)=algebraMap (lEN FX) SeedField (MvPolynomial.C b)
      rw[hC]
      exact MvPolynomial.eval_X 1
    · change e (MvPolynomial.C (dIt 0))=dIt 0
      exact MvPolynomial.eval_C (dIt 0)
    · change e (MvPolynomial.C (dIt 1))=dIt 1
      exact MvPolynomial.eval_C (dIt 1)
 have hm:I.map lFO≤RingHom.ker e:=by
  rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,hcomp]
  intro f hf
  apply RingHom.mem_ker.mpr
  change algebraMap (lEN FX) SeedField (mbE a b f)=0
  rw[RingHom.mem_ker.mp (hI hf),map_zero]
 have hn:I.map lFO≠ ⊤ := fun ht=>
  RingHom.ker_ne_top e (top_unique (ht ▸ hm))
 let:Nontrivial (lEY I):=Ideal.Quotient.nontrivial_iff.mpr hn
 change 0<Module.finrank SeedField (lEY I)
 exact(Module.finrank_pos_iff_of_free SeedField (lEY I)).mpr inferInstance
theorem proof:ma4.c2:=by
 intro I _ hdim hm hfinite hmark
 let:Module.Finite SeedField (lEY I):=hfinite
 obtain⟨z,R,hon⟩:=hmark
 obtain⟨h₀,h₁⟩:=mc7 hm hon
 exact mbY I _ _ (mbF hdim h₀ h₁)
end
end ma6
end
section
set_option maxHeartbeats 1000000
namespace mbb
noncomputable section
open K1 a6C dHs ma8 dHu ma9
open scoped Polynomial
local instance (I:Ideal Seeds):CommRing (Polynomial (mbc I)):=
 @AddMonoidAlgebra.commRing (mbc I) ℕ (Ideal.Quotient.commRing (dLq I 0 1)) _
private def dJl(R:Type)[CommRing R]:
  MvPolynomial (Fin 3) R ≃ₐ[R] (Polynomial (MvPolynomial (Fin 2) R)):=
 (MvPolynomial.renameEquiv R finSuccEquivLast).trans (MvPolynomial.optionEquivLeft R (Fin 2))
private theorem mcL:finSuccEquivLast (2:Fin 3)=none:=finSuccEquivLast_last
private abbrev incl(R:Type)[CommRing R]:
  MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 3) R:=
 (MvPolynomial.rename (Fin.castLE (by decide:2≤3))).toRingHom
private theorem mcF(R:Type)[CommRing R]:
  (dJl R).toRingEquiv.toRingHom.comp (incl R)=Polynomial.C:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[dJl]
 · intro i
   fin_cases i<;>simp[dJl,mcM,mcK]
private abbrev toOver(n:ℕ):Raw n →+* Over n:=
 MvPolynomial.map (algebraMap FX SeedField)
private theorem mbR:
  (incl SeedField).comp (toOver 2)=(toOver 3).comp dLl:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[dLl]
 · intro i
   simp[dLl]
private theorem mbS:incl SeedField (lF8 0 1)=lF8 0 1:=by
 simp[lF8]
private theorem mcJ:
  (dJl SeedField).toRingEquiv.toRingHom.comp (toOver 3) =
   (Polynomial.mapRingHom (toOver 2)).comp mcH.toRingEquiv.toRingHom:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[dJl,mcH]
 · intro i
   fin_cases i<;>simp[dJl,mcH,mcM,mcK,mcL]
private theorem mbM(C₀:dHo)[Fact (Irreducible C₀)]
  (hC:mbe C₀)(P:Ideal (Polynomial (dHn C₀))):
  (P.comap (dIu C₀)).map (dIu C₀)=P:=by
 let A:=Seeds ⧸ lPy C₀
 let T:=dHn C₀
 let:CommRing A:=Ideal.Quotient.commRing (lPy C₀)
 let:CommRing (Polynomial A):=AddMonoidAlgebra.commRing
 let φ:A →+* T:=mcQ C₀ hC.kernel
 let:Algebra A T:=φ.toAlgebra
 let:IsFractionRing A T:=hC.localized
 let:Algebra (Polynomial A) (Polynomial T):=Polynomial.algebra A T
 let M:Submonoid (Polynomial A):=(nonZeroDivisors A).map Polynomial.C
 let:IsLocalization M (Polynomial T):=Polynomial.isLocalization (nonZeroDivisors A) T
 let u:dHH →+* (Polynomial A):=
  (Polynomial.mapRingHom (Ideal.Quotient.mk (lPy C₀))).comp
   mcH.toRingEquiv.toRingHom
 have hu:Function.Surjective u:=
  (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp mcH.surjective
 have hφ:φ.comp (Ideal.Quotient.mk (lPy C₀))=mbK C₀:=rfl
 have h:dIu C₀=(algebraMap (Polynomial A) (Polynomial T)).comp u:=by
  rw[mbJ, ←hφ, ←Polynomial.mapRingHom_comp]
  rfl
 rw[h, ←Ideal.comap_comap, ←Ideal.map_map,Ideal.map_comap_of_surjective _ hu]
 exact IsLocalization.map_under M (Polynomial T) P
private theorem mdd(C₀:dHo)[Fact (Irreducible C₀)]
  (hC:mbe C₀)(J:Ideal dHH)(P:Ideal (Polynomial (dHn C₀)))
  (hJ:J=P.comap (dIu C₀)):
  (lPy C₀).map dLl≤J:=by
 apply Ideal.map_le_iff_le_comap.mpr
 intro s hs
 have hzero:mbK C₀ s=0:=RingHom.mem_ker.mp (hC.kernel.symm ▸ hs)
 have hsC:mcH.toRingEquiv.toRingHom (dLl s)=Polynomial.C s:=
  DFunLike.congr_fun mcI s
 have h:dIu C₀ (dLl s)=0:=by
  rw[mbJ,RingHom.comp_apply,hsC]
  rw[Polynomial.coe_mapRingHom,Polynomial.map_C,hzero,map_zero]
 rw[hJ]
 change dIu C₀ (dLl s)∈P
 rw[h]
 exact P.zero_mem
private def mcg(I:Ideal Seeds):Over 3 →ₐ[SeedField] (Polynomial (mbc I)):=
 (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ SeedField (dLq I 0 1))).comp
  (dJl SeedField).toAlgHom
private theorem mci(I:Ideal Seeds):
  Function.Surjective (mcg I):=
 (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp
  (dJl SeedField).surjective
private theorem mch(I:Ideal Seeds):
  RingHom.ker (mcg I).toRingHom =
   (dLq I 0 1).map (incl SeedField):=by
 let e:=(dJl SeedField).toRingEquiv
 change RingHom.ker ((Polynomial.mapRingHom (Ideal.Quotient.mk (dLq I 0 1))).comp
  e.toRingHom)=_
 rw[←RingHom.comap_ker,Polynomial.ker_mapRingHom,Ideal.mk_ker,
  ←mcF SeedField, ←Ideal.map_map]
 exact Ideal.comap_map_of_bijective e.toRingHom e.bijective
private def mcG(I:Ideal Seeds)(J:Ideal dHH)
  (hseed:I.map dLl≤J):
  lE4 J ≃ₐ[SeedField]
   ((Polynomial (mbc I)) ⧸ (J.map (toOver 3)).map (mcg I).toRingHom):=by
 let W:=J.map (toOver 3)
 let f:=mcg I
 have hker:RingHom.ker f.toRingHom =
   (I.map dLl).map (toOver 3)⊔Ideal.span {lF8 (0:Fin 3) 1}:=by
  rw[mch]
  change ((I.map (toOver 2)⊔Ideal.span {lF8 (0:Fin 2) 1}).map (incl SeedField))=_
  rw[Ideal.map_sup,Ideal.map_map,mbR, ←Ideal.map_map,Ideal.map_span,
   Set.image_singleton,mbS]
 have hsmall:(I.map dLl).map (toOver 3)≤W:=
  Ideal.map_mono (f:=toOver 3) hseed
 have hsup:W⊔(I.map dLl).map (toOver 3)=W:=sup_eq_left.mpr hsmall
 have hW:W⊔RingHom.ker f.toRingHom=dLq J 0 1:=by
  rw[hker, ←sup_assoc,hsup]
 let g:=(Ideal.Quotient.mkₐ SeedField (W.map f.toRingHom)).comp f
 have hf:Function.Surjective f.toRingHom:=mci I
 have hg:Function.Surjective g:=Ideal.Quotient.mk_surjective.comp hf
 have hgker:RingHom.ker g.toRingHom=dLq J 0 1:=by
  change RingHom.ker ((Ideal.Quotient.mk (W.map f.toRingHom)).comp f.toRingHom)=_
  rw[←RingHom.comap_ker,Ideal.mk_ker,
   Ideal.comap_map_of_surjective f.toRingHom hf W,
   ←RingHom.ker_eq_comap_bot,hW]
 exact(Ideal.quotientEquivAlgOfEq SeedField hgker.symm).trans
  (Ideal.quotientKerAlgEquivOfSurjective hg)
private theorem mcx{T B:Type} [Field T][Field B]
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
private theorem mcP{F T B R:Type} [Field F][Field T][Field B]
  [CommRing R][Algebra F R][Algebra F B](η:T →+* B)(P:Ideal (Polynomial T))
  (e:R ≃ₐ[F] ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η))):
  Module.finrank F R=Module.finrank F B*Module.finrank T ((Polynomial T) ⧸ P):=by
 calc
  Module.finrank F R=Module.finrank F ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η)):=
   e.toLinearEquiv.finrank_eq
  _=Module.finrank F B*Module.finrank B ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η)):=
   (Module.finrank_mul_finrank F B _).symm
  _=_:=congrArg (Module.finrank F B * ·) (mcx η P)
theorem proof:ma9.c2:=by
 intro C₀ hC₀ J P hC _ hJ _ _
 let I:=lPy C₀
 let A:=CoordinateRing I
 let B:=mbc I
 let T:=dHn C₀
 let:I.IsPrime:=show(lPy C₀).IsPrime from
  hC.kernel ▸ RingHom.ker_isPrime (mbK C₀)
 let:Field B:=(mcn C₀ hC).toField
 let:CommRing A:=Ideal.Quotient.commRing I
 let φ:A →+* T:=mcQ C₀ hC.kernel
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
 have hφ:φ.comp u=mbK C₀:=rfl
 have hbu:b.comp u=(Ideal.Quotient.mk (dLq I 0 1)).comp (toOver 2):=rfl
 have hη:η.comp (mbK C₀)=(Ideal.Quotient.mk (dLq I 0 1)).comp (toOver 2):=by
  rw[←hφ, ←RingHom.comp_assoc,hηbase,hbu]
 have hcomp:(mcg I).toRingHom.comp (toOver 3) =
   (Polynomial.mapRingHom η).comp (dIu C₀):=by
  change (Polynomial.mapRingHom (Ideal.Quotient.mk (dLq I 0 1))).comp
   ((dJl SeedField).toRingEquiv.toRingHom.comp (toOver 3))=_
  rw[mcJ,mbJ, ←RingHom.comp_assoc,Polynomial.mapRingHom_comp,
   ←hη, ←Polynomial.mapRingHom_comp,RingHom.comp_assoc]
 have hmap:(J.map (toOver 3)).map (mcg I).toRingHom =
   P.map (Polynomial.mapRingHom η):=by
  rw[Ideal.map_map,hcomp, ←Ideal.map_map,hJ,mbM C₀ hC]
 let e:=(mcG I J (mdd C₀ hC J P hJ)).trans
  (Ideal.quotientEquivAlgOfEq SeedField hmap)
 exact mcP η P e
end
end mbb
end
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
namespace ma7
noncomputable section
open a6C dHs lEQ lQj
open ma8 (coord lUU dLC toSlice lU0)
open scoped Polynomial nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev lWs:Seeds →+* dJB:=dLk.comp dLl
private theorem lWF{I:Ideal dJB}(hI:Active I):
  Function.Injective ((Ideal.Quotient.mk I).comp lWs):=by
 let q:=(Ideal.Quotient.mk (I.map lFP)).comp lFP
 let e:SeedField →+* lE1 I:=algebraMap SeedField (lE1 I)
 have he:q.comp lWs=e.comp (algebraMap Seeds SeedField):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply]
    rw[←MvPolynomial.algebraMap_eq, ←IsScalarTower.algebraMap_apply FX Seeds SeedField]
    simp[q,dLk,dLl,lFP]
    rfl
  · intro i
    fin_cases i<;>simp[q,lWs,dLk,dLl,lFP,e,dIt]<;>rfl
 let:Nontrivial (lE1 I):=Module.nontrivial_of_finrank_pos hI.lGc.1
 apply(injective_iff_map_eq_zero ((Ideal.Quotient.mk I).comp lWs)).2
 intro f hf
 have hmem:lWs f∈I:=Ideal.Quotient.eq_zero_iff_mem.mp hf
 have hz:q (lWs f)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem lFP hmem)
 have hzero:(e.comp (algebraMap Seeds SeedField)) f=0:=by
  rw[←he]
  exact hz
 have hinj:Function.Injective (e.comp (algebraMap Seeds SeedField)):=
  e.injective.comp (IsFractionRing.injective Seeds SeedField)
 exact hinj (hzero.trans (map_zero (e.comp (algebraMap Seeds SeedField))).symm)
theorem mcf{I:Ideal dJB}(hI:Active I):
  Function.Injective (lUU I 0 1):=by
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
 let g:=(Ideal.Quotient.mk I).comp lWs
 have hg:(Polynomial.mapRingHom g).comp u=lUU I 0 1:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[g,u,lUU,lWs,dLk,dLl,RingHom.comp_apply]
    rfl
  · intro j
    fin_cases j <;>
     simp[g,u,lUU,lWs,dLk,dLl,coord,RingHom.comp_apply]
 rw[←hg]
 exact(Polynomial.map_injective g (lWF hI)).comp hu
private abbrev lPX:=MvPolynomial (Fin 4) Seeds
private abbrev lR8:Submonoid lPX:=
 Seeds⁰.map (MvPolynomial.C (σ:=Fin 4))
private def lRl:dJB →+* lPX:=MvPolynomial.map MvPolynomial.C
private def mbh:lPX:=
 MvPolynomial.X 0+MvPolynomial.C (MvPolynomial.X 0)*MvPolynomial.X 1 -
  MvPolynomial.C (MvPolynomial.X 1)
private def lRm(I:Ideal dJB):lPX →+* (Polynomial (CoordinateRing I)):=
 MvPolynomial.eval₂Hom (lUU I 0 1) (fun i=>Polynomial.C (coord I i))
private theorem lRn(I:Ideal dJB):
  (lRm I).comp lRl=Polynomial.C.comp (Ideal.Quotient.mk I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[lRm,lRl,lUU]
   rfl
 · intro i
   simp[lRm,lRl,coord]
private theorem lRo(I:Ideal dJB):Function.Surjective (lRm I):=by
 let u:=Polynomial.eval₂RingHom lRl
  (MvPolynomial.C (MvPolynomial.X 0):lPX)
 have he:(lRm I).comp u=Polynomial.mapRingHom (Ideal.Quotient.mk I):=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,u,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
     Polynomial.coe_mapRingHom,Polynomial.map_C]
    exact RingHom.congr_fun (lRn I) a
  · simp[u,lRm,lUU]
 have hs:Function.Surjective ((lRm I).comp u):=by
  rw[he]
  exact Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
 exact Function.Surjective.of_comp (f:=lRm I) (g:=u) hs
private theorem lUa:
  (algebraMap lPX lQY).comp lRl=lWd:=by
 change (MvPolynomial.map (algebraMap Seeds SeedField)).comp lRl=lWd
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,lRl,lWd,MvPolynomial.map_C]
   rfl
 · intro i
   simp only[RingHom.comp_apply,lRl,lWd,MvPolynomial.map_X]
private theorem mb4:
  algebraMap lPX lQY mbh=lF8 0 1:=by
 change MvPolynomial.map (algebraMap Seeds SeedField) mbh=lF8 0 1
 simp only[mbh,map_add,map_mul,map_sub,MvPolynomial.map_X,MvPolynomial.map_C,
  lF8,dIt]
private theorem lSf(I:Ideal dJB):
  (Ideal.Quotient.mk (lWr I)).comp (algebraMap lPX lQY) =
   (dLC I 0 1).comp (lRm I):=by
 change (Ideal.Quotient.mk (lWr I)).comp (MvPolynomial.map (algebraMap Seeds SeedField))=_
 apply MvPolynomial.ringHom_ext
 · intro a
   change Ideal.Quotient.mk (lWr I)
     (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.C a)) =
    dLC I 0 1 (lRm I (MvPolynomial.C a))
   rw[MvPolynomial.map_C,lRm,MvPolynomial.eval₂Hom_C]
   have h:=(RingHom.congr_fun (lU0 I 0 1) a).symm
   change Ideal.Quotient.mk (ma8.dLq I 0 1)
     (MvPolynomial.C (algebraMap Seeds SeedField a)) =
    dLC I 0 1 (lUU I 0 1 a) at h
   change Ideal.Quotient.mk (ma8.dLq I 0 1)
     (MvPolynomial.C (algebraMap Seeds SeedField a)) =
    dLC I 0 1 (lUU I 0 1 a)
   exact h
 · intro i
   change Ideal.Quotient.mk (lWr I)
     (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.X i)) =
    dLC I 0 1 (lRm I (MvPolynomial.X i))
   rw[MvPolynomial.map_X,lRm,MvPolynomial.eval₂Hom_X',dLC,
    Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,toSlice,coord,Ideal.quotientMap_mk,
    MvPolynomial.map_X]
   rfl
abbrev lWa(I:Ideal dJB):
  Algebra ((Polynomial (CoordinateRing I))) (dJM I):=
 (dLC I 0 1).toAlgebra
abbrev mcR(I:Ideal dJB):Submonoid ((Polynomial (CoordinateRing I))):=
 Seeds⁰.map (lUU I 0 1)
theorem mb3(I:Ideal dJB):
  letI:Algebra ((Polynomial (CoordinateRing I))) (dJM I):=lWa I
  IsLocalization (mcR I) (dJM I):=by
 let:Algebra ((Polynomial (CoordinateRing I))) (dJM I):=lWa I
 have hden:lR8.map (lRm I)=mcR I:=by
  change (Seeds⁰.map (MvPolynomial.C (σ:=Fin 4)).toMonoidHom).map
   (lRm I).toMonoidHom=Seeds⁰.map (lUU I 0 1).toMonoidHom
  rw[Submonoid.map_map]
  congr 1
  apply MonoidHom.ext
  intro a
  exact MvPolynomial.eval₂Hom_C _ _ _
 rw[←hden]
 apply IsLocalization.of_surjective (S':=dJM I) lR8 lQY
  (lRm I) (lRo I) (Ideal.Quotient.mk (lWr I))
  Ideal.Quotient.mk_surjective (lSf I)
 rw[Ideal.mk_ker,lWr]
 apply sup_le
 · rw[←lUa, ←Ideal.map_map]
   apply Ideal.map_mono
   rw[Ideal.map_le_iff_le_comap]
   intro a ha
   change lRm I (lRl a)=0
   rw[show lRm I (lRl a)=Polynomial.C (Ideal.Quotient.mk I a)
     from RingHom.congr_fun (lRn I) a,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
 · rw[←mb4,Ideal.span_singleton_le_iff_mem]
   apply Ideal.mem_map_of_mem
   change lRm I mbh=0
   simp[lRm,mbh,lUU]
private theorem kXc(k A:Type)[Field k][CommRing A][IsDomain A]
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
private theorem lXH:Algebra.trdeg FX SeedField=2:=by
 have:FaithfulSMul Seeds SeedField:=(faithfulSMul_iff_algebraMap_injective Seeds SeedField).mpr (IsFractionRing.injective Seeds SeedField)
 let:Algebra.IsAlgebraic Seeds SeedField:=IsLocalization.isAlgebraic SeedField Seeds⁰
 simpa[Seeds,trdeg_eq_zero (R:=Seeds) (A:=SeedField),Cardinal.mk_fin] using
  (trdeg_add_eq (A:=SeedField) FX Seeds).symm
private theorem mcC{I:Ideal dJB} [I.IsPrime](hI:Active I):
  mcR I≤(Polynomial (CoordinateRing I))⁰:=
 map_le_nonZeroDivisors_of_injective (lUU I 0 1) (mcf hI) le_rfl
private theorem mde{I:Ideal dJB} [I.IsPrime](hI:Active I):
  IsDomain (dJM I):=by
 let:Algebra ((Polynomial (CoordinateRing I))) (dJM I):=lWa I
 let:IsLocalization (mcR I) (dJM I):=mb3 I
 exact IsLocalization.isDomain_of_le_nonZeroDivisors (dJM I) (mcC hI)
private theorem mcO(I:Ideal dJB)(a:FX):
  algebraMap FX (dJM I) a =
   dLC I 0 1 (algebraMap FX (Polynomial (CoordinateRing I)) a):=by
 change Ideal.Quotient.mk (lWr I) (MvPolynomial.C (algebraMap FX SeedField a)) =
  dLC I 0 1 (Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.C a)))
 rw[dLC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,toSlice,
  Ideal.quotientMap_mk,MvPolynomial.map_C]
 rfl
private theorem lXE(k R S:Type)[Field k][CommRing R][CommRing S]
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
private theorem lXF(k R:Type)[Field k][CommRing R][IsDomain R]
  [Algebra k R][FaithfulSMul k R]:
  Algebra.trdeg k (Polynomial R)=Algebra.trdeg k R+1:=by
 let:FaithfulSMul R (Polynomial R):=(faithfulSMul_iff_algebraMap_injective R (Polynomial R)).mpr
  Polynomial.C_injective
 simpa only[Polynomial.trdeg_of_isDomain] using (trdeg_add_eq (A:=(Polynomial R)) k R).symm
private theorem lXG{I:Ideal dJB} [I.IsPrime]
  [IsDomain (dJM I)](hI:Active I):
  Algebra.trdeg FX (dJM I)=Algebra.trdeg FX (CoordinateRing I)+1:=by
 let R:=CoordinateRing I
 let S:=dJM I
 let:FaithfulSMul FX R:=
  (faithfulSMul_iff_algebraMap_injective FX R).mpr (algebraMap FX R).injective
 let:FaithfulSMul FX (Polynomial R):=
  (faithfulSMul_iff_algebraMap_injective FX (Polynomial R)).mpr (algebraMap FX (Polynomial R)).injective
 have hloc:=lXE FX (Polynomial R) S (hAlg:=lWa I)
  (mcR I) (hLoc:=mb3 I)
  (mcC hI) (mcO I)
 exact hloc.trans (lXF FX R)
theorem proof:lQj.c1:=by
 intro I hI
 let S:=dJM I
 let:I.IsPrime:=hI.prime
 let:IsDomain S:=mde hI
 refine⟨?_, ?_⟩
 · intro htop
   have hsub:Subsingleton S:=Ideal.Quotient.subsingleton_iff.mpr htop
   exact zero_ne_one (hsub.elim (0:S) 1)
 obtain⟨d,hd,ht⟩:=kXc FX (CoordinateRing I)
 have hd':d=2:=by
  rw[hI.dimension] at hd
  exact_mod_cast hd.symm
 have htotal:Algebra.trdeg FX S=3:=by
  rw[lXG hI,ht,hd']
  norm_num
 let:FaithfulSMul SeedField S:=
  (faithfulSMul_iff_algebraMap_injective SeedField S).mpr (algebraMap SeedField S).injective
 have htower:=trdeg_add_eq (A:=S) FX SeedField
 rw[lXH,htotal] at htower
 have hrel:Algebra.trdeg SeedField S=1:=by
  apply Cardinal.eq_of_add_eq_add_left (a:=2)
  · exact htower.trans (by norm_num)
  · simp
 obtain⟨e,he,hte⟩:=kXc SeedField S
 have he':e=1:=by
  rw[hrel] at hte
  exact_mod_cast hte.symm
 simpa[he'] using he
end
end ma7
end
section
set_option maxHeartbeats 1000000
namespace ma8
noncomputable section
open K1 a6C dHs dJO
open scoped Polynomial
private theorem mcX(I:Ideal dJB)[I.IsPrime][Nontrivial (dJM I)]
  [Module.Finite SeedField (dJM I)]:dLu I≠ ⊥ := by
 have hf:=Module.Finite.of_injective (mcj I).toLinearMap (mck I)
 intro h
 rw[h] at hf
 let e:=lO1 (⊥ : Ideal Seeds)
 have he:(⊥ : Ideal Seeds).map mb1= ⊥ := Ideal.map_bot
 have e':mbc (⊥ : Ideal Seeds) ≃ₐ[SeedField]
   ((Polynomial SeedField) ⧸ (⊥ : Ideal (Polynomial SeedField))):=he ▸ e
 exact Polynomial.not_finite
  (Module.Finite.equiv (e'.trans (AlgEquiv.quotientBot SeedField (Polynomial SeedField))).toLinearEquiv)
private theorem mcY(I:Ideal dJB)[Nontrivial (dJM I)]:
  ¬ (dLu I).IsMaximal:=by
 intro hM
 let P:=dLu I
 let B:=CoordinateRing P
 let:P.IsMaximal:=hM
 let:Field B:=Ideal.Quotient.field P
 let:Module.Finite FX B:=finite_of_finite_type_of_isJacobsonRing FX B
 let f:Seeds →ₐ[FX] (Polynomial B):=
  ⟨lUU P 0 1,by
   intro a
   change lUU P 0 1 (MvPolynomial.C a)=Polynomial.C (algebraMap FX B a)
   simp[lUU]
   rfl⟩
 have hdim:=trdeg_le_of_injective f (mcq I)
 rw[MvPolynomial.trdeg_of_isDomain, ←trdeg_add_eq FX B (A:=(Polynomial B)),
  trdeg_eq_zero (R:=FX) (A:=B),Polynomial.trdeg_of_isDomain,zero_add] at hdim
 have hbad:(2:Cardinal.{0})≤1:=by
  simpa only[Cardinal.lift_id,Cardinal.mk_fin,Nat.cast_ofNat] using hdim
 have hn:(2:ℕ)≤1:=by exact_mod_cast hbad
 omega
private theorem mcW(I:Ideal dJB)[I.IsPrime][Nontrivial (dJM I)]
  [Module.Finite SeedField (dJM I)]:(dLu I).height=1:=by
 let P:=dLu I
 let:P.IsPrime:=mcZ I
 have hP0:(⊥ : Ideal Seeds)<P:=bot_lt_iff_ne_bot.mpr (mcX I)
 have hlo:1≤P.height:=by
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime hP0
 obtain⟨M,hM,hPM⟩:=P.exists_le_maximal (Ideal.IsPrime.ne_top ‹P.IsPrime›)
 let:M.IsPrime:=hM.isPrime
 have hlt:P<M:=lt_of_le_of_ne hPM (by
  intro h
  have hmax:P.IsMaximal:=by rw[h];exact hM
  exact mcY I hmax)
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
theorem proof:dJO.c1:=by
 intro I h
 let:I.IsPrime:=h.1
 let:Module.Finite SeedField (dJM I):=h.2.2.1
 let:Nontrivial (dJM I):=Module.nontrivial_of_finrank_pos h.2.2.2
 let P:=dLu I
 let:P.IsPrime:=mcZ I
 have:UniqueFactorizationMonoid FX:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 have:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 obtain⟨F,hmem,hprime⟩:=Ideal.IsPrime.exists_mem_prime_of_ne_bot
  (mcZ I) (mcX I)
 have hspan:P=Ideal.span {F}:=
  Ideal.eq_span_singleton_of_height_eq_one (mcW I) hmem hprime
 refine⟨F,hprime.irreducible,hspan, ?_, ?_⟩
 · by_contra! hz
   have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
   have hc:F.coeff 0≠0:=by
    intro h0
    exact hprime.ne_zero (by simpa[h0] using he)
   exact hprime.not_isUnit (he ▸ hc.isUnit.map MvPolynomial.C)
 · have hbound:=LinearMap.finrank_le_finrank_of_injective
    (f:=(mcj I).toLinearMap) (mck I)
   have hd:Module.finrank SeedField (mbc P)=F.totalDegree:=by
    rw[(lO1 P).toLinearEquiv.finrank_eq,hspan,Ideal.map_span,Set.image_singleton,
     finrank_quotient_span_eq_natDegree,mdl]
   exact hd ▸ hbound
end
end ma8
end
end
end
