import ProximityPrize.SubmissionLower.RevisedLegacyPart171
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart180
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dRo.rUK
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
open Polynomial MvPolynomial Finset
open scoped Pointwise WithZero
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ dZ0 dZR kbG d0b)
open lEO (lEJ)
open lQv (Place lQ2 residueDegree boN lVn lXM lVk)
open dZX.dZY (dZ1 hasse2 kc6 kgc ftM)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.bd9 (dTi ge9 ge8)
open bd8.dTf (dTg mwh geX mwW myk mwX myl myB myx myC myy mwU mwC mwV myj mx3 mx4 J4 M4 I4 mxd mxc mw7 mw6 mw9 mw8 mxa gfj gfk mwO myq mys myp myt mxt myD mwi mxi mya mwv mxR mxX mxK mxT mxQ mxV mxW mxL mxS mxU mxM mxN mxO mxP myb myd myi mxo mxr mye myh mxj myc mxk mxm mxl gfy mxp kcc)
open dRo.mvx (mvz mvy mvH mvI mvG mv3 mv4 mv5 mvP)
open dRo.mCk (mDk mCn mCj mDa mDh mC2 mC4 mC8 mDf mC7 mDd mDD mDy mDj mCF mCE mCL)
open dRo.mDE (mDF mDG mDH)
open scoped Polynomial BigOperators
abbrev mDI:=MvPolynomial (Fin 3) dVZ
abbrev kbK:=Polynomial bdH
lemma mDL(r:ℕ)(g:bdH)(m:Fin 4 →₀ ℕ):
  (mDD r g).coeff m=if m 3=0 then g.coeff (m+Finsupp.single (3:Fin 4) r) else 0:=by
 classical
 unfold mDD
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases hm3:m 3=0
 · rw[ite_eq_left hm3]
   by_cases hmem:m+Finsupp.single (3:Fin 4) r∈g.support
   · have hflt:m+Finsupp.single (3:Fin 4) r∈g.support.filter (fun k=>k 3=r):=
      Finset.mem_filter.mpr ⟨hmem,by simp[hm3]⟩
     rw[Finset.sum_eq_single (m+Finsupp.single (3:Fin 4) r)]
     · have hsub:m+Finsupp.single (3:Fin 4) r-Finsupp.single (3:Fin 4) r=m:=by
        ext i;simp
       rw[hsub,ite_eq_left rfl]
     · intro b hb hne
       have hb3:b 3=r:=(Finset.mem_filter.mp hb).2
       refine ite_eq_right fun heq=>hne ?_
       ext i;by_cases hi:i=3
       · subst hi;simp[hb3,hm3]
       · have:=congrArg (fun s:Fin 4 →₀ ℕ=>s i) heq;simpa[hi] using this
     · intro hnot;exact(hnot hflt).elim
   · rw[MvPolynomial.notMem_support_iff.mp hmem]
     refine Finset.sum_eq_zero fun b hb=> ?_
     have hb3:b 3=r:=(Finset.mem_filter.mp hb).2
     refine ite_eq_right fun heq=>hmem ?_
     have hb_eq:b=m+Finsupp.single (3:Fin 4) r:=by
      ext i;by_cases hi:i=3
      · subst hi;simp[hb3,hm3]
      · have:=congrArg (fun s:Fin 4 →₀ ℕ=>s i) heq;simpa[hi] using this
     rw[←hb_eq];exact(Finset.mem_filter.mp hb).1
 · rw[ite_eq_right hm3]
   refine Finset.sum_eq_zero fun b hb=> ?_
   have hb3:b 3=r:=(Finset.mem_filter.mp hb).2
   refine ite_eq_right fun heq=>hm3 ?_
   have:=congrArg (fun s:Fin 4 →₀ ℕ=>s 3) heq
   simp[hb3] at this;exact this.symm
lemma mDM(g:bdH)(m:Fin 4 →₀ ℕ):
  (mDD (m 3) g).coeff (m-Finsupp.single (3:Fin 4) (m 3))=g.coeff m:=by
 rw[mDL]
 have hm0:(m-Finsupp.single (3:Fin 4) (m 3)) 3=0:=by simp
 rw[ite_eq_left hm0]
 congr 1;ext i;by_cases hi:i=3<;>simp[hi]
lemma mDN(Q:dZ1)(i0 j0:ℕ)(m:Fin 4 →₀ ℕ):
  (mDH Q i0 j0).coeff m =
   ftM Q (dRo.dRq.kdT (m 0) (m 1) (m 2)) (m 3)
    (Finsupp.single (0:Fin 2) i0+Finsupp.single (1:Fin 2) j0):=by
 classical
 unfold mDH
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 let e0:Fin 3 →₀ ℕ:=dRo.dRq.kdT (m 0) (m 1) (m 2)
 have hterm:∀e∈Q.support, ∑a∈(Q.coeff e).support,
   (if Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1)+Finsupp.single 2 (e 2) +
     Finsupp.single 3 a=m then
    ((Q.coeff e).coeff a).coeff (Finsupp.single 0 i0+Finsupp.single 1 j0) else 0) =
   if e=e0 then ftM Q e (m 3) (Finsupp.single 0 i0+Finsupp.single 1 j0) else 0:=by
  intro e _
  by_cases he:e=e0
  · subst he;rw[ite_eq_left rfl]
    by_cases ha:m 3∈(Q.coeff e0).support
    · rw[Finset.sum_eq_single (m 3)]
      · rw[ite_eq_left (by ext k;fin_cases k<;>simp[e0,dRo.dRq.kdT])];rfl
      · intro a _ hne;refine ite_eq_right fun h=>hne ?_
        simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 3) h
      · intro h;exact(h ha).elim
    · rw[Finset.sum_eq_zero fun a ha'=>ite_eq_right fun h=>ha (by
        have:a=m 3:=by simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 3) h
        exact this ▸ ha')]
      simp[ftM,Polynomial.notMem_support_iff.mp ha]
  · rw[ite_eq_right he]
    refine Finset.sum_eq_zero fun a _=>ite_eq_right fun h=>he ?_
    ext k;fin_cases k
    · simpa[e0,dRo.dRq.kdT] using congrArg (fun s:Fin 4 →₀ ℕ=>s 0) h
    · simpa[e0,dRo.dRq.kdT] using congrArg (fun s:Fin 4 →₀ ℕ=>s 1) h
    · simpa[e0,dRo.dRq.kdT] using congrArg (fun s:Fin 4 →₀ ℕ=>s 2) h
 rw[Finset.sum_congr rfl hterm]
 by_cases he:e0∈Q.support
 · rw[Finset.sum_eq_single e0 (fun e _ hne=>ite_eq_right hne) (fun h=>(h he).elim),ite_eq_left rfl]
 · rw[Finset.sum_eq_zero fun e he'=>ite_eq_right fun h:e=e0=>he (h ▸ he')]
   unfold ftM
   rw[show dRo.dRq.kdT (m 0) (m 1) (m 2)=e0 from rfl,MvPolynomial.notMem_support_iff.mp he]
   simp
lemma mDR(w:Fin 4 →₀ ℕ)(c:L):
  mDF (MvPolynomial.monomial w c) =
   MvPolynomial.monomial (Finsupp.single (0:Fin 4) (w 0)+Finsupp.single 1 (w 1)+Finsupp.single 2 (w 2))
    (algebraMap (Polynomial L) dVZ (Polynomial.monomial (w 3) c)):=by
 rw[MvPolynomial.monomial_eq,map_mul,mDF,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,
  Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _=>pow_zero _),
  Fin.prod_univ_four,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',
  MvPolynomial.monomial_eq,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _=>pow_zero _),
  Fin.prod_univ_four]
 simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Finsupp.add_apply,
  Finsupp.single_apply,Fin.reduceEq,ite_true,ite_false,add_zero,zero_add,pow_zero,mul_one,
  ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,MvPolynomial.C_mul,MvPolynomial.C_pow]
 rw[show algebraMap (Polynomial L) dVZ (Polynomial.C c)=algebraMap L dVZ c from rfl]
 ring
def mDO:mDI →ₐ[dVZ] bdH:=
 MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
lemma mDX(p:mDI):mCj (mDO p):=by
 induction p using MvPolynomial.induction_on with
 | C c=>simpa[mDO] using mC2 c
 | add p q hp hq=>rw[map_add];exact mC4 hp hq
 | mul_X p i hp=>
  rw[map_mul]
  refine mC7 hp ?_
  fin_cases i<;>(intro m hm;simp[mDO,MvPolynomial.support_X] at hm;subst hm;simp)
def mD0:bdH ≃ₐ[dVZ] Polynomial mDI:=
 AlgEquiv.ofAlgHom
  (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0),Polynomial.C (MvPolynomial.X 1),
   Polynomial.C (MvPolynomial.X 2),Polynomial.X])
  (Polynomial.eval₂AlgHom mDO (MvPolynomial.X 3) (fun _=>Commute.all _ _))
  (by
   apply Polynomial.algHom_ext'
   · apply MvPolynomial.algHom_ext;intro i;fin_cases i<;>simp[mDO]
   · simp)
  (by
   apply MvPolynomial.algHom_ext;intro i;fin_cases i<;>simp[mDO])
lemma mD1(p:mDI):mD0.symm (Polynomial.C p)=mDO p:=by
 simp[mD0]
lemma mD2:mD0.symm Polynomial.X=MvPolynomial.X 3:=by
 simp[mD0]
lemma mDP(f:bdH)(r:ℕ):
  mDO ((mD0 f).coeff r)=mDD r f:=by
 have h1:f= ∑j∈(mD0 f).support,mDO ((mD0 f).coeff j)*(MvPolynomial.X 3)^j:=by
  have hs:=(mD0 f).as_sum_support_C_mul_X_pow
  have h2:=congrArg mD0.symm hs
  simp only[AlgEquiv.symm_apply_apply,map_sum,map_mul,map_pow,mD1,
   mD2] at h2
  exact h2
 ext m
 rw[mDL]
 by_cases hm3:m 3=0
 · rw[ite_eq_left hm3]
   conv_rhs=>rw[h1]
   rw[MvPolynomial.coeff_sum]
   have hterm:∀j∈(mD0 f).support,
     (mDO ((mD0 f).coeff j)*(MvPolynomial.X 3)^j).coeff (m+Finsupp.single (3:Fin 4) r) =
     if j=r then (mDO ((mD0 f).coeff j)).coeff m else 0:=by
    intro j _
    rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_mul_monomial']
    by_cases hjr:j=r
    · subst hjr
      have hle:Finsupp.single (3:Fin 4) j≤ m+Finsupp.single (3:Fin 4) j:=by
       intro i;by_cases hi:i=3<;>simp[hi]
      rw[ite_eq_left hle,ite_eq_left rfl,mul_one]
      congr 1;ext i;simp
    · rw[ite_eq_right hjr]
      split_ifs with hle
      · have hle3:j≤r:=by have:=hle 3;simp[hm3] at this;exact this
        have hnz:(m+Finsupp.single (3:Fin 4) r-Finsupp.single (3:Fin 4) j) 3≠0:=by simp[hm3];omega
        have hc0:(mDO ((mD0 f).coeff j)).coeff
          (m+Finsupp.single (3:Fin 4) r-Finsupp.single (3:Fin 4) j)=0:=by
         by_contra hc
         exact hnz (mDX _ _ (MvPolynomial.mem_support_iff.mpr hc))
        rw[hc0,zero_mul]
      · rfl
   rw[Finset.sum_congr rfl hterm]
   by_cases hr:r∈(mD0 f).support
   · rw[Finset.sum_eq_single r (fun j _ hjr=>ite_eq_right hjr) (fun h=>(h hr).elim),ite_eq_left rfl]
   · rw[Finset.sum_eq_zero (fun j hj=>ite_eq_right (fun h:j=r=>hr (h ▸ hj))),
      Polynomial.notMem_support_iff.mp hr,map_zero]
     simp
 · rw[ite_eq_right hm3]
   by_contra hc
   exact hm3 (mDX _ _ (MvPolynomial.mem_support_iff.mpr hc))
def mDT(r:ℕ):bdH →ₗ[dVZ] bdH:=
 mD0.symm.toLinearMap.comp
  (((Polynomial.hasseDeriv r).restrictScalars dVZ).comp mD0.toLinearMap)
lemma mDU(f:bdH):mDT 0 f=f:=by
 simp[mDT]
lemma mD9(r i:ℕ)(f:bdH):
  mDD i (mDT r f)=(((i+r).choose r:ℕ):dVZ)•mDD (i+r) f:=by
 rw[←mDP, ←mDP]
 simp only[mDT,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,LinearMap.coe_restrictScalars,
  AlgEquiv.apply_symm_apply,Polynomial.hasseDeriv_coeff,map_mul,map_natCast,Algebra.smul_def]
lemma mDJ(r:ℕ)(f:bdH)(m:Fin 4 →₀ ℕ):
  (mDT r f).coeff m=(((m 3+r).choose r:ℕ):dVZ)*f.coeff (m+Finsupp.single (3:Fin 4) r):=by
 have h1:=congrArg (fun g:bdH=>g.coeff (m-Finsupp.single (3:Fin 4) (m 3))) (mD9 r (m 3) f)
 rw[MvPolynomial.coeff_smul,mDM,mDL] at h1
 have hm0:(m-Finsupp.single (3:Fin 4) (m 3)) 3=0:=by simp
 rw[ite_eq_left hm0] at h1
 have hm_eq2:m-Finsupp.single (3:Fin 4) (m 3)+Finsupp.single (3:Fin 4) (m 3+r) =
   m+Finsupp.single (3:Fin 4) r:=by
  ext i;by_cases hi:i=3<;>simp[hi]
 rw[hm_eq2] at h1
 simpa[smul_eq_mul] using h1
def mDV(r:ℕ)(H:kbK):kbK:=
 ∑j∈H.support,Polynomial.monomial j (mDT r (H.coeff j))
lemma mDK(r:ℕ)(H:kbK)(j:ℕ):
  (mDV r H).coeff j=mDT r (H.coeff j):=by
 unfold mDV
 rw[Polynomial.finsetSum_coeff]
 have hterm:∀k∈H.support,(Polynomial.monomial k (mDT r (H.coeff k))).coeff j =
   if k=j then mDT r (H.coeff k) else 0:=fun k _=>Polynomial.coeff_monomial_apply
 rw[Finset.sum_congr rfl hterm]
 by_cases hj:j∈H.support
 · rw[Finset.sum_eq_single j (fun k _ hkj=>ite_eq_right hkj) (fun h=>(h hj).elim),ite_eq_left rfl]
 · rw[Finset.sum_eq_zero (fun k hk=>ite_eq_right (fun h:k=j=>hj (h ▸ hk)))]
   rw[Polynomial.notMem_support_iff.mp hj,map_zero]
lemma mDW(r:ℕ)(H1 H2:kbK):
  mDV r (H1+H2)=mDV r H1+mDV r H2:=by
 apply Polynomial.ext_iff.mpr;intro j;simp[mDK]
def mD4:ftJ →+* kbK:=
 MvPolynomial.eval₂Hom
  (Polynomial.C.comp (MvPolynomial.C.comp ((algebraMap (Polynomial L) dVZ).comp Polynomial.C)))
  ![Polynomial.C (MvPolynomial.X 3),Polynomial.X]
def mD3:Polynomial ftJ →+* kbK:=
 Polynomial.eval₂RingHom mD4
  (Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) dVZ Polynomial.X)))
def kgi:dZ1 →+* kbK:=
 MvPolynomial.eval₂Hom mD3
  ![Polynomial.C (MvPolynomial.X 0),Polynomial.C (MvPolynomial.X 1),Polynomial.C (MvPolynomial.X 2)]
lemma mD8(P:dZ1)(i j:ℕ):
  mDD i ((kgi P).coeff j)=mDF (mDH P i j):=by
 classical
 ext m
 rw[mDL]
 by_cases hm3:m 3=0
 · rw[ite_eq_left hm3]
   have hsrc:kgi P =
     ∑e∈P.support, ∑a∈(P.coeff e).support, ∑u∈((P.coeff e).coeff a).support,
      Polynomial.monomial (u 1)
       (MvPolynomial.monomial (Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1) +
        Finsupp.single 2 (e 2)+Finsupp.single 3 (u 0))
        (algebraMap (Polynomial L) dVZ
         (Polynomial.monomial a ((((P.coeff e).coeff a).coeff u))))):=by
    conv_lhs=>rw[P.as_sum,map_sum]
    refine Finset.sum_congr rfl fun e _=> ?_
    rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
     (fun _ _=>pow_zero _),Fin.prod_univ_three]
    simp only[kgi,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,map_mul,map_pow]
    conv_lhs=>rw[(P.coeff e).as_sum_support_C_mul_X_pow]
    rw[map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _=> ?_
    rw[map_mul,map_pow,mD3,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
    conv_lhs=>rw[((P.coeff e).coeff a).as_sum]
    rw[map_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _=> ?_
    rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
     (fun _ _=>pow_zero _),Fin.prod_univ_two]
    simp only[mD4,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.comp_apply,
     Matrix.cons_val_zero,Matrix.cons_val_one,map_mul,map_pow]
    rw[←Polynomial.C_pow, ←Polynomial.C_pow, ←Polynomial.C_pow, ←Polynomial.C_pow, ←Polynomial.C_pow,
     ←Polynomial.C_mul, ←Polynomial.C_mul]
    have hre:∀(p1 p2 p3 p4 q:kbK),p1*(p2*q)*p3*p4=(p1*p2*p3*p4)*q:=
     fun _ _ _ _ _=>by ring
    rw[hre, ←Polynomial.C_mul, ←Polynomial.C_mul, ←Polynomial.C_mul,Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    rw[MvPolynomial.monomial_eq,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
     (fun _ _=>pow_zero _),Fin.prod_univ_four, ←Polynomial.C_mul_X_pow_eq_monomial,
     map_mul,map_pow,MvPolynomial.C_mul,MvPolynomial.C_pow]
    simp only[Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq,ite_true,ite_false,
     add_zero,zero_add]
    ring
   rw[hsrc,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
   let e0:Fin 3 →₀ ℕ:=dRo.dRq.kdT (m 0) (m 1) (m 2)
   let u0:Fin 2 →₀ ℕ:=Finsupp.single 0 i+Finsupp.single 1 j
   have hlhs: ∑e∈P.support,
      ((∑a∈(P.coeff e).support, ∑u∈((P.coeff e).coeff a).support,
       Polynomial.monomial (u 1)
        (MvPolynomial.monomial (Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1) +
         Finsupp.single 2 (e 2)+Finsupp.single 3 (u 0))
         (algebraMap (Polynomial L) dVZ
          (Polynomial.monomial a ((((P.coeff e).coeff a).coeff u)))))).coeff j).coeff
       (m+Finsupp.single (3:Fin 4) i) =
     ∑e∈P.support, ∑a∈(P.coeff e).support,
      if e=e0 then algebraMap (Polynomial L) dVZ (Polynomial.monomial a (((P.coeff e).coeff a).coeff u0))
      else 0:=by
    refine Finset.sum_congr rfl fun e _=> ?_
    rw[Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun a _=> ?_
    rw[Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
    have hinner:∀u∈((P.coeff e).coeff a).support,
      ((Polynomial.monomial (u 1)
       (MvPolynomial.monomial (Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1) +
        Finsupp.single 2 (e 2)+Finsupp.single 3 (u 0))
        (algebraMap (Polynomial L) dVZ
         (Polynomial.monomial a (((P.coeff e).coeff a).coeff u))))).coeff j).coeff
       (m+Finsupp.single (3:Fin 4) i) =
      if u=u0∧e=e0 then
       algebraMap (Polynomial L) dVZ (Polynomial.monomial a (((P.coeff e).coeff a).coeff u))
      else 0:=by
     intro u _
     rw[Polynomial.coeff_monomial_apply]
     by_cases hu1:u 1=j
     · rw[ite_eq_left hu1,MvPolynomial.coeff_monomial]
       have hiff:(Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1)+Finsupp.single 2 (e 2) +
         Finsupp.single 3 (u 0)=m+Finsupp.single (3:Fin 4) i)↔(u=u0∧e=e0):=by
        constructor
        · intro heq
          have h0:=congrArg (fun s:Fin 4 →₀ ℕ=>s 0) heq
          have h1:=congrArg (fun s:Fin 4 →₀ ℕ=>s 1) heq
          have h2:=congrArg (fun s:Fin 4 →₀ ℕ=>s 2) heq
          have h3:=congrArg (fun s:Fin 4 →₀ ℕ=>s 3) heq
          simp[hm3] at h0 h1 h2 h3
          exact⟨by ext t;fin_cases t<;>simp[u0,h3,hu1],
           by ext t;fin_cases t<;>simp[e0,dRo.dRq.kdT,h0,h1,h2]⟩
        · rintro ⟨rfl,rfl⟩
          ext t;fin_cases t<;>simp[e0,u0,dRo.dRq.kdT,hm3]
       by_cases hcond:u=u0∧e=e0
       · rw[ite_eq_left (hiff.mpr hcond),ite_eq_left hcond]
       · rw[ite_eq_right (mt hiff.mp hcond),ite_eq_right hcond]
     · rw[ite_eq_right hu1]
       have hnot:¬ (u=u0∧e=e0):=fun h=>hu1 (by rw[h.1];simp[u0])
       rw[ite_eq_right hnot];simp
    rw[Finset.sum_congr rfl hinner]
    by_cases he:e=e0
    · rw[ite_eq_left he]
      by_cases hu0:u0∈((P.coeff e).coeff a).support
      · rw[Finset.sum_eq_single u0 (fun u _ hne=>ite_eq_right (fun h:u=u0∧e=e0=>hne h.1))
         (fun h=>(h hu0).elim),ite_eq_left ⟨rfl,he⟩]
      · rw[Finset.sum_eq_zero (fun u hu=>ite_eq_right (fun h:u=u0∧e=e0=>hu0 (h.1 ▸ hu))),
         MvPolynomial.notMem_support_iff.mp hu0,Polynomial.monomial_zero_right,map_zero]
    · rw[ite_eq_right he]
      exact Finset.sum_eq_zero fun u _=>ite_eq_right (fun h:u=u0∧e=e0=>he h.2)
   rw[hlhs]
   unfold mDH
   rw[map_sum,MvPolynomial.coeff_sum]
   refine Finset.sum_congr rfl fun e _=> ?_
   rw[map_sum,MvPolynomial.coeff_sum]
   refine Finset.sum_congr rfl fun a _=> ?_
   rw[show Finsupp.single (0:Fin 2) i+Finsupp.single 1 j=u0 from rfl,mDR]
   simp only[Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq,ite_true,ite_false,add_zero,zero_add]
   rw[MvPolynomial.coeff_monomial]
   have hiff:(Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1)+Finsupp.single 2 (e 2)=m)↔e=e0:=by
    constructor
    · intro heq;ext t;fin_cases t
      · simpa[e0,dRo.dRq.kdT] using congrArg (fun s:Fin 4 →₀ ℕ=>s 0) heq
      · simpa[e0,dRo.dRq.kdT] using congrArg (fun s:Fin 4 →₀ ℕ=>s 1) heq
      · simpa[e0,dRo.dRq.kdT] using congrArg (fun s:Fin 4 →₀ ℕ=>s 2) heq
    · rintro rfl;ext t;fin_cases t<;>simp[e0,dRo.dRq.kdT,hm3]
   by_cases he:e=e0
   · rw[ite_eq_left he,ite_eq_left (hiff.mpr he)]
   · rw[ite_eq_right he,ite_eq_right (mt hiff.mp he)]
 · rw[ite_eq_right hm3]
   by_contra hc
   exact hm3 (mDG _ m (MvPolynomial.mem_support_iff.mpr (Ne.symm hc)))
lemma mDQ:Function.Injective mDF:=by
 classical
 intro f g hfg
 have hsub:mDF (f-g)=0:=by rw[map_sub,hfg,sub_self]
 suffices h0:∀q:MvPolynomial (Fin 4) L,mDF q=0→ q=0 from sub_eq_zero.mp (h0 _ hsub)
 intro q hq
 by_contra hne
 obtain⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr hne
 let m3:Fin 4 →₀ ℕ:=Finsupp.single (0:Fin 4) (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2)
 have hc0:(mDF q).coeff m3=0:=by rw[hq];simp
 let pX:Polynomial L:=
  ∑w∈q.support.filter (fun w=>w 0=m 0∧w 1=m 1∧w 2=m 2),
   Polynomial.monomial (w 3) (q.coeff w)
 have hceq:(mDF q).coeff m3=algebraMap (Polynomial L) dVZ pX:=by
  conv_lhs=>rw[q.as_sum,map_sum,MvPolynomial.coeff_sum]
  rw[map_sum, ←Finset.sum_subset (Finset.filter_subset (fun w:Fin 4 →₀ ℕ=>w 0=m 0∧w 1=m 1∧w 2=m 2) q.support)]
  · refine Finset.sum_congr rfl fun w hw=> ?_
    obtain⟨_,hw0,hw1,hw2⟩:=Finset.mem_filter.mp hw
    rw[mDR,show Finsupp.single (0:Fin 4) (w 0)+Finsupp.single 1 (w 1)+Finsupp.single 2 (w 2)=m3 by
     simp[m3,hw0,hw1,hw2],MvPolynomial.coeff_monomial,ite_eq_left rfl]
  · intro w hw hnf
    have hnot:¬ (w 0=m 0∧w 1=m 1∧w 2=m 2):=fun h=>hnf (Finset.mem_filter.mpr ⟨hw,h⟩)
    have hne':Finsupp.single (0:Fin 4) (w 0)+Finsupp.single 1 (w 1)+Finsupp.single 2 (w 2)≠m3:=fun h=>
     hnot ⟨by simpa[m3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 0) h,
      by simpa[m3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 1) h,
      by simpa[m3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 2) h⟩
    rw[mDR,MvPolynomial.coeff_monomial,ite_eq_right hne']
 rw[hceq] at hc0
 have hp0:pX=0:=(map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) dVZ)).mp hc0
 have hcm:=congrArg (fun s:Polynomial L=>s.coeff (m 3)) hp0
 rw[Polynomial.coeff_zero] at hcm;dsimp only[pX] at hcm
 rw[Polynomial.finsetSum_coeff] at hcm
 have hterm:∀w∈q.support.filter (fun w=>w 0=m 0∧w 1=m 1∧w 2=m 2),
   (Polynomial.monomial (w 3) (q.coeff w)).coeff (m 3)=if w=m then q.coeff w else 0:=by
  intro w hw;obtain⟨_,hw0,hw1,hw2⟩:=Finset.mem_filter.mp hw
  rw[Polynomial.coeff_monomial_apply]
  by_cases hwm:w=m
  · subst hwm;rw[ite_eq_left rfl,ite_eq_left rfl]
  · rw[ite_eq_right hwm,ite_eq_right (fun h3=>hwm (by ext t;fin_cases t<;>assumption))]
 rw[Finset.sum_congr rfl hterm,
  Finset.sum_eq_single m (fun w _ hwm=>ite_eq_right hwm)
   (fun hnm=>(hnm (Finset.mem_filter.mpr ⟨hm,rfl,rfl,rfl⟩)).elim),ite_eq_left rfl] at hcm
 exact MvPolynomial.mem_support_iff.mp hm hcm
lemma kgj{D w t u A B:ℕ}{P:dZ1}
  (hP:P∈dRo.dRr.ftK D w t u A B):
  (kgi P).natDegree≤B∧ ∀j,mwv ((kgi P).coeff j) (kcc D w t u,A):=by
 have hzero:∀j i,(B<j∨A< i)→mDD i ((kgi P).coeff j)=0:=by
  intro j i hgt
  rw[mD8]
  suffices hzv:mDH P i j=0 by rw[hzv,map_zero]
  ext m;rw[mDN];simp only[ftM]
  have h0:ftM P (dRo.dRq.kdT (m 0) (m 1) (m 2)) (m 3) (Finsupp.single 0 i+Finsupp.single 1 j)=0:=by
   apply hP _ (m 3) _;rintro ⟨_,hA,hB⟩;simp at hA hB;omega
  simpa[ftM] using h0
 constructor
 · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
   intro j hj
   rw[←mDy ((kgi P).coeff j)]
   refine Finset.sum_eq_zero fun i _=> ?_
   rw[hzero j i (Or.inl hj),zero_mul]
 · intro j m hm
   have hm_z:m-Finsupp.single (3:Fin 4) (m 3)∈(mDD (m 3) ((kgi P).coeff j)).support:=by
    rw[MvPolynomial.mem_support_iff,mDM]
    exact MvPolynomial.mem_support_iff.mp hm
   have hnz:mDD (m 3) ((kgi P).coeff j)≠0:=MvPolynomial.support_nonempty.mp ⟨_,hm_z⟩
   have hm3_le:m 3≤A:=by
    by_contra hgt;exact hnz (hzero j (m 3) (Or.inr (by omega)))
   rw[mD8] at hm_z
   have hsupp_zv:∃a,ftM P (dRo.dRq.kdT (m 0) (m 1) (m 2)) a
     (Finsupp.single (0:Fin 2) (m 3)+Finsupp.single 1 j)≠0:=by
    by_contra! hall
    apply MvPolynomial.mem_support_iff.mp hm_z
    conv_lhs=>rw[(mDH P (m 3) j).as_sum,map_sum,MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun w _=> ?_
    rw[mDR,MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have hw0:w 0=m 0:=by simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 0) heq
      have hw1:w 1=m 1:=by simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 1) heq
      have hw2:w 2=m 2:=by simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 2) heq
      rw[mDN,hw0,hw1,hw2,hall (w 3),Polynomial.monomial_zero_right,map_zero]
    · rfl
   obtain⟨a,ha⟩:=hsupp_zv
   by_contra hnot
   apply ha;apply hP _ a _
   rintro ⟨⟨hD,ht,hu,hw⟩,_⟩
   apply hnot
   simp only[gfj,kcc,Set.mem_ofPred_eq]
   have hD':m 0+m 1+m 2≤D:=by simpa[dRo.dRq.kdT] using hD
   have ht':m 1+m 2≤t:=by simpa[dRo.dRq.kdT] using ht
   have hu':m 2≤u:=by simpa[dRo.dRq.kdT] using hu
   have hw':m 1+2*m 2≤w:=by simpa[dRo.dRq.kdT] using hw
   omega
lemma mD6(r:ℕ)(P:dZ1):
  kgi (kgc 0 r P)=mDV r (kgi P):=by
 apply Polynomial.ext_iff.mpr;intro j
 rw[mDK]
 apply MvPolynomial.ext;intro m
 conv_lhs=>rw[←mDM]
 conv_rhs=>rw[←mDM]
 refine congrArg (fun q:bdH=>q.coeff (m-Finsupp.single (3:Fin 4) (m 3))) ?_
 rw[mD8,mD9,mD8]
 have hzv:mDH (kgc 0 r P) (m 3) j =
   (((m 3+r).choose r:ℕ):L)•mDH P (m 3+r) j:=by
  apply MvPolynomial.ext;intro w
  rw[MvPolynomial.coeff_smul,mDN,mDN,
   dZX.dZY.kco,dZX.dZY.kfT]
  have hadd:Finsupp.single (0:Fin 2) (m 3)+Finsupp.single 1 j+Finsupp.single 0 r =
    Finsupp.single 0 (m 3+r)+Finsupp.single 1 j:=by ext k;fin_cases k<;>simp
  have h0:(Finsupp.single (0:Fin 2) (m 3)+Finsupp.single (1:Fin 2) j:Fin 2 →₀ ℕ) 0=m 3:=by simp
  rw[h0,hadd,smul_eq_mul];rfl
 rw[hzv,show(((m 3+r).choose r:ℕ):L)•mDH P (m 3+r) j =
   MvPolynomial.C (((m 3+r).choose r:ℕ):L)*mDH P (m 3+r) j by simp[Algebra.smul_def],
  map_mul,mDF,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,map_natCast,map_natCast,
  Algebra.smul_def]
 simp
lemma mD5(r:ℕ)(P:dZ1):
  kgi (kgc 1 r P)=Polynomial.hasseDeriv r (kgi P):=by
 apply Polynomial.ext_iff.mpr;intro j
 rw[Polynomial.hasseDeriv_coeff]
 apply MvPolynomial.ext;intro m
 conv_lhs=>rw[←mDM]
 conv_rhs=>rw[←mDM]
 refine congrArg (fun q:bdH=>q.coeff (m-Finsupp.single (3:Fin 4) (m 3))) ?_
 rw[show(((j+r).choose r:ℕ):bdH)*(kgi P).coeff (j+r) =
   (((j+r).choose r:ℕ):dVZ)•(kgi P).coeff (j+r) by
  simp[Algebra.smul_def]]
 conv_rhs=>rw[←mDP,map_smul,Polynomial.coeff_smul,map_smul,mDP]
 rw[mD8,mD8]
 have hzv:mDH (kgc 1 r P) (m 3) j =
   (((j+r).choose r:ℕ):L)•mDH P (m 3) (j+r):=by
  apply MvPolynomial.ext;intro w
  rw[MvPolynomial.coeff_smul,mDN,mDN,
   dZX.dZY.kco,dZX.dZY.kfT]
  have hadd:Finsupp.single (0:Fin 2) (m 3)+Finsupp.single 1 j+Finsupp.single 1 r =
    Finsupp.single 0 (m 3)+Finsupp.single 1 (j+r):=by ext k;fin_cases k<;>simp
  have h1:(Finsupp.single (0:Fin 2) (m 3)+Finsupp.single (1:Fin 2) j:Fin 2 →₀ ℕ) 1=j:=by simp
  rw[h1,hadd,smul_eq_mul];rfl
 rw[hzv,show(((j+r).choose r:ℕ):L)•mDH P (m 3) (j+r) =
   MvPolynomial.C (((j+r).choose r:ℕ):L)*mDH P (m 3) (j+r) by simp[Algebra.smul_def],
  map_mul,mDF,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,map_natCast,map_natCast,
  Algebra.smul_def]
 simp
lemma toPoly3Z_injective:Function.Injective toPoly3Z:=by
 let ι:Polynomial dVZ →+* gdz:=algebraMap (Polynomial dVZ) gdz
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial dVZ) gdz
 let e4:bdH →+* MvPolynomial (Fin 3) (Polynomial dVZ):=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
   ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.C Polynomial.X]
 have he4_inj:Function.Injective e4:=by
  let inv:MvPolynomial (Fin 3) (Polynomial dVZ) →+* bdH:=
   MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 3))
    ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
  have hcomp:∀x:bdH,inv (e4 x)=x:=fun x=>by
   have hring:inv.comp e4=RingHom.id bdH:=by
    apply MvPolynomial.ringHom_ext'
    · ext c;simp[inv,e4]
    · intro i;fin_cases i<;>simp[inv,e4]
   exact RingHom.congr_fun hring x
  exact Function.LeftInverse.injective hcomp
 have hfac:toPoly3Z=(MvPolynomial.map ι).comp e4:=by
  apply MvPolynomial.ringHom_ext'
  · ext c;simp[toPoly3Z,e4,ι]
  · intro i;fin_cases i<;>simp[toPoly3Z,e4,ι]
 rw[hfac]
 exact(MvPolynomial.map_injective ι hι).comp he4_inj
lemma toPoly3Z_aeval_X3(p:Polynomial dVZ):
  toPoly3Z (Polynomial.aeval (MvPolynomial.X (3:Fin 4)) p) =
   MvPolynomial.C (algebraMap (Polynomial dVZ) gdz p):=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>simp only[map_add,ha,hb]
 | monomial k a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
   MvPolynomial.algebraMap_eq,map_mul,map_pow,toPoly3Z,MvPolynomial.eval₂Hom_C,
   MvPolynomial.eval₂Hom_X',RingHom.comp_apply,map_mul,map_pow,
   MvPolynomial.C_mul,MvPolynomial.C_pow]
  rfl
lemma mDS(g:Poly3Z):
  ∃(d:Polynomial dVZ) (f:bdH),
   d≠0∧toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d)*g=toPoly3Z f:=by
 classical
 let ι:Polynomial dVZ →+* gdz:=algebraMap (Polynomial dVZ) gdz
 have hrat:∀q:gdz, ∃(n d:Polynomial dVZ),d≠0∧ι d*q=ι n:=fun q=>by
  obtain⟨⟨n,d⟩,hq⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial dVZ)) q
  refine⟨n,d.1,mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
  rw[mul_comm];exact hq
 choose numOf denOf hden_ne hden_eq using fun m:Fin 3 →₀ ℕ=>hrat (g.coeff m)
 let d:Polynomial dVZ:= ∏m∈g.support,denOf m
 have hd_ne:d≠0:=Finset.prod_ne_zero_iff.mpr fun m _=>hden_ne m
 let f:bdH:= ∑m∈g.support,
  Polynomial.aeval (MvPolynomial.X 3) (numOf m * ∏k∈g.support.erase m,denOf k) *
   ((MvPolynomial.X 0)^(m 0)*(MvPolynomial.X 1)^(m 1)*(MvPolynomial.X 2)^(m 2))
 refine⟨d,f,hd_ne, ?_⟩
 rw[toPoly3Z_aeval_X3]
 conv_lhs=>rw[g.as_sum,Finset.mul_sum]
 dsimp only[f];rw[map_sum]
 refine Finset.sum_congr rfl fun m hm=> ?_
 rw[map_mul,toPoly3Z_aeval_X3,MvPolynomial.monomial_eq,
  Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _=>pow_zero _),Fin.prod_univ_three]
 simp only[map_mul,map_pow,toPoly3Z,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,
  Matrix.cons_val_one,Matrix.cons_val]
 rw[←mul_assoc, ←MvPolynomial.C_mul]
 congr 1;congr 1
 have hd_split:d=(∏k∈g.support.erase m,denOf k)*denOf m:=by
  dsimp only[d];rw[mul_comm,Finset.mul_prod_erase _ _ hm]
 rw[←MvPolynomial.C_mul]
 congr 1
 rw[hd_split,map_mul,mul_assoc,hden_eq m,mul_comm]
lemma mDZ{C:Ideal bdH}(hC:C.IsPrime)
  (hdomZ:∀f:Polynomial dVZ,f≠0→ Polynomial.aeval (MvPolynomial.X 3) f∉C)
  (f:bdH):
  toPoly3Z f∈C.map toPoly3Z↔f∈C:=by
 constructor
 · intro hf
   have hclear:∀g∈C.map toPoly3Z, ∃(d:Polynomial dVZ) (c:bdH),
     d≠0∧c∈C∧toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d)*g=toPoly3Z c:=by
    intro g hg
    rw[Ideal.map] at hg
    refine Submodule.span_induction (p:=fun g _=> ∃(d:Polynomial dVZ) (c:bdH),
      d≠0∧c∈C∧toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d)*g=toPoly3Z c)
     ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨c,hc,rfl⟩
      exact⟨1,c,one_ne_zero,hc,by simp⟩
    · exact⟨1,0,one_ne_zero,C.zero_mem,by simp⟩
    · rintro x y _ _ ⟨d1,c1,hd1,hc1,h1⟩ ⟨d2,c2,hd2,hc2,h2⟩
      refine⟨d1*d2,Polynomial.aeval (MvPolynomial.X 3) d2*c1 +
       Polynomial.aeval (MvPolynomial.X 3) d1*c2,mul_ne_zero hd1 hd2,
       C.add_mem (C.mul_mem_left _ hc1) (C.mul_mem_left _ hc2), ?_⟩
      rw[map_mul,map_mul,mul_add,map_add,map_mul,map_mul, ←h1, ←h2]
      ring
    · rintro r x _ ⟨dx,cx,hdx,hcx,hx⟩
      obtain⟨dr,fr,hdr,hfr⟩:=mDS r
      refine⟨dr*dx,fr*cx,mul_ne_zero hdr hdx,C.mul_mem_left _ hcx, ?_⟩
      rw[smul_eq_mul,map_mul,map_mul,map_mul, ←hfr, ←hx];ring
   obtain⟨d,c,hd,hc,heq⟩:=hclear _ hf
   rw[←map_mul] at heq
   have hmul:=toPoly3Z_injective heq
   exact(hC.mem_or_mem (hmul ▸ hc)).resolve_left (hdomZ d hd)
 · intro hf;exact Ideal.mem_map_of_mem toPoly3Z hf
lemma mzQ{C:Ideal bdH}(hC:C.IsPrime)
  (hdomZ:∀f:Polynomial dVZ,f≠0→ Polynomial.aeval (MvPolynomial.X 3) f∉C):
  (C.map toPoly3Z).IsPrime:=by
 refine⟨fun htop=> ?_,fun {g1 g2} hmul=> ?_⟩
 · have h1:toPoly3Z 1∈C.map toPoly3Z:=by rw[htop];trivial
   exact hC.ne_top (Ideal.eq_top_of_isUnit_mem C ((mDZ hC hdomZ 1).mp h1) isUnit_one)
 · obtain⟨d1,f1,hd1,hf1⟩:=mDS g1
   obtain⟨d2,f2,hd2,hf2⟩:=mDS g2
   have h12:toPoly3Z (f1*f2)∈C.map toPoly3Z:=by
    rw[map_mul, ←hf1, ←hf2]
    have:toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d1)*g1 *
      (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d2)*g2) =
      (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d1) *
       toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d2))*(g1*g2):=by ring
    rw[this];exact Ideal.mul_mem_left _ _ hmul
   have hunit:∀d:Polynomial dVZ,d≠0→IsUnit (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d)):=by
    intro d hd
    rw[toPoly3Z_aeval_X3]
    exact(isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial dVZ) gdz)).mpr hd)).map MvPolynomial.C
   rcases hC.mem_or_mem ((mDZ hC hdomZ (f1*f2)).mp h12) with hf1C | hf2C
   · left
     obtain⟨u,hu⟩:=hunit d1 hd1
     have hm:=Ideal.mem_map_of_mem toPoly3Z hf1C
     rw[←hf1, ←hu] at hm
     have:=Ideal.mul_mem_left _ (u⁻¹:Poly3Zˣ).1 hm
     rwa[←mul_assoc,Units.inv_mul,one_mul] at this
   · right
     obtain⟨u,hu⟩:=hunit d2 hd2
     have hm:=Ideal.mem_map_of_mem toPoly3Z hf2C
     rw[←hf2, ←hu] at hm
     have:=Ideal.mul_mem_left _ (u⁻¹:Poly3Zˣ).1 hm
     rwa[←mul_assoc,Units.inv_mul,one_mul] at this
lemma toPoly3Z_support_subset{c:mwh}{f:bdH}(hf:mwv f c):
  ∀m∈(toPoly3Z f).support,m∈gfk c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2:=by
 intro m hm
 rw[MvPolynomial.mem_support_iff] at hm
 conv at hm=>rw[f.as_sum,map_sum,MvPolynomial.coeff_sum]
 obtain⟨m4,hm4,hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hm
 have hm4_cap:=hf m4 hm4
 have hmon:toPoly3Z (MvPolynomial.monomial m4 (f.coeff m4)) =
   MvPolynomial.monomial (Finsupp.single (0:Fin 3) (m4 0)+Finsupp.single 1 (m4 1)+Finsupp.single 2 (m4 2))
    (algebraMap (Polynomial dVZ) gdz (Polynomial.monomial (m4 3) (f.coeff m4))):=by
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
   (fun _ _=>pow_zero _),Fin.prod_univ_four]
  simp only[toPoly3Z,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.comp_apply,
   Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,map_mul,map_pow]
  rw[MvPolynomial.monomial_eq,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
   (fun _ _=>pow_zero _),Fin.prod_univ_three, ←Polynomial.C_mul_X_pow_eq_monomial,
   map_mul,map_pow,MvPolynomial.C_mul,MvPolynomial.C_pow]
  simp only[Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq,ite_true,ite_false,
   add_zero,zero_add]
  ring
 rw[hmon,MvPolynomial.coeff_monomial] at hne
 split_ifs at hne with hmeq
 · rw[←hmeq]
   simp only[gfk,Set.mem_ofPred_eq,Finsupp.add_apply,Finsupp.single_apply,
    Fin.reduceEq,ite_true,ite_false,add_zero,zero_add]
   exact⟨hm4_cap.2.1,hm4_cap.2.2.1,hm4_cap.2.2.2.1,hm4_cap.2.2.2.2⟩
 · exact(hne rfl).elim
theorem mDY{k:ℕ}{L0:dTg}
  (hChL:geX L0)(hL_pos:1≤L0.1)(heps:1000*dTi 179108 k L0<129*bb9)
  {C:Ideal bdH}(hC_prime:C.IsPrime)(hC_dim:mvy C 1)
  (hdomZ:∀f:Polynomial dVZ,f≠0→ Polynomial.aeval (MvPolynomial.X 3) f∉C)
  (hdomY:∀f:Polynomial dVZ,f≠0→ Polynomial.aeval (MvPolynomial.X 0) f∉C)
  (hdegU:mxj C mwU<(bb9:ℚ))
  {s0 s1 s2:mwh}(hs0:geX s0.1)(hs1:geX s1.1)(hs2:geX s2.1)
  (hsum1:s0.1.1+s1.1.1+s2.1.1≤L0.1+3)
  (hsum2:s0.1.2.1+s1.1.2.1+s2.1.2.1≤L0.2.1+2)
  (hsum3:s0.1.2.2.1+s1.1.2.2.1+s2.1.2.2.1≤L0.2.2.1+1)
  (hsum4:s0.1.2.2.2+s1.1.2.2.2+s2.1.2.2.2≤L0.2.2.2+3)
  {P0 P1 P2:bdH}(hP0:mwv P0 s0)(hP1:mwv P1 s1)(hP2:mwv P2 s2)
  (hmin:(Ideal.span {P0,P1,P2}).IsMinimalPrime C):
  ge8 179108 k L0 C:=by
 classical
 have hli_bound:∀{m:ℕ} (v:Fin m→ Poly3Z ⧸ C.map toPoly3Z),
   LinearIndependent gdz v→(m:ℚ)≤ mxj C mwU:=by
  intro m v hv
  choose gOf hgOf using fun j:Fin m=>Ideal.Quotient.mk_surjective (v j)
  choose dOf fOf hd_ne hf_eq using fun j:Fin m=>mDS (gOf j)
  apply mCL 3 mwU mw7 mxP hC_prime hC_dim fOf
  intro c hc
  have hsum_zero: ∑j:Fin m,(algebraMap (Polynomial dVZ) gdz (c j*dOf j))•v j=0:=by
   have h1:toPoly3Z (∑j:Fin m,Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (c j)*fOf j)∈C.map toPoly3Z:=
    Ideal.mem_map_of_mem toPoly3Z hc
   rw[map_sum] at h1
   have h2:(∑j:Fin m,MvPolynomial.C (algebraMap (Polynomial dVZ) gdz (c j*dOf j))*gOf j)∈C.map toPoly3Z:=by
    convert h1 using 1
    refine Finset.sum_congr rfl fun j _=> ?_
    symm
    rw[map_mul, ←hf_eq j]
    have hc_eq:Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (3:Fin 4)) (c j) =
      Polynomial.aeval (MvPolynomial.X (3:Fin 4)) (c j):=rfl
    rw[hc_eq,toPoly3Z_aeval_X3,toPoly3Z_aeval_X3, ←mul_assoc, ←MvPolynomial.C_mul, ←map_mul]
   rw[←Ideal.Quotient.eq_zero_iff_mem,map_sum] at h2
   convert h2 using 1
   refine Finset.sum_congr rfl fun j _=> ?_
   rw[←hgOf j, ←MvPolynomial.smul_eq_C_mul]
   rfl
  have hcoeff0:=Fintype.linearIndependent_iff.mp hv (fun j=>algebraMap (Polynomial dVZ) gdz (c j*dOf j)) hsum_zero
  intro j
  have hj:=(map_eq_zero_iff _ (IsFractionRing.injective (Polynomial dVZ) gdz)).mp (hcoeff0 j)
  exact(mul_eq_zero.mp hj).resolve_right (hd_ne j)
 let M3:=Poly3Z ⧸ C.map toPoly3Z
 let b:=Module.Basis.ofVectorSpace gdz M3
 have hfin_idx:Finite (Module.Basis.ofVectorSpaceIndex gdz M3):=by
  by_contra hinf
  haveI:Infinite (Module.Basis.ofVectorSpaceIndex gdz M3):=not_finite_iff_infinite.mp hinf
  let emb:Fin bb9→Module.Basis.ofVectorSpaceIndex gdz M3:=
   fun i=>Infinite.natEmbedding _ i.1
  have hemb_inj:Function.Injective emb:=fun i j hij=>
   Fin.ext ((Infinite.natEmbedding _).injective hij)
  have hli:LinearIndependent gdz (b ∘ emb):=b.linearIndependent.comp emb hemb_inj
  have hle:=hli_bound (b ∘ emb) hli
  linarith
 haveI:Fintype (Module.Basis.ofVectorSpaceIndex gdz M3):=Fintype.ofFinite _
 have hfin:Module.Finite gdz M3:=Module.Finite.of_basis b
 have hfinrank_le:(Module.finrank gdz M3:ℚ)≤ mxj C mwU:=by
  let eFin:Fin (Fintype.card (Module.Basis.ofVectorSpaceIndex gdz M3)) ≃
    Module.Basis.ofVectorSpaceIndex gdz M3:=(Fintype.equivFin _).symm
  have hli:LinearIndependent gdz (b ∘ eFin):=b.linearIndependent.comp eFin eFin.injective
  have hcard:Module.finrank gdz M3=Fintype.card (Module.Basis.ofVectorSpaceIndex gdz M3):=
   Module.finrank_eq_card_basis b
  rw[hcard];exact hli_bound (b ∘ eFin) hli
 have hdeg_lt:Module.finrank gdz M3<bb9:=by
  have:(Module.finrank gdz M3:ℚ)<(bb9:ℚ):=hfinrank_le.trans_lt hdegU
  exact_mod_cast this
 have hprime3:(C.map toPoly3Z).IsPrime:=mzQ hC_prime hdomZ
 have hdeg_pos:1≤Module.finrank gdz M3:=by
  haveI:Nontrivial M3:=Ideal.Quotient.nontrivial_iff.mpr hprime3.ne_top
  exact Module.finrank_pos
 have hisol:(Ideal.span {toPoly3Z P0,toPoly3Z P1,toPoly3Z P2}).IsMinimalPrime (C.map toPoly3Z):=by
  refine⟨⟨hprime3, ?_⟩,fun Q' hQ' hle=> ?_⟩
  · rw[Ideal.span_le]
    rintro x (rfl | rfl | rfl)
    · exact Ideal.mem_map_of_mem _ (hmin.le (Ideal.subset_span (by simp)))
    · exact Ideal.mem_map_of_mem _ (hmin.le (Ideal.subset_span (by simp)))
    · exact Ideal.mem_map_of_mem _ (hmin.le (Ideal.subset_span (by simp)))
  · let Q:Ideal bdH:=Q'.comap toPoly3Z
    have hQ_prime:Q.IsPrime:=Ideal.IsPrime.comap toPoly3Z (hK:=hQ'.1)
    have hQ_ge:Ideal.span {P0,P1,P2}≤Q:=by
     rw[Ideal.span_le]
     rintro x (rfl | rfl | rfl)
     · exact hQ'.2 (Ideal.subset_span (by simp))
     · exact hQ'.2 (Ideal.subset_span (by simp))
     · exact hQ'.2 (Ideal.subset_span (by simp))
    have hQ_le:Q≤C:=fun f hf=>
     (mDZ hC_prime hdomZ f).mp (hle hf)
    have hQ_eq:C≤Q:=hmin.2 ⟨hQ_prime,hQ_ge⟩ hQ_le
    exact Ideal.map_le_iff_le_comap.mpr hQ_eq
 refine⟨hC_prime,hChL,hL_pos,heps,hdomZ,hdomY,hfin,hdeg_pos,hdeg_lt,
  ![s0.1,s1.1,s2.1], ![toPoly3Z P0,toPoly3Z P1,toPoly3Z P2], ?_,hsum1,hsum2,hsum3,hsum4, ?_, ?_⟩
 · intro i;fin_cases i
   · exact hs0
   · exact hs1
   · exact hs2
 · intro i;fin_cases i
   · exact toPoly3Z_support_subset hP0
   · exact toPoly3Z_support_subset hP1
   · exact toPoly3Z_support_subset hP2
 · simpa using hisol
end
end dRo.rUK
