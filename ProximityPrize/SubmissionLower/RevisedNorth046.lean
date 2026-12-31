import ProximityPrize.SubmissionLower.RevisedLegacyPart171
import ProximityPrize.SubmissionLower.LegacyPart180
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift
import ProximityPrize.SubmissionLower.LegacyPart178
import ProximityPrize.SubmissionLower.LegacyPart182
import ProximityPrize.SubmissionLower.RevisedSky011
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Koala7000.RevisedFloor
noncomputable section
open Polynomial MvPolynomial Finset
open scoped Pointwise WithZero
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly PoleData CRTLift MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_14_2_2_7_4_4 (Place Separating residueDegree zeroOrder poleOrder zeroDegree poleDegree)
open Koala6971.Order2 (Source2 hasse2 evalAt2 sourceHasse2 coeffAt2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.RevisedJet22J (lamMode1 Kcost1 IsolatedCurve22J_7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4 zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray2 leCap4 leClass4 J4 M4 I4 chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_ray2 chamber4_add chamber4_scale Support4Cap Support4Cap3 Support4Cap5 support4Cap5_eq_image support4Cap5_mono support4Cap5_add support4Cap5_nsmul family4 zero_mem_family4 CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_zero hasCap4_C hasCap4_neg hasCap4_add hasCap4_sub hasCap4_sum hasCap4_C_mul hasCap4_mul hasCap4_pow hasCap4_X_0 hasCap4_X_1 hasCap4_X_2 hasCap4_X_3 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4 mixedDeg4_pointKer4 point_component4_poly4 curveDeg4 mixedDeg4_curve_eq_curveDeg4 curveDeg4_add curveDeg4_zero curveDeg4_scale deg4Cap deg4Cap_eq_curveDeg4 cap4OfRow)
open Koala7000.Bezout3Cap (LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective ext5)
open Koala7000.StaticDiff (n7000 b7000 IsZFree isZFree_of_hasCap4 isZFree_zero isZFree_C isZFree_add isZFree_neg isZFree_sub isZFree_mul isZFree_pow zCoeff sum_zCoeff_eq mixedDeg4_comp_equiv dimLE4_pointKer4 dimLE4_iff_hilbert_le finrank_le_curveDeg4_var)
open Koala7000.StaticSurface (embedL4 isZFree_embedL4 zvCoeff4)
open scoped Polynomial BigOperators
abbrev Poly3:=MvPolynomial (Fin 3) BaseField
abbrev Poly5:=Polynomial Poly4
lemma coeff_zCoeff(r:ℕ)(g:Poly4)(m:Fin 4 →₀ ℕ):
  (zCoeff r g).coeff m=if m 3=0 then g.coeff (m+Finsupp.single (3:Fin 4) r) else 0:=by
 classical
 unfold zCoeff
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
lemma coeff_zCoeff_self(g:Poly4)(m:Fin 4 →₀ ℕ):
  (zCoeff (m 3) g).coeff (m-Finsupp.single (3:Fin 4) (m 3))=g.coeff m:=by
 rw[coeff_zCoeff]
 have hm0:(m-Finsupp.single (3:Fin 4) (m 3)) 3=0:=by simp
 rw[ite_eq_left hm0]
 congr 1;ext i;by_cases hi:i=3<;>simp[hi]
lemma coeff_zvCoeff4(Q:Source2)(i0 j0:ℕ)(m:Fin 4 →₀ ℕ):
  (zvCoeff4 Q i0 j0).coeff m =
   coeffAt2 Q (Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)) (m 3)
    (Finsupp.single (0:Fin 2) i0+Finsupp.single (1:Fin 2) j0):=by
 classical
 unfold zvCoeff4
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 let e0:Fin 3 →₀ ℕ:=Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)
 have hterm:∀e∈Q.support, ∑a∈(Q.coeff e).support,
   (if Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1)+Finsupp.single 2 (e 2) +
     Finsupp.single 3 a=m then
    ((Q.coeff e).coeff a).coeff (Finsupp.single 0 i0+Finsupp.single 1 j0) else 0) =
   if e=e0 then coeffAt2 Q e (m 3) (Finsupp.single 0 i0+Finsupp.single 1 j0) else 0:=by
  intro e _
  by_cases he:e=e0
  · subst he;rw[ite_eq_left rfl]
    by_cases ha:m 3∈(Q.coeff e0).support
    · rw[Finset.sum_eq_single (m 3)]
      · rw[ite_eq_left (by ext k;fin_cases k<;>simp[e0,Koala7000.Plucker.jetMon3])];rfl
      · intro a _ hne;refine ite_eq_right fun h=>hne ?_
        simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 3) h
      · intro h;exact(h ha).elim
    · rw[Finset.sum_eq_zero fun a ha'=>ite_eq_right fun h=>ha (by
        have:a=m 3:=by simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 3) h
        exact this ▸ ha')]
      simp[coeffAt2,Polynomial.notMem_support_iff.mp ha]
  · rw[ite_eq_right he]
    refine Finset.sum_eq_zero fun a _=>ite_eq_right fun h=>he ?_
    ext k;fin_cases k
    · simpa[e0,Koala7000.Plucker.jetMon3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 0) h
    · simpa[e0,Koala7000.Plucker.jetMon3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 1) h
    · simpa[e0,Koala7000.Plucker.jetMon3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 2) h
 rw[Finset.sum_congr rfl hterm]
 by_cases he:e0∈Q.support
 · rw[Finset.sum_eq_single e0 (fun e _ hne=>ite_eq_right hne) (fun h=>(h he).elim),ite_eq_left rfl]
 · rw[Finset.sum_eq_zero fun e he'=>ite_eq_right fun h:e=e0=>he (h ▸ he')]
   unfold coeffAt2
   rw[show Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)=e0 from rfl,MvPolynomial.notMem_support_iff.mp he]
   simp
lemma embedL4_monomial(w:Fin 4 →₀ ℕ)(c:L):
  embedL4 (MvPolynomial.monomial w c) =
   MvPolynomial.monomial (Finsupp.single (0:Fin 4) (w 0)+Finsupp.single 1 (w 1)+Finsupp.single 2 (w 2))
    (algebraMap (Polynomial L) BaseField (Polynomial.monomial (w 3) c)):=by
 rw[MvPolynomial.monomial_eq,map_mul,embedL4,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,
  Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _=>pow_zero _),
  Fin.prod_univ_four,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',
  MvPolynomial.monomial_eq,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _=>pow_zero _),
  Fin.prod_univ_four]
 simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Finsupp.add_apply,
  Finsupp.single_apply,Fin.reduceEq,ite_true,ite_false,add_zero,zero_add,pow_zero,mul_one,
  ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,MvPolynomial.C_mul,MvPolynomial.C_pow]
 rw[show algebraMap (Polynomial L) BaseField (Polynomial.C c)=algebraMap L BaseField c from rfl]
 ring
def emb34:Poly3 →ₐ[BaseField] Poly4:=
 MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
lemma isZFree_emb34(p:Poly3):IsZFree (emb34 p):=by
 induction p using MvPolynomial.induction_on with
 | C c=>simpa[emb34] using isZFree_C c
 | add p q hp hq=>rw[map_add];exact isZFree_add hp hq
 | mul_X p i hp=>
  rw[map_mul]
  refine isZFree_mul hp ?_
  fin_cases i<;>(intro m hm;simp[emb34,MvPolynomial.support_X] at hm;subst hm;simp)
def poly4EquivPolyZ:Poly4 ≃ₐ[BaseField] Polynomial Poly3:=
 AlgEquiv.ofAlgHom
  (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0),Polynomial.C (MvPolynomial.X 1),
   Polynomial.C (MvPolynomial.X 2),Polynomial.X])
  (Polynomial.eval₂AlgHom emb34 (MvPolynomial.X 3) (fun _=>Commute.all _ _))
  (by
   apply Polynomial.algHom_ext'
   · apply MvPolynomial.algHom_ext;intro i;fin_cases i<;>simp[emb34]
   · simp)
  (by
   apply MvPolynomial.algHom_ext;intro i;fin_cases i<;>simp[emb34])
lemma poly4EquivPolyZ_symm_C(p:Poly3):poly4EquivPolyZ.symm (Polynomial.C p)=emb34 p:=by
 simp[poly4EquivPolyZ]
lemma poly4EquivPolyZ_symm_X:poly4EquivPolyZ.symm Polynomial.X=MvPolynomial.X 3:=by
 simp[poly4EquivPolyZ]
lemma emb34_coeff_poly4EquivPolyZ(f:Poly4)(r:ℕ):
  emb34 ((poly4EquivPolyZ f).coeff r)=zCoeff r f:=by
 have h1:f= ∑j∈(poly4EquivPolyZ f).support,emb34 ((poly4EquivPolyZ f).coeff j)*(MvPolynomial.X 3)^j:=by
  have hs:=(poly4EquivPolyZ f).as_sum_support_C_mul_X_pow
  have h2:=congrArg poly4EquivPolyZ.symm hs
  simp only[AlgEquiv.symm_apply_apply,map_sum,map_mul,map_pow,poly4EquivPolyZ_symm_C,
   poly4EquivPolyZ_symm_X] at h2
  exact h2
 ext m
 rw[coeff_zCoeff]
 by_cases hm3:m 3=0
 · rw[ite_eq_left hm3]
   conv_rhs=>rw[h1]
   rw[MvPolynomial.coeff_sum]
   have hterm:∀j∈(poly4EquivPolyZ f).support,
     (emb34 ((poly4EquivPolyZ f).coeff j)*(MvPolynomial.X 3)^j).coeff (m+Finsupp.single (3:Fin 4) r) =
     if j=r then (emb34 ((poly4EquivPolyZ f).coeff j)).coeff m else 0:=by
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
        have hc0:(emb34 ((poly4EquivPolyZ f).coeff j)).coeff
          (m+Finsupp.single (3:Fin 4) r-Finsupp.single (3:Fin 4) j)=0:=by
         by_contra hc
         exact hnz (isZFree_emb34 _ _ (MvPolynomial.mem_support_iff.mpr hc))
        rw[hc0,zero_mul]
      · rfl
   rw[Finset.sum_congr rfl hterm]
   by_cases hr:r∈(poly4EquivPolyZ f).support
   · rw[Finset.sum_eq_single r (fun j _ hjr=>ite_eq_right hjr) (fun h=>(h hr).elim),ite_eq_left rfl]
   · rw[Finset.sum_eq_zero (fun j hj=>ite_eq_right (fun h:j=r=>hr (h ▸ hj))),
      Polynomial.notMem_support_iff.mp hr,map_zero]
     simp
 · rw[ite_eq_right hm3]
   by_contra hc
   exact hm3 (isZFree_emb34 _ _ (MvPolynomial.mem_support_iff.mpr hc))
def hasseZ4(r:ℕ):Poly4 →ₗ[BaseField] Poly4:=
 poly4EquivPolyZ.symm.toLinearMap.comp
  (((Polynomial.hasseDeriv r).restrictScalars BaseField).comp poly4EquivPolyZ.toLinearMap)
lemma hasseZ4_zero(f:Poly4):hasseZ4 0 f=f:=by
 simp[hasseZ4]
lemma zCoeff_hasseZ4(r i:ℕ)(f:Poly4):
  zCoeff i (hasseZ4 r f)=(((i+r).choose r:ℕ):BaseField)•zCoeff (i+r) f:=by
 rw[←emb34_coeff_poly4EquivPolyZ, ←emb34_coeff_poly4EquivPolyZ]
 simp only[hasseZ4,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,LinearMap.coe_restrictScalars,
  AlgEquiv.apply_symm_apply,Polynomial.hasseDeriv_coeff,map_mul,map_natCast,Algebra.smul_def]
lemma coeff_hasseZ4(r:ℕ)(f:Poly4)(m:Fin 4 →₀ ℕ):
  (hasseZ4 r f).coeff m=(((m 3+r).choose r:ℕ):BaseField)*f.coeff (m+Finsupp.single (3:Fin 4) r):=by
 have h1:=congrArg (fun g:Poly4=>g.coeff (m-Finsupp.single (3:Fin 4) (m 3))) (zCoeff_hasseZ4 r (m 3) f)
 rw[MvPolynomial.coeff_smul,coeff_zCoeff_self,coeff_zCoeff] at h1
 have hm0:(m-Finsupp.single (3:Fin 4) (m 3)) 3=0:=by simp
 rw[ite_eq_left hm0] at h1
 have hm_eq2:m-Finsupp.single (3:Fin 4) (m 3)+Finsupp.single (3:Fin 4) (m 3+r) =
   m+Finsupp.single (3:Fin 4) r:=by
  ext i;by_cases hi:i=3<;>simp[hi]
 rw[hm_eq2] at h1
 simpa[smul_eq_mul] using h1
def hasseZ5(r:ℕ)(H:Poly5):Poly5:=
 ∑j∈H.support,Polynomial.monomial j (hasseZ4 r (H.coeff j))
lemma coeff_hasseZ5(r:ℕ)(H:Poly5)(j:ℕ):
  (hasseZ5 r H).coeff j=hasseZ4 r (H.coeff j):=by
 unfold hasseZ5
 rw[Polynomial.finsetSum_coeff]
 have hterm:∀k∈H.support,(Polynomial.monomial k (hasseZ4 r (H.coeff k))).coeff j =
   if k=j then hasseZ4 r (H.coeff k) else 0:=fun k _=>Polynomial.coeff_monomial_apply
 rw[Finset.sum_congr rfl hterm]
 by_cases hj:j∈H.support
 · rw[Finset.sum_eq_single j (fun k _ hkj=>ite_eq_right hkj) (fun h=>(h hj).elim),ite_eq_left rfl]
 · rw[Finset.sum_eq_zero (fun k hk=>ite_eq_right (fun h:k=j=>hj (h ▸ hk)))]
   rw[Polynomial.notMem_support_iff.mp hj,map_zero]
lemma hasseZ5_add(r:ℕ)(H1 H2:Poly5):
  hasseZ5 r (H1+H2)=hasseZ5 r H1+hasseZ5 r H2:=by
 apply Polynomial.ext_iff.mpr;intro j;simp[coeff_hasseZ5]
def seedToPoly5:SeedPoly →+* Poly5:=
 MvPolynomial.eval₂Hom
  (Polynomial.C.comp (MvPolynomial.C.comp ((algebraMap (Polynomial L) BaseField).comp Polynomial.C)))
  ![Polynomial.C (MvPolynomial.X 3),Polynomial.X]
def polySeedToPoly5:Polynomial SeedPoly →+* Poly5:=
 Polynomial.eval₂RingHom seedToPoly5
  (Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
def sourceToPoly5:Source2 →+* Poly5:=
 MvPolynomial.eval₂Hom polySeedToPoly5
  ![Polynomial.C (MvPolynomial.X 0),Polynomial.C (MvPolynomial.X 1),Polynomial.C (MvPolynomial.X 2)]
lemma zCoeff_coeff_sourceToPoly5(P:Source2)(i j:ℕ):
  zCoeff i ((sourceToPoly5 P).coeff j)=embedL4 (zvCoeff4 P i j):=by
 classical
 ext m
 rw[coeff_zCoeff]
 by_cases hm3:m 3=0
 · rw[ite_eq_left hm3]
   have hsrc:sourceToPoly5 P =
     ∑e∈P.support, ∑a∈(P.coeff e).support, ∑u∈((P.coeff e).coeff a).support,
      Polynomial.monomial (u 1)
       (MvPolynomial.monomial (Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1) +
        Finsupp.single 2 (e 2)+Finsupp.single 3 (u 0))
        (algebraMap (Polynomial L) BaseField
         (Polynomial.monomial a ((((P.coeff e).coeff a).coeff u))))):=by
    conv_lhs=>rw[P.as_sum,map_sum]
    refine Finset.sum_congr rfl fun e _=> ?_
    rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
     (fun _ _=>pow_zero _),Fin.prod_univ_three]
    simp only[sourceToPoly5,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,map_mul,map_pow]
    conv_lhs=>rw[(P.coeff e).as_sum_support_C_mul_X_pow]
    rw[map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _=> ?_
    rw[map_mul,map_pow,polySeedToPoly5,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
    conv_lhs=>rw[((P.coeff e).coeff a).as_sum]
    rw[map_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _=> ?_
    rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
     (fun _ _=>pow_zero _),Fin.prod_univ_two]
    simp only[seedToPoly5,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.comp_apply,
     Matrix.cons_val_zero,Matrix.cons_val_one,map_mul,map_pow]
    rw[←Polynomial.C_pow, ←Polynomial.C_pow, ←Polynomial.C_pow, ←Polynomial.C_pow, ←Polynomial.C_pow,
     ←Polynomial.C_mul, ←Polynomial.C_mul]
    have hre:∀(p1 p2 p3 p4 q:Poly5),p1*(p2*q)*p3*p4=(p1*p2*p3*p4)*q:=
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
   let e0:Fin 3 →₀ ℕ:=Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)
   let u0:Fin 2 →₀ ℕ:=Finsupp.single 0 i+Finsupp.single 1 j
   have hlhs: ∑e∈P.support,
      ((∑a∈(P.coeff e).support, ∑u∈((P.coeff e).coeff a).support,
       Polynomial.monomial (u 1)
        (MvPolynomial.monomial (Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1) +
         Finsupp.single 2 (e 2)+Finsupp.single 3 (u 0))
         (algebraMap (Polynomial L) BaseField
          (Polynomial.monomial a ((((P.coeff e).coeff a).coeff u)))))).coeff j).coeff
       (m+Finsupp.single (3:Fin 4) i) =
     ∑e∈P.support, ∑a∈(P.coeff e).support,
      if e=e0 then algebraMap (Polynomial L) BaseField (Polynomial.monomial a (((P.coeff e).coeff a).coeff u0))
      else 0:=by
    refine Finset.sum_congr rfl fun e _=> ?_
    rw[Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun a _=> ?_
    rw[Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
    have hinner:∀u∈((P.coeff e).coeff a).support,
      ((Polynomial.monomial (u 1)
       (MvPolynomial.monomial (Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1) +
        Finsupp.single 2 (e 2)+Finsupp.single 3 (u 0))
        (algebraMap (Polynomial L) BaseField
         (Polynomial.monomial a (((P.coeff e).coeff a).coeff u))))).coeff j).coeff
       (m+Finsupp.single (3:Fin 4) i) =
      if u=u0∧e=e0 then
       algebraMap (Polynomial L) BaseField (Polynomial.monomial a (((P.coeff e).coeff a).coeff u))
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
           by ext t;fin_cases t<;>simp[e0,Koala7000.Plucker.jetMon3,h0,h1,h2]⟩
        · rintro ⟨rfl,rfl⟩
          ext t;fin_cases t<;>simp[e0,u0,Koala7000.Plucker.jetMon3,hm3]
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
   unfold zvCoeff4
   rw[map_sum,MvPolynomial.coeff_sum]
   refine Finset.sum_congr rfl fun e _=> ?_
   rw[map_sum,MvPolynomial.coeff_sum]
   refine Finset.sum_congr rfl fun a _=> ?_
   rw[show Finsupp.single (0:Fin 2) i+Finsupp.single 1 j=u0 from rfl,embedL4_monomial]
   simp only[Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq,ite_true,ite_false,add_zero,zero_add]
   rw[MvPolynomial.coeff_monomial]
   have hiff:(Finsupp.single (0:Fin 4) (e 0)+Finsupp.single 1 (e 1)+Finsupp.single 2 (e 2)=m)↔e=e0:=by
    constructor
    · intro heq;ext t;fin_cases t
      · simpa[e0,Koala7000.Plucker.jetMon3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 0) heq
      · simpa[e0,Koala7000.Plucker.jetMon3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 1) heq
      · simpa[e0,Koala7000.Plucker.jetMon3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 2) heq
    · rintro rfl;ext t;fin_cases t<;>simp[e0,Koala7000.Plucker.jetMon3,hm3]
   by_cases he:e=e0
   · rw[ite_eq_left he,ite_eq_left (hiff.mpr he)]
   · rw[ite_eq_right he,ite_eq_right (mt hiff.mp he)]
 · rw[ite_eq_right hm3]
   by_contra hc
   exact hm3 (isZFree_embedL4 _ m (MvPolynomial.mem_support_iff.mpr (Ne.symm hc)))
lemma embedL4_injective:Function.Injective embedL4:=by
 classical
 intro f g hfg
 have hsub:embedL4 (f-g)=0:=by rw[map_sub,hfg,sub_self]
 suffices h0:∀q:MvPolynomial (Fin 4) L,embedL4 q=0→ q=0 from sub_eq_zero.mp (h0 _ hsub)
 intro q hq
 by_contra hne
 obtain⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr hne
 let m3:Fin 4 →₀ ℕ:=Finsupp.single (0:Fin 4) (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2)
 have hc0:(embedL4 q).coeff m3=0:=by rw[hq];simp
 let pX:Polynomial L:=
  ∑w∈q.support.filter (fun w=>w 0=m 0∧w 1=m 1∧w 2=m 2),
   Polynomial.monomial (w 3) (q.coeff w)
 have hceq:(embedL4 q).coeff m3=algebraMap (Polynomial L) BaseField pX:=by
  conv_lhs=>rw[q.as_sum,map_sum,MvPolynomial.coeff_sum]
  rw[map_sum, ←Finset.sum_subset (Finset.filter_subset (fun w:Fin 4 →₀ ℕ=>w 0=m 0∧w 1=m 1∧w 2=m 2) q.support)]
  · refine Finset.sum_congr rfl fun w hw=> ?_
    obtain⟨_,hw0,hw1,hw2⟩:=Finset.mem_filter.mp hw
    rw[embedL4_monomial,show Finsupp.single (0:Fin 4) (w 0)+Finsupp.single 1 (w 1)+Finsupp.single 2 (w 2)=m3 by
     simp[m3,hw0,hw1,hw2],MvPolynomial.coeff_monomial,ite_eq_left rfl]
  · intro w hw hnf
    have hnot:¬ (w 0=m 0∧w 1=m 1∧w 2=m 2):=fun h=>hnf (Finset.mem_filter.mpr ⟨hw,h⟩)
    have hne':Finsupp.single (0:Fin 4) (w 0)+Finsupp.single 1 (w 1)+Finsupp.single 2 (w 2)≠m3:=fun h=>
     hnot ⟨by simpa[m3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 0) h,
      by simpa[m3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 1) h,
      by simpa[m3] using congrArg (fun s:Fin 4 →₀ ℕ=>s 2) h⟩
    rw[embedL4_monomial,MvPolynomial.coeff_monomial,ite_eq_right hne']
 rw[hceq] at hc0
 have hp0:pX=0:=(map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp hc0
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
lemma sourceToPoly5_caps{D w t u A B:ℕ}{P:Source2}
  (hP:P∈Koala7000.TriNodeRank.TriRectAmbient D w t u A B):
  (sourceToPoly5 P).natDegree≤B∧ ∀j,HasCap4 ((sourceToPoly5 P).coeff j) (cap4OfRow D w t u,A):=by
 have hzero:∀j i,(B<j∨A< i)→zCoeff i ((sourceToPoly5 P).coeff j)=0:=by
  intro j i hgt
  rw[zCoeff_coeff_sourceToPoly5]
  suffices hzv:zvCoeff4 P i j=0 by rw[hzv,map_zero]
  ext m;rw[coeff_zvCoeff4];simp only[coeffAt2]
  have h0:coeffAt2 P (Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)) (m 3) (Finsupp.single 0 i+Finsupp.single 1 j)=0:=by
   apply hP _ (m 3) _;rintro ⟨_,hA,hB⟩;simp at hA hB;omega
  simpa[coeffAt2] using h0
 constructor
 · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
   intro j hj
   rw[←sum_zCoeff_eq ((sourceToPoly5 P).coeff j)]
   refine Finset.sum_eq_zero fun i _=> ?_
   rw[hzero j i (Or.inl hj),zero_mul]
 · intro j m hm
   have hm_z:m-Finsupp.single (3:Fin 4) (m 3)∈(zCoeff (m 3) ((sourceToPoly5 P).coeff j)).support:=by
    rw[MvPolynomial.mem_support_iff,coeff_zCoeff_self]
    exact MvPolynomial.mem_support_iff.mp hm
   have hnz:zCoeff (m 3) ((sourceToPoly5 P).coeff j)≠0:=MvPolynomial.support_nonempty.mp ⟨_,hm_z⟩
   have hm3_le:m 3≤A:=by
    by_contra hgt;exact hnz (hzero j (m 3) (Or.inr (by omega)))
   rw[zCoeff_coeff_sourceToPoly5] at hm_z
   have hsupp_zv:∃a,coeffAt2 P (Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)) a
     (Finsupp.single (0:Fin 2) (m 3)+Finsupp.single 1 j)≠0:=by
    by_contra! hall
    apply MvPolynomial.mem_support_iff.mp hm_z
    conv_lhs=>rw[(zvCoeff4 P (m 3) j).as_sum,map_sum,MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun w _=> ?_
    rw[embedL4_monomial,MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have hw0:w 0=m 0:=by simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 0) heq
      have hw1:w 1=m 1:=by simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 1) heq
      have hw2:w 2=m 2:=by simpa using congrArg (fun s:Fin 4 →₀ ℕ=>s 2) heq
      rw[coeff_zvCoeff4,hw0,hw1,hw2,hall (w 3),Polynomial.monomial_zero_right,map_zero]
    · rfl
   obtain⟨a,ha⟩:=hsupp_zv
   by_contra hnot
   apply ha;apply hP _ a _
   rintro ⟨⟨hD,ht,hu,hw⟩,_⟩
   apply hnot
   simp only[Support4Cap,cap4OfRow,Set.mem_ofPred_eq]
   have hD':m 0+m 1+m 2≤D:=by simpa[Koala7000.Plucker.jetMon3] using hD
   have ht':m 1+m 2≤t:=by simpa[Koala7000.Plucker.jetMon3] using ht
   have hu':m 2≤u:=by simpa[Koala7000.Plucker.jetMon3] using hu
   have hw':m 1+2*m 2≤w:=by simpa[Koala7000.Plucker.jetMon3] using hw
   omega
lemma sourceToPoly5_hasseZ(r:ℕ)(P:Source2):
  sourceToPoly5 (sourceHasse2 0 r P)=hasseZ5 r (sourceToPoly5 P):=by
 apply Polynomial.ext_iff.mpr;intro j
 rw[coeff_hasseZ5]
 apply MvPolynomial.ext;intro m
 conv_lhs=>rw[←coeff_zCoeff_self]
 conv_rhs=>rw[←coeff_zCoeff_self]
 refine congrArg (fun q:Poly4=>q.coeff (m-Finsupp.single (3:Fin 4) (m 3))) ?_
 rw[zCoeff_coeff_sourceToPoly5,zCoeff_hasseZ4,zCoeff_coeff_sourceToPoly5]
 have hzv:zvCoeff4 (sourceHasse2 0 r P) (m 3) j =
   (((m 3+r).choose r:ℕ):L)•zvCoeff4 P (m 3+r) j:=by
  apply MvPolynomial.ext;intro w
  rw[MvPolynomial.coeff_smul,coeff_zvCoeff4,coeff_zvCoeff4,
   Koala6971.Order2.coeffAt2_sourceHasse2,Koala6971.Order2.seedCoeff_coeff_eq]
  have hadd:Finsupp.single (0:Fin 2) (m 3)+Finsupp.single 1 j+Finsupp.single 0 r =
    Finsupp.single 0 (m 3+r)+Finsupp.single 1 j:=by ext k;fin_cases k<;>simp
  have h0:(Finsupp.single (0:Fin 2) (m 3)+Finsupp.single (1:Fin 2) j:Fin 2 →₀ ℕ) 0=m 3:=by simp
  rw[h0,hadd,smul_eq_mul];rfl
 rw[hzv,show(((m 3+r).choose r:ℕ):L)•zvCoeff4 P (m 3+r) j =
   MvPolynomial.C (((m 3+r).choose r:ℕ):L)*zvCoeff4 P (m 3+r) j by simp[Algebra.smul_def],
  map_mul,embedL4,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,map_natCast,map_natCast,
  Algebra.smul_def]
 simp
lemma sourceToPoly5_hasseV(r:ℕ)(P:Source2):
  sourceToPoly5 (sourceHasse2 1 r P)=Polynomial.hasseDeriv r (sourceToPoly5 P):=by
 apply Polynomial.ext_iff.mpr;intro j
 rw[Polynomial.hasseDeriv_coeff]
 apply MvPolynomial.ext;intro m
 conv_lhs=>rw[←coeff_zCoeff_self]
 conv_rhs=>rw[←coeff_zCoeff_self]
 refine congrArg (fun q:Poly4=>q.coeff (m-Finsupp.single (3:Fin 4) (m 3))) ?_
 rw[show(((j+r).choose r:ℕ):Poly4)*(sourceToPoly5 P).coeff (j+r) =
   (((j+r).choose r:ℕ):BaseField)•(sourceToPoly5 P).coeff (j+r) by
  simp[Algebra.smul_def]]
 conv_rhs=>rw[←emb34_coeff_poly4EquivPolyZ,map_smul,Polynomial.coeff_smul,map_smul,emb34_coeff_poly4EquivPolyZ]
 rw[zCoeff_coeff_sourceToPoly5,zCoeff_coeff_sourceToPoly5]
 have hzv:zvCoeff4 (sourceHasse2 1 r P) (m 3) j =
   (((j+r).choose r:ℕ):L)•zvCoeff4 P (m 3) (j+r):=by
  apply MvPolynomial.ext;intro w
  rw[MvPolynomial.coeff_smul,coeff_zvCoeff4,coeff_zvCoeff4,
   Koala6971.Order2.coeffAt2_sourceHasse2,Koala6971.Order2.seedCoeff_coeff_eq]
  have hadd:Finsupp.single (0:Fin 2) (m 3)+Finsupp.single 1 j+Finsupp.single 1 r =
    Finsupp.single 0 (m 3)+Finsupp.single 1 (j+r):=by ext k;fin_cases k<;>simp
  have h1:(Finsupp.single (0:Fin 2) (m 3)+Finsupp.single (1:Fin 2) j:Fin 2 →₀ ℕ) 1=j:=by simp
  rw[h1,hadd,smul_eq_mul];rfl
 rw[hzv,show(((j+r).choose r:ℕ):L)•zvCoeff4 P (m 3) (j+r) =
   MvPolynomial.C (((j+r).choose r:ℕ):L)*zvCoeff4 P (m 3) (j+r) by simp[Algebra.smul_def],
  map_mul,embedL4,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,map_natCast,map_natCast,
  Algebra.smul_def]
 simp
lemma toPoly3Z_injective:Function.Injective toPoly3Z:=by
 let ι:Polynomial BaseField →+* RatZ:=algebraMap (Polynomial BaseField) RatZ
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial BaseField) RatZ
 let e4:Poly4 →+* MvPolynomial (Fin 3) (Polynomial BaseField):=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
   ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.C Polynomial.X]
 have he4_inj:Function.Injective e4:=by
  let inv:MvPolynomial (Fin 3) (Polynomial BaseField) →+* Poly4:=
   MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 3))
    ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
  have hcomp:∀x:Poly4,inv (e4 x)=x:=fun x=>by
   have hring:inv.comp e4=RingHom.id Poly4:=by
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
lemma toPoly3Z_aeval_X3(p:Polynomial BaseField):
  toPoly3Z (Polynomial.aeval (MvPolynomial.X (3:Fin 4)) p) =
   MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ p):=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>simp only[map_add,ha,hb]
 | monomial k a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
   MvPolynomial.algebraMap_eq,map_mul,map_pow,toPoly3Z,MvPolynomial.eval₂Hom_C,
   MvPolynomial.eval₂Hom_X',RingHom.comp_apply,map_mul,map_pow,
   MvPolynomial.C_mul,MvPolynomial.C_pow]
  rfl
lemma exists_clear_denom_toPoly3Z(g:Poly3Z):
  ∃(d:Polynomial BaseField) (f:Poly4),
   d≠0∧toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d)*g=toPoly3Z f:=by
 classical
 let ι:Polynomial BaseField →+* RatZ:=algebraMap (Polynomial BaseField) RatZ
 have hrat:∀q:RatZ, ∃(n d:Polynomial BaseField),d≠0∧ι d*q=ι n:=fun q=>by
  obtain⟨⟨n,d⟩,hq⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial BaseField)) q
  refine⟨n,d.1,mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
  rw[mul_comm];exact hq
 choose numOf denOf hden_ne hden_eq using fun m:Fin 3 →₀ ℕ=>hrat (g.coeff m)
 let d:Polynomial BaseField:= ∏m∈g.support,denOf m
 have hd_ne:d≠0:=Finset.prod_ne_zero_iff.mpr fun m _=>hden_ne m
 let f:Poly4:= ∑m∈g.support,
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
lemma mem_map_toPoly3Z_iff{C:Ideal Poly4}(hC:C.IsPrime)
  (hdomZ:∀f:Polynomial BaseField,f≠0→ Polynomial.aeval (MvPolynomial.X 3) f∉C)
  (f:Poly4):
  toPoly3Z f∈C.map toPoly3Z↔f∈C:=by
 constructor
 · intro hf
   have hclear:∀g∈C.map toPoly3Z, ∃(d:Polynomial BaseField) (c:Poly4),
     d≠0∧c∈C∧toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d)*g=toPoly3Z c:=by
    intro g hg
    rw[Ideal.map] at hg
    refine Submodule.span_induction (p:=fun g _=> ∃(d:Polynomial BaseField) (c:Poly4),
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
      obtain⟨dr,fr,hdr,hfr⟩:=exists_clear_denom_toPoly3Z r
      refine⟨dr*dx,fr*cx,mul_ne_zero hdr hdx,C.mul_mem_left _ hcx, ?_⟩
      rw[smul_eq_mul,map_mul,map_mul,map_mul, ←hfr, ←hx];ring
   obtain⟨d,c,hd,hc,heq⟩:=hclear _ hf
   rw[←map_mul] at heq
   have hmul:=toPoly3Z_injective heq
   exact(hC.mem_or_mem (hmul ▸ hc)).resolve_left (hdomZ d hd)
 · intro hf;exact Ideal.mem_map_of_mem toPoly3Z hf
lemma isPrime_map_toPoly3Z{C:Ideal Poly4}(hC:C.IsPrime)
  (hdomZ:∀f:Polynomial BaseField,f≠0→ Polynomial.aeval (MvPolynomial.X 3) f∉C):
  (C.map toPoly3Z).IsPrime:=by
 refine⟨fun htop=> ?_,fun {g1 g2} hmul=> ?_⟩
 · have h1:toPoly3Z 1∈C.map toPoly3Z:=by rw[htop];trivial
   exact hC.ne_top (Ideal.eq_top_of_isUnit_mem C ((mem_map_toPoly3Z_iff hC hdomZ 1).mp h1) isUnit_one)
 · obtain⟨d1,f1,hd1,hf1⟩:=exists_clear_denom_toPoly3Z g1
   obtain⟨d2,f2,hd2,hf2⟩:=exists_clear_denom_toPoly3Z g2
   have h12:toPoly3Z (f1*f2)∈C.map toPoly3Z:=by
    rw[map_mul, ←hf1, ←hf2]
    have:toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d1)*g1 *
      (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d2)*g2) =
      (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d1) *
       toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d2))*(g1*g2):=by ring
    rw[this];exact Ideal.mul_mem_left _ _ hmul
   have hunit:∀d:Polynomial BaseField,d≠0→IsUnit (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d)):=by
    intro d hd
    rw[toPoly3Z_aeval_X3]
    exact(isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mpr hd)).map MvPolynomial.C
   rcases hC.mem_or_mem ((mem_map_toPoly3Z_iff hC hdomZ (f1*f2)).mp h12) with hf1C | hf2C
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
lemma toPoly3Z_support_subset{c:Class4}{f:Poly4}(hf:HasCap4 f c):
  ∀m∈(toPoly3Z f).support,m∈Support4Cap3 c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2:=by
 intro m hm
 rw[MvPolynomial.mem_support_iff] at hm
 conv at hm=>rw[f.as_sum,map_sum,MvPolynomial.coeff_sum]
 obtain⟨m4,hm4,hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hm
 have hm4_cap:=hf m4 hm4
 have hmon:toPoly3Z (MvPolynomial.monomial m4 (f.coeff m4)) =
   MvPolynomial.monomial (Finsupp.single (0:Fin 3) (m4 0)+Finsupp.single 1 (m4 1)+Finsupp.single 2 (m4 2))
    (algebraMap (Polynomial BaseField) RatZ (Polynomial.monomial (m4 3) (f.coeff m4))):=by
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
   simp only[Support4Cap3,Set.mem_ofPred_eq,Finsupp.add_apply,Finsupp.single_apply,
    Fin.reduceEq,ite_true,ite_false,add_zero,zero_add]
   exact⟨hm4_cap.2.1,hm4_cap.2.2.1,hm4_cap.2.2.2.1,hm4_cap.2.2.2.2⟩
 · exact(hne rfl).elim
theorem isolatedCurve22J_of_minimalPrime{k:ℕ}{L0:Cap4}
  (hChL:Chamber4 L0)(hL_pos:1≤L0.1)(heps:1000*lamMode1 179108 k L0<129*p7000)
  {C:Ideal Poly4}(hC_prime:C.IsPrime)(hC_dim:DimLE4 C 1)
  (hdomZ:∀f:Polynomial BaseField,f≠0→ Polynomial.aeval (MvPolynomial.X 3) f∉C)
  (hdomY:∀f:Polynomial BaseField,f≠0→ Polynomial.aeval (MvPolynomial.X 0) f∉C)
  (hdegU:curveDeg4 C UClass4<(p7000:ℚ))
  {s0 s1 s2:Class4}(hs0:Chamber4 s0.1)(hs1:Chamber4 s1.1)(hs2:Chamber4 s2.1)
  (hsum1:s0.1.1+s1.1.1+s2.1.1≤L0.1+3)
  (hsum2:s0.1.2.1+s1.1.2.1+s2.1.2.1≤L0.2.1+2)
  (hsum3:s0.1.2.2.1+s1.1.2.2.1+s2.1.2.2.1≤L0.2.2.1+1)
  (hsum4:s0.1.2.2.2+s1.1.2.2.2+s2.1.2.2.2≤L0.2.2.2+3)
  {P0 P1 P2:Poly4}(hP0:HasCap4 P0 s0)(hP1:HasCap4 P1 s1)(hP2:HasCap4 P2 s2)
  (hmin:(Ideal.span {P0,P1,P2}).IsMinimalPrime C):
  IsolatedCurve22J_7014 179108 k L0 C:=by
 classical
 have hli_bound:∀{m:ℕ} (v:Fin m→ Poly3Z ⧸ C.map toPoly3Z),
   LinearIndependent RatZ v→(m:ℚ)≤curveDeg4 C UClass4:=by
  intro m v hv
  choose gOf hgOf using fun j:Fin m=>Ideal.Quotient.mk_surjective (v j)
  choose dOf fOf hd_ne hf_eq using fun j:Fin m=>exists_clear_denom_toPoly3Z (gOf j)
  apply finrank_le_curveDeg4_var 3 UClass4 chamber4_U hasCap4_X_3 hC_prime hC_dim fOf
  intro c hc
  have hsum_zero: ∑j:Fin m,(algebraMap (Polynomial BaseField) RatZ (c j*dOf j))•v j=0:=by
   have h1:toPoly3Z (∑j:Fin m,Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (c j)*fOf j)∈C.map toPoly3Z:=
    Ideal.mem_map_of_mem toPoly3Z hc
   rw[map_sum] at h1
   have h2:(∑j:Fin m,MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ (c j*dOf j))*gOf j)∈C.map toPoly3Z:=by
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
  have hcoeff0:=Fintype.linearIndependent_iff.mp hv (fun j=>algebraMap (Polynomial BaseField) RatZ (c j*dOf j)) hsum_zero
  intro j
  have hj:=(map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp (hcoeff0 j)
  exact(mul_eq_zero.mp hj).resolve_right (hd_ne j)
 let M3:=Poly3Z ⧸ C.map toPoly3Z
 let b:=Module.Basis.ofVectorSpace RatZ M3
 have hfin_idx:Finite (Module.Basis.ofVectorSpaceIndex RatZ M3):=by
  by_contra hinf
  haveI:Infinite (Module.Basis.ofVectorSpaceIndex RatZ M3):=not_finite_iff_infinite.mp hinf
  let emb:Fin p7000→Module.Basis.ofVectorSpaceIndex RatZ M3:=
   fun i=>Infinite.natEmbedding _ i.1
  have hemb_inj:Function.Injective emb:=fun i j hij=>
   Fin.ext ((Infinite.natEmbedding _).injective hij)
  have hli:LinearIndependent RatZ (b ∘ emb):=b.linearIndependent.comp emb hemb_inj
  have hle:=hli_bound (b ∘ emb) hli
  linarith
 haveI:Fintype (Module.Basis.ofVectorSpaceIndex RatZ M3):=Fintype.ofFinite _
 have hfin:Module.Finite RatZ M3:=Module.Finite.of_basis b
 have hfinrank_le:(Module.finrank RatZ M3:ℚ)≤curveDeg4 C UClass4:=by
  let eFin:Fin (Fintype.card (Module.Basis.ofVectorSpaceIndex RatZ M3)) ≃
    Module.Basis.ofVectorSpaceIndex RatZ M3:=(Fintype.equivFin _).symm
  have hli:LinearIndependent RatZ (b ∘ eFin):=b.linearIndependent.comp eFin eFin.injective
  have hcard:Module.finrank RatZ M3=Fintype.card (Module.Basis.ofVectorSpaceIndex RatZ M3):=
   Module.finrank_eq_card_basis b
  rw[hcard];exact hli_bound (b ∘ eFin) hli
 have hdeg_lt:Module.finrank RatZ M3<p7000:=by
  have:(Module.finrank RatZ M3:ℚ)<(p7000:ℚ):=hfinrank_le.trans_lt hdegU
  exact_mod_cast this
 have hprime3:(C.map toPoly3Z).IsPrime:=isPrime_map_toPoly3Z hC_prime hdomZ
 have hdeg_pos:1≤Module.finrank RatZ M3:=by
  haveI:Nontrivial M3:=Ideal.Quotient.nontrivial_iff.mpr hprime3.ne_top
  exact Module.finrank_pos
 have hisol:(Ideal.span {toPoly3Z P0,toPoly3Z P1,toPoly3Z P2}).IsMinimalPrime (C.map toPoly3Z):=by
  refine⟨⟨hprime3, ?_⟩,fun Q' hQ' hle=> ?_⟩
  · rw[Ideal.span_le]
    rintro x (rfl | rfl | rfl)
    · exact Ideal.mem_map_of_mem _ (hmin.le (Ideal.subset_span (by simp)))
    · exact Ideal.mem_map_of_mem _ (hmin.le (Ideal.subset_span (by simp)))
    · exact Ideal.mem_map_of_mem _ (hmin.le (Ideal.subset_span (by simp)))
  · let Q:Ideal Poly4:=Q'.comap toPoly3Z
    have hQ_prime:Q.IsPrime:=Ideal.IsPrime.comap toPoly3Z (hK:=hQ'.1)
    have hQ_ge:Ideal.span {P0,P1,P2}≤Q:=by
     rw[Ideal.span_le]
     rintro x (rfl | rfl | rfl)
     · exact hQ'.2 (Ideal.subset_span (by simp))
     · exact hQ'.2 (Ideal.subset_span (by simp))
     · exact hQ'.2 (Ideal.subset_span (by simp))
    have hQ_le:Q≤C:=fun f hf=>
     (mem_map_toPoly3Z_iff hC_prime hdomZ f).mp (hle hf)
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
end Koala7000.RevisedFloor
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7014.RevisedPair
open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal gradedIdeal_homogeneous diagonal_hilbert)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.RevisedJet22J (n7014 lamMode1 Kcost1 IsolatedCurve22J_7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4 zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray2 leCap4 leClass4 J4 M4 M4Z cap4Z I4 chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_ray2 chamber4_add chamber4_scale M4_diag M4_symm12 M4_symm23 M4_add_left M4_scale_left I4_symm01 I4_symm12 I4_symm23 I4_add_left I4_scale_left Support4Cap5 family4 family4_castSucc family4_last zero_mem_family4 CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_pow sumClass4 chamber4_sumClass4 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4 mixedDeg4_pointKer4 curveDeg4 mixedDeg4_curve_eq_curveDeg4 curveDeg4_add curveDeg4_zero curveDeg4_scale deg4Cap_eq_curveDeg4)
open Koala7000.Bezout3Cap (ext5 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7000.StaticDiff (n7000 b7000 mixedDeg4_comp_equiv dimLE4_iff_hilbert_le natDegree_ext5_principalCut one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ zCoeff)
open Koala7000.RevisedFloor (Poly3 Poly5 emb34 hasseZ4 hasseZ5 isolatedCurve22J_of_minimalPrime)
open scoped Polynomial BigOperators Pointwise
noncomputable local instance:CommRing Poly4:=inferInstance
noncomputable section
private lemma finrank_restrictSupport_mono_mod_X4'(I:Ideal Poly4){S T:Set Exponent}
  [Finite S][Finite T](hsub:∀m∈S,m 4=0→m∈T):
  Module.finrank GeoField
   ((MvPolynomial.restrictSupport GeoField S).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) ≤
  Module.finrank GeoField
   ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap):=by
 have hfinT:Module.Finite GeoField (MvPolynomial.restrictSupport GeoField T):=
  Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField T)
 haveI:Module.Finite GeoField
   ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap):=
  Module.Finite.map _ _
 refine Submodule.finrank_mono ?_
 rintro _ ⟨p,hp,rfl⟩
 let q:GeoJets5:= ∑m∈p.support.filter (fun m=>m 4=0),MvPolynomial.monomial m (p.coeff m)
 refine⟨q, ?_, ?_⟩
 · rw[SetLike.mem_coe,MvPolynomial.mem_restrictSupport_iff]
   intro m hm
   have hsup:q.support⊆p.support.filter (fun m=>m 4=0):=by
    intro k hk
    rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_sum] at hk
    obtain⟨k',hk',hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hk
    rw[MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · exact heq ▸ hk'
    · exact(hne rfl).elim
   have hms:=Finset.mem_filter.mp (hsup hm)
   exact hsub m (((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp)) hms.1) hms.2
 · change Ideal.Quotient.mk (ext5 I) q=Ideal.Quotient.mk (ext5 I) p
   symm
   rw[←sub_eq_zero, ←map_sub,Ideal.Quotient.eq_zero_iff_mem,Koala7000.Bezout3Cap.mem_ext5_iff,map_sub]
   have hpq:Koala7000.Bezout3Cap.proj54 p=Koala7000.Bezout3Cap.proj54 q:=by
    conv_lhs=>rw[←p.support_sum_monomial_coeff]
    rw[map_sum,map_sum, ←Finset.sum_filter_add_sum_filter_not p.support (fun m=>m 4=0)]
    have hzero: ∑m∈p.support.filter (fun m=> ¬m 4=0),
      Koala7000.Bezout3Cap.proj54 (MvPolynomial.monomial m (p.coeff m))=0:=
     Finset.sum_eq_zero fun m hm=>by
      have hm4:m 4≠0:=(Finset.mem_filter.mp hm).2
      rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod,map_prod]
      have h4mem:(4:Fin 5)∈m.support:=Finsupp.mem_support_iff.mpr hm4
      rw[←Finset.mul_prod_erase _ _ h4mem,map_pow,Koala7000.Bezout3Cap.proj54_X_last,
       zero_pow hm4,zero_mul,mul_zero]
    rw[hzero,add_zero]
   rw[hpq,sub_self];exact Submodule.zero_mem _
private lemma m4_zero_of_mem_support4Cap5_add_last'{c:Class4}{k:ℕ}{m:Exponent}
  (hm:m∈Support4Cap5 c+k•Koala7000.Bezout3Cap.lastSlotSet)(hm4:m 4=0):
  m∈Support4Cap5 c:=by
 rcases hm with ⟨a,ha,b,hb,rfl⟩
 have hlast:∀(n:ℕ) {b:Exponent},b∈n•Koala7000.Bezout3Cap.lastSlotSet→ ∀i:Fin 4,b i.castSucc=0:=by
  intro n
  induction n with
  | zero=>intro b hb i;simp only[zero_smul,Set.mem_zero] at hb;subst hb;simp
  | succ n ih=>
   intro b hb i;rw[succ_nsmul] at hb
   rcases hb with ⟨x,hx,y,hy,rfl⟩
   rw[Finsupp.add_apply,ih hx i,zero_add]
   rcases hy with rfl | rfl
   · simp
   · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
 have hb4:b 4=0:=by rw[Finsupp.add_apply,ha.2.2.2.2.2,zero_add] at hm4;exact hm4
 have hb0:b=0:=by ext i;exact Fin.lastCases hb4 (fun j=>hlast k hb j) i
 simpa[hb0] using ha
private lemma quad_coeff2_le_of_eventually_le{a0 b0 c0 a1 b1 c1:ℚ}{N0:ℕ}
  (hle:∀N:ℕ,N0≤N→a0*(N:ℚ)^2+b0*N+c0≤a1*(N:ℚ)^2+b1*N+c1):
  a0≤a1:=by
 by_contra hgt;push Not at hgt
 have hdiff:0<a0-a1:=sub_pos.mpr hgt
 obtain⟨K,hK⟩:=exists_nat_gt ((|b1-b0| + |c1-c0| + 1)/(a0-a1))
 let N:ℕ:=max (max N0 K) 1
 have hN1:(1:ℚ)≤(N:ℚ):=by exact_mod_cast le_max_right (max N0 K) 1
 have hNK:(K:ℚ)≤(N:ℚ):=by exact_mod_cast (le_max_right N0 K).trans (le_max_left _ 1)
 have hN0:N0≤N:=(le_max_left N0 K).trans (le_max_left _ 1)
 have h1:=hle N hN0
 have hmul: |b1-b0| + |c1-c0| + 1<(a0-a1)*(N:ℚ):=by
  have:=(div_lt_iff₀ hdiff).mp (hK.trans_le hNK)
  linarith
 have hNsq:(a0-a1)*(N:ℚ)^2≥(a0-a1)*(N:ℚ)*(N:ℚ):=by linarith [sq (N:ℚ)]
 have hb:(b1-b0)*(N:ℚ)≤ |b1-b0| * (N:ℚ):=
  mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
 have hc:c1-c0≤ |c1-c0| * (N:ℚ):=
  (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hN1)
 nlinarith
private def grade5'(a0 a1 a2 a3 a4:ℕ):Grade:=
 Finsupp.equivFunOnFinite.symm ![a0,a1,a2,a3,a4]
@[simp] private lemma grade5'_0 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 0=a0:=rfl
@[simp] private lemma grade5'_1 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 1=a1:=rfl
@[simp] private lemma grade5'_2 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 2=a2:=rfl
@[simp] private lemma grade5'_3 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 3=a3:=rfl
@[simp] private lemma grade5'_4 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 4=a4:=rfl
@[simp] private lemma grade5'_cs0 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (0:Fin 4))=a0:=rfl
@[simp] private lemma grade5'_cs1 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (1:Fin 4))=a1:=rfl
@[simp] private lemma grade5'_cs2 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (2:Fin 4))=a2:=rfl
@[simp] private lemma grade5'_cs3 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (3:Fin 4))=a3:=rfl
private lemma finset_sum_mem_sum'{ι:Type*} [DecidableEq ι](s:Finset ι)
  {f:ι→Exponent}{S:ι→ Set Exponent}(h:∀i∈s,f i∈S i):
  (∑i∈s,f i)∈ ∑i∈s,S i:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih=>
  rw[Finset.sum_insert hi,Finset.sum_insert hi]
  exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
   (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
private lemma diagonalExponents_family4'(cs:Fin 4→ Class4)(hc:∀i,Chamber4 (cs i).1)
  (t:Grade):
  diagonalExponents (family4 cs) t =
   Support4Cap5 (scaleClass4 2 (sumClass4 cs (fun i=>t i.castSucc))) +
    (t (Fin.last 4))•Koala7000.Bezout3Cap.lastSlotSet:=by
 classical
 have hsum4:∀(s:Finset (Fin 4)),
   (∑i∈s,(t i.castSucc)•Support4Cap5 (scaleClass4 2 (cs i))) =
    Support4Cap5 (scaleClass4 2
     ((∑i∈s,t i.castSucc*(cs i).1.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.2.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.2.2),
      ∑i∈s,t i.castSucc*(cs i).2)):=by
  intro s
  induction s using Finset.induction_on with
  | empty=>
   simp only[Finset.sum_empty]
   simpa[scaleClass4,scaleCap4,zeroClass4,zeroCap4] using Koala7014.Bezout4Cap.support4Cap5_zero.symm
  | insert i s hi ih=>
   rw[Finset.sum_insert hi,ih,Koala7014.Bezout4Cap.support4Cap5_nsmul (chamber4_scale (hc i) 2)]
   have hch1:Chamber4 (scaleClass4 (t i.castSucc) (scaleClass4 2 (cs i))).1:=
    chamber4_scale (chamber4_scale (hc i) 2) _
   have hch2:Chamber4 (scaleClass4 2
     ((∑j∈s,t j.castSucc*(cs j).1.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.2),
      ∑j∈s,t j.castSucc*(cs j).2)).1:=by
    apply chamber4_scale
    refine⟨Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hc j).1,
     Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hc j).2.1, ?_, ?_⟩
    · refine max_le (Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc j).2.2.1)) ?_
      rw[Finset.mul_sum]
      refine Finset.sum_le_sum fun j _=> ?_
      calc 2*(t j.castSucc*(cs j).1.2.2.1)=t j.castSucc*(2*(cs j).1.2.2.1):=by ring
       _≤t j.castSucc*(cs j).1.2.2.2:=Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc j).2.2.1)
    · rw[←Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _=> ?_
      rw[←Nat.mul_add]
      exact Nat.mul_le_mul_left _ (hc j).2.2.2
   rw[Koala7014.Bezout4Cap.support4Cap5_add hch1 hch2]
   congr 1
   simp only[addClass4,addCap4,scaleClass4,scaleCap4,Finset.sum_insert hi]
   refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>ring
 have hdiag:diagonalExponents (family4 cs) t =
   ∑i:Fin 5,(t i)•family4 cs i:=by
  ext m
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hmem:∀i:Fin 5,(∑j:Fin (t i),u i j)∈(t i)•family4 cs i:=by
     intro i
     have hstep:∀(k:ℕ) (f:Fin k→Exponent),(∀j,f j∈family4 cs i) →
       (∑j:Fin k,f j)∈k•family4 cs i:=by
      intro k
      induction k with
      | zero=>intro f _;simp
      | succ k ih=>
       intro f hf
       rw[Fin.sum_univ_castSucc,succ_nsmul]
       exact Set.add_mem_add (ih _ fun j=>hf j.castSucc) (hf (Fin.last k))
     exact hstep (t i) (u i) (hu i)
    exact finset_sum_mem_sum' Finset.univ (fun i _=>hmem i)
  · intro hm
    have hex:∀(s:Finset (Fin 5)) {m:Exponent},m∈ ∑i∈s,(t i)•family4 cs i →
      ∃u:(i:Fin 5)→Fin (t i)→Exponent,
       (∀i∈s, ∀j,u i j∈family4 cs i)∧m= ∑i∈s, ∑j,u i j:=by
     intro s
     induction s using Finset.induction_on with
     | empty=>
      intro m hm;simp only[Finset.sum_empty,Set.mem_zero] at hm;subst hm
      exact⟨fun _ _=>0,fun _ h=>(Finset.notMem_empty _ h).elim,by simp⟩
     | insert i s hi ih=>
      intro m hm
      rw[Finset.sum_insert hi] at hm
      rcases hm with ⟨a,ha,b,hb,rfl⟩
      obtain⟨u,hu,rfl⟩:=ih hb
      have h1:∀(k:ℕ) {a:Exponent},a∈k•family4 cs i →
        ∃v:Fin k→Exponent,(∀j,v j∈family4 cs i)∧a= ∑j,v j:=by
       intro k
       induction k with
       | zero=>
        intro a ha;simp only[zero_smul,Set.mem_zero] at ha;subst ha
        exact⟨fun j=>j.elim0,fun j=>j.elim0,by simp⟩
       | succ k ihk=>
        intro a ha;rw[succ_nsmul] at ha
        rcases ha with ⟨a1,ha1,a2,ha2,rfl⟩
        obtain⟨v,hv,rfl⟩:=ihk ha1
        refine⟨Fin.snoc v a2,fun j=>Fin.lastCases (by simpa using ha2) (fun j'=>by simpa using hv j') j, ?_⟩
        rw[Fin.sum_univ_castSucc];simp
      obtain⟨v,hv,rfl⟩:=h1 (t i) ha
      refine⟨Function.update u i v, ?_, ?_⟩
      · intro k hk j
        rcases Finset.mem_insert.mp hk with rfl | hks
        · simp[hv j]
        · have hne:k≠i:=fun he=>hi (he ▸ hks)
          simp[Function.update_of_ne hne,hu k hks j]
      · rw[Finset.sum_insert hi,Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk=> ?_
        have hne:k≠i:=fun he=>hi (he ▸ hk)
        simp[Function.update_of_ne hne]
    obtain⟨u,hu,rfl⟩:=hex Finset.univ hm
    exact⟨u,fun i j=>hu i (Finset.mem_univ i) j,rfl⟩
 rw[hdiag,Fin.sum_univ_castSucc]
 have hcast:(∑i:Fin 4,(t i.castSucc)•family4 cs i.castSucc) =
   ∑i:Fin 4,(t i.castSucc)•Support4Cap5 (scaleClass4 2 (cs i)):=by
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[family4_castSucc]
 rw[hcast,hsum4 Finset.univ,family4_last]
 rfl
private lemma eval_quad_ray(P:MvPolynomial (Fin 5) ℚ)(hdeg:P.totalDegree≤2)
  (k c:ℕ):
  ∃b0 c0:ℚ, ∀N:ℕ,
   P.eval (fun i=>((grade5' N (k*N) c c c i:ℕ):ℚ)) =
    (P.coeff (Finsupp.single 0 2)+P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
     P.coeff (Finsupp.single 1 2)*(k:ℚ)^2)*(N:ℚ)^2+b0*(N:ℚ)+c0:=by
 let qN:Polynomial ℚ:=
  ∑α∈P.support,
   Polynomial.C (P.coeff α*(k:ℚ)^α 1*(c:ℚ)^(α 2+α 3+α 4)) *
    Polynomial.X^(α 0+α 1)
 have hqN_deg:qN.natDegree≤2:=by
  refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun α hα=> ?_)
  have hle:=(MvPolynomial.le_totalDegree hα).trans hdeg
  rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_five] at hle
  exact(Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
 have hqN_ev:∀N:ℕ,qN.eval (N:ℚ)=P.eval (fun i=>((grade5' N (k*N) c c c i:ℕ):ℚ)):=fun N=>by
  dsimp only[qN];rw[←Polynomial.coe_evalRingHom,map_sum,MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α _=> ?_
  simp only[Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X,Fin.prod_univ_five,
   grade5'_0,grade5'_1,grade5'_2,grade5'_3,grade5'_4,Nat.cast_mul]
  rw[mul_pow,pow_add,pow_add,pow_add];ring
 have hqN_c2:qN.coeff 2 =
   P.coeff (Finsupp.single 0 2)+P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
    P.coeff (Finsupp.single 1 2)*(k:ℚ)^2:=by
  dsimp only[qN];rw[Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  let e20:Fin 5 →₀ ℕ:=Finsupp.single 0 2
  let e11:Fin 5 →₀ ℕ:=Finsupp.single 0 1+Finsupp.single 1 1
  let e02:Fin 5 →₀ ℕ:=Finsupp.single 1 2
  have hsub:P.support.filter (fun α=>α 0+α 1=2)⊆({e20,e11,e02}:Finset (Fin 5 →₀ ℕ)):=by
   intro α hα
   obtain⟨hαs,h01⟩:=Finset.mem_filter.mp hα
   have hle:=(MvPolynomial.le_totalDegree hαs).trans hdeg
   rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_five] at hle
   have h2:α 2=0:=by omega
   have h3:α 3=0:=by omega
   have h4:α 4=0:=by omega
   have hcases:(α 0=2∧α 1=0)∨(α 0=1∧α 1=1)∨(α 0=0∧α 1=2):=by omega
   rcases hcases with ⟨ha0,ha1⟩ | ⟨ha0,ha1⟩ | ⟨ha0,ha1⟩
   · have hEq:α=e20:=by ext j;fin_cases j<;>simp[e20,ha0,ha1,h2,h3,h4]
     rw[hEq];exact Finset.mem_insert_self _ _
   · have hEq:α=e11:=by ext j;fin_cases j<;>simp[e11,ha0,ha1,h2,h3,h4]
     rw[hEq];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
   · have hEq:α=e02:=by ext j;fin_cases j<;>simp[e02,ha0,ha1,h2,h3,h4]
     rw[hEq];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hsplit: ∑α∈P.support,P.coeff α*(k:ℚ)^α 1*(c:ℚ)^(α 2+α 3+α 4) *
    (if 2=α 0+α 1 then (1:ℚ) else 0) =
    ∑α∈P.support.filter (fun α=>α 0+α 1=2),
     P.coeff α*(k:ℚ)^α 1*(c:ℚ)^(α 2+α 3+α 4):=by
   rw[Finset.sum_filter]
   refine Finset.sum_congr rfl fun α _=> ?_
   by_cases h:α 0+α 1=2
   · rw[ite_eq_left h.symm,ite_eq_left h,mul_one]
   · rw[ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero]
  rw[hsplit]
  rw[Finset.sum_subset hsub (fun α _ hnot=>by
   have h0:P.coeff α=0:=by
    by_contra hne
    have hmem:α∈P.support:=MvPolynomial.mem_support_iff.mpr hne
    have h01:α 0+α 1=2:=by
     rcases Finset.mem_insert.mp ‹_› with rfl | h'
     · simp[e20]
     · rcases Finset.mem_insert.mp h' with rfl | h''
       · simp[e11]
       · rw[Finset.mem_singleton.mp h''];simp[e02]
    exact hnot (Finset.mem_filter.mpr ⟨hmem,h01⟩)
   simp[h0])]
  have hne1:e20≠e11:=fun h=>by have:=congrArg (fun f:Fin 5 →₀ ℕ=>f 0) h;simp[e20,e11] at this
  have hne2:e20≠e02:=fun h=>by have:=congrArg (fun f:Fin 5 →₀ ℕ=>f 0) h;simp[e20,e02] at this
  have hne3:e11≠e02:=fun h=>by have:=congrArg (fun f:Fin 5 →₀ ℕ=>f 0) h;simp[e11,e02] at this
  rw[Finset.sum_insert (by simp[hne1,hne2]),Finset.sum_insert (by simp[hne3]),Finset.sum_singleton]
  simp only[e20,e11,e02,Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq, ↓reduceIte,
   add_zero,zero_add,pow_zero,pow_one,mul_one];ring
 refine⟨qN.coeff 1,qN.coeff 0,fun N=> ?_⟩
 rw[←hqN_ev N,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqN_deg),Finset.sum_range_succ,
  Finset.sum_range_succ,Finset.sum_range_one,hqN_c2]
 simp only[pow_zero,pow_one,mul_one];ring
theorem mixedDeg4_surf_indep{S:Ideal Poly4}(hdim:DimLE4 S 2)
  {c0 c1 p1 p2:Class4}(hc0:Chamber4 c0.1)(hc1:Chamber4 c1.1)
  (hp1:Chamber4 p1.1)(hp2:Chamber4 p2.1)
  (hcov:leClass4 unitClass4 (addClass4 p1 p2)):
  mixedDeg4 ![c0,c1,unitClass4,unitClass4] S {0,1} =
   mixedDeg4 ![p1,p2,c0,c1] S {2,3}:=by
 let e:Fin 4 ≃ Fin 4:=
  { toFun:= ![2,3,0,1]
    invFun:= ![2,3,0,1]
    left_inv:=fun i=>by fin_cases i<;>rfl
    right_inv:=fun i=>by fin_cases i<;>rfl }
 have hswap:mixedDeg4 ![p1,p2,c0,c1] S {2,3}=mixedDeg4 ![c0,c1,p1,p2] S {0,1}:=by
  have hcomp:(![p1,p2,c0,c1]:Fin 4→ Class4) ∘ e= ![c0,c1,p1,p2]:=by
   funext i;fin_cases i<;>rfl
  have himg:({2,3}:Finset (Fin 4)).map e.symm.toEmbedding={0,1}:=by decide
  have h:=mixedDeg4_comp_equiv e ![p1,p2,c0,c1] S {2,3}
  rw[hcomp,himg] at h;exact h.symm
 rw[hswap]
 let cs0:Fin 4→ Class4:= ![c0,c1,unitClass4,unitClass4]
 let cs1:Fin 4→ Class4:= ![c0,c1,p1,p2]
 have hch0:∀i,Chamber4 (cs0 i).1:=fun i=>by
  fin_cases i<;>first | exact hc0 | exact hc1 | exact chamber4_unit
 have hch1:∀i,Chamber4 (cs1 i).1:=fun i=>by
  fin_cases i<;>first | exact hc0 | exact hc1 | exact hp1 | exact hp2
 have hex_poly:∀(cs:Fin 4→ Class4),
   ∃(P:MvPolynomial (Fin 5) ℚ) (N0:ℕ),
    P.totalDegree≤2 ∧
    mixedDeg4 cs S {0,1}=P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)/4 ∧
    ∀t:Grade,(∀i,N0≤t i) →
     P.eval (fun i=>(t i:ℚ)) =
      (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs) t)).map
       (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap):ℚ):=fun cs=>by
  obtain⟨P,_,hp,_,_⟩:=K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
   (Low48BentCycle.Generator (family4 cs)) (Low48BentCycle.slot (family4 cs))
   (gradedIdeal (family4 cs) (ext5 S)) (gradedIdeal (family4 cs) (ext5 S))
   (gradedIdeal_homogeneous (family4 cs) (ext5 S))
   (gradedIdeal_homogeneous (family4 cs) (ext5 S)) le_rfl
  have hdiag (t:Grade) (_:∀j,0<t j) (n:ℕ):=
   diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t n
  have hP_deg:P.totalDegree≤2:=
   Low48BentCycle.gradedIdeal_degree_le (family4 cs) (ext5 S) hdim hp hdiag
  obtain⟨N0,hN0⟩:=hp
  have hmd_eq:mixedDeg4 cs S {0,1}=P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)/4:=by
   unfold mixedDeg4
   rw[Low48BentCycle.mixedDegree_eq (family4 cs) (ext5 S) _ ⟨N0,hN0⟩ hdiag]
   have hcard:(({0,1}:Finset (Fin 4)).image Fin.castSucc).card=2:=by decide
   have hsq:K1_13_6_2_4_1.squarefree (({0,1}:Finset (Fin 4)).image Fin.castSucc) =
     Finsupp.single 0 1+Finsupp.single 1 1:=by
    have himg:(({0,1}:Finset (Fin 4)).image Fin.castSucc)=({0,1}:Finset (Fin 5)):=by decide
    rw[himg,K1_13_6_2_4_1.squarefree,Finset.sum_pair (by decide)];rfl
   rw[hcard,hsq];norm_num
  refine⟨P,N0,hP_deg,hmd_eq,fun t ht=> ?_⟩
  rw[hN0 t ht]
  have h1:=diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t 1
  rw[one_smul] at h1
  have haff:=K1_13_6_2_4_1_2.quotient_image_finrank
   (MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1)
   (diagonalIdeal (family4 cs) (ext5 S) t) (ext5 S)
   (MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) t)) le_rfl (fun _ _ h=>h)
  have hzero_d:(0:Exponent)∈diagonalExponents (family4 cs) t:=
   ⟨fun _ _=>0,fun i _=>zero_mem_family4 cs i,by simp⟩
  have himg:=K1_13_6_2_4_1_2.affine_image (diagonalExponents (family4 cs) t) hzero_d 1
  rw[one_smul] at himg
  change (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot (family4 cs)) (gradedIdeal (family4 cs) (ext5 S)) t:ℚ)=_
  rw[h1]
  change (Module.finrank GeoField
   ((MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1).map
    (Ideal.Quotient.mkₐ GeoField (diagonalIdeal (family4 cs) (ext5 S) t)).toLinearMap):ℚ)=_
  rw[haff,himg]
 obtain⟨P0,N0,hdeg0,hmd0,hev0⟩:=hex_poly cs0
 obtain⟨P1,N1,hdeg1,hmd1,hev1⟩:=hex_poly cs1
 let R:=addClass4 p1 p2
 let M:ℕ:=max (max R.1.1 (max R.1.2.2.2 R.2)) 1
 have hR_le:leClass4 R (scaleClass4 M unitClass4):=by
  have hchR:Chamber4 R.1:=chamber4_add hp1 hp2
  have h1:=hchR.1;have h2:=hchR.2.1;have h3:=hchR.2.2.1;have h4:=hchR.2.2.2
  simp only[leClass4,leCap4,scaleClass4,scaleCap4,unitClass4,unitCap4,M]
  omega
 let B0:ℕ:=max (max N0 N1) 1
 have hray_eq:∀k:ℕ,1≤k →
   P0.coeff (Finsupp.single 0 2)+P0.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
    P0.coeff (Finsupp.single 1 2)*(k:ℚ)^2 =
   P1.coeff (Finsupp.single 0 2)+P1.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
    P1.coeff (Finsupp.single 1 2)*(k:ℚ)^2:=fun k hk=>by
  apply le_antisymm
  · obtain⟨b0,d0,hq0⟩:=eval_quad_ray P0 hdeg0 k B0
    obtain⟨b1,d1,hq1⟩:=eval_quad_ray P1 hdeg1 k (2*B0)
    apply quad_coeff2_le_of_eventually_le (b0:=b0) (c0:=d0) (b1:=b1) (c1:=d1) (N0:=B0)
    intro N hN
    rw[←hq0 N, ←hq1 N]
    let t0:=grade5' N (k*N) B0 B0 B0
    let t1:=grade5' N (k*N) (2*B0) (2*B0) (2*B0)
    have hB0_N0:N0≤B0:=(le_max_left N0 N1).trans (le_max_left _ 1)
    have hB0_N1:N1≤B0:=(le_max_right N0 N1).trans (le_max_left _ 1)
    have ht0:∀i,N0≤t0 i:=fun i=>by
     fin_cases i
     · change N0≤N;omega
     · change N0≤k*N;nlinarith
     · change N0≤B0;omega
     · change N0≤B0;omega
     · change N0≤B0;omega
    have ht1:∀i,N1≤t1 i:=fun i=>by
     fin_cases i
     · change N1≤N;omega
     · change N1≤k*N;nlinarith
     · change N1≤2*B0;omega
     · change N1≤2*B0;omega
     · change N1≤2*B0;omega
    rw[hev0 t0 ht0,hev1 t1 ht1]
    exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4=>by
     rw[diagonalExponents_family4' cs0 hch0 t0] at hm
     rw[diagonalExponents_family4' cs1 hch1 t1]
     have hm0:=m4_zero_of_mem_support4Cap5_add_last' hm hm4
     have hle_sum:leClass4 (scaleClass4 2 (sumClass4 cs0 fun i=>t0 i.castSucc))
       (scaleClass4 2 (sumClass4 cs1 fun i=>t1 i.castSucc)):=by
      have h1:=hcov.1.1;have h2:=hcov.1.2.1;have h3:=hcov.1.2.2.1
      have h4:=hcov.1.2.2.2;have h5:=hcov.2
      simp only[addClass4,addCap4,unitClass4,unitCap4] at h1 h2 h3 h4 h5
      simp only[leClass4,leCap4,scaleClass4,scaleCap4,sumClass4,Fin.sum_univ_four,
       cs0,cs1,t0,t1,unitClass4,unitCap4,Matrix.cons_val_zero,Matrix.cons_val_one,
       Matrix.cons_val,grade5'_cs0,grade5'_cs1,grade5'_cs2,grade5'_cs3]
      refine⟨⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩,by nlinarith⟩
     simpa using Set.add_mem_add (Koala7014.Bezout4Cap.support4Cap5_mono hle_sum hm0)
      (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
  · obtain⟨b1,d1,hq1⟩:=eval_quad_ray P1 hdeg1 k B0
    obtain⟨b0,d0,hq0⟩:=eval_quad_ray P0 hdeg0 k (M*B0)
    apply quad_coeff2_le_of_eventually_le (b0:=b1) (c0:=d1) (b1:=b0) (c1:=d0) (N0:=B0)
    intro N hN
    rw[←hq1 N, ←hq0 N]
    let t1:=grade5' N (k*N) B0 B0 B0
    let t0:=grade5' N (k*N) (M*B0) (M*B0) (M*B0)
    have hM1:1≤M:=le_max_right _ 1
    have hB0_N0:N0≤B0:=(le_max_left N0 N1).trans (le_max_left _ 1)
    have hB0_N1:N1≤B0:=(le_max_right N0 N1).trans (le_max_left _ 1)
    have ht1:∀i,N1≤t1 i:=fun i=>by
     fin_cases i
     · change N1≤N;omega
     · change N1≤k*N;nlinarith
     · change N1≤B0;omega
     · change N1≤B0;omega
     · change N1≤B0;omega
    have ht0:∀i,N0≤t0 i:=fun i=>by
     fin_cases i
     · change N0≤N;omega
     · change N0≤k*N;nlinarith
     · change N0≤M*B0;nlinarith
     · change N0≤M*B0;nlinarith
     · change N0≤M*B0;nlinarith
    rw[hev1 t1 ht1,hev0 t0 ht0]
    exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4=>by
     rw[diagonalExponents_family4' cs1 hch1 t1] at hm
     rw[diagonalExponents_family4' cs0 hch0 t0]
     have hm0:=m4_zero_of_mem_support4Cap5_add_last' hm hm4
     have hle_sum:leClass4 (scaleClass4 2 (sumClass4 cs1 fun i=>t1 i.castSucc))
       (scaleClass4 2 (sumClass4 cs0 fun i=>t0 i.castSucc)):=by
      have h1:=hR_le.1.1;have h2:=hR_le.1.2.1;have h3:=hR_le.1.2.2.1
      have h4:=hR_le.1.2.2.2;have h5:=hR_le.2
      simp only[R,addClass4,addCap4,scaleClass4,scaleCap4,unitClass4,unitCap4] at h1 h2 h3 h4 h5
      simp only[leClass4,leCap4,scaleClass4,scaleCap4,sumClass4,Fin.sum_univ_four,
       cs0,cs1,t0,t1,unitClass4,unitCap4,Matrix.cons_val_zero,Matrix.cons_val_one,
       Matrix.cons_val,grade5'_cs0,grade5'_cs1,grade5'_cs2,grade5'_cs3]
      refine⟨⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩,by nlinarith⟩
     simpa using Set.add_mem_add (Koala7014.Bezout4Cap.support4Cap5_mono hle_sum hm0)
      (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
 have h1:=hray_eq 1 (by decide)
 have h2:=hray_eq 2 (by decide)
 have h3:=hray_eq 3 (by decide)
 rw[hmd0,hmd1]
 push_cast at h1 h2 h3
 linarith
private lemma lengthAt4_pow_ge{P1 P2:Poly4}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  {S:Ideal Poly4}(hmin:(Ideal.span {P1,P2}).IsMinimalPrime S)
  (w:ℕ)(h1:(w:ℕ∞)≤LengthAt4 (Ideal.span {P1,P2}) S hmin.isPrime):
  ∀N:ℕ,((N*w:ℕ):ℕ∞)≤LengthAt4 (Ideal.span {P1,P2^N}) S hmin.isPrime:=by
 have hP1_prime:(Ideal.span {P1}).IsPrime:=
  (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
 have hP2_not:P2∉Ideal.span {P1}:=fun h=>hndvd (Ideal.mem_span_singleton.mp h)
 intro N
 induction N with
 | zero=>simp
 | succ k ih=>
  have:=hmin.isPrime
  let A:=Localization.AtPrime S
  let f:Poly4 →+* A:=algebraMap Poly4 A
  have ha:∀x:Poly4,x*P2^k∈Ideal.span {P1,P2^(k+1)}↔x∈Ideal.span {P1,P2}:=fun x=>by
   constructor
   · intro hx
     rw[Ideal.mem_span_pair] at hx ⊢
     obtain⟨u,v,huv⟩:=hx
     have hmem1:(x-v*P2)*P2^k∈Ideal.span {P1}:=by
      rw[Ideal.mem_span_singleton]
      refine⟨u, ?_⟩
      rw[pow_succ'] at huv
      linear_combination -huv
     have hpow_not:P2^k∉Ideal.span {P1}:=fun hp=>hP2_not (hP1_prime.mem_of_pow_mem k hp)
     have hsub:x-v*P2∈Ideal.span {P1}:=(hP1_prime.mem_or_mem hmem1).resolve_right hpow_not
     obtain⟨w,hw⟩:=Ideal.mem_span_singleton.mp hsub
     exact⟨w,v,by linear_combination -hw⟩
   · intro hx
     rw[Ideal.mem_span_pair] at hx ⊢
     obtain⟨u,v,huv⟩:=hx
     refine⟨u*P2^k,v, ?_⟩
     rw[pow_succ']
     linear_combination huv*P2^k
  have hsup:Ideal.span {P1,P2^(k+1)}⊔Ideal.span {P2^k}=Ideal.span {P1,P2^k}:=by
   apply le_antisymm
   · refine sup_le ?_ ?_
     · rw[Ideal.span_le];rintro g (rfl | rfl)
       · exact Ideal.subset_span (by simp)
       · rw[pow_succ'];exact Ideal.mul_mem_left _ P2 (Ideal.subset_span (by simp))
     · rw[Ideal.span_singleton_le_iff_mem];exact Ideal.subset_span (by simp)
   · rw[Ideal.span_le];rintro g (rfl | rfl)
     · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
     · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hf:=K1_13_7_6_1.length_factor (K1_13_7_6_1.factor_localizes (S:=A) S.primeCompl ha)
  have hlen_eq:LengthAt4 (Ideal.span {P1,P2^(k+1)}) S hmin.isPrime =
    LengthAt4 (Ideal.span {P1,P2}) S hmin.isPrime +
    LengthAt4 (Ideal.span {P1,P2^k}) S hmin.isPrime:=by
   change Module.length A (A ⧸ (Ideal.span {P1,P2^(k+1)}).map f) =
    Module.length A (A ⧸ (Ideal.span {P1,P2}).map f) +
    Module.length A (A ⧸ (Ideal.span {P1,P2^k}).map f)
   rw[←hsup,Ideal.map_sup]
   rw[Ideal.map_span f {P2^k},Set.image_singleton]
   exact hf
  rw[hlen_eq,Nat.succ_mul,Nat.cast_add,add_comm]
  exact add_le_add h1 ih
lemma sum_surfs_weighted{x y E0 E1:Class4}
  (hx:Chamber4 x.1)(hy:Chamber4 y.1)(hE0:Chamber4 E0.1)(hE1:Chamber4 E1.1)
  {P1 P2:Poly4}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  (hP1_cap:HasCap4 P1 x)(hP2_cap:HasCap4 P2 y)
  (Surfs:Finset (Ideal Poly4))
  (hSurfs:∀S∈Surfs,(Ideal.span {P1,P2}).IsMinimalPrime S)
  (W:Ideal Poly4→ℕ)
  (hw:∀S, ∀hS:S∈Surfs,
   (W S:ℕ∞)≤LengthAt4 (Ideal.span {P1,P2}) S (hSurfs S hS).isPrime):
  ∑S∈Surfs,(W S:ℚ)*mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}≤(I4 x y E0 E1:ℚ):=by
 have hP1_prime:(Ideal.span {P1}).IsPrime:=
  (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
 have hP2_not:P2∉Ideal.span {P1}:=fun h=>hndvd (Ideal.mem_span_singleton.mp h)
 have hdim_P1:DimLE4 (Ideal.span {P1}) 3:=by
  have hr:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
  simpa using dimLE4_after_section hr dimLE4_bot

 have hstepN:∀N:ℕ,1≤N →
   (N:ℚ)*(∑S∈Surfs,(W S:ℚ)*mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}) ≤
    (N:ℚ)*(I4 x y E0 E1:ℚ)+(I4 x unitClass4 E0 E1:ℚ):=fun N hN=>by
  let yN:Class4:=addClass4 (scaleClass4 N y) unitClass4
  have hyN_ch:Chamber4 yN.1:=chamber4_add (chamber4_scale hy N) chamber4_unit
  have hcov_yN:leClass4 unitClass4 yN:=by
   simp only[yN,leClass4,leCap4,addClass4,addCap4,scaleClass4,scaleCap4,unitClass4,unitCap4];omega
  have hcov_xyN:leClass4 unitClass4 (addClass4 x yN):=by
   have h1:=hcov_yN.1.1;have h2:=hcov_yN.1.2.1;have h3:=hcov_yN.1.2.2.1
   have h4:=hcov_yN.1.2.2.2;have h5:=hcov_yN.2
   simp only[leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4] at h1 h2 h3 h4 h5 ⊢;omega
  let cs:Fin 4→ Class4:= ![x,yN,E0,E1]
  have hcov_cs:CoversCoords4 cs:=coversCoords4_of_unit (i:=1) hcov_yN
  have hch_cs:∀i,Chamber4 (cs i).1:=fun i=>by
   fin_cases i<;>first | exact hx | exact hyN_ch | exact hE0 | exact hE1
  have hP2N_not:P2^N∉Ideal.span {P1}:=fun hp=>hP2_not (hP1_prime.mem_of_pow_mem N hp)
  have hspan_eq:Ideal.span {P1,P2^N}=Ideal.span {P1}⊔Ideal.span {P2^N}:=by
   rw[Ideal.span_insert,sup_comm]
  have hdim_12N:DimLE4 (Ideal.span {P1,P2^N}) 2:=by
   rw[hspan_eq]
   have hr:IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2^N)):=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
   exact dimLE4_after_section hr hdim_P1
  have hmin_iff:∀Q:Ideal Poly4,Q.IsPrime →
    (Ideal.span {P1,P2^N}≤Q↔Ideal.span {P1,P2}≤Q):=fun Q hQ=>by
   simp only[Ideal.span_le,Set.subset_def,Set.mem_insert_iff,Set.mem_singleton_iff,forall_eq_or_imp,forall_eq]
   exact⟨fun ⟨h1,h2⟩=>⟨h1,hQ.mem_of_pow_mem N h2⟩,fun ⟨h1,h2⟩=>⟨h1,Q.pow_mem_of_mem h2 N (by omega)⟩⟩
  have hSurfsN:∀S∈Surfs,(Ideal.span {P1,P2^N}).IsMinimalPrime S:=fun S hS=>by
   have hm:=hSurfs S hS
   refine⟨⟨hm.isPrime,(hmin_iff S hm.isPrime).mpr hm.le⟩,fun Q ⟨hQp,hQle⟩ hQS=>
    hm.2 ⟨hQp,(hmin_iff Q hQp).mp hQle⟩ hQS⟩
  have hsum_eq:(N:ℚ)*(∑S∈Surfs,(W S:ℚ)*mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}) =
    ∑S∈Surfs,((N*W S:ℕ):ℚ)*mixedDeg4 cs S {2,3}:=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun S hS=> ?_
   rw[Nat.cast_mul,mul_assoc]
   congr 1
   congr 1
   exact mixedDeg4_surf_indep (dimLE4_of_le (hSurfsN S hS).le hdim_12N) hE0 hE1 hx hyN_ch hcov_xyN
  rw[hsum_eq]
  have hstep1:=cycleComparison4_poly4 hcov_cs (Ideal.span {P1,P2^N}) {2,3} (by simpa using hdim_12N)
   Surfs id (fun S=>N*W S) (Set.injOn_id _)
   (fun S hS=>⟨hSurfsN S hS,lengthAt4_pow_ge hP1_irr hndvd (hSurfs S hS) (W S) (hw S hS) N⟩)
  have hP2N_cap:HasCap4 (P2^N) yN:=by
   have hp:=hasCap4_pow hP2_cap N
   exact hasCap4_mono (by
    simp only[yN,leClass4,leCap4,addClass4,addCap4,scaleClass4,scaleCap4,unitClass4,unitCap4];omega) hp
  have hstep2:mixedDeg4 cs (Ideal.span {P1,P2^N}) {2,3}≤ mixedDeg4 cs (Ideal.span {P1}) {1,2,3}:=by
   rw[hspan_eq]
   have hr:IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2^N)):=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
   simpa[show insert (1:Fin 4) ({2,3}:Finset (Fin 4))={1,2,3} by decide] using
    properCut4_poly4 cs (Ideal.span {P1}) {2,3} 1 (by decide) (by simpa using hdim_P1) (P2^N) (by simpa[cs] using hP2N_cap) hr
  have hstep3:mixedDeg4 cs (Ideal.span {P1}) {1,2,3}≤ mixedDeg4 cs ⊥ {0,1,2,3}:=by
   have hr:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1):=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
   simpa[show insert (0:Fin 4) ({1,2,3}:Finset (Fin 4))={0,1,2,3} by decide] using
    properCut4_poly4 cs ⊥ {1,2,3} 0 (by decide) (by simpa using dimLE4_bot) P1 (by simpa[cs] using hP1_cap) hr
  have hbot:mixedDeg4 cs ⊥ {0,1,2,3}=(I4 x yN E0 E1:ℚ):=by
   simpa[cs,show({0,1,2,3}:Finset (Fin 4))=Finset.univ by decide] using mixedDeg4_bot_eq_I4 cs hch_cs
  have hI4_lin:(I4 x yN E0 E1:ℚ)=(N:ℚ)*(I4 x y E0 E1:ℚ)+(I4 x unitClass4 E0 E1:ℚ):=by
   have hZ:I4 x yN E0 E1=(N:ℤ)*I4 x y E0 E1+I4 x unitClass4 E0 E1:=by
    rw[I4_symm01 x yN,I4_add_left,I4_scale_left,I4_symm01 y x,I4_symm01 unitClass4 x]
   exact_mod_cast hZ
  dsimp only[id] at hstep1
  linarith [hstep1,hstep2,hstep3,hbot,hI4_lin]
 by_contra hgt;push Not at hgt
 set S_val:= ∑S∈Surfs,(W S:ℚ)*mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}
 set diff:=S_val-(I4 x y E0 E1:ℚ)
 have hdiff_pos:0<diff:=sub_pos.mpr hgt
 obtain⟨N0,hN0⟩:=exists_nat_gt ((I4 x unitClass4 E0 E1:ℚ)/diff)
 let N:=max N0 1
 have hN_pos:(0:ℚ)<(N:ℚ):=by exact_mod_cast le_max_right N0 1
 have hN_gt:(I4 x unitClass4 E0 E1:ℚ)/diff<(N:ℚ):=
  hN0.trans_le (by exact_mod_cast le_max_left N0 1)
 have hmul:(I4 x unitClass4 E0 E1:ℚ)<(N:ℚ)*diff:=by
  have:=(div_lt_iff₀ hdiff_pos).mp hN_gt;linarith
 have hbd:=hstepN N (le_max_right N0 1)
 dsimp only[S_val,diff] at hmul
 linarith
lemma sum_surfs_mixedDeg4_le_I4{x y E0 E1:Class4}
  (hx:Chamber4 x.1)(hy:Chamber4 y.1)(hE0:Chamber4 E0.1)(hE1:Chamber4 E1.1)
  {P1 P2:Poly4}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  (hP1_cap:HasCap4 P1 x)(hP2_cap:HasCap4 P2 y)
  (Surfs:Finset (Ideal Poly4))
  (hSurfs:∀S∈Surfs,(Ideal.span {P1,P2}).IsMinimalPrime S):
  ∑S∈Surfs,mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}≤(I4 x y E0 E1:ℚ):=by
 simpa using sum_surfs_weighted hx hy hE0 hE1 hP1_irr hndvd hP1_cap hP2_cap
  Surfs hSurfs (fun _=>1) (fun S hS=>by simpa using one_le_lengthAt4 (hSurfs S hS))
lemma minimalPrime_pair_dim2{P1 P2:Poly4}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  {S:Ideal Poly4}(hmin:(Ideal.span {P1,P2}).IsMinimalPrime S):
  DimLE4 S 2∧ ¬ DimLE4 S 1:=by
 have hP1_prime:(Ideal.span {P1}).IsPrime:=
  (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
 have hP2_not:P2∉Ideal.span {P1}:=fun h=>hndvd (Ideal.mem_span_singleton.mp h)
 have hdeg0:(MvPolynomial.affineHilbertPolynomial (ext5 (⊥ : Ideal Poly4))).natDegree=4:=by
  rw[Koala7000.StaticDiff.natDegree_affineHilbertPolynomial_ext5_eq,
   MvPolynomial.natDegree_affineHilbertPolynomial_bot]
  simp
 have hmin1:((⊥ : Ideal Poly4)⊔Ideal.span {P1}).IsMinimalPrime (Ideal.span {P1}):=by
  rw[bot_sup_eq]
  exact⟨⟨hP1_prime,le_rfl⟩,fun _ hQ _=>hQ.2⟩
 have hbot_prime:(⊥ : Ideal Poly4).IsPrime:=
  ⟨by simp,fun {a b} h=>by simpa using mul_eq_zero.mp (by simpa using h)⟩
 have hdeg1:=natDegree_ext5_principalCut hbot_prime
  (by simpa using hP1_irr.ne_zero:P1∉(⊥ : Ideal Poly4)) hmin1
 have hspan_eq:Ideal.span {P1,P2}=Ideal.span {P1}⊔Ideal.span {P2}:=by
  rw[Ideal.span_insert,sup_comm]
 rw[hspan_eq] at hmin
 have hdeg2:=natDegree_ext5_principalCut hP1_prime hP2_not hmin
 have hdegS:(MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree=2:=by omega
 rw[dimLE4_iff_hilbert_le hmin.isPrime.ne_top,dimLE4_iff_hilbert_le hmin.isPrime.ne_top]
 omega
lemma minimalPrime_surfCut_dim1{S C:Ideal Poly4}(hP:S.IsPrime)(hdim2:DimLE4 S 2)
  (hnd1:¬ DimLE4 S 1){D:Poly4}(hprop:D∉S)
  (hmin:(S⊔Ideal.span {D}).IsMinimalPrime C):
  DimLE4 C 1∧ ¬ DimLE4 C 0:=by
 have hdegS:(MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree=2:=by
  rw[dimLE4_iff_hilbert_le hP.ne_top] at hdim2 hnd1;omega
 have hdegC:=natDegree_ext5_principalCut hP hprop hmin
 rw[dimLE4_iff_hilbert_le hmin.isPrime.ne_top,dimLE4_iff_hilbert_le hmin.isPrime.ne_top]
 omega
end
end Koala7014.RevisedPair
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzEnvelope -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
variable(W:Window){C:Ideal Poly4}{D:ℕ}
def moving
  (hC:Witness C D)(Q:Finset Poly4):Finset (CurveK4 C hC):=
 ((Q).image (CurveK4.fromPoly4 C hC)).filter (· ≠ 0)
lemma moving_ne_zero
  (hC:Witness C D)(Q:Finset Poly4){x:CurveK4 C hC}
  (hx:x∈moving hC Q):x≠0:=
 (Finset.mem_filter.mp hx).2
lemma moving_nonempty
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  (moving hC Q).Nonempty:=by
 by_contra hemp
 rw[Finset.not_nonempty_iff_eq_empty] at hemp
 have hall0:∀p∈Q,CurveK4.fromPoly4 C hC p=0:=by
  intro p hp
  by_contra hne
  have hmem:CurveK4.fromPoly4 C hC p∈moving hC Q:=
   Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hne⟩
  rw[hemp] at hmem
  exact Finset.notMem_empty _ hmem
 have h1_mem:(1:Poly4)∈Submodule.span BaseField (Q:Set Poly4):=
  W.one_mem hdet
 have h1_zero:CurveK4.fromPoly4 C hC (1:Poly4)=0:=by
  refine Submodule.span_induction
   (p:=fun q _=>CurveK4.fromPoly4 C hC q=0) ?_ (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c q _ hq=>by
    rw[MvPolynomial.smul_eq_C_mul,map_mul,hq,mul_zero]) h1_mem
  intro q hq
  exact hall0 q (Finset.mem_coe.mp hq)
 rw[map_one] at h1_zero
 exact one_ne_zero h1_zero
lemma moving_pole
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  let S_fin:=moving hC Q
  let hne:(S_fin.image (toFX L (CurveK4 C hC))).Nonempty:=
   (moving_nonempty W hC hdet).image _
  mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
   (S_fin.image (toFX L (CurveK4 C hC))) hne=W.pole hC:=by
 dsimp only
 let S_fin:=moving hC Q
 have hneS:S_fin.Nonempty:=moving_nonempty W hC hdet
 let hne:(S_fin.image (toFX L (CurveK4 C hC))).Nonempty:=hneS.image _
 let:Algebra BaseField (FiberX L (CurveK4 C hC)):=
  ((algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))).comp baseFieldEquivRatFunc.toRingHom).toAlgebra
 let φ:Poly4 →ₐ[BaseField] FiberX L (CurveK4 C hC):=
  { toRingHom:=evalFX hC
    commutes':=fun r=>evalFX_C hC r }
 ext v
 have hv_const:∀c:BaseField,c≠0 →
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (algebraMap BaseField (FiberX L (CurveK4 C hC)) c)=1:=fun c hc=>by
  change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
   (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c))=1
  exact Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v
   ((map_ne_zero_iff baseFieldEquivRatFunc baseFieldEquivRatFunc.injective).mpr hc)
 have hsup_eq:=Koala7014.ShiftedBasis.sup_val_eq_of_span_eq
  (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) hv_const φ
  (A:=Q) (B:=W.terms) hdet
 let dL:ℤ:=mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
  (S_fin.image (toFX L (CurveK4 C hC))) hne v
 let dR:ℤ:=W.pole hC v
 have hLHS:(Q).sup
   (fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
   WithZero.exp dL:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    by_cases hp0:CurveK4.fromPoly4 C hC p=0
    · have hev0:evalFX hC p=0:=by
       change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC p)=0
       rw[hp0,map_zero]
      rw[hev0,map_zero];exact zero_le
    · have hmem:evalFX hC p∈S_fin.image (toFX L (CurveK4 C hC)):=
       Finset.mem_image.mpr ⟨CurveK4.fromPoly4 C hC p,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hp0⟩,rfl⟩
      have hev_ne:evalFX hC p≠0:=
       (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hp0
      rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne,
       WithZero.exp_le_exp]
      exact Finset.le_sup' (f:=fun y=> -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
       hmem
  · obtain⟨y,hy_mem,hy_eq⟩:=Finset.exists_mem_eq_sup' hne
     (fun y=> -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
    obtain⟨x,hx_S,rfl⟩:=Finset.mem_image.mp hy_mem
    have hx0:x≠0:=moving_ne_zero hC Q hx_S
    obtain⟨p,hp_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
    have hev_ne:evalFX hC p≠0:=
     (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hx0
    have hdL_eq:dL= -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p):=hy_eq
    rw[hdL_eq, ←Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne]
    exact Finset.le_sup (f:=fun q=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC q)) hp_poly
 have hRHS:((W.finite).toFinset.image
   (fun m=>MvPolynomial.monomial m (1:BaseField))).sup
   (fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
   WithZero.exp dR:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hp
    have hm_bz:=W.finite.mem_toFinset.mp hm
    exact monomial_mem_rrSpace_poleDivOfSet hC hm_bz v
  · by_cases hd0:dR=0
    · rw[hd0,WithZero.exp_zero]
      have h0_mem:MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField) ∈
        (W.finite).toFinset.image
         (fun m=>MvPolynomial.monomial m (1:BaseField)):=
       Finset.mem_image.mpr ⟨0,
         (W.finite.mem_toFinset.mpr W.zero),rfl⟩
      have h1:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField)))=1:=by
       have:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField))=1:=by simp
       rw[this,map_one]
      rw[←h1]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC p)) h0_mem
    · have hnn:0≤dR:=poleDivOfSet_nonneg hC _ v
      have hpos:0<(W.finite).toFinset.sup (fun m=>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
         (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
       dsimp only[dR] at hd0 hnn;rw[Window.pole,poleDivOfSet_apply] at hd0 hnn;omega
      have hneM:(W.finite).toFinset.Nonempty:=
       ⟨0,(W.finite).mem_toFinset.mpr (W.zero)⟩
      obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image
       (W.finite).toFinset
       (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hneM
      have hm_eq:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
        (W.finite).toFinset.sup (fun m'=>
         (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=
       le_antisymm
        (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
         (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
        (Finset.sup_le hmax)
      have hm_ne:evalFX hC (MvPolynomial.monomial m (1:BaseField))≠0:=fun h0=>by
       have hord0:Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v 0=0:=by simp[Place.ord]
       rw[h0,hord0] at hm_eq;simp at hm_eq;omega
      have hdR_eq:dR= -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)):=by
       dsimp only[dR];rw[Window.pole,poleDivOfSet_apply, ←hm_eq];omega
      have hm_bz:=(W.finite).mem_toFinset.mp hm_fin
      have hm_sh:m∈W.support:=hm_bz
      have hmem_img:MvPolynomial.monomial m (1:BaseField) ∈
        (W.finite).toFinset.image
         (fun m'=>MvPolynomial.monomial m' (1:BaseField)):=
       Finset.mem_image.mpr ⟨m,
        (W.finite).mem_toFinset.mpr hm_sh,rfl⟩
      rw[hdR_eq, ←Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hm_ne]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC p)) hmem_img
 have hexp_eq:WithZero.exp dL=WithZero.exp dR:=by
  rw[←hLHS, ←hRHS]
  exact hsup_eq
 exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma moving_spans_FX(hs:Spans C W.front)
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  Submodule.span (RatFunc (RatFunc L))
   (((moving hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC)))= ⊤ := by
 rw[eq_top_iff, ←W.spans_curve hC hs]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 have hm_sh:embed3 m∈W.support:=hm
 have hmem_span:MvPolynomial.monomial (embed3 m) (1:BaseField) ∈
   Submodule.span BaseField (Q:Set Poly4):=by
  unfold Window.generates at hdet
  rw[hdet]
  exact Submodule.subset_span (W.term_mem hm_sh)
 change evalFX hC (MvPolynomial.monomial (embed3 m) (1:BaseField))∈_
 refine Submodule.span_induction
  (p:=fun q _=>evalFX hC q∈Submodule.span (RatFunc (RatFunc L))
   (((moving hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC))))
  ?_ (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[map_add];exact Submodule.add_mem _ hx hy)
  (fun c q _ hq=>by
   rw[MvPolynomial.smul_eq_C_mul,map_mul,evalFX_C]
   let cRF:RatFunc (RatFunc L):=algebraMap (RatFunc L) (RatFunc (RatFunc L))
    (baseFieldEquivRatFunc c)
   have hsm:algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c) *
     evalFX hC q=cRF•evalFX hC q:=by
    rw[Algebra.smul_def]
    congr 1
   rw[hsm]
   exact Submodule.smul_mem _ cRF hq) hmem_span
 intro q hq
 by_cases hq0:CurveK4.fromPoly4 C hC q=0
 · change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC q)∈_
   rw[hq0,map_zero];exact Submodule.zero_mem _
 · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨CurveK4.fromPoly4 C hC q,
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq),hq0⟩,rfl⟩))
lemma moving_spans_FZ(hs:Spans C W.front)
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=moving hC Q
  Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))):Finset (FiberZ L (CurveK4 C hC))):
    Set (FiberZ L (CurveK4 C hC)))= ⊤ := by
 dsimp only
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=moving hC Q
 let eXZ:FiberX L (CurveK4 C hC) ≃+* FiberZ L (CurveK4 C hC):=RingEquiv.refl (CurveK4 C hC)
 rw[eq_top_iff]
 intro y _
 have hy_mem:eXZ.symm y∈Submodule.span (RatFunc (RatFunc L))
   (((moving hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC))):=by
  rw[moving_spans_FX W hs hC hdet];trivial
 have hmem:=Submodule.span_induction
  (p:=fun z _=>eXZ z∈Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))):Finset (FiberZ L (CurveK4 C hC))):
    Set (FiberZ L (CurveK4 C hC))))
  (fun z hz=>by
   obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
   exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add];exact Submodule.add_mem _ ha hb)
  (fun (r:RatFunc (RatFunc L)) z _ hz=>by
   let r':RatFunc (RatFunc L):=
    K0Field.equivRatFunc L (swapK0 L ((K0Field.equivRatFunc L).symm r))
   have hsmul:eXZ (r•z)=r'•eXZ z:=by
    let zK:CurveK4 C hC:=(toFX L (CurveK4 C hC)).symm z
    let r0:K0Field L:=(K0Field.equivRatFunc L).symm r
    have hr':(K0Field.equivRatFunc L).symm r'=swapK0 L r0:=AlgEquiv.symm_apply_apply _ _
    change algebraMap (K0Field L) (CurveK4 C hC) r0*zK =
     algebraMap (K0Field L) (CurveK4 C hC) (swapK0 L ((K0Field.equivRatFunc L).symm r'))*zK
    rw[hr',swapK0_swapK0]
   rw[hsmul]
   exact Submodule.smul_mem _ r' hz) hy_mem
 rwa[eXZ.apply_symm_apply] at hmem
lemma moving_Z_bound(hs:Spans C W.front)
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=moving hC Q
  let hneZ:(S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty:=
   (moving_nonempty W hC hdet).image _
  let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
   (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
  0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z ∧
  Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) ≤
   2*Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=by
 dsimp only
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=moving hC Q
 have hneS:(moving hC Q).Nonempty:=moving_nonempty W hC hdet
 let S_Z:Finset (FiberZ L (CurveK4 C hC)):=S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))
 have hneZ:S_Z.Nonempty:=hneS.image _
 let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_Z hneZ
 obtain⟨m₀,hm₀⟩:=hneS
 have hm₀_ne:m₀≠0:=moving_ne_zero hC Q hm₀
 let y₀:FiberZ L (CurveK4 C hC):=toFX L (SwapK L (CurveK4 C hC)) m₀
 have hy₀_mem:y₀∈S_Z:=Finset.mem_image_of_mem _ hm₀
 have hy₀_ne:y₀≠0:=
  (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
   (toFX L (SwapK L (CurveK4 C hC))).injective).mpr hm₀_ne
 have hS_Z_ne:∀y∈S_Z,y≠0:=fun y hy=>by
  obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hy
  exact(map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
   (toFX L (SwapK L (CurveK4 C hC))).injective).mpr (moving_ne_zero hC Q hm)
 let S_div:Finset (FiberZ L (CurveK4 C hC)):=S_Z.image (· / y₀)
 have h1_div:(1:FiberZ L (CurveK4 C hC))∈S_div:=
  Finset.mem_image.mpr ⟨y₀,hy₀_mem,div_self hy₀_ne⟩
 have hne_div:S_div.Nonempty:=⟨1,h1_div⟩
 let Δ_Z':=poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_div hne_div
 have hΔ_shift:Δ_Z+principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) y₀=Δ_Z':=by
  ext v
  dsimp only[Δ_Z,Δ_Z']
  rw[Finsupp.add_apply,mobileDivCurve_apply,principalDiv_apply _ _ hy₀_ne v,
   poleDivMobileCurve_apply]
  have hord_div:∀y∈S_Z,
    -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y/y₀) =
     -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y +
     Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y₀:=fun y hy=>by
   rw[Place.ord_div (RatFunc L) (FiberZ L (CurveK4 C hC)) v (hS_Z_ne y hy) hy₀_ne];ring
  apply le_antisymm
  · rw[←le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun y hy=> ?_
    have hmem:y/y₀∈S_div:=Finset.mem_image_of_mem _ hy
    have hle:=Finset.le_sup' (f:=fun u=>
     max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v u)) hmem
    have hmax:=le_max_right (0:ℤ)
     (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y/y₀))
    have hd:=hord_div y hy
    omega
  · refine Finset.sup'_le _ _ fun u hu=> ?_
    obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    rw[hord_div y hy]
    refine max_le ?_ ?_
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy₀_mem
      omega
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy
      omega
 have hdeg_eq:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z =
   Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z':=by
  have h:=congr_arg (Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))) hΔ_shift
  rw[Divisor.deg_add,deg_principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) hy₀_ne,
   add_zero] at h
  exact h
 have hΔ_Z'_nn:0≤Δ_Z':=fun v=>by
  dsimp only[Δ_Z'];rw[poleDivMobileCurve_apply]
  exact le_trans (le_max_left 0 _)
   (Finset.le_sup' (f:=fun m=>
    max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v m)) h1_div)
 have hdeg_nn:0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=by
  rw[hdeg_eq]
  have h:=Divisor.deg_mono (RatFunc L) (FiberZ L (CurveK4 C hC)) hΔ_Z'_nn
  rwa[Divisor.deg_zero] at h
 have hS_div_rr:(S_div:Set (FiberZ L (CurveK4 C hC))) ⊆
   (rrSpace (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z':Set (FiberZ L (CurveK4 C hC))):=by
  intro u hu v
  have hu_fin:u∈S_div:=Finset.mem_coe.mp hu
  by_cases hu0:u=0
  · rw[hu0,map_zero];exact bot_le
  · rw[Place.val_le_exp_iff (RatFunc L) (FiberZ L (CurveK4 C hC)) v hu0]
    dsimp only[Δ_Z'];rw[poleDivMobileCurve_apply]
    have hle:=Finset.le_sup' (f:=fun z=>
     max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v z)) hu_fin
    omega
 have hS_div_spans:Submodule.span (RatFunc (RatFunc L))
   (S_div:Set (FiberZ L (CurveK4 C hC)))= ⊤ := by
  rw[eq_top_iff]
  intro z _
  have hzy₀:z*y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_Z:Set (FiberZ L (CurveK4 C hC))):=by
   rw[moving_spans_FZ W hs hC hdet];trivial
  have hdiv_mem:(z*y₀)/y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_div:Set (FiberZ L (CurveK4 C hC))):=by
   refine Submodule.span_induction
    (p:=fun w _=>w/y₀∈Submodule.span (RatFunc (RatFunc L))
     (S_div:Set (FiberZ L (CurveK4 C hC))))
    (fun w hw=>Submodule.subset_span (Finset.mem_coe.mpr
     (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
    (by rw[zero_div];exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb=>by rw[add_div];exact Submodule.add_mem _ ha hb)
    (fun r w _ hw=>by
     rw[Algebra.smul_def,mul_div_assoc, ←Algebra.smul_def]
     exact Submodule.smul_mem _ r hw) hzy₀
  rwa[mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
 have htame_FZ:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (FiberZ L (CurveK4 C hC))<ringChar (RatFunc L):=by
  rw[FiberX.ringChar_ratFunc L]
  change ringChar L=0∨Module.finrank (K0Field L) (SwapK L (CurveK4 C hC))<ringChar L
  rw[(SwapK.finrank_eq L (CurveK4 C hC)).2]
  exact CurveK4.tame_K0 C hC
 have hG_le:=ConstFiber.different_deg_le_two_mul_deg_of_span_tame
  (RatFunc L) (FiberZ L (CurveK4 C hC)) htame_FZ hS_div_rr hS_div_spans
 rw[←hdeg_eq] at hG_le
 exact⟨hdeg_nn,hG_le⟩
end
end Quartz72.Census
end

/- QuartzStill -/
section
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)
open Quartz72.Curve (Model Family double_count_lt_seven_mul_7014)
variable(W:Window){C:Ideal Poly4}{D:ℕ}
theorem Window.weight_pos(hC:Witness C D):
  1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈W.support:=W.value
 have hle:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤W.pole hC:=fun v=>by
  rw[poleDivElem_apply hYk_ne v,Window.pole,poleDivOfSet_apply]
  have hm:=W.finite.mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:BaseField) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have hY_pole_pos:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk):=by
  by_contra hlt;push Not at hlt
  have hnn:0≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk:=fun v=>by
   rw[Finsupp.zero_apply,poleDivElem_apply hYk_ne v];omega
  have h0:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk=0:=by
   ext v
   by_contra hne
   have hne':poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v≠0:=by simpa using hne
   have hpos:1≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v:=by
    have:=hnn v;rw[Finsupp.zero_apply] at this;omega
   have hdeg_pos:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
     (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk):=by
    unfold Divisor.deg
    rw[Finsupp.sum]
    have hv_mem:v∈(poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk).support:=
     Finsupp.mem_support_iff.mpr hne'
    have hterm:1≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v *
      (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) v:ℤ):=
     one_le_mul_of_one_le_of_one_le hpos
      (by exact_mod_cast Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) v)
    have hsum_ge:=Finset.single_le_sum
     (f:=fun w=>poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk w *
      (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) w:ℤ))
     (fun w _=>mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
    linarith
   omega
  have hYk_rr0:Yk∈rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0:=fun v=>by
   have hv0:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v=0:=by rw[h0];rfl
   rw[poleDivElem_apply hYk_ne v] at hv0
   rw[Finsupp.zero_apply,
    Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hYk_ne 0]
   omega
  have hYk_alg:IsAlgebraic (RatFunc L) Yk:=by
   let A0:Subalgebra (RatFunc L) (FiberX L (CurveK4 C hC)):=
    { carrier:=
       (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0:Set (FiberX L (CurveK4 C hC)))
      add_mem':=(rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0).add_mem
      one_mem':=fun v=>by simp
      mul_mem':=fun hf hg=>by
       simpa using rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK4 C hC)) hf hg
      algebraMap_mem':=fun c v=>by
       change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c)≤WithZero.exp 0
       rw[WithZero.exp_zero]
       rcases eq_or_ne c 0 with rfl | hc
       · simp
       · rw[Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v hc] }
   letI:FiniteDimensional (RatFunc L) A0:=
    inferInstanceAs
     (FiniteDimensional (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0))
   exact(IsIntegral.map A0.val (Algebra.IsIntegral.isIntegral (⟨Yk,hYk_rr0⟩:A0))).isAlgebraic
  obtain⟨f,hf0,hfev⟩:=hYk_alg
  let fB:Polynomial BaseField:=f.map baseFieldEquivRatFunc.symm.toRingHom
  have hfB0:fB≠0:=fun hzero=>
   hf0 (Polynomial.map_injective _ baseFieldEquivRatFunc.symm.injective
    (by simpa[fB] using hzero))
  have hev_all:∀g:Polynomial (RatFunc L),
    evalFX hC (Polynomial.aeval (MvPolynomial.X (0:Fin 4))
      (g.map baseFieldEquivRatFunc.symm.toRingHom)) =
     Polynomial.aeval (R:=RatFunc L) Yk g:=fun g=>by
   induction g using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>rw[Polynomial.map_add,map_add,map_add,map_add,h₁,h₂]
   | monomial n c=>
    rw[Polynomial.map_monomial,Polynomial.aeval_monomial,Polynomial.aeval_monomial,
     map_mul,map_pow,MvPolynomial.algebraMap_eq,evalFX_C]
    change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm c))*Yk^n=_
    rw[AlgEquiv.apply_symm_apply]
  have hmemC:Polynomial.aeval (MvPolynomial.X (0:Fin 4)) fB∈C:=by
   rw[←ker_evalFX hC,RingHom.mem_ker,hev_all f,hfev]
  exact hC.dom_Y fB hfB0 hmemC
 exact le_trans hY_pole_pos (Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) hle)
theorem still
  (M:Model){Γ:Finset K}
  (F:Family M Γ)
  (hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5526)
  (hC:Witness C D)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC)))=0)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (v_of:K→ Place (RatFunc L) (FiberX L (CurveK4 C hC)))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
    (evalFX hC (MvPolynomial.X (3:Fin 4)) -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (RatFunc.C (algebraMap K L (M.label γ))))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
    (evalFX hC (MvPolynomial.X (0:Fin 4)) -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ))))<1):
  (Γ_C.card:ℚ) ≤
   (89/10:ℚ)*(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈W.support:=W.value
 have hpoleY_le:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤W.pole hC:=fun v=>by
  rw[poleDivElem_apply hYk_ne v,Window.pole,poleDivOfSet_apply]
  have hm:=W.finite.mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:BaseField) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 have hdegY_le_a:Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk)≤(a:ℤ):=by
  rw[ha_cast];exact Divisor.deg_mono _ _ hpoleY_le
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_C:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let s_of:K→ L[X]:=fun γ=>liftPoly (F.scalar γ)
 have hs_inj:Set.InjOn s_of Γ_C:=fun γ₁ hγ₁ γ₂ hγ₂ h=>
  F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
 have hs_deg:∀γ∈Γ_C,(s_of γ).natDegree≤136597:=fun γ hγ=>by
  dsimp only[s_of,liftPoly]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.overhead at hle
    omega
 let nodeL:P1.I→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective nodeL:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:P1.I→ L:=fun i=>algebraMap K L (M.word i)
 have hagree:∀γ∈Γ_C,
   178305≤(Finset.univ.filter fun i:P1.I=>(s_of γ).eval (nodeL i)=wordL i).card:=by
  intro γ hγ
  let B:=(F.mark γ (hΓ_sub hγ)).bad
  have hsub:B.support ⊆
    Finset.univ.filter fun i:P1.I=>(s_of γ).eval (nodeL i)=wordL i:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
   dsimp only[s_of,liftPoly,nodeL,wordL]
   rw[Polynomial.eval_map_apply,(F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  exact le_trans B.agreement (Finset.card_le_card hsub)
 have hdich:∀i:P1.I,
   (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)=wordL i).card≤a ∨
   (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠wordL i).card≤a:=by
  intro i
  have hv_z':∀γ∈Γ_C,
    Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
     (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)))<1:=
   fun γ hγ=>by rw[←evalFX_X3 hC];exact hv_z γ hγ
  rcases zero_vert_diff_node_dichotomy (CurveK4.tame_K0 C hC) hG0 Yk hYk_ne
    Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
  · left
    have:((Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)=wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h1 hdegY_le_a
    omega
  · right
    have:((Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h2 hdegY_le_a
    omega
 have hlt:Γ_C.card<7*a:=
  double_count_lt_seven_mul_7014 Γ_C s_of hs_inj hs_deg nodeL hnode_inj wordL hagree a ha_pos
   hdich
 rw[←ha_cast]
 have hq:(Γ_C.card:ℚ)≤7*(a:ℚ):=by
  have hnat:Γ_C.card≤7*a:=le_of_lt hlt
  exact_mod_cast hnat
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 push_cast
 linarith
end
end Quartz72.Census
end
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)

/- QuartzMissing -/
section
variable(W:Window){C:Ideal Poly4}{D:ℕ}
def plainFamily
  (hC:Witness C D):Finset (CurveK4 C hC):=
 (((W.finite).toFinset).image
  fun m=>CurveK4.fromPoly4 C hC (MvPolynomial.monomial m (1:BaseField))).filter (· ≠ 0)
lemma exists_exp_of_mem_plainFamily
  (hC:Witness C D){x:CurveK4 C hC}(hx:x∈plainFamily W hC):
  ∃e∈W.support,
   x=CurveK4.fromPoly4 C hC (MvPolynomial.monomial e (1:BaseField)):=by
 obtain⟨e,he,hEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
 exact⟨e,(W.finite).mem_toFinset.mp he,hEq.symm⟩
lemma plainSpans(hs:Spans C W.front)
  (hC:Witness C D):
  Submodule.span (RatFunc (RatFunc L))
   (((plainFamily W hC).image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
    Set (FiberX L (CurveK4 C hC)))= ⊤ := by
 rw[eq_top_iff, ←W.spans_curve hC hs]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 dsimp only
 by_cases hm0:CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) (1:BaseField))=0
 · rw[hm0,map_zero]
   exact Submodule.zero_mem _
 · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
   refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨embed3 m, ?_,rfl⟩,hm0⟩
   refine(W.finite).mem_toFinset.mpr ?_
   exact hm
lemma missing_bound(M:Curve.Model)(jet:K→Fin 4→BaseField)(hs:Spans C W.front)
   (hC:Witness C D)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberX L (CurveK4 C hC))) ≤
   2*Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=by
 dsimp only
 let S_fin:=plainFamily W hC
 have hS_rr_FX:((S_fin.image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
   Set (FiberX L (CurveK4 C hC))) ⊆
   (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):
    Set (FiberX L (CurveK4 C hC))):=by
  rintro _ hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_plainFamily W hC hx
  exact monomial_mem_rrSpace_poleDivOfSet hC he
 have htame_FX:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))<ringChar (RatFunc L):=by
  rw[FiberX.ringChar_ratFunc L,FiberX.finrank_eq]
  exact CurveK4.tame_K0 C hC
 let Γ_miss:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
 obtain⟨b,hb_sub,hb_span,hb_li⟩:=
  exists_linearIndependent (RatFunc (RatFunc L))
   ((S_fin.image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
    Set (FiberX L (CurveK4 C hC)))
 let b_basis:Module.Basis b (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  Module.Basis.mk hb_li
   (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hb_span,plainSpans W hs hC])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  (Module.finrank_eq_card_basis b_basis).symm
 let e_b:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) ≃ b:=
  (Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) →
   FiberX L (CurveK4 C hC):=
  fun i=>(e_b i:FiberX L (CurveK4 C hC))
 have hs_exp:∀i, ∃e∈W.support,
   s i=evalFX hC (MvPolynomial.monomial e (1:BaseField)):=fun i=>by
  have hmem:s i∈S_fin.image (toFX L (CurveK4 C hC)):=Finset.mem_coe.mp (hb_sub (e_b i).2)
  obtain⟨x,hx,hEq⟩:=Finset.mem_image.mp hmem
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_plainFamily W hC hx
  exact⟨e,he,hEq.symm⟩
 let mkZ:K→RatFunc L:=fun γ=>RatFunc.C (algebraMap K L (M.label γ))
 have hmkZ_inj:Function.Injective mkZ:=fun γ₁ γ₂ h=>by
  have h1:Polynomial.C (algebraMap K L (M.label γ₁)) =
    Polynomial.C (algebraMap K L (M.label γ₂)):=
   IsFractionRing.injective L[X] (RatFunc L) h
  have h2:M.label γ₁=M.label γ₂:=(algebraMap K L).injective (Polynomial.C_injective h1)
  unfold Curve.Model.label at h2
  exact sub_left_inj.mp h2
 let T_miss:Finset (RatFunc L):=Γ_miss.image mkZ
 have hT_card:T_miss.card=Γ_miss.card:=Finset.card_image_of_injective _ hmkZ_inj
 have hs_indep:LinearIndependent (RatFunc (RatFunc L)) s:=hb_li.comp e_b e_b.injective
 have hbound:=ConstFiber.missing_rational_lifts_bound_tame (RatFunc L) (FiberX L (CurveK4 C hC))
  htame_FX hs_indep (fun i=>hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
   intro t₀ ht₀
   obtain⟨γ,hγm,rfl⟩:=Finset.mem_image.mp ht₀
   have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγm).1
   have hdeg_ne1:Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1:=
    (Finset.mem_filter.mp hγm).2
   refine⟨v_of γ,hv_under γ hγC, ?_⟩
   have hΔ_nn:0≤W.pole hC (Sum.inl (v_of γ)):=poleDivOfSet_nonneg hC _ _
   by_cases hΔ0:W.pole hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨baseFieldEquivRatFunc
        (MvPolynomial.aeval (jet γ) (MvPolynomial.monomial e (1:BaseField))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rwa[hT_card] at hbound
end

/- QuartzReady -/
section
open Quartz72.Curve (Model Family fieldHom_injective residue_eq_aeval_of_place_val_lt residue_aeval_ne_zero_of_ne_zero)
def Prepared(W:Window)(jet:K→Fin 4→BaseField)(Ω:Finset K)(n:ℕ):Prop:=
 ∃Q:Finset Poly4,W.generates Q ∧
  ∀γ∈Ω, ∃g:L[X], ∀P∈Q, ∃q:L[X],q.natDegree≤n ∧
   MvPolynomial.aeval (jet γ) P=algebraMap L[X] BaseField (g*q)
theorem Window.exists_term{W:Window}{Q:Finset Poly4}(hQ:W.generates Q)
  {x:Fin 4→BaseField}{n:ℕ}{g:L[X]}(hx:∀P∈Q, ∃q:L[X],
   q.natDegree≤n∧MvPolynomial.aeval x P=algebraMap L[X] BaseField (g*q)):
  ∃P∈Q, ∃r:L[X],r≠0 ∧
   MvPolynomial.aeval x P=algebraMap L[X] BaseField r:=by
 by_contra! hh
 have hzero:∀P∈Q,MvPolynomial.aeval x P=0:=by
  intro P hP
  obtain⟨q,_,he⟩:=hx P hP
  have hr:g*q=0:=Classical.byContradiction fun hn=>hh _ hP _ hn he
  rw[he,hr,map_zero]
 have hmem:(1:Poly4)∈LinearMap.ker (MvPolynomial.aeval x).toLinearMap:=by
  refine(Submodule.span_le.mpr ?_:Submodule.span BaseField (Q:Set Poly4) ≤
   LinearMap.ker (MvPolynomial.aeval x).toLinearMap) (W.one_mem hQ)
  exact fun P hP=>hzero _ hP
 change MvPolynomial.aeval x (1:Poly4)=0 at hmem
 rw[map_one] at hmem
 exact one_ne_zero hmem
variable(W:Window){C:Ideal Poly4}{D:ℕ}
lemma mobile_price(M:Model)(jet:K→Fin 4→BaseField)
  (h₃:∀γ,jet γ 3=algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:Cap4)(hC:Witness C D)(hs:Spans C W.front)
  (heps:1000*lamMode1 178305 (131071+M.overhead.toNat) L0<129*p7000)
  (hG_pos:0<Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))))
  (Γ_C:Finset K)
  (hprep:Prepared W jet Γ_C (lamMode1 178305 (131071+M.overhead.toNat) L0))
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p)))<1):
  let k_deg:ℕ:=131071+M.overhead.toNat
  let ε:ℚ:=1-(1000*(lamMode1 178305 k_deg L0:ℚ))/(129*(p7000:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(lamMode1 178305 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 obtain⟨Q,hdet,hfactor⟩:=hprep
 let S_fin:=moving hC Q
 have hne_S:S_fin.Nonempty:=moving_nonempty W hC hdet
 have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>moving_ne_zero hC Q hm
 have hmiss_bound:=missing_bound W M jet hs hC Γ_C v_of hv_under hv_le hv_lt
 obtain⟨hb0_nn,hG_le⟩:=moving_Z_bound W hs hC hdet
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=S_fin
 let hneZ:(S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty:=hne_S.image _
 let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
  (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
 let b_0:ℕ:=(Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z).toNat
 have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=
  Int.toNat_of_nonneg hb0_nn
 let Γ_rat:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))=1
 let Γ_miss:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
 have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
  Finset.card_filter_add_card_filter_not _
 obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
  exists_minimal_tame_jung_resolution (C:=L) (K:=CurveK4 C hC) (CurveK4.tame_K0 C hC)
 have hAB_pos:0< inter S (SurfaceCanonical7000.poleDivX S) (SurfaceCanonical7000.poleDivZ S):=by
  rw[hAB_eq,CurveK4.finrank_K0_eq C hC];have:=hC.deg_pos;omega
 have hG_S_pos:0< inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S):=by
  rw[hRB_eq];exact hG_pos
 have hDA_le:inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivX S)≤(a:ℤ):=by
  rw[mobileDiv_inter_poleDivX S hnoX S_fin hne_S,
   moving_pole W hC hdet,ha_cast]
 have hDB_eq:inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivZ S)=(b_0:ℤ):=by
  rw[mobileDiv_inter_poleDivZ S hnoZ S_fin hne_S];exact hb0_cast.symm
 have hG_S_le:inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S)≤2*(b_0:ℤ):=by
  rw[hRB_eq,hb0_cast];exact hG_le
 have hmiss_S:2*(Γ_miss.card:ℤ) +
   inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S)≤2*(a:ℤ):=by
  rw[hRA_eq,ha_cast];exact hmiss_bound
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let C_pair:K→{ D:S.toProjModel.PrimeDiv // IsHorizX S D }:=fun γ=>
  (horizPrimeDivEquivPlace S hnoX).symm (Sum.inl (v_of γ))
 let C_i:K→ S.toProjModel.PrimeDiv:=fun γ=>(C_pair γ).1
 have hG_lift:∀γ∈Γ_rat,IsRatLiftGraph S (z_of γ) (C_i γ):=fun γ hγ=>by
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  have hdeg1:Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))=1:=
   (Finset.mem_filter.mp hγ).2
  constructor
  · rw[horizPrimeDivEquivPlace_ord S hnoX (C_pair γ),Equiv.apply_symm_apply]
    have hfx_eq:
      toFX L (CurveK4 C hC) (zk L (CurveK4 C hC)-algebraMap L (CurveK4 C hC) (z_of γ)) =
      evalFX hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)):=by
     rw[map_sub,evalFX_X3 hC];rfl
    rw[hfx_eq]
    have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
    have h3:baseFieldEquivRatFunc
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
      RatFunc.C (z_of γ):=by
     rw[MvPolynomial.aeval_X,h₃ γ]
     change baseFieldEquivRatFunc
      (algebraMap (Polynomial L) BaseField (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
     rw[baseFieldEquivRatFunc_algebraMap];rfl
    rw[h3] at hlt
    have hne:evalFX hC (MvPolynomial.X (3:Fin 4)) -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ))≠0:=by
     rw[evalFX_X3 hC]
     have hrew:
       algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
        (RatFunc.X:RatFunc (RatFunc L)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) =
       algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
        (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
      rw[map_sub];congr 1
     rw[hrew]
     refine(map_ne_zero_iff _
      (fieldHom_injective (algebraMap (RatFunc (RatFunc L))
       (FiberX L (CurveK4 C hC))))).mpr ?_
     rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
     exact(map_ne_zero_iff _
      (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
    change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
    rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) hne,
     ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
    omega
  · rw[inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
     Equiv.apply_symm_apply,hdeg1];rfl
 have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (CurveK4 C hC)∈(C_i γ).1),
    q.natDegree≤lamMode1 178305 k_deg L0 ∧
    IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK4 C hC),hXC⟩)
      (g*q)):=by
  intro γ hγ
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  obtain⟨g,hfact⟩:=hfactor γ hγC
  refine⟨g, ?_, ?_⟩
  · obtain⟨P_idx,hidx,p,hp_ne,hev_eq⟩:=Window.exists_term hdet hfact
    let m₀:CurveK4 C hC:=CurveK4.fromPoly4 C hC P_idx
    have hm₀_ne:m₀≠0:=by
     intro h0
     have hmemC:P_idx∈C:=by
      rw[←CurveK4.ker_fromPoly4 C hC,RingHom.mem_ker];exact h0
     have hev0:MvPolynomial.aeval (jet γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
     rw[hev_eq] at hev0
     exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] BaseField)).mp hev0)
    have hm₀_S:m₀∈S_fin:=
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
    have hx_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
      (horizPrimeDivEquivPlace S hnoX (C_pair γ)) (toFX L (CurveK4 C hC) m₀)≤1:=by
     rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
      (horizPrimeDivEquivPlace S hnoX (C_pair γ))
      (toFX L (CurveK4 C hC) m₀ -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,baseFieldEquivRatFunc_algebraMap] at h
     exact h
    obtain⟨hm₀C,hXC,hres⟩:=residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) m₀ p hx_le hx_lt
    refine⟨m₀,hm₀_S,hm₀C, ?_⟩
    rw[hres]
    exact residue_aeval_ne_zero_of_ne_zero S (C_pair γ) p hp_ne hXC
  · intro m hm
    obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    obtain⟨q,hq_deg,hev_eq⟩:=hfact _ hP_poly
    have hx_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
      (horizPrimeDivEquivPlace S hnoX (C_pair γ))
      (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx))≤1:=by
     rw[Equiv.apply_symm_apply]
     exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
      (horizPrimeDivEquivPlace S hnoX (C_pair γ))
      (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,baseFieldEquivRatFunc_algebraMap] at h
     exact h
    obtain⟨hmC,hXC,hres⟩:=
     residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
    exact⟨q,hmC,hXC,hq_deg,hres⟩
 have hp_pos:0<ringChar L:=by rw[ringChar_L];decide
 have heps_char:1000*lamMode1 178305 k_deg L0<129*ringChar L:=by
  rw[ringChar_L];exact heps
 have hcore:=core_mode1_surface_bound hnoX hnoZ (CurveK4.tame_K0 C hC) hnef hAA hBB hAB_pos
  hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (lamMode1 178305 k_deg L0)
  heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
 rw[hcard_split,ringChar_L] at hcore
 rw[←ha_cast]
 dsimp only[k_deg,ε] at hcore ⊢
 simpa using hcore
end
end
end Quartz72.Census
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzPrice -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
section
open Quartz72.Curve (Model Family exists_finPlace_of_jetPoint)
open Koala7014.RevisedJet22J (scaled_max_le_Kcost1)
variable(W:Window){C:Ideal Poly4}{D:ℕ}
theorem window_price(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5526)
  (jet:K→Fin 4→BaseField)(h₀:∀γ,jet γ 0 =
   algebraMap L[X] BaseField (liftPoly (F.scalar γ)))
  (h₃:∀γ,jet γ 3=algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:Cap4)(hC:Witness C D)(hs:Spans C W.front)
  (heps:1000*lamMode1 178305 (131071+M.overhead.toNat) L0<129*p7000)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (hprep:Γ_C.card≤1∨Prepared W jet Γ_C (lamMode1 178305 (131071+M.overhead.toNat) L0)):
  ((10000*Γ_C.card:ℕ):ℚ) ≤
   (Kcost1 178305 (131071+M.overhead.toNat) L0:ℚ)*(W.weight hC:ℚ):=by
 by_cases hsmall:Γ_C.card≤1
 · have hwe:(1:ℚ)≤(W.weight hC:ℚ):=by
    unfold Window.weight
    exact_mod_cast W.weight_pos hC
   have hK:=scaled_max_le_Kcost1 178305 (131071+M.overhead.toNat) L0 heps
   have hk':(10000:ℚ)≤(Kcost1 178305 (131071+M.overhead.toNat) L0:ℚ):=
    le_trans (le_trans (by norm_num:(10000:ℚ)≤10000*(89/10))
     (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) hK
   push_cast
   exact mul_le_mul hk' (le_trans (by exact_mod_cast hsmall:(Γ_C.card:ℚ)≤1) hwe)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 replace hprep:=hprep.resolve_left hsmall
 have hΓ_empty:Γ_C≠ ∅ := by
  intro hh
  simp[hh] at hsmall
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC))
     (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p)))<1):=
  fun γ hγ=>exists_finPlace_of_jetPoint hC (jet γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) (h₃ γ)
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:Poly4,
   (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(lamMode1 178305 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have hdeg_nn:(0:ℚ) ≤
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=by
  have:=W.weight_pos hC
  exact_mod_cast (show(0:ℤ)≤_ by omega)
 have hG_nn:0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK4 C hC)) P) (Nat.cast_nonneg _)
 have hmain_bound:(Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=by
  by_cases hG0:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC)))=0
  · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
      (evalFX hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
     have h3:baseFieldEquivRatFunc
       (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
       RatFunc.C (algebraMap K L (M.label γ)):=by
      rw[MvPolynomial.aeval_X,h₃ γ]
      change baseFieldEquivRatFunc
       (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
       RatFunc.C (algebraMap K L (M.label γ))
      rw[baseFieldEquivRatFunc_algebraMap];rfl
     rw[h3] at h;exact h
    have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
      (evalFX hC (MvPolynomial.X (0:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
     have h0:baseFieldEquivRatFunc
       (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=BaseField) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X,h₀ γ]
      change baseFieldEquivRatFunc
       (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))=_
      exact baseFieldEquivRatFunc_algebraMap _
     rw[h0] at h;exact h
    have h89:=still W M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact mobile_price W M jet h₃ L0 hC hs heps
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hprep hΓ_vanish v_of hv_under hv_le hv_lt
 unfold Window.weight
 have hK:=scaled_max_le_Kcost1 178305 k_deg L0 heps
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(Kcost1 178305 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end

/- QuartzJet -/
section
open scoped Pointwise
open Koala7014.Bezout4Cap (support4Cap_deg4Cap_sets)
namespace Window
variable{C:Ideal Poly4}{D:ℕ}
def jet(L0:Cap4)(hp:1≤L0.1):Window where
 support:=Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 finite:=Support4Cap_finite _ _ _ _ _
 zero:=zero_mem_Support4Cap _ _ _ _ _
 value:=by simp[Support4Cap,hp]
theorem jet_front{L0:Cap4}(hp:1≤L0.1):(jet L0 hp).front=Slice L0:=by
 ext m
 simp[front,jet,Slice,Support4Cap,Support4Cap3,embed3]
theorem jet_generates{L0:Cap4}(hp:1≤L0.1)(hch:Chamber4 L0)
  {Q:Finset Poly4}(hdet:Quartz72.Curve.ShortFrame L0 Q):
  (jet L0 hp).generates Q:=by
 unfold generates terms
 rw[hdet,Finset.coe_image,Set.Finite.coe_toFinset]
 have he:Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 =
   (jet L0 hp).support:=by
  ext m
  simp[Koala7014.ShiftedBasis.Support4Cap,jet,Support4Cap]
  tauto
 rw[he]
variable(hC:Witness C D){L0:Cap4}(hch:Chamber4 L0)
lemma jet_sub_poles(hch:Chamber4 L0):
  poleDivOfSet hC
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) -
  poleDivOfSet hC
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   poleDivOfSet hC (Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0):=by
 let S₀:=Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 let S₁:=Support4Cap 1 1 1 2 1
 have h0₀:(0:Fin 4 →₀ ℕ)∈S₀:=zero_mem_Support4Cap _ _ _ _ _
 have h0₁:(0:Fin 4 →₀ ℕ)∈S₁:=zero_mem_Support4Cap _ _ _ _ _
 obtain⟨hset2,hset1⟩:=support4Cap_deg4Cap_sets hch
 have h2S₀:(2:ℕ)•S₀=S₀+S₀:=by
  rw[succ_nsmul,one_nsmul]
 have h0_add:(0:Fin 4 →₀ ℕ)∈S₀+S₀:=by
  simpa using Set.add_mem_add h0₀ h0₀
 let:Finite (S₀+S₀):=(S₀.toFinite.add S₀.toFinite).to_subtype
 let:Finite (S₀+S₀+S₁):=((S₀+S₀).toFinite.add S₁.toFinite).to_subtype
 let:Finite (S₀+S₁):=(S₀.toFinite.add S₁.toFinite).to_subtype
 have hdiv2:poleDivOfSet hC
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) =
   poleDivOfSet hC S₀+poleDivOfSet hC S₀+poleDivOfSet hC S₁:=by
  rw[poleDivOfSet_congr hC (h2S₀ ▸ hset2).symm,
   poleDivOfSet_add hC h0_add h0₁,poleDivOfSet_add hC h0₀ h0₀]
 have hdiv1:poleDivOfSet hC
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   poleDivOfSet hC S₀+poleDivOfSet hC S₁:=by
  rw[poleDivOfSet_congr hC hset1.symm,poleDivOfSet_add hC h0₀ h0₁]
 rw[hdiv2,hdiv1]
 abel
theorem jet_weight(hch:Chamber4 L0)(hp:1≤L0.1):
  deg4Cap C L0=((jet L0 hp).weight hC:ℚ):=by
 unfold weight pole
 unfold deg4Cap
 rw[affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   ←Int.cast_sub, ←Divisor.deg_sub,jet_sub_poles hC hch]
 rfl
end Window
end
end
end Quartz72.Census

/- QuartzPrepare -/
section
namespace Quartz72.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Quartz72.Curve (Keep Model Family Admissible selectedJet eval_shift_selected)
theorem prepared_jet(keep:Keep)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5526)
  (L0:Cap4)(hch:Chamber4 L0)(hp:1≤L0.1)
  (hkeep:Admissible keep L0)(Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ):
  Γ_C.card≤1∨Prepared (Window.jet L0 hp) (selectedJet keep M F) Γ_C
   (lamMode1 178305 (131071+M.overhead.toNat) L0):=by
 let k_deg:ℕ:=131071+M.overhead.toNat
 let nodeL:Fin (2^18)→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective nodeL:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:Fin (2^18)→ L:=fun i=>algebraMap K L (M.word i)
 have hsL_deg:∀γ∈Γ_C,(liftPoly (F.scalar γ)).natDegree≤k_deg:=fun γ hγ=>by
  dsimp only[liftPoly,k_deg]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.overhead at hle
    omega
 have hsL_match:∀(γ:K) (hγ:γ∈Γ_C),
   let S_γ:Finset (Fin (2^18)):=(F.mark γ (hΓ_sub hγ)).bad.support
   178305≤S_γ.card∧ ∀i∈S_γ,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i:=by
  intro γ hγ
  refine⟨(F.mark γ (hΓ_sub hγ)).bad.agreement,fun i hi=> ?_⟩
  dsimp only[liftPoly,nodeL,wordL]
  rw[Polynomial.eval_map_apply,(F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
 obtain⟨Q,hdet,hB_factor⟩:=Quartz72.Curve.short_frame (h:=M.overhead.toNat)
  hnode_inj hch.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
 exact Or.inr ⟨Q,Window.jet_generates hp hch hdet,hB_factor⟩
end
end Quartz72.Census
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap)
open Curve Census
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.spanning(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {k:ℕ}(hk₀:B.natDegree-a≤k)(hk₁:k≤5526)
  (keep:Keep){L0:Cap4}{C:Ideal Poly4}(hk:Admissible keep L0)
  (hch:Chamber4 L0)(hp:1≤L0.1)
  (heps:1000*lamMode1 178305 (131071+k) L0<129*p7000)
  (hcore:Core C)(hspan:Spans C (Slice L0))
  (hv:∀z∈Γ, ∀f∈C,MvPolynomial.eval (point4 keep g z) f=0):
  ((10000*Γ.card:ℕ):ℚ) ≤
   (Kcost1 178305 (131071+k) L0:ℚ)*deg4Cap C L0:=by
 obtain⟨D,hC⟩:=hcore.witness
 let fam:Family (model r k) t:={
  scalar:=g
  mark:=fun z hz=>
   { bad:=⟨marks r (g z),h.hits z hz⟩
     scalar_degree:=by
      right
      have h₀:=h.degree z hz
      simp only[model]
      omega
     scalar_hits:=fun i hi=>(Finset.mem_filter.mp hi).2 }
  distinct:=h.inj }
 have hm:(model r k).overhead.toNat=k:=by simp[model]
 have hs:0≤(model r k).overhead:=by simp[model]
 have ht:(model r k).overhead≤5526:=by
  simp only[model]
  omega
 rw[Window.jet_weight hC hch hp,←hm]
 refine window_price (Window.jet L0 hp) _ fam hs ht
  (selectedJet keep _ fam) (fun _=>rfl) (fun _=>rfl) L0 hC
  (by rwa[Window.jet_front]) (by rwa[hm]) Γ hΓ ?_
  (prepared_jet keep _ fam hs ht L0 hch hp hk Γ hΓ)
 intro z hz f hf
 have hj:selectedJet keep _ fam z=point4 keep g z:=by
  simp only[selectedJet,fam,model,Model.label,sub_zero]
  rfl
 rw[hj]
 exact hv z hz f hf
end Quartz72
end
end
namespace Quartz72.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open scoped Pointwise
namespace Window

/- QuartzSegment -/
section
def segment(i:Fin 4)(n:ℕ):Set (Fin 4 →₀ ℕ):=Finsupp.single i '' Set.Iic n
instance (i:Fin 4) (n:ℕ):Finite (segment i n):=
 ((Set.finite_Iic n).image (Finsupp.single i)).to_subtype
lemma segment_zero(i:Fin 4)(n:ℕ):0∈segment i n:=by
 exact⟨0,Nat.zero_le _,Finsupp.single_zero _⟩
theorem segment_add(i:Fin 4)(a b:ℕ):segment i (a+b)=segment i a+segment i b:=by
 ext m
 constructor
 · rintro ⟨j,hj,rfl⟩
   change j≤a+b at hj
   refine⟨_,⟨min j a,Set.mem_Iic.mpr (min_le_right _ _),rfl⟩,
    _,⟨j-min j a,Set.mem_Iic.mpr (by omega),rfl⟩,?_⟩
   dsimp only
   rw[←Finsupp.single_add,Nat.add_sub_of_le (min_le_left _ _)]
 · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,rfl⟩
   exact⟨j+k,Nat.add_le_add hj hk,Finsupp.single_add _ _ _⟩
lemma segment_one(i:Fin 4):segment i 1={0,Finsupp.single i 1}:=by
 ext m
 constructor
 · rintro ⟨n,hn,rfl⟩
   change n≤1 at hn
   interval_cases n<;>simp
 · rintro (rfl|rfl)
   · exact segment_zero _ _
   · exact⟨1,Set.mem_Iic.mpr le_rfl,rfl⟩
def rectangle(d a:ℕ)(hd:1≤d):Window where
 support:=segment 0 d+segment 1 a
 finite:=(segment 0 d).toFinite.add (segment 1 a).toFinite
 zero:=by simpa using Set.add_mem_add (segment_zero 0 d) (segment_zero 1 a)
 value:=by
  have h:Finsupp.single (0:Fin 4) 1∈segment 0 d:=⟨1,hd,rfl⟩
  simpa using Set.add_mem_add h (segment_zero 1 a)
theorem rectangle_front{d:ℕ}(a:ℕ)(hd:1≤d):
  (rectangle d a hd).front=Rectangle d a:=by
 ext m
 constructor
 · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,he⟩
   have h₀:=DFunLike.congr_fun he 0
   have h₁:=DFunLike.congr_fun he 1
   have h₂:=DFunLike.congr_fun he 2
   simp[embed3] at h₀ h₁ h₂
   exact⟨h₀ ▸ hj,h₁ ▸ hk,h₂.symm⟩
 · rintro ⟨hj,hk,hl⟩
   refine⟨_,⟨m 0,hj,rfl⟩,_,⟨m 1,hk,rfl⟩,?_⟩
   simp[embed3,hl]
variable{C:Ideal Poly4}{D:ℕ}(hC:Witness C D)
lemma segment_cost(i:Fin 4)(n:ℕ){h:ℕ}(hb:PoleBound C i h):
  Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivOfSet hC (segment i n))≤ ↑(n*h):=by
 induction n with
 | zero=>
  let:Finite (segment i 0+segment i 0):=
   ((segment i 0).toFinite.add (segment i 0).toFinite).to_subtype
  have he:=poleDivOfSet_congr hC (segment_add i 0 0)
  rw[poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _)] at he
  have hd:=congrArg (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))) he
  rw[Divisor.deg_add] at hd
  simp only[Nat.zero_add,Nat.zero_mul,Nat.cast_zero] at *
  omega
 | succ n ih=>
  let:Finite (segment i n+segment i 1):=
   ((segment i n).toFinite.add (segment i 1).toFinite).to_subtype
  rw[poleDivOfSet_congr hC (segment_add i n 1),
   poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _),
   poleDivOfSet_congr hC (segment_one i),Divisor.deg_add,Nat.succ_mul n h,Nat.cast_add]
  exact add_le_add ih (hb D hC)
theorem rectangle_cost{d H T:ℕ}(a:ℕ)(hd:1≤d)
  (hu:PoleBound C 0 H)(ht:PoleBound C 1 T):
  (rectangle d a hd).weight hC≤ ↑(d*H+a*T):=by
 let:Finite (segment 0 d+segment 1 a):=
  ((segment 0 d).toFinite.add (segment 1 a).toFinite).to_subtype
 unfold weight pole
 change Divisor.deg _ _ (poleDivOfSet hC (segment 0 d+segment 1 a))≤_
 rw[poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _),Divisor.deg_add,Nat.cast_add]
 exact add_le_add (segment_cost hC _ _ hu) (segment_cost hC _ _ ht)
end

/- QuartzExpand -/
section
theorem mem_terms{W:Window}{P:Poly4}:P∈W.terms↔
  ∃m∈W.support,MvPolynomial.monomial m (1:BaseField)=P:=by
 simp[terms,Finset.mem_image,Set.Finite.mem_toFinset]
abbrev line(d:ℕ) (hd:1≤d):=jet (d,0,0,0) hd
theorem line_support{d:ℕ}(hd:1≤d):
  (line d hd).support=segment 0 d:=by
 ext m
 constructor
 · rintro ⟨h₃,h₂,h₁,hw,hu⟩
   dsimp only at h₃ h₂ h₁ hw hu
   refine⟨m 0,Set.mem_Iic.mpr (by omega),?_⟩
   ext i
   fin_cases i<;>simp<;>omega
 · rintro ⟨j,hj,rfl⟩
   change j≤d at hj
   simp[line,jet,Support4Cap,hj]
def expand(Q:Finset Poly4)(a:ℕ):Finset Poly4:=
 (Q ×ˢ Finset.range (a+1)).image (fun p=>p.1*MvPolynomial.X (1:Fin 4)^p.2)
lemma mem_expand{Q:Finset Poly4}{P:Poly4}{a:ℕ}:
  P∈expand Q a↔ ∃R∈Q, ∃j≤a,R*MvPolynomial.X (1:Fin 4)^j=P:=by
 simp[expand,Finset.mem_image,and_assoc]
lemma rectangle_terms{d:ℕ}(hd:1≤d)(a:ℕ):
  (rectangle d a hd).terms=expand (line d hd).terms a:=by
 ext P
 rw[mem_terms,mem_expand]
 constructor
 · rintro ⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,rfl⟩
   refine⟨_,(line d hd).term_mem (m:=m) (by rwa[line_support]),j,hj,?_⟩
   exact(MvPolynomial.monomial_add_single).symm
 · rintro ⟨R,hR,j,hj,rfl⟩
   obtain⟨m,hm,rfl⟩:=mem_terms.mp hR
   rw[line_support] at hm
   exact⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,MvPolynomial.monomial_add_single⟩
lemma span_expand_le{Q R:Finset Poly4}(a:ℕ)
  (hle:Submodule.span BaseField (Q:Set Poly4)≤Submodule.span BaseField (R:Set Poly4)):
  Submodule.span BaseField (expand Q a:Set Poly4) ≤
   Submodule.span BaseField (expand R a:Set Poly4):=by
 rw[Submodule.span_le]
 intro P hP
 obtain⟨U,hY,j,hj,rfl⟩:=mem_expand.mp hP
 have hY':=hle (Submodule.subset_span (a:=U) hY)
 exact Submodule.span_induction
  (p:=fun U _=>U*MvPolynomial.X (1:Fin 4)^j ∈
   Submodule.span BaseField (expand R a:Set Poly4))
  (fun X₀ hX=>Submodule.subset_span (mem_expand.mpr ⟨X₀,hX,j,hj,rfl⟩))
  (by rw[zero_mul];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[add_mul];exact Submodule.add_mem _ hx hy)
  (fun r _ _ hx=>by rw[smul_mul_assoc];exact Submodule.smul_mem _ r hx) hY'
theorem rectangle_generates{d:ℕ}{hd:1≤d}{Q:Finset Poly4}(a:ℕ)
  (hQ:(line d hd).generates Q):
  (rectangle d a hd).generates (expand Q a):=by
 unfold generates at *
 rw[rectangle_terms]
 exact le_antisymm (span_expand_le a hQ.le) (span_expand_le a hQ.ge)
theorem eval_line{d:ℕ}{hd:1≤d}{Q:Finset Poly4}
  (hQ:(line d hd).generates Q){P:Poly4}(hP:P∈Q)
  {x y:Fin 4→BaseField}(hxy:x 0=y 0):
  MvPolynomial.aeval x P=MvPolynomial.aeval y P:=by
 have hm:P∈Submodule.span BaseField ((line d hd).terms:Set Poly4):=by
  rw[←hQ]
  exact Submodule.subset_span hP
 refine Submodule.span_induction
  (p:=fun R _=>MvPolynomial.aeval x R=MvPolynomial.aeval y R)
  ?_ (by simp) (fun _ _ _ _ hx hy=>by simp only[map_add,hx,hy])
  (fun r _ _ hx=>by simp only[map_smul,hx]) hm
 intro R hR
 obtain⟨m,hm,rfl⟩:=mem_terms.mp hR
 rw[line_support] at hm
 obtain⟨j,_,rfl⟩:=hm
 rw[←MvPolynomial.X_pow_eq_monomial]
 simp[hxy]
end
end Window
end
end Quartz72.Census
end
section
set_option maxRecDepth 10000

/- QuartzScale -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz72.Curve Census
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Curve.cost_rectangle{T k:ℕ}{L0:Cap4}(hlam:lamMode1 T k L0≤18720360):
  1000*lamMode1 T k L0<129*p7000∧Kcost1 T k L0≤89000:=by
 exact Curve.cost_low hlam
theorem Census.Prepared.rectangle{d n:ℕ}(A:ℕ){hd:1≤d}
  {x:K→Fin 4→BaseField}(hx:∀z,x z 0=rectPoint g z 0)
  (hp:Prepared (Window.line d hd) x Γ n):
  Prepared (Window.rectangle d A hd) (rectPoint g) Γ n:=by
 obtain⟨Q,hQ,he⟩:=hp
 refine⟨_,Window.rectangle_generates A hQ,?_⟩
 intro z hz
 obtain⟨g₀,hg₀⟩:=he z hz
 refine⟨g₀,?_⟩
 intro R hR
 obtain⟨P,hP,j,_,rfl⟩:=Window.mem_expand.mp hR
 obtain⟨q,hq,heq⟩:=hg₀ P hP
 refine⟨q*Polynomial.C ((algebraMap K L (σ z))^j),
  (Polynomial.natDegree_mul_C_le _ _).trans hq,?_⟩
 rw[map_mul,Window.eval_line hQ hP (hx z).symm,heq,map_pow,aeval_X]
 change algebraMap (Polynomial L) BaseField (g₀*q) *
  (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (σ z))))^j=_
 rw[map_mul _ g₀ q,map_mul _ g₀ (q*_),
  map_mul _ q (Polynomial.C _),map_pow Polynomial.C,map_pow,mul_assoc]
theorem consume_rectangle_price{c k h:ℕ}{v:ℤ}
  (hp:((10000*c:ℕ):ℚ)≤(k:ℚ)*(v:ℚ))
  (hv:v≤(h:ℤ)):10000*c≤k*h:=by
 have hv':(v:ℚ)≤(h:ℚ):=by exact_mod_cast hv
 exact_mod_cast hp.trans (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _))
end Quartz72
end
end

/- QuartzRectJet -/
section
set_option profiler true
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz72.Curve Census
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.rect_prepared(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {d:ℕ}(A:ℕ)(hd:1≤d)
  (hs:0≤(model r (B.natDegree-a)).overhead)
  (ht':(model r (B.natDegree-a)).overhead≤5526):
  Γ.card≤1∨Prepared (Window.rectangle d A hd) (rectPoint g) Γ
   (lamMode1 178305 (131071+(model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)):=by
 let x:=selectedJet value _ (fromInput h)
 have he:∀z,x z 0=rectPoint g z 0:=by
  intro z
  dsimp only[x]
  rw[fromInput_jet]
  rfl
 have hc:Chamber4 (d,0,0,0):=
  ⟨Nat.le_refl _,Nat.zero_le _,le_rfl,le_rfl⟩
 have ha:Admissible value (d,0,0,0):=⟨.inr rfl,.inr rfl⟩
 let m:=lamMode1 178305 (131071+(model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)
 have hmap:Prepared (Window.line d hd) x Γ m →
   Prepared (Window.rectangle d A hd) (rectPoint g) Γ m:=
  Prepared.rectangle (hd:=hd) (x:=x) (Γ:=Γ) (g:=g) A he
 exact Or.imp_right hmap (prepared_jet value _ (fromInput h) hs ht' (d,0,0,0) hc hd ha Γ hΓ)
end Quartz72
end
end
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz72.Curve Census
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}

/- QuartzRectUpper -/
section
theorem Input.rectangle_Kcost(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {d A H T:ℕ}{C:Ideal Poly4}(hd:1≤d)
  (heps:1000*lamMode1 178305 (131071+(B.natDegree-a)) (d,0,0,0)<129*p7000)
  (hcore:Core C)(hspan:Spans C (Rectangle d A))
  (hu:PoleBound C 0 H)(ht:PoleBound C 1 T)
  (hv:∀z∈Γ, ∀f∈C,eval (rectPoint g z) f=0):
  10000*Γ.card≤Kcost1 178305 (131071+(B.natDegree-a)) (d,0,0,0)*(d*H+A*T):=by
 obtain⟨D,hC⟩:=hcore.witness
 have hm:(model r (B.natDegree-a)).overhead.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).overhead:=by simp[model]
 have ht':(model r (B.natDegree-a)).overhead≤5526:=by
  have:=h.upper
  simp only[model]
  omega
 rw[←hm]
 refine consume_rectangle_price (c:=Γ.card) (k:=Kcost1 178305 (131071+(model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)) (h:=d*H+A*T) (v:=(Window.rectangle d A hd).weight hC) ?_
  (Window.rectangle_cost hC A hd hu ht)
 refine window_price (Window.rectangle d A hd) _ (fromInput h) hs ht'
  (rectPoint g) (fun _=>rfl) ?_ (d,0,0,0) hC
  (by rw[Window.rectangle_front];exact hspan) (by rw[hm];exact heps) Γ hΓ (fun z hz f hf=>hv z hz f hf) ?_
 · intro z
   change algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)) =
    algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (z-0)))
   rw[sub_zero]
 · exact h.rect_prepared hΓ A hd hs ht'
end

/- QuartzRectangle -/
section
theorem Input.rectangle(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {A H T:ℕ}{C:Ideal Poly4}(hcore:Core C)(hspan:Spans C (Rectangle 1158 A))
  (hu:PoleBound C 0 H)(ht:PoleBound C 1 T)
  (hv:∀z∈Γ, ∀f∈C,eval (rectPoint g z) f=0):
  10000*Γ.card≤89000*(1158*H+A*T):=by
 have hk:131071+(B.natDegree-a)≤136597:=by have:=h.upper;omega
 obtain⟨heps,hcost⟩:=Curve.cost_rectangle
  ((Curve.lam_mono (T:=178305) (L0:=(1158,0,0,0)) hk).trans (by decide))
 exact(h.rectangle_Kcost (d:=1158) hΓ (by decide) heps hcore hspan hu ht hv).trans
  (Nat.mul_le_mul_right _ hcost)
end
end Quartz72
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCut -/
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Curve
noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators
open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.RevisedPair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.RevisedJet22J (Kcost1 lamMode1)
open Koala7000.RevisedFloor (isolatedCurve22J_of_minimalPrime)
def onPlane:Poly4 →ₐ[BaseField] Poly4:=aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,MvPolynomial.X 3]
lemma onPlane_fixed{P:Poly4}(hP:P.degreeOf 2=0):onPlane P=P:=by
 classical
 have hmem:∀m∈P.support,m 2=0:=by
  intro m hm
  rw[degreeOf_eq_sup] at hP
  exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f:=fun t:Fin 4 →₀ ℕ=>t 2) hm).trans hP.le)
 conv_lhs=>rw[P.as_sum,map_sum]
 conv_rhs=>rw[P.as_sum]
 refine Finset.sum_congr rfl fun m hm=> ?_
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_four,hmem _ hm]
 simp[onPlane,algebraMap_eq]
lemma van_plane(P:Poly4):MvPolynomial.X 2∣P-onPlane P:=by
 induction P using MvPolynomial.induction_on with
 | C r=>simp[onPlane]
 | add p q hp hq=>rw[map_add,add_sub_add_comm];exact dvd_add hp hq
 | mul_X p k hp=>
  have hk:(MvPolynomial.X 2:Poly4)∣MvPolynomial.X k-onPlane (MvPolynomial.X k):=by
   fin_cases k<;>simp[onPlane]
  rw[map_mul]
  convert dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X k))
   (dvd_mul_of_dvd_right hk (onPlane p)) using 1
  ring
def surface(f:Poly4):=Ideal.span {MvPolynomial.X 2,f}
lemma surface_mem{f:Poly4}(hplane:onPlane f=f)(Q:Poly4):
  Q∈surface f↔f∣onPlane Q:=by
 have he:surface f=Ideal.span {MvPolynomial.X 2}⊔Ideal.span {f}:=by
  rw[surface,Ideal.span_insert,sup_comm]
 rw[he]
 constructor
 · intro h
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp h
   obtain⟨u,rfl⟩:=Ideal.mem_span_singleton.mp ha
   obtain⟨v,rfl⟩:=Ideal.mem_span_singleton.mp hb
   have hv:onPlane (MvPolynomial.X 2)=0:=by simp[onPlane]
   rw[map_add,map_mul,map_mul,hv,hplane,zero_mul,zero_add]
   exact dvd_mul_right _ _
 · intro h
   have h1:=Ideal.mem_span_singleton.mpr (van_plane Q)
   have h2:=Ideal.mem_span_singleton.mpr h
   exact Submodule.mem_sup.mpr ⟨_,h1,_,h2,sub_add_cancel _ _⟩
lemma surface_prime{f:Poly4}(hf:Irreducible f)(hplane:onPlane f=f):
  (surface f).IsPrime:=by
 have hp:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
 constructor
 · intro htop
   have hu:=(surface_mem hplane 1).mp (by rw[htop];trivial)
   rw[map_one] at hu
   exact hf.not_isUnit (isUnit_of_dvd_one hu)
 · intro a b hab
   rw[surface_mem hplane,map_mul] at hab
   rw[surface_mem hplane,surface_mem hplane]
   exact hp.dvd_or_dvd hab
lemma surface_min{f:Poly4}(hf:Irreducible f)(hplane:onPlane f=f):
  (Ideal.span {MvPolynomial.X 2,f}).IsMinimalPrime (surface f):=
 ⟨⟨surface_prime hf hplane,le_rfl⟩,fun _ h _=>h.2⟩
lemma surface_proper{f:Poly4}(hf:f≠0)(hplane:onPlane f=f):
  ¬ MvPolynomial.X 2∣f:=by
 rintro ⟨a,ha⟩
 apply hf
 calc
  f= onPlane f:=hplane.symm
  _=0:=by rw[ha,map_mul];simp[onPlane]
lemma surface_cut_degrees{f g:Poly4}(hf:Irreducible f)
  (hplane:onPlane f=f)(hg:g∉surface f){x y:Class4}
  (hx:Chamber4 x.1)(hy:Chamber4 y.1)
  (hfx:HasCap4 f x)(hgy:HasCap4 g y)
  (T:Finset (Ideal Poly4))
  (hT:∀C∈T,(surface f⊔Ideal.span {g}).IsMinimalPrime C)
  (v:Class4)(hv:Chamber4 v.1):
  ∑C∈T,curveDeg4 C v≤(I4 x y J0Class4 v:ℚ):=by
 let P:=surface f
 have hP:=surface_prime hf hplane
 have hmin:=surface_min hf hplane
 have hir:Irreducible (MvPolynomial.X 2:Poly4):=prime_X.irreducible
 have hn:=surface_proper hf.ne_zero hplane
 obtain⟨hd,hnd⟩:=minimalPrime_pair_dim2 hir hn hmin
 let cs:Fin 4→ Class4:= ![v,y,unitClass4,unitClass4]
 have hcov:CoversCoords4 cs:=coversCoords4_of_unit (i:=2) (by simp[cs,leClass4,leCap4])
 have hc:∀i,Chamber4 (cs i).1:=fun i=>by
  fin_cases i<;>first | exact hv | exact hy | exact chamber4_unit
 have hdiv:=divisorBound4_poly4 hcov P {0} 1 hP (by decide) (by simpa using hd)
  g (by simpa[cs] using hgy) hg T id (fun _=>1) (Set.injOn_id _)
  (fun C hC=>⟨hT C hC,one_le_lengthAt4 (hT C hC)⟩)
 have hsum: ∑C∈T,((1:ℕ):ℚ)*mixedDeg4 cs C {0}= ∑C∈T,curveDeg4 C v:=by
  refine Finset.sum_congr rfl fun C hC=> ?_
  rw[Nat.cast_one,one_mul]
  have hdim:=(minimalPrime_surfCut_dim1 hP hd hnd hg (hT C hC)).1
  exact mixedDeg4_curve_eq_curveDeg4 hdim hc
   (by simp[cs,leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4])
 dsimp only[id] at hdiv
 rw[hsum,show insert (1:Fin 4) ({0}:Finset (Fin 4))={0,1} by decide] at hdiv
 have hb:=sum_surfs_mixedDeg4_le_I4 chamber4_J0 hx hv hy hir hn hasCap4_X_2 hfx
  {P} (fun S hS=>by rw[Finset.mem_singleton.mp hS];exact hmin)
 rw[Finset.sum_singleton,I4_symm01,I4_symm23,I4_symm12] at hb
 exact hdiv.trans hb
lemma coordinate_free{C:Ideal Poly4}(hC:C.IsPrime)
  {a b:Fin 4→BaseField}(ha:C≤pointKer4 a)(hb:C≤pointKer4 b)
  {i:Fin 4}(hab:a i≠b i):
  ∀f:Polynomial BaseField,f≠0→ Polynomial.aeval (MvPolynomial.X i) f∉C:=by
 intro f
 induction hdeg:f.natDegree using Nat.strong_induction_on generalizing f with
 | ind n ih=>
  intro hf h
  have hev:f.eval (a i)=0:=by
   have h0:=RingHom.mem_ker.mp (ha h)
   have he:MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X i) f)=f.eval (a i):=by
    clear hdeg ih hf h h0 n
    induction f using Polynomial.induction_on' with
    | add p q hp hq=>simp[map_add,hp,hq]
    | monomial n r=>simp[Polynomial.eval_monomial]
   rwa[he] at h0
  obtain⟨g,hg⟩:=Polynomial.dvd_iff_isRoot.mpr hev
  rw[hg,map_mul] at h
  rcases hC.mem_or_mem h with h1|h2
  · have hb0:=RingHom.mem_ker.mp (hb h1)
    simp only[map_sub,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
     MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at hb0
    exact hab hb0.symm
  · have hg0:g≠0:=fun he=>hf (by rw[hg,he,mul_zero])
    have hd:=Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (a i)) hg0
    rw[←hg,Polynomial.natDegree_X_sub_C] at hd
    exact ih g.natDegree (by omega) g rfl hg0 h2
theorem selZ_inj(keep:Keep)(M:Model){Γ:Finset K}(F:Family M Γ):
  Function.Injective fun γ=>selectedJet keep M F γ 3:=by
 intro a b he
 have hm:M.label a=M.label b:=by
  apply(algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) BaseField he
 exact sub_left_inj.mp hm
lemma selY_inj(keep:Keep)(M:Model){Γ:Finset K}(F:Family M Γ):
  Set.InjOn (fun γ=>selectedJet keep M F γ 0) (Γ:Set K):=by
 intro a ha b hb he
 apply F.distinct ha hb
 have hL:liftPoly (F.scalar a)=liftPoly (F.scalar b):=
  IsFractionRing.injective (Polynomial L) BaseField he
 exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
def charge(x y:Class4)(l:Cap4)(R:ℕ):ℤ:=
 10000*I4 x y J0Class4 J0Class4+10000*I4 x y J0Class4 UClass4 +
 (R:ℤ)*I4 x y J0Class4 (l,0)
theorem curve_count(keep:Keep)(hk₂:keep.second=false)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hlo:0≤M.overhead)(hhi:M.overhead≤5526)
  {f g:Poly4}(hf:Irreducible f)(hp:onPlane f=f)(hg:onPlane g=g)(hnd:¬f∣g)
  {x y:Class4}(hx:Chamber4 x.1)(hy:Chamber4 y.1)
  (hfx:HasCap4 f x)(hgy:HasCap4 g y)
  {l:Cap4}(hkeep:Admissible keep l)(hch:Chamber4 l)(hpos:1≤l.1)
  {R:ℕ}(heps:1000*lamMode1 178305 (131071+M.overhead.toNat) l<129*p7000)
  (hk:Kcost1 178305 (131071+M.overhead.toNat) l≤R)
  (h1:x.1.1+y.1.1≤l.1+2)
  (h2:x.1.2.1+y.1.2.1≤l.2.1+1)
  (h3:x.1.2.2.1+y.1.2.2.1=0)
  (h4:x.1.2.2.2+y.1.2.2.2≤l.2.2.2+1)
  (hU:I4 x y J0Class4 UClass4<(p7000:ℤ))
  {Δ:Finset K}(hs:Δ⊆Γ)
  (hvf:∀γ∈Δ,eval (selectedJet keep M F γ) f=0)
  (hvg:∀γ∈Δ,eval (selectedJet keep M F γ) g=0):
  10000*(Δ.card:ℤ)≤charge x y l R:=by
 have hP:=surface_prime hf hp
 have hir:Irreducible (MvPolynomial.X 2:Poly4):=prime_X.irreducible
 have hgP:g∉surface f:=by rw[surface_mem hp,hg];exact hnd
 obtain⟨hdim,hndim⟩:=minimalPrime_pair_dim2 hir (surface_proper hf.ne_zero hp) (surface_min hf hp)
 let J:=surface f⊔Ideal.span {g}
 let Q (γ:K):=selectedJet keep M F γ
 let pts (C:Ideal Poly4):=Δ.filter fun γ=>C≤pointKer4 (Q γ)
 let T:=J.minimalPrimesFinset.filter fun C=>(pts C).Nonempty
 have hmin:∀C∈T,J.IsMinimalPrime C:=fun C hC=>
  Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
 have hall:Δ⊆T.biUnion pts:=by
  intro γ hγ
  have he:J≤pointKer4 (Q γ):=by
   refine sup_le ?_ (by rw[Ideal.span_singleton_le_iff_mem];exact RingHom.mem_ker.mpr (hvg γ hγ))
   rw[surface,Ideal.span_le]
   rintro P (rfl|rfl)
   · apply RingHom.mem_ker.mpr
     rw[MvPolynomial.eval_X]
     simp[Q,selectedJet,hk₂]
   · exact RingHom.mem_ker.mpr (hvf γ hγ)
  have:(pointKer4 (Q γ)).IsPrime:=RingHom.ker_isPrime _
  obtain⟨C,hm,hle⟩:=Ideal.exists_minimalPrimes_le he
  have hγC:γ∈pts C:=Finset.mem_filter.mpr ⟨hγ,hle⟩
  exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
 have hdv:=surface_cut_degrees hf hp hgP hx hy hfx hgy T hmin
 let k:=131071+M.overhead.toNat
 have hone:∀C∈T,
   10000*((pts C).card:ℚ)≤10000*curveDeg4 C J0Class4+10000*curveDeg4 C UClass4 +
    (R:ℚ)*curveDeg4 C (l,0):=by
  intro C hC
  have hc:=hmin C hC
  obtain⟨hc1,hc0⟩:=minimalPrime_surfCut_dim1 hP hdim hndim hgP hc
  have hnonneg (v:Class4):0≤curveDeg4 C v:=
   mixedDeg4_nonneg _ C {0} (by simpa using hc1)
  have hJ:=hnonneg J0Class4
  have hV:=hnonneg UClass4
  have hL:=hnonneg (l,0)
  have hRL:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) R) hL
  by_cases hsingle:(pts C).card≤1
  · have hb:((pts C).card:ℚ)≤1:=by exact_mod_cast hsingle
    obtain⟨γ,hγ⟩:=(Finset.mem_filter.mp hC).2
    have ha:C≤pointKer4 (Q γ):=(Finset.mem_filter.mp hγ).2
    by_cases hx3:MvPolynomial.X 3-MvPolynomial.C (Q γ 3)∈C
    · linarith [one_le_curveDeg4_J0_of_vertical hc.isPrime hc1 hc0 ha hx3]
    · linarith [one_le_curveDeg4_U_of_domZ hc.isPrime hc1 ha hx3]
  obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (lt_of_not_ge hsingle)
  have hxa:C≤pointKer4 (Q a):=(Finset.mem_filter.mp ha).2
  have hxb:C≤pointKer4 (Q b):=(Finset.mem_filter.mp hb).2
  have hsub:pts C⊆Γ:=(Finset.filter_subset _ _).trans hs
  have hz:=coordinate_free hc.isPrime hxa hxb
   (show Q a 3≠Q b 3 from fun h=>hab (selZ_inj keep M F h))
  have hy0:=coordinate_free hc.isPrime hxa hxb
   (show Q a 0≠Q b 0 from fun h=>hab (selY_inj keep M F (hsub ha) (hsub hb) h))
  have hdeg:curveDeg4 C UClass4<(p7000:ℚ):=by
   have h:=surface_cut_degrees hf hp hgP hx hy hfx hgy {C}
    (fun t ht=>(Finset.mem_singleton.mp ht).symm ▸ hc) UClass4 chamber4_U
   rw[Finset.sum_singleton] at h
   exact h.trans_lt (by exact_mod_cast hU)
  have he:J=Ideal.span {MvPolynomial.X 2,f,g}:=by
   unfold J surface;rw[Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
   ac_rfl
  rw[he] at hc
  have hi:=isolatedCurve22J_of_minimalPrime (k:=0) (L0:=l)
   hch hpos (by
    simp[lamMode1,p7000]) hc.isPrime hc1 hz hy0 hdeg
   chamber4_J0 hx hy
   (by change 1+_+_≤l.1+3;omega)
   (by change 1+_+_≤l.2.1+2;omega)
   (by change 1+_+_≤l.2.2.1+1;omega)
   (by change 2+_+_≤l.2.2.2+3;omega)
   hasCap4_X_2 hfx hgy hc
  have hi':=selected_jet keep M F hlo hhi l C hkeep (retune (T':=178305) (k':=131071+M.overhead.toNat) hi heps)
   (pts C) hsub (fun γ hγ f hf=>by
    have h0:C≤pointKer4 (Q γ):=(Finset.mem_filter.mp hγ).2
    exact RingHom.mem_ker.mp (h0 hf))
  rw[deg4Cap_eq_curveDeg4 hc1 hch] at hi'
  push_cast at hi'
  have hkk:(Kcost1 178305 k l:ℚ)≤(R:ℚ):=by exact_mod_cast hk
  have hll:=mul_le_mul_of_nonneg_right hkk hL
  unfold k at hll
  linarith
 have hb:(Δ.card:ℚ)≤ ∑C∈T,((pts C).card:ℚ):=by
  exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_biUnion_le)
 have ht:=Finset.sum_le_sum hone
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at ht
 have hc:10000*(Δ.card:ℚ)≤(charge x y l R:ℚ):=by
  unfold charge
  push_cast
  linarith [hdv J0Class4 chamber4_J0,hdv UClass4 chamber4_U,mul_le_mul_of_nonneg_left (hdv (l,0) hch) (Nat.cast_nonneg (α:=ℚ) R)]
 exact_mod_cast hc
end
end Quartz72.Curve
end
end
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScalar -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
section
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
variable{d e l R:ℕ}{P:Poly4}
theorem value_class(h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)
  (hd:P.degreeOf 0≤d)(he:P.degreeOf 3≤e):
  HasCap4 P ((d,0,0,0),e):=by
 intro m hm
 have h0:=(le_degreeOf_of_mem_support 0 hm).trans hd
 have h1:=(le_degreeOf_of_mem_support 1 hm).trans h₁.le
 have h2:=(le_degreeOf_of_mem_support 2 hm).trans h₂.le
 have h3:=(le_degreeOf_of_mem_support 3 hm).trans he
 exact⟨h3,h2,by omega,by omega,by change m 0+m 1+m 2≤d;omega⟩
theorem value_proper(hp:P≠0)(h₁:P.degreeOf 1=0):¬ MvPolynomial.X 1∣P:=by
 rintro ⟨f,hf⟩
 have hn:f≠0:=fun h=>hp (hf.trans (by rw[h,mul_zero]))
 rw[hf,degreeOf_mul_eq (X_ne_zero _) hn,degreeOf_X] at h₁
 simp at h₁
theorem value_charge(d e l R:ℕ):
  charge (ray2,0) ((d,0,0,0),e) (l,0,0,0) R =
   10000*(d:ℤ)+10000*(e:ℤ)+(R:ℤ)*l*e:=by
 simp[charge,I4,M4,M4Z,cap4Z,ray2,J0Class4,UClass4]
 ring
theorem value_plane(M:Model)(G:Family M t)(hlo:0≤M.overhead)
  (hhi:M.overhead≤5526)(hΓ:Γ⊆t)(hp:P≠0)
  (h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)(hd:P.degreeOf 0≤d)
  (he:P.degreeOf 3≤e)(hp0:1≤l)(hl:d≤l+1)(hdp:d<p7000)
  (heps:1000*lamMode1 178305 (131071+M.overhead.toNat) (l,0,0,0)<129*p7000)
  (hk:Kcost1 178305 (131071+M.overhead.toNat) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (selectedJet value M G z) P=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have hir:Irreducible (MvPolynomial.X 1:Poly4):=prime_X.irreducible
 have hy:Chamber4 (((d,0,0,0),e):Class4).1:=by simp[Chamber4]
 have hfix:onPlane (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[onPlane]
 have hkeep:Admissible value (l,0,0,0):=⟨Or.inr rfl,Or.inr rfl⟩
 have hu:I4 (ray2,0) ((d,0,0,0),e) J0Class4 UClass4<(p7000:ℤ):=by
  simpa[I4,M4,M4Z,cap4Z,ray2,J0Class4,UClass4] using hdp
 have hx:Chamber4 ((ray2,0):Class4).1:=chamber4_ray2
 have hv':∀z∈Γ,eval (selectedJet value M G z) (MvPolynomial.X 1)=0:=by
  intro z _
  rw[eval_X]
  rfl
 have h:=curve_count value rfl M G hlo hhi hir hfix (onPlane_fixed h₂)
  (value_proper hp h₁) hx hy hasCap4_X_1 (value_class h₁ h₂ hd he) hkeep
  (by simp[Chamber4]) hp0 heps hk (by change 1+d≤l+2;omega)
  (by change 1+0≤0+1;decide) (by change 0+0=0;decide) (by change 1+0≤0+1;decide) hu hΓ hv' hv
 rw[value_charge] at h
 exact_mod_cast h
end Curve
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
/- QuartzLinear -/
section
open Finset Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
section Transfer
open Matrix
variable{R E D ι:Type*} [CommRing R][Field E][Field D][Fintype ι][DecidableEq ι]
theorem specialize_kernel{j:R →+* E}(hj:Function.Injective j)(ρ:R →+* D)
  (A:Matrix ι ι R){v:ι→E}(hne:v≠0)(hv:(A.map j) *ᵥ v=0):
  ∃w≠0,(A.map ρ) *ᵥ w=0:=by
 have hd:=Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hne,hv⟩
 apply Matrix.exists_mulVec_eq_zero_iff.mpr
 have hz:=hj (((j.map_det A).trans hd).trans (map_zero j).symm)
 exact(ρ.map_det A).symm.trans (by rw[hz,map_zero])
end Transfer
section Linear
variable{k:ℕ}
private abbrev Grid(k:ℕ):=Fin k ⊕ Fin k
private def rows{R:Type*} [CommRing R](s y:Grid k→R):
  Matrix (Grid k) (Grid k) R:=
 Matrix.of fun i=>Sum.elim
  (fun j:Fin k=>y i*s i^j.val)
  (fun j:Fin k=>s i^j.val)
private theorem rows_map{R E:Type*} [CommRing R][CommRing E]
  (s y:Grid k→R)(j:R →+* E):
  (rows s y).map j=rows (j ∘ s) (j ∘ y):=by
 ext i b
 cases b<;>simp only[Matrix.map_apply,rows,Matrix.of_apply,Sum.elim_inl,
  Sum.elim_inr,Function.comp_apply,map_mul,map_pow]
private theorem rows_mul{R:Type*} [CommRing R](s y v:Grid k→R)(i:Grid k):
  (rows s y).mulVec v i =
   y i*(∑j:Fin k,s i^j.val*v (.inl j)) +
    ∑j:Fin k,s i^j.val*v (.inr j):=by
 rw[Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type,mul_sum]
 simp only[Matrix.row,rows,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,mul_assoc]
private theorem rows_injective{E:Type*} [Field E]{s y v:Grid k→E}{d:E}
  (hl:Function.Injective (fun j:Fin k=>s (.inl j)))
  (hr:Function.Injective (fun j:Fin k=>s (.inr j)))
  (he:∀j,y (.inl j)=d)(hne:∀j,y (.inr j)≠d)
  (hv:(rows s y).mulVec v=0):v=0:=by
 have ha:(fun j:Fin k=>d*v (.inl j)+v (.inr j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hl
  intro i
  have h:=congrFun hv (.inl i)
  rw[rows_mul,he,mul_sum] at h
  simp only[mul_add,sum_add_distrib]
  simpa only[Pi.zero_apply,mul_left_comm d] using h
 have hb:(fun j:Fin k=>v (.inl j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hr
  intro i
  have h:=congrFun hv (.inr i)
  rw[rows_mul,Pi.zero_apply] at h
  have hc: ∑j:Fin k,s (.inr i)^j.val*(d*v (.inl j)+v (.inr j))=0:=by
   simp only[show ∀j:Fin k,d*v (.inl j)+v (.inr j)=0 from fun j=>congrFun ha j,
    mul_zero,sum_const_zero]
  simp only[mul_add,sum_add_distrib,←mul_left_comm d,←mul_sum] at hc
  apply(mul_eq_zero.mp (show(y (.inr i)-d) *
    (∑j:Fin k,s (.inr i)^j.val*v (.inl j))=0 by
   rw[sub_mul]
   exact sub_eq_zero.mpr (add_right_cancel (h.trans hc.symm)))).resolve_left
  exact sub_ne_zero.mpr (hne i)
 ext j
 cases j with
 | inl j=>exact congrFun hb j
 | inr j=>
  have h:d*v (.inl j)+v (.inr j)=0:=congrFun ha j
  simpa only[show v (.inl j)=0 from congrFun hb j,mul_zero,zero_add,Pi.zero_apply] using h
private theorem rows_kernel{E:Type*} [Field E]{s y:Grid k→E}
  {P Q:Polynomial E}(hp:P.natDegree<k)(hq:Q.natDegree<k)
  (hn:P≠0∨Q≠0)
  (hv:∀j,y j*P.eval (s j)+Q.eval (s j)=0):
  ∃v≠0,(rows s y).mulVec v=0:=by
 let v:Grid k→E:=Sum.elim (fun j=>P.coeff j.val) (fun j=>Q.coeff j.val)
 refine⟨v,?_,?_⟩
 · intro h
   rcases hn with hn|hn
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inl ⟨_,hp⟩))
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inr ⟨_,hq⟩))
 · funext i
   rw[rows_mul,Pi.zero_apply]
   have h:=hv i
   rw[eval_eq_sum_range' hp,eval_eq_sum_range' hq,←Fin.sum_univ_eq_sum_range,
    ←Fin.sum_univ_eq_sum_range] at h
   simpa only[v,Sum.elim_inl,Sum.elim_inr,mul_comm ((s i)^_)] using h
private theorem choose_distinct{Γ:Finset K}(h:k≤Γ.card):
  ∃f:Fin k→K,Function.Injective f∧ ∀i,f i∈Γ:=by
 obtain⟨f⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin k)≤Fintype.card Γ by simpa using h)
 exact⟨fun i=>(f i).val,Subtype.val_injective.comp f.injective,fun i=>(f i).property⟩
theorem linear_split{e:ℕ}{P Q:Polynomial XField}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,physical (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  SplitAt r g Γ e:=by
 intro i
 by_contra! hbad
 obtain⟨l,hl,hleft⟩:=choose_distinct (k:=e+1) hbad.1
 obtain⟨m,hm,hright⟩:=choose_distinct (k:=e+1) hbad.2
 let z:Grid (e+1)→K:=Sum.elim l m
 have hz (j):z j∈Γ:=by
  cases j with
  | inl j=>exact(mem_filter.mp (hleft j)).1
  | inr j=>exact(mem_filter.mp (hright j)).1
 let s (j):=C (algebraMap K L (z j))
 let y (j):=liftPoly (g (z j))
 let ρ:=evalRingHom (algebraMap K L (P1.node i))
 let ι:=algebraMap (Polynomial L) XField
 have hs:ι ∘ s=seed ∘ z:=by
  funext j
  exact RatFunc.algebraMap_C _
 obtain⟨v,hv₀,hv₁⟩:=rows_kernel (s:=seed ∘ z) (y:=ι ∘ y)
  (Nat.lt_succ_iff.mpr hP) (Nat.lt_succ_iff.mpr hQ) hn (fun j=>hv (z j) (hz j))
 rw[←hs,←rows_map] at hv₁
 obtain⟨u,hu₀,hu₁⟩:=specialize_kernel (RatFunc.algebraMap_injective L) ρ (rows s y) hv₀ hv₁
 rw[rows_map] at hu₁
 have hse (j):(ρ ∘ s) j=algebraMap K L (z j):=eval_C
 have hye (j):(ρ ∘ y) j=algebraMap K L ((g (z j)).eval (P1.node i)):=
  eval_map_apply _ _
 refine hu₀ (rows_injective (d:=algebraMap K L (r i)) ?_ ?_ ?_ ?_ hu₁)
 · intro x y h
   simp only[hse] at h
   exact hl ((algebraMap K L).injective h)
 · intro x y h
   simp only[hse] at h
   exact hm ((algebraMap K L).injective h)
 · intro j
   rw[hye]
   exact congrArg (algebraMap K L) (mem_filter.mp (hleft j)).2
 · intro j h
   rw[hye] at h
   exact(mem_filter.mp (hright j)).2 ((algebraMap K L).injective h)
theorem Input.linear_value(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {e:ℕ}(he:1≤e){P Q:Polynomial XField}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,physical (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  Γ.card<7*e:=
 h.lt_seven hΓ he (linear_split hP hQ hn hv)
end Linear
end

/- QuartzSlices -/
section
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{d:Fin 4 →₀ ℕ}{i j:ℕ}
theorem seed_frob(z:K):seed (σ z)=seed z^p:=by
 change seed (z^p)=seed z^p
 simp only[seed,map_pow]
def tag(d:Fin 4 →₀ ℕ):ℕ:=d 2+p*d 3
def seedDegree(H:Law):ℕ:=degreeOf 2 H+p*degreeOf 3 H
def sliceSupport(H:Law)(i j:ℕ):=
 H.support.filter fun d=>d 0=i∧d 1=j
def slice(H:Law)(i j:ℕ):Polynomial XField:=
 ∑d∈sliceSupport H i j,Polynomial.monomial (tag d) (H.coeff d)
theorem slice_degree(H:Law)(i j:ℕ):(slice H i j).natDegree≤ seedDegree H:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 have hs:d∈H.support:=(mem_filter.mp hd).1
 exact(Polynomial.natDegree_monomial_le _).trans
  (Nat.add_le_add (le_degreeOf_of_mem_support 2 hs)
   (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hs)))
theorem tag_inj(h:degreeOf 2 H<p):Set.InjOn tag (sliceSupport H i j):=by
 intro u hu v hv he
 obtain⟨hu,hu₀,hu₁⟩:=mem_filter.mp hu
 obtain⟨hv,hv₀,hv₁⟩:=mem_filter.mp hv
 have hu₂:=(le_degreeOf_of_mem_support 2 hu).trans_lt h
 have hv₂:=(le_degreeOf_of_mem_support 2 hv).trans_lt h
 unfold tag at he
 unfold Soft.Twist.p at hu₂ hv₂ he
 ext k
 fin_cases k
 · exact hu₀.trans hv₀.symm
 · exact hu₁.trans hv₁.symm
 · change u 2=v 2
   omega
 · change u 3=v 3
   omega
theorem slice_coeff(h:degreeOf 2 H<p)(hd:d∈sliceSupport H i j):
  (slice H i j).coeff (tag d)=H.coeff d:=by
 rw[slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hd,Polynomial.coeff_monomial_same]
 intro u hu hne
 exact Polynomial.coeff_monomial_of_ne _ (fun he=>hne (tag_inj h hd hu he).symm)
theorem slice_ne(h:degreeOf 2 H<p)(hd:d∈H.support):
  slice H (d 0) (d 1)≠0:=by
 have hc:=slice_coeff (i:=d 0) (j:=d 1) h (mem_filter.mpr ⟨hd,rfl,rfl⟩)
 intro hz
 rw[hz,Polynomial.coeff_zero] at hc
 exact(mem_support_iff.mp hd) hc.symm
def jetIndex(d:Fin 4 →₀ ℕ):=(d 0,d 1)
theorem eval_slices(S:Finset (ℕ×ℕ))(hs:∀d∈H.support,jetIndex d∈S)
  (u v:XField)(z:K):
  eval ![u,v,seed z,seed (σ z)] H =
   ∑k∈S,u^k.1*v^k.2*(slice H k.1 k.2).eval (seed z):=by
 rw[eval_eq',←sum_fiberwise_of_maps_to hs]
 refine sum_congr rfl fun k _=> ?_
 rw[slice,Polynomial.eval_finsetSum,mul_sum]
 have he:(H.support.filter fun d=>jetIndex d=k)=sliceSupport H k.1 k.2:=by
  cases k
  ext d
  simp only[mem_filter,sliceSupport,jetIndex,Prod.mk.injEq]
 rw[he]
 refine sum_congr rfl fun d hd=> ?_
 obtain⟨_,hd₀,hd₁⟩:=mem_filter.mp hd
 rw[Polynomial.eval_monomial,Fin.prod_univ_four,hd₀,hd₁]
 change H.coeff d*(u^k.1*v^k.2*seed z^d 2*seed (σ z)^d 3)=_
 rw[seed_frob,tag,pow_add,pow_mul]
 ac_rfl
theorem eval_linear_slices(hu:degreeOf 0 H≤1)(hv:degreeOf 1 H=0)
  (g:Decoders)(z:K):
  eval (point g z) H =
   physical (g z)*(slice H 1 0).eval (seed z)+(slice H 0 0).eval (seed z):=by
 have hs:∀d∈H.support,jetIndex d∈({(1,0),(0,0)}:Finset (ℕ×ℕ)):=by
  intro d hd
  have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv.le
  simp only[jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
 rw[point,eval_slices _ hs]
 simp
theorem Input.linear_law(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hn:H≠0)
  (hu:degreeOf 0 H≤1)(hv:degreeOf 1 H=0)(hm:degreeOf 2 H<p)
  (he:1≤ seedDegree H)(hh:Counts g Γ H):
  Γ.card<7*seedDegree H:=by
 refine h.linear_value hΓ he (slice_degree H 1 0) (slice_degree H 0 0) ?_ ?_
 · obtain⟨d,hd⟩:=support_nonempty.mpr hn
   have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
   have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv.le
   have hc:=slice_ne hm hd
   rw[show d 1=0 by omega] at hc
   rcases show d 0=1∨d 0=0 by omega with h₀|h₀
   · exact .inl (h₀ ▸ hc)
   · exact .inr (h₀ ▸ hc)
 · intro z hz
   rw[←eval_linear_slices hu hv]
   exact hh z hz
end
end
end Quartz72
end

/- QuartzValue -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
def toBase:Law →+* Poly4:=MvPolynomial.map baseFieldEquivRatFunc.symm.toRingHom
def scalarPoint(g:Decoders)(z:K):Fin 4→XField:= ![physical (g z),0,0,seed z]
theorem toBase_support(H:Law):(toBase H).support=H.support:=
 support_map_of_injective _ baseFieldEquivRatFunc.symm.toRingHom.injective
theorem toBase_ne{H:Law}(h:H≠0):toBase H≠0:=by
 rw[←support_nonempty,toBase_support]
 exact support_nonempty.mpr h
theorem toBase_degree(H:Law)(i:Fin 4):degreeOf i (toBase H)=degreeOf i H:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup,toBase_support]
theorem toBase_point(g:Decoders)(z:K):
  baseFieldEquivRatFunc.symm.toRingHom ∘ scalarPoint g z=point4 value g z:=by
 funext i
 apply baseFieldEquivRatFunc.injective
 change baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm _)=_
 rw[AlgEquiv.apply_symm_apply]
 fin_cases i
 · exact(baseFieldEquivRatFunc_algebraMap _).symm
 · exact(map_zero baseFieldEquivRatFunc).symm
 · exact(map_zero baseFieldEquivRatFunc).symm
 · change seed z=baseFieldEquivRatFunc
    (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)))
   rw[baseFieldEquivRatFunc_algebraMap,RatFunc.algebraMap_C]
   rfl
theorem toBase_eval(h:Input r g t B V F a w)(H:Law)(z:K)
  (hv:eval (scalarPoint g z) H=0):
  eval (selectedJet value _ (fromInput h) z) (toBase H)=0:=by
 rw[fromInput_jet,←toBase_point,toBase,←map_eval,hv,map_zero]
end Curve
open Quartz72.Curve
variable{H:Law}{d e l R:ℕ}
theorem Input.scalar_cost(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hp0:1≤l)
  (hl:d≤l+1)(hdp:d<p7000)
  (heps:1000*lamMode1 178305 (131071+(B.natDegree-a)) (l,0,0,0)<129*p7000)
  (hk:Kcost1 178305 (131071+(B.natDegree-a)) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (scalarPoint g z) H=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have ht:(model r (B.natDegree-a)).overhead≤5526:=by
  have:=h.upper
  simp only[model]
  omega
 have h₁':=(toBase_degree H 1).trans h₁
 have h₂':=(toBase_degree H 2).trans h₂
 have hd':=(toBase_degree H 0).le.trans hd
 have he':=(toBase_degree H 3).le.trans he
 have hm:(model r (B.natDegree-a)).overhead.toNat=B.natDegree-a:=by simp[model]
 exact value_plane _ (fromInput h) (by simp[model]) ht hΓ (toBase_ne hp)
  h₁' h₂' hd' he' hp0 hl hdp (by rw[hm];exact heps) (by rw[hm];exact hk)
  (fun z hz=>toBase_eval h H z (hv z hz))
theorem Input.scalar_small(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hlo:2≤d)(hhi:d≤448)
  (hv:∀z∈Γ,eval (scalarPoint g z) H=0):
  10000*Γ.card≤10000*d+10000*e+89000*(d-1)*e:=by
 have hb:=h.upper
 obtain⟨heps,hk⟩:=value_cost (d:=d-1) (k:=131071+(B.natDegree-a))
  (by omega) (by omega)
 exact h.scalar_cost hΓ hp h₁ h₂ hd he (by omega) (by omega) (hhi.trans_lt (by decide))
  heps hk hv
end Quartz72
end
