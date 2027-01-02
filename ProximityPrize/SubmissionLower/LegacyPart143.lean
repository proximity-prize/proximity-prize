-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart142
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace lQm
open a6C dHs lEQ lQj lQk MvPolynomial
open scoped Polynomial RatFunc TensorProduct
noncomputable section
attribute [local instance] Polynomial.algebra
private abbrev dJ1:=RatFunc SeedField
private abbrev lP5:=RatFunc dJ1
private local instance (priority:=high) lTk (I:Ideal dJB):Algebra (Polynomial dJ1) (lQ3 I):=
 (Polynomial.aeval (lTo I):_ →ₐ[dJ1] lQ3 I).toRingHom.toAlgebra
private local instance (priority:=high) l1U (I:Ideal dJB):
  Module (Polynomial dJ1) (lQ3 I):=
 (lTk I).toModule
private abbrev Fibre(I:Ideal dJB):=
 letI:Algebra (Polynomial dJ1) (lQ3 I):=lTk I
 lP5 ⊗[(Polynomial dJ1)] lQ3 I
private abbrev l1V(I:Ideal dJB):Ideal lE6:=
 I.map lF1⊔Ideal.span {lF4,lF3}
private def l1W(I:Ideal dJB):lE6 →+* lEZ I:=
 Ideal.Quotient.mk (l1V I)
private theorem l1Y(I:Ideal dJB):l1W I lF4=0:=
 Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
private theorem l1X(I:Ideal dJB):l1W I lF3=0:=
 Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
private abbrev l12(I:Ideal dJB):lP5 →+* lEZ I:=
 (algebraMap lE7 (lEZ I)).comp coefficients.toRingHom
private theorem l13(I:Ideal dJB)(a:FX):
  l12 I (RatFunc.C (RatFunc.C (algebraMap FX SeedField a))) =
   l1W I (C (algebraMap FX lE7 a)):=by
 change l1W I (C (coefficients (RatFunc.C (RatFunc.C (algebraMap FX SeedField a)))))=_
 rw[lRM]
private theorem l15(I:Ideal dJB)(i:Fin 2):
  l12 I (RatFunc.C (RatFunc.C (dIt i))) =
   l1W I (C (lGe (![0,2] i))):=by
 change l1W I (C (coefficients (RatFunc.C (RatFunc.C (dIt i)))))=_
 rw[lRT]
private theorem l16(I:Ideal dJB):
  l12 I (RatFunc.C RatFunc.X)=l1W I (C (lGe 1)):=by
 change l1W I (C (coefficients (RatFunc.C RatFunc.X)))=_
 rw[lRU]
private theorem l14(I:Ideal dJB):
  l12 I RatFunc.X=l1W I (C (lGe 3)):=by
 change l1W I (C (coefficients RatFunc.X))=_
 rw[lRO]
private def l2b(I:Ideal dJB):lQY →+* lEZ I:=
 eval₂Hom ((l12 I).comp (RatFunc.C.comp RatFunc.C)) (fun i=>l1W I (MvPolynomial.X i))
private theorem l2c(I:Ideal dJB):
  (l2b I).comp lWd=(l1W I).comp lF1:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simpa only[RingHom.comp_apply,lWd,lF1,map_C,l2b,eval₂Hom_C]
    using l13 I a
 · intro i
   simp[l2b,lWd,lF1]
private def l2d(I:Ideal dJB):dJM I →+* lEZ I:=
 Ideal.Quotient.lift (lWr I) (l2b I) <| by
  change lWr I≤RingHom.ker (l2b I)
  apply sup_le
  · rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,l2c]
    intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
     (Ideal.mem_sup_left (Ideal.mem_map_of_mem lF1 hp))
  · rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    simp only[lF8,map_sub,map_add,map_mul,l2b,eval₂Hom_C,eval₂Hom_X']
    change l1W I (MvPolynomial.X 0) +
     l12 I (RatFunc.C (RatFunc.C (dIt 0)))*l1W I (MvPolynomial.X 1) -
     l12 I (RatFunc.C (RatFunc.C (dIt 1)))=0
    rw[l15 I 0,l15 I 1]
    change l1W I (MvPolynomial.X 0)+l1W I (C (lGe 0)) *
     l1W I (MvPolynomial.X 1)-l1W I (C (lGe 2))=0
    simpa only[lF4,map_sub,map_add,map_mul] using l1Y I
private theorem l2e(I:Ideal dJB)(p:lQY):
  l2d I (Ideal.Quotient.mk (lWr I) p)=l2b I p:=
 rfl
private def tensorLift{R A B T:Type} [CommRing R][CommRing A][CommRing B]
  [CommRing T][Algebra R A][Algebra R B]
  (f:A →+* T)(g:B →+* T)
  (h:f.comp (algebraMap R A)=g.comp (algebraMap R B)):A ⊗[R] B →+* T:=by
 letI:Algebra R T:=(f.comp (algebraMap R A)).toAlgebra
 let f':A →ₐ[R] T:={ f with commutes':=fun _=>rfl }
 let g':B →ₐ[R] T:={ g with commutes':=fun r=>(RingHom.congr_fun h r).symm }
 exact(Algebra.TensorProduct.lift (S:=R) f' g' (fun _ _=>Commute.all _ _)).toRingHom
private theorem tensorLift_tmul{R A B T:Type} [CommRing R][CommRing A][CommRing B]
  [CommRing T][Algebra R A][Algebra R B]
  (f:A →+* T)(g:B →+* T)(h:f.comp (algebraMap R A)=g.comp (algebraMap R B))
  (a:A)(b:B):tensorLift f g h (a ⊗ₜ[R] b)=f a*g b:=
 rfl
private def l2g(I:Ideal dJB):lQ3 I →+* lEZ I:=
 tensorLift ((l12 I).comp RatFunc.C) (l2d I) <| by
  apply RingHom.ext
  intro a
  change l12 I (RatFunc.C (algebraMap SeedField dJ1 a)) =
   l2d I (Ideal.Quotient.mk (lWr I) (C a))
  rw[l2e,l2b,eval₂Hom_C,RatFunc.algebraMap_eq_C]
  rfl
private theorem l2h(I:Ideal dJB):
  l2g I (lTo I)=l12 I RatFunc.X:=by
 apply sub_eq_zero.mp
 simp only[lV4,map_add,l2g,tensorLift_tmul,map_one,one_mul,
  lWk,l2e,l2b,eval₂Hom_X']
 change l1W I (MvPolynomial.X 2) +
  l12 I (RatFunc.C RatFunc.X)*l1W I (MvPolynomial.X 3) -
  l12 I RatFunc.X=0
 rw[l16,l14]
 simpa only[lF3,map_sub,map_add,map_mul] using l1X I
private def toMixed(I:Ideal dJB):Fibre I →+* lEZ I:=
 tensorLift (R:=(Polynomial dJ1)) (l12 I) (l2g I) <| by
  apply Polynomial.ringHom_ext
  · intro a
    change l12 I (algebraMap (Polynomial dJ1) lP5 (Polynomial.C a)) =
     l2g I (Polynomial.aeval (lTo I) (Polynomial.C a))
    rw[RatFunc.algebraMap_C,Polynomial.aeval_C,Algebra.TensorProduct.algebraMap_apply]
    simp only[l2g,tensorLift_tmul,map_one,mul_one]
    rfl
  · change l12 I (algebraMap (Polynomial dJ1) lP5 Polynomial.X) =
     l2g I (Polynomial.aeval (lTo I) Polynomial.X)
    rw[RatFunc.algebraMap_X,Polynomial.aeval_X,l2h]
private abbrev l1O(I:Ideal dJB):lP5 →+* Fibre I:=
 algebraMap lP5 (Fibre I)
private abbrev l1R(I:Ideal dJB):lQ3 I →+* Fibre I:=
 Algebra.TensorProduct.includeRight.toRingHom
private abbrev l2f(I:Ideal dJB):dJM I →+* lQ3 I:=
 Algebra.TensorProduct.includeRight.toRingHom
private abbrev l1P(I:Ideal dJB):dJM I →+* Fibre I:=
 (l1R I).comp (l2f I)
private theorem l1T(I:Ideal dJB)(a:dJ1):
  l1R I (algebraMap dJ1 (lQ3 I) a) =
   l1O I (RatFunc.C a):=by
 have h:l1O I (algebraMap (Polynomial dJ1) lP5 (Polynomial.C a)) =
   l1R I (algebraMap (Polynomial dJ1) (lQ3 I) (Polynomial.C a)):=
  RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
   (R:=(Polynomial dJ1)) (A:=lP5) (B:=lQ3 I)) (Polynomial.C a)
 rw[RatFunc.algebraMap_C,
  show algebraMap (Polynomial dJ1) (lQ3 I) (Polynomial.C a) =
   algebraMap dJ1 (lQ3 I) a from Polynomial.aeval_C _ _] at h
 exact h.symm
private theorem l1Q(I:Ideal dJB)(a:SeedField):
  l1P I (Ideal.Quotient.mk (lWr I) (C a)) =
   l1O I (RatFunc.C (RatFunc.C a)):=by
 have h:=RingHom.congr_fun
  (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R:=SeedField)
   (A:=dJ1) (B:=dJM I)) a
 change l1R I (Algebra.TensorProduct.includeRight (algebraMap SeedField (dJM I) a))=_
 rw[←show Algebra.TensorProduct.includeLeftRingHom (algebraMap SeedField dJ1 a) =
   (Algebra.TensorProduct.includeRight (B:=dJM I) (A:=dJ1))
    (algebraMap SeedField (dJM I) a) from h]
 exact(l1T I _).trans (by rw[RatFunc.algebraMap_eq_C])
private theorem l1S(I:Ideal dJB):
  l1R I (lTo I)=l1O I RatFunc.X:=by
 have h:l1O I (algebraMap (Polynomial dJ1) lP5 Polynomial.X) =
   l1R I (algebraMap (Polynomial dJ1) (lQ3 I) Polynomial.X):=
  RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
   (R:=(Polynomial dJ1)) (A:=lP5) (B:=lQ3 I)) Polynomial.X
 rw[RatFunc.algebraMap_X,
  show algebraMap (Polynomial dJ1) (lQ3 I) Polynomial.X =
   lTo I from Polynomial.aeval_X _] at h
 exact h.symm
private abbrev l10(I:Ideal dJB):lE7 →+* Fibre I:=
 (l1O I).comp coefficients.symm.toRingHom
private def l17(I:Ideal dJB):lE6 →+* Fibre I:=
 eval₂Hom (l10 I) (fun i=>l1P I (lWk I i))
private theorem l11(I:Ideal dJB)(i:Fin 2):
  l10 I (lGe (![0,2] i)) =
   l1O I (RatFunc.C (RatFunc.C (dIt i))):=by
 change l1O I (coefficients.symm (lGe (![0,2] i)))=_
 rw[←lRT i,RingEquiv.symm_apply_apply]
private theorem l18(I:Ideal dJB):
  (l17 I).comp lF1=(l1P I).comp (lWC I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   change l17 I (MvPolynomial.map (algebraMap FX lE7) (C a)) =
    l1P I (Ideal.Quotient.mk (lWr I) (MvPolynomial.map (algebraMap FX SeedField) (C a)))
   rw[map_C,map_C,l17,eval₂Hom_C,l1Q]
   change l1O I (coefficients.symm (algebraMap FX lE7 a))=_
   rw[←lRM a,RingEquiv.symm_apply_apply]
 · intro i
   change l17 I (MvPolynomial.map (algebraMap FX lE7) (MvPolynomial.X i)) =
    l1P I (Ideal.Quotient.mk (lWr I)
     (MvPolynomial.map (algebraMap FX SeedField) (MvPolynomial.X i)))
   rw[map_X,map_X,l17,eval₂Hom_X']
   rfl
private theorem l2a(I:Ideal dJB):
  l17 I lF4=0:=by
 have h:Ideal.Quotient.mk (lWr I) (lF8 0 1)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
 have h₀:l10 I (lGe 0)=l1O I (RatFunc.C (RatFunc.C (dIt 0))):=
  l11 I 0
 have h₂:l10 I (lGe 2)=l1O I (RatFunc.C (RatFunc.C (dIt 1))):=
  l11 I 1
 have h':=congrArg (l1P I) h
 simp only[lF8,map_add,map_mul,map_sub,map_zero,l1Q] at h'
 simpa only[lF4,l17,map_add,map_mul,map_sub,eval₂Hom_C,
  eval₂Hom_X',h₀,h₂,lWk] using h'
private theorem l19(I:Ideal dJB):
  l17 I lF3=0:=by
 have h₁:l10 I (lGe 1)=l1O I (RatFunc.C RatFunc.X):=by
  change l1O I (coefficients.symm (lGe 1))=_
  rw[←lRU,RingEquiv.symm_apply_apply]
 have h₃:l10 I (lGe 3)=l1O I RatFunc.X:=by
  change l1O I (coefficients.symm (lGe 3))=_
  rw[←lRO,RingEquiv.symm_apply_apply]
 have h:=sub_eq_zero.mpr (l1S I)
 have hm:lTo I=l2f I (lWk I 2) +
   algebraMap dJ1 (lQ3 I) RatFunc.X*l2f I (lWk I 3):=by
  simp[lV4,Algebra.TensorProduct.algebraMap_apply]
 rw[hm,map_add,map_mul,l1T] at h
 simpa only[lF3,l17,map_add,map_mul,map_sub,eval₂Hom_C,
  eval₂Hom_X',h₁,h₃,l1P,RingHom.comp_apply] using h
private def toFibre(I:Ideal dJB):lEZ I →+* Fibre I:=
 Ideal.Quotient.lift (l1V I) (l17 I) <| by
  change l1V I≤RingHom.ker (l17 I)
  apply sup_le
  · rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,l18]
    intro p hp
    have hz:Ideal.Quotient.mk (lWr I) (lWd p)=0:=
     Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem lWd hp))
    change l1P I (lWC I p)=0
    exact(congrArg (l1P I) hz).trans (map_zero _)
  · rw[Ideal.span_insert,sup_le_iff]
    exact⟨(Ideal.span_singleton_le_iff_mem _).mpr (l2a I),
     (Ideal.span_singleton_le_iff_mem _).mpr (l19 I)⟩
private theorem toMixed_scalar(I:Ideal dJB)(a:lP5):
  toMixed I (l1O I a)=l12 I a:=by
 change toMixed I (a ⊗ₜ[(Polynomial dJ1)] 1)=_
 simp only[toMixed,tensorLift_tmul,map_one,mul_one]
private theorem toMixed_slope(I:Ideal dJB)(b:lQ3 I):
  toMixed I (l1R I b)=l2g I b:=by
 change toMixed I (1 ⊗ₜ[(Polynomial dJ1)] b)=_
 simp only[toMixed,tensorLift_tmul,map_one,one_mul]
private theorem l2j(I:Ideal dJB)(b:dJM I):
  l2g I (l2f I b)=l2d I b:=by
 change l2g I (1 ⊗ₜ[SeedField] b)=_
 simp only[l2g,tensorLift_tmul,map_one,one_mul]
private theorem l2i(I:Ideal dJB)(a:dJ1):
  l2g I (algebraMap dJ1 (lQ3 I) a)=l12 I (RatFunc.C a):=by
 change l2g I (a ⊗ₜ[SeedField] 1)=_
 simp only[l2g,tensorLift_tmul,map_one,mul_one]
 rfl
private theorem toMixed_seed(I:Ideal dJB)(b:dJM I):
  toMixed I (l1P I b)=l2d I b:=by
 change toMixed I (l1R I (l2f I b))=_
 rw[toMixed_slope,l2j]
private theorem toMixed_coord(I:Ideal dJB)(i:Fin 4):
  toMixed I (l1P I (lWk I i))=l1W I (MvPolynomial.X i):=by
 rw[toMixed_seed,lWk,l2e,l2b,eval₂Hom_X']
private theorem toFibre_mk(I:Ideal dJB)(p:lE6):
  toFibre I (l1W I p)=l17 I p:=
 rfl
private theorem toFibre_scalar(I:Ideal dJB)(a:lE7):
  toFibre I (algebraMap lE7 (lEZ I) a)=l1O I (coefficients.symm a):=
 eval₂Hom_C _ _ _
private theorem toFibre_scalarToMixed(I:Ideal dJB)(a:lP5):
  toFibre I (l12 I a)=l1O I a:=by
 change toFibre I (algebraMap lE7 (lEZ I) (coefficients a))=_
 rw[toFibre_scalar,RingEquiv.symm_apply_apply]
private def lSr(I:Ideal dJB):Fibre I ≃+* lEZ I:=
 RingEquiv.ofRingHom (toMixed I) (toFibre I)
  (by
   apply Ideal.Quotient.ringHom_ext
   apply MvPolynomial.ringHom_ext
   · intro a
     change toMixed I (toFibre I (algebraMap lE7 (lEZ I) a)) =
      algebraMap lE7 (lEZ I) a
     rw[toFibre_scalar,toMixed_scalar]
     simp[l12]
   · intro i
     change toMixed I (toFibre I (l1W I (MvPolynomial.X i)))=l1W I (MvPolynomial.X i)
     rw[toFibre_mk,l17,eval₂Hom_X',toMixed_coord])
  (by
   apply Algebra.TensorProduct.ringHom_ext
   · apply RingHom.ext
     intro a
     change toFibre I (toMixed I (l1O I a))=l1O I a
     rw[toMixed_scalar,toFibre_scalarToMixed]
   · apply Algebra.TensorProduct.ringHom_ext
     · apply RingHom.ext
       intro a
       change toFibre I (toMixed I (l1R I (algebraMap dJ1 (lQ3 I) a)))=_
       rw[toMixed_slope,l2i,toFibre_scalarToMixed]
       exact(l1T I a).symm
     · apply Ideal.Quotient.ringHom_ext
       apply MvPolynomial.ringHom_ext
       · intro a
         change toFibre I (toMixed I (l1P I (Ideal.Quotient.mk (lWr I) (C a)))) =
          l1P I (Ideal.Quotient.mk (lWr I) (C a))
         rw[toMixed_seed,l2e,l2b,eval₂Hom_C,l1Q]
         exact toFibre_scalarToMixed I _
       · intro i
         change toFibre I (toMixed I (l1P I (lWk I i)))=l1P I (lWk I i)
         rw[toMixed_coord,toFibre_mk,l17,eval₂Hom_X'])
theorem proof:lQk.c3:=by
 intro I
 change Module.finrank lP5 (Fibre I)=Module.finrank lE7 (lEZ I)
 apply Algebra.finrank_eq_of_equiv_equiv coefficients (lSr I)
 apply RingHom.ext
 intro a
 change l12 I a=toMixed I (l1O I a)
 exact(toMixed_scalar I a).symm
end
end lQm
end
end
section
section Merged_Fast061
set_option autoImplicit true
section
namespace lGo
noncomputable section
open K1 a6C lER lES Polynomial
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
def c2:Prop:=
 ∀(f:Equation),Irreducible f→0<f.natDegree→f.natDegree<p →
  ∃(g:lEC) (a:(Polynomial L)),lEK f g a ∧
   lE3 (C f) (lGA g) ∧
   lE5 (C f) ⟨0,f.natDegree,0,lFV f⟩ ∧
   lE5 (lGA g) ⟨0,f.natDegree,1,lFV f⟩
end
end lGo
end
section
namespace l1N
noncomputable section
open K1 a6C lER lES lGo Polynomial
private theorem l1Z(f:Equation)(j:ℕ):
  lE5 (C f) ⟨0,f.natDegree,j,lFV f⟩:=by
 intro v y hv
 cases v with
 | zero=>
  rw[coeff_C_zero] at hv
  change y+0≤f.natDegree∧0≤j ∧
   (((C f:Jet).coeff 0).coeff y).totalDegree≤lFV f
  rw[coeff_C_zero,Nat.add_zero]
  exact⟨le_natDegree_of_ne_zero hv,Nat.zero_le j,
   Finset.le_sup (f:=fun i=>(f.coeff i).totalDegree)
    (Polynomial.mem_support_iff.mpr hv)⟩
 | succ v=>
  rw[coeff_C_succ,coeff_zero] at hv
  exact(hv rfl).elim
theorem proof:lGo.c2:=by
 intro f hi hd hp
 obtain⟨g,a,ha,hproper,_⟩:=lNR.lPa f hi hd hp
 refine⟨g,a,ha,hproper,l1Z f 0, ?_⟩
 change lE5 (lNR.lN0 g) ⟨0,f.natDegree,1,lFV f⟩
 exact lNR.lN1 hproper.left_ne (l1Z f 1)
  le_rfl (dvd_refl (C f:Jet)) ha
end
end l1N
end
end Merged_Fast061
end
