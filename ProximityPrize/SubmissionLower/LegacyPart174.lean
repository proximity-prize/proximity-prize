import ProximityPrize.SubmissionLower.LegacyPart172
import ProximityPrize.SubmissionLower.LegacyPart065
import ProximityPrize.SubmissionLower.LegacyPart111
import Mathlib.Algebra.EuclideanDomain.Basic
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace Bezoutian4Cap7014
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite zero_mem_Support4Cap support4Cap_deg4Cap_sets)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)
open K1_14 (L)
open SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000 CurveFiberDeg7000 TameJung7000
open CurveRR7000 CurveRRConst7000 BezoutianSpan4Cap7014
open Bezoutian3Cap7000 (charP_L prime_p7000 ringChar_L charP_baseField charP_ratZ baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap ratZEquivRatFunc ratZEquivRatFunc_algebraMap_poly ratZEquivRatFunc_algebraMap_base ratZEquivRatFunc_X ratZEquivK0Field ratZEquivK0Field_z poly4SubmonoidZ toPoly3Z_aeval_X3 toPoly3Z_X_lt toPoly3Z_C embed3 proj3 toPoly3Z_monomial_embed3 toPoly3Z_coeff_eq toPoly3Z_injective isLocalization_poly3Z exists_notMem_biUnion_of_infinite finrank_rrSpace_le_deg_add_constRank poly_coeff_one_eq_of_linear_sandwich)
section CurveK4Setup
lemma isPrime_map_toPoly3Z{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  (C.map toPoly3Z).IsPrime:=by
 let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=isLocalization_poly3Z
 have hdisj:Disjoint (poly4SubmonoidZ:Set Poly4) (C:Set Poly4):=by
  rw[Set.disjoint_left]
  rintro _ ⟨f,hf,rfl⟩ hmem
  exact hC.dom_z f hf hmem
 exact IsLocalization.isPrime_of_isPrime_disjoint poly4SubmonoidZ Poly3Z C hC.isPrime hdisj
lemma comap_map_toPoly3Z{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  (C.map toPoly3Z).comap toPoly3Z=C:=by
 let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=isLocalization_poly3Z
 apply le_antisymm
 · intro p hp
   change toPoly3Z p∈C.map (algebraMap Poly4 Poly3Z) at hp
   rw[IsLocalization.mem_map_algebraMap_iff poly4SubmonoidZ Poly3Z] at hp
   obtain⟨⟨⟨c,hcC⟩,⟨s,f,hf,rfl⟩⟩,hEq⟩:=hp
   have hmul:Polynomial.aeval (MvPolynomial.X 3) f*p=c:=
    toPoly3Z_injective (by rw[map_mul,mul_comm];exact hEq)
   have hmem:Polynomial.aeval (MvPolynomial.X 3) f*p∈C:=hmul ▸ hcC
   exact(hC.isPrime.mem_or_mem hmem).resolve_left (hC.dom_z f hf)
 · exact Ideal.le_comap_map
lemma isMaximal_map_toPoly3Z{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  (C.map toPoly3Z).IsMaximal:=by
 have:(C.map toPoly3Z).IsPrime:=isPrime_map_toPoly3Z hC
 have:IsDomain (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.isDomain _
 have:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 have:Algebra.IsIntegral RatZ (Poly3Z ⧸ C.map toPoly3Z):=
  Algebra.IsIntegral.of_finite RatZ _
 have hinj:Function.Injective (algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z)):=
  RingHom.injective _
 have hfield:IsField (Poly3Z ⧸ C.map toPoly3Z):=
  (Algebra.IsIntegral.isField_iff_isField (R:=RatZ) (S:=Poly3Z ⧸ C.map toPoly3Z) hinj).mp
   (Field.toIsField RatZ)
 exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient (C.map toPoly3Z)).mpr hfield
structure CurveK4{T k:ℕ} {L0:Cap4} (C:Ideal Poly4) (_hC:IsolatedCurve22J_7014 T k L0 C) where
 val:Poly3Z ⧸ C.map toPoly3Z
namespace CurveK4
variable{T k:ℕ}{L0:Cap4}(C:Ideal Poly4)(hC:IsolatedCurve22J_7014 T k L0 C)
def equivQuot:CurveK4 C hC ≃ (Poly3Z ⧸ C.map toPoly3Z) where
 toFun:=CurveK4.val
 invFun:=CurveK4.mk
 left_inv _:=rfl
 right_inv _:=rfl
instance instField:Field (CurveK4 C hC):=
 letI:(C.map toPoly3Z).IsMaximal:=isMaximal_map_toPoly3Z hC
 letI:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 (equivQuot C hC).field
def ringEquivQuot:CurveK4 C hC ≃+* (Poly3Z ⧸ C.map toPoly3Z) where
 toFun:=CurveK4.val
 invFun:=CurveK4.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
def mkQuot:Poly3Z →+* CurveK4 C hC:=
 (ringEquivQuot C hC).symm.toRingHom.comp (Ideal.Quotient.mk (C.map toPoly3Z))
instance instAlgebraRatZ:Algebra RatZ (CurveK4 C hC):=
 ((mkQuot C hC).comp MvPolynomial.C).toAlgebra
instance instAlgebraK0:Algebra (K0Field L) (CurveK4 C hC):=
 ((algebraMap RatZ (CurveK4 C hC)).comp ratZEquivK0Field.symm.toRingHom).toAlgebra
instance instAlgebraL:Algebra L (CurveK4 C hC):=
 ((algebraMap (K0Field L) (CurveK4 C hC)).comp (algebraMap L (K0Field L))).toAlgebra
instance instIsScalarTowerLK0:IsScalarTower L (K0Field L) (CurveK4 C hC):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
def fromPoly4:Poly4 →+* CurveK4 C hC:=
 (mkQuot C hC).comp toPoly3Z
lemma fromPoly4_eq_mk_toPoly3Z(p:Poly4):
  fromPoly4 C hC p=CurveK4.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p)):=rfl
lemma fromPoly4_C(r:BaseField):
  fromPoly4 C hC (MvPolynomial.C r) =
   algebraMap RatZ (CurveK4 C hC) (algebraMap BaseField RatZ r):=by
 rw[fromPoly4_eq_mk_toPoly3Z,toPoly3Z_C];rfl
lemma fromPoly4_X3:
  fromPoly4 C hC (MvPolynomial.X (3:Fin 4)) =
   algebraMap (K0Field L) (CurveK4 C hC) (K0Field.z0 L):=by
 rw[fromPoly4_eq_mk_toPoly3Z]
 have h1:toPoly3Z (MvPolynomial.X (3:Fin 4)) =
   MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X):=by
  unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_X'];rfl
 rw[h1]
 change algebraMap RatZ (CurveK4 C hC) (algebraMap (Polynomial BaseField) RatZ Polynomial.X) =
  algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (K0Field.z0 L))
 rw[←ratZEquivK0Field_z,AlgEquiv.symm_apply_apply]
lemma fromPoly4_C_baseField(r:BaseField):
  fromPoly4 C hC (MvPolynomial.C r) =
   algebraMap (K0Field L) (CurveK4 C hC)
    (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)):=by
 rw[fromPoly4_C]
 change algebraMap RatZ (CurveK4 C hC) (algebraMap BaseField RatZ r) =
  algebraMap RatZ (CurveK4 C hC)
   (ratZEquivK0Field.symm (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)))
 congr 1
 apply ratZEquivK0Field.injective
 rw[AlgEquiv.apply_symm_apply]
 unfold ratZEquivK0Field
 rw[AlgEquiv.trans_apply,ratZEquivRatFunc_algebraMap_base]
 rfl
lemma ker_fromPoly4:RingHom.ker (fromPoly4 C hC)=C:=by
 ext p
 rw[RingHom.mem_ker,fromPoly4_eq_mk_toPoly3Z]
 change CurveK4.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p))=CurveK4.mk 0↔p∈C
 rw[show(CurveK4.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p))=CurveK4.mk 0)↔
   Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p)=0 from
   ⟨fun h=>congr_arg CurveK4.val h,fun h=>congr_arg CurveK4.mk h⟩,
  Ideal.Quotient.eq_zero_iff_mem]
 have h:=comap_map_toPoly3Z hC
 exact⟨fun hp=>by rw[←h];exact hp,fun hp=>by rw[←h] at hp;exact hp⟩
def toQuotEquiv:CurveK4 C hC ≃ₗ[RatZ] (Poly3Z ⧸ C.map toPoly3Z) where
 toFun:=CurveK4.val
 invFun:=CurveK4.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' r x:=by
  obtain⟨p,hp⟩:=Ideal.Quotient.mk_surjective x.val
  change Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.C r)*x.val=r•x.val
  rw[←hp, ←map_mul, ←MvPolynomial.smul_eq_C_mul]
  exact map_smul (Ideal.Quotient.mkₐ RatZ (C.map toPoly3Z)) r p
instance instFiniteDimensionalRatZ:FiniteDimensional RatZ (CurveK4 C hC):=
 haveI:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 (toQuotEquiv C hC).symm.finiteDimensional
instance instFiniteDimensionalK0:FiniteDimensional (K0Field L) (CurveK4 C hC):=by
 obtain ⟨s,hs⟩:=Module.Finite.fg_top (R:=RatZ) (M:=CurveK4 C hC)
 refine Module.Finite.of_fg_top ⟨s, ?_⟩
 rw [eq_top_iff]
 intro x _
 have hx:x∈Submodule.span RatZ (s:Set (CurveK4 C hC)):=by rw [hs]; trivial
 refine Submodule.span_induction
  (p:=fun y _ => y∈Submodule.span (K0Field L) (s:Set (CurveK4 C hC)))
  (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
  (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
  (fun r y _ hy => ?_) hx
 have hsmul:r•y=(ratZEquivK0Field r)•y:=by
  rw [Algebra.smul_def,Algebra.smul_def]
  change algebraMap RatZ (CurveK4 C hC) r*y =
   algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r))*y
  rw [AlgEquiv.symm_apply_apply]
 rw [hsmul]
 exact Submodule.smul_mem _ _ hy
lemma finrank_K0_eq:
  Module.finrank (K0Field L) (CurveK4 C hC)=Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z):=by
 let b:=Module.finBasis RatZ (CurveK4 C hC)
 let e:CurveK4 C hC ≃ₗ[K0Field L] (Fin (Module.finrank RatZ (CurveK4 C hC))→K0Field L):=
  { toFun:=fun x i=>ratZEquivK0Field (b.repr x i)
    invFun:=fun v=> ∑i,(ratZEquivK0Field.symm (v i))•b i
    map_add':=fun x y=>funext fun i=>by simp[map_add]
    map_smul':=fun r x=>funext fun i=>by
     have hsmul:r•x=(ratZEquivK0Field.symm r)•x:=by
      rw[Algebra.smul_def,Algebra.smul_def];rfl
     rw[hsmul,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,
      AlgEquiv.apply_symm_apply];rfl
    left_inv:=fun x=>by
     dsimp only
     conv_rhs=>rw[←b.sum_repr x]
     refine Finset.sum_congr rfl fun i _=>by rw[AlgEquiv.symm_apply_apply]
    right_inv:=fun v=>funext fun i=>by
     dsimp only
     rw[map_sum]
     change ratZEquivK0Field ((Finsupp.applyAddHom i)
      (∑x,b.repr (ratZEquivK0Field.symm (v x)•b x)))=v i
     rw[map_sum,Finset.sum_eq_single i]
     · simp[AlgEquiv.apply_symm_apply]
     · intro j _ hji;simp[hji.symm]
     · intro hnot;exact absurd (Finset.mem_univ i) hnot }
 rw[e.finrank_eq,Module.finrank_fin_fun,(toQuotEquiv C hC).finrank_eq]
instance instIsSeparableK0:Algebra.IsSeparable (K0Field L) (CurveK4 C hC):=by
 have:CharP RatZ p7000:=charP_ratZ
 have:CharP (K0Field L) p7000:=
  charP_of_injective_ringHom ratZEquivK0Field.toRingHom.injective p7000
 have hlt:Module.finrank (K0Field L) (CurveK4 C hC)<p7000:=by
  rw[finrank_K0_eq C hC];exact hC.deg_lt_p
 exact Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char prime_p7000 hlt
lemma tame_K0:
  ringChar L=0∨Module.finrank (K0Field L) (CurveK4 C hC)<ringChar L:=by
 right
 rw[ringChar_L,finrank_K0_eq C hC]
 exact hC.deg_lt_p
end CurveK4
end CurveK4Setup
section BezoutianBridge
theorem support4Cap3_spans_curveK{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  Submodule.span (RatFunc (RatFunc L))
   ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
    (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
     Support4Cap3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2)= ⊤ := by
 have:(C.map toPoly3Z).IsMaximal:=isMaximal_map_toPoly3Z hC
 let:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 have:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 have:CharP RatZ p7000:=charP_ratZ
 have:Algebra.IsSeparable RatZ (Poly3Z ⧸ C.map toPoly3Z):=
  Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char prime_p7000 hC.deg_lt_p
 obtain⟨s,P,_,hs1,hs2,hs3,hs4,hP,hmin⟩:=hC.isolated
 have hspan_ratZ:=
  BezoutianSpan4Cap7014.support4Cap3_spans_of_isMinimalPrime (C.map toPoly3Z) L0 s P
   hs1 hs2 hs3 hs4 hP hmin
 rw[eq_top_iff]
 intro x _
 let xQ:Poly3Z ⧸ C.map toPoly3Z:=
  CurveK4.toQuotEquiv C hC ((TameJung7000.toFX L (CurveK4 C hC)).symm x)
 have hx_mem:xQ∈Submodule.span RatZ
   ((fun α=>Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))) ''
    Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2):=by
  rw[hspan_ratZ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun y _=>
   TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y) ∈
    Submodule.span (RatFunc (RatFunc L))
     ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
      (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
       Support4Cap3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2))
  (by
   rintro _ ⟨α,hα,rfl⟩
   refine Submodule.subset_span ⟨α,hα, ?_⟩
   change TameJung7000.toFX L (CurveK4 C hC)
     (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 α) 1)) =
    TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm
     (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))))
   congr 1
   rw[CurveK4.fromPoly4_eq_mk_toPoly3Z,toPoly3Z_monomial_embed3];rfl)
  (by rw[map_zero,map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add,map_add];exact Submodule.add_mem _ ha hb)
  (fun r y _ hy=>by
   have hsmul:TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm (r•y)) =
     (ratZEquivRatFunc r) •
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y):=by
    rw[map_smul]
    change TameJung7000.toFX L (CurveK4 C hC)
      (algebraMap RatZ (CurveK4 C hC) r*(CurveK4.toQuotEquiv C hC).symm y) =
     algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (ratZEquivRatFunc r) *
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y)
    rw[map_mul]
    congr 1
    change algebraMap RatZ (CurveK4 C hC) r =
     algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r))
    rw[AlgEquiv.symm_apply_apply]
   rw[hsmul]
   exact Submodule.smul_mem _ _ hy) hx_mem
 simpa[xQ] using hmem
end BezoutianBridge
section Deg4CapBridge
private lemma place_ord_zero{F K:Type*} [Field F][Field K]
  [Algebra F K][Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K][IsScalarTower F F[X] K][IsScalarTower F[X] (RatFunc F) K]
  [Algebra (InftyRing F) K][IsScalarTower F (InftyRing F) K]
  [IsScalarTower (InftyRing F) (RatFunc F) K]
  [FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
  (v:Place F K):
  Place.ord F K v 0=0:=by
 simp[Place.ord]
section ForFixedCurve
variable{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}(hC:IsolatedCurve22J_7014 T k L0 C)
def evalFX:Poly4 →+* FiberX L (CurveK4 C hC):=
 (TameJung7000.toFX L (CurveK4 C hC)).toRingHom.comp (CurveK4.fromPoly4 C hC)
lemma evalFX_C(r:BaseField):
  evalFX hC (MvPolynomial.C r) =
   algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc r):=by
 change TameJung7000.toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC (MvPolynomial.C r))=_
 rw[CurveK4.fromPoly4_C_baseField]
 rfl
lemma evalFX_X3:
  evalFX hC (MvPolynomial.X (3:Fin 4)) =
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
    (RatFunc.X:RatFunc (RatFunc L)):=by
 change TameJung7000.toFX L (CurveK4 C hC)
  (CurveK4.fromPoly4 C hC (MvPolynomial.X (3:Fin 4)))=_
 rw[CurveK4.fromPoly4_X3, ←FiberX.algebraMap_curve_X L (CurveK4 C hC)]
 rfl
lemma ker_evalFX:RingHom.ker (evalFX hC)=C:=by
 ext p
 rw[RingHom.mem_ker]
 change TameJung7000.toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC p)=0↔p∈C
 rw[map_eq_zero_iff _ (TameJung7000.toFX L (CurveK4 C hC)).injective, ←RingHom.mem_ker,
  CurveK4.ker_fromPoly4 C hC]
private def poleSupportSet(S:Set (Fin 4 →₀ ℕ))[Finite S]:
  Finset (Place (RatFunc L) (FiberX L (CurveK4 C hC))):=
 S.toFinite.toFinset.biUnion fun m=>
  (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC))
   (evalFX hC (MvPolynomial.monomial m 1))).support
def poleDivOfSet(S:Set (Fin 4 →₀ ℕ))[Finite S]:
  Divisor (RatFunc L) (FiberX L (CurveK4 C hC)):=
 Finsupp.onFinset (poleSupportSet hC S)
  (fun v=>(((S.toFinite.toFinset.sup fun m=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m 1)))).toNat):ℕ):ℤ))
  (fun v hv=>by
   have hpos:0<S.toFinite.toFinset.sup fun m=>
     (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1)))).toNat:=by
    have hne:(((S.toFinite.toFinset.sup fun m=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m 1)))).toNat):ℕ):ℤ)≠0:=hv
    omega
   obtain⟨m,hm,hm_pos⟩:∃m∈S.toFinite.toFinset,
     0<(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1)))).toNat:=by
    by_contra hall;push Not at hall
    have h0:(S.toFinite.toFinset.sup fun m=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m 1)))).toNat)≤0:=
     Finset.sup_le fun m hm=>Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hall m hm))
    omega
   refine Finset.mem_biUnion.mpr ⟨m,hm, ?_⟩
   have hm_ne:evalFX hC (MvPolynomial.monomial m 1)≠0:=fun h0=>by
    rw[h0,place_ord_zero] at hm_pos;simp at hm_pos
   rw[Finsupp.mem_support_iff,poleDivElem_apply hm_ne v]
   omega)
lemma poleDivOfSet_apply(S:Set (Fin 4 →₀ ℕ))[Finite S]
  (v:Place (RatFunc L) (FiberX L (CurveK4 C hC))):
  poleDivOfSet hC S v=(((S.toFinite.toFinset.sup fun m=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m 1)))).toNat):ℕ):ℤ):=rfl
lemma poleDivOfSet_nonneg(S:Set (Fin 4 →₀ ℕ))[Finite S]:
  0≤poleDivOfSet hC S:=fun v=>by
 rw[Finsupp.zero_apply,poleDivOfSet_apply]
 exact Nat.cast_nonneg _
lemma poleDivOfSet_congr{S₁ S₂:Set (Fin 4 →₀ ℕ)} [Finite S₁][Finite S₂](hEq:S₁=S₂):
  poleDivOfSet hC S₁=poleDivOfSet hC S₂:=by
 ext v
 rw[poleDivOfSet_apply,poleDivOfSet_apply]
 congr 1
 have hfin:S₁.toFinite.toFinset=S₂.toFinite.toFinset:=by
  ext m;simp[Set.Finite.mem_toFinset,hEq]
 rw[hfin]
lemma monomial_mem_rrSpace_poleDivOfSet{S:Set (Fin 4 →₀ ℕ)} [Finite S]
  {m:Fin 4 →₀ ℕ}(hm:m∈S):
  evalFX hC (MvPolynomial.monomial m 1) ∈
   rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet hC S):=by
 intro v
 by_cases hx0:evalFX hC (MvPolynomial.monomial m 1)=0
 · rw[hx0,map_zero];exact zero_le
 · rw[Place.val_le_exp_iff _ _ v hx0,poleDivOfSet_apply]
   have hm_fin:m∈S.toFinite.toFinset:=S.toFinite.mem_toFinset.mpr hm
   have hsup:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat ≤
     S.toFinite.toFinset.sup (fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=
    Finset.le_sup (f:=fun m'=>
     (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin
   omega
lemma poleDivOfSet_add{S₁ S₂:Set (Fin 4 →₀ ℕ)} [Finite S₁][Finite S₂]
  (h0₁:(0:Fin 4 →₀ ℕ)∈S₁)(h0₂:(0:Fin 4 →₀ ℕ)∈S₂):
  letI:Finite (S₁+S₂):=(S₁.toFinite.add S₂.toFinite).to_subtype
  poleDivOfSet hC (S₁+S₂)=poleDivOfSet hC S₁+poleDivOfSet hC S₂:=by
 let:Finite (S₁+S₂):=(S₁.toFinite.add S₂.toFinite).to_subtype
 have hwitness:∀(S:Set (Fin 4 →₀ ℕ)) [Finite S],(0:Fin 4 →₀ ℕ)∈S →
   ∀v:Place (RatFunc L) (FiberX L (CurveK4 C hC)),
    ∃m∈S,evalFX hC (MvPolynomial.monomial m 1)≠0 ∧
     -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1))=poleDivOfSet hC S v:=by
  intro S _ h0S v
  by_cases hzero:poleDivOfSet hC S v=0
  · refine⟨0,h0S, ?_, ?_⟩
    · have h1:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) 1)=1:=by simp
      rw[h1];exact one_ne_zero
    · have h1:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) 1)=1:=by simp
      rw[h1,Place.ord_one,neg_zero,hzero]
  · have hnn:=poleDivOfSet_nonneg hC S v
    rw[Finsupp.zero_apply] at hnn
    have hpos:0<S.toFinite.toFinset.sup (fun m=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
     rw[poleDivOfSet_apply] at hzero hnn;omega
    have hne:S.toFinite.toFinset.Nonempty:=⟨0,S.toFinite.mem_toFinset.mpr h0S⟩
    obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image S.toFinite.toFinset
     (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hne
    have hm_eq:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
      S.toFinite.toFinset.sup (fun m'=>
       (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=
     le_antisymm
      (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
      (Finset.sup_le hmax)
    have hm_ne:evalFX hC (MvPolynomial.monomial m 1)≠0:=fun h0=>by
     rw[h0,place_ord_zero] at hm_eq;simp at hm_eq;omega
    refine⟨m,S.toFinite.mem_toFinset.mp hm_fin,hm_ne, ?_⟩
    rw[poleDivOfSet_apply, ←hm_eq];omega
 ext v
 rw[Finsupp.add_apply,poleDivOfSet_apply,poleDivOfSet_apply,poleDivOfSet_apply,
  ←Nat.cast_add]
 congr 1
 apply le_antisymm
 · refine Finset.sup_le fun m hm=> ?_
   have hm_add:m∈S₁+S₂:=(S₁+S₂).toFinite.mem_toFinset.mp hm
   obtain⟨m₁,hm₁,m₂,hm₂,rfl⟩:=Set.mem_add.mp hm_add
   have hmul:evalFX hC (MvPolynomial.monomial (m₁+m₂) 1) =
     evalFX hC (MvPolynomial.monomial m₁ 1)*evalFX hC (MvPolynomial.monomial m₂ 1):=by
    rw[←map_mul,MvPolynomial.monomial_mul_monomial,mul_one]
   rw[hmul]
   by_cases hprod0:evalFX hC (MvPolynomial.monomial m₁ 1) *
     evalFX hC (MvPolynomial.monomial m₂ 1)=0
   · rw[hprod0,place_ord_zero];simp
   · have hne₁:evalFX hC (MvPolynomial.monomial m₁ 1)≠0:=fun h=>hprod0 (by simp[h])
     have hne₂:evalFX hC (MvPolynomial.monomial m₂ 1)≠0:=fun h=>hprod0 (by simp[h])
     rw[Place.ord_mul (RatFunc L) (FiberX L (CurveK4 C hC)) v hne₁ hne₂]
     have hle₁:=Finset.le_sup (f:=fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) (S₁.toFinite.mem_toFinset.mpr hm₁)
     have hle₂:=Finset.le_sup (f:=fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) (S₂.toFinite.mem_toFinset.mpr hm₂)
     omega
 · obtain⟨m₁,hm₁,hne₁,hord₁⟩:=hwitness S₁ h0₁ v
   obtain⟨m₂,hm₂,hne₂,hord₂⟩:=hwitness S₂ h0₂ v
   have hmem:m₁+m₂∈(S₁+S₂).toFinite.toFinset:=
    (S₁+S₂).toFinite.mem_toFinset.mpr (Set.add_mem_add hm₁ hm₂)
   have hmul:evalFX hC (MvPolynomial.monomial (m₁+m₂) 1) =
     evalFX hC (MvPolynomial.monomial m₁ 1)*evalFX hC (MvPolynomial.monomial m₂ 1):=by
    rw[←map_mul,MvPolynomial.monomial_mul_monomial,mul_one]
   have hord_sum: -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial (m₁+m₂) 1)) =
     poleDivOfSet hC S₁ v+poleDivOfSet hC S₂ v:=by
    rw[hmul,Place.ord_mul (RatFunc L) (FiberX L (CurveK4 C hC)) v hne₁ hne₂]
    omega
   have hle:=Finset.le_sup (f:=fun m'=>
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hmem
   rw[hord_sum,poleDivOfSet_apply,poleDivOfSet_apply] at hle
   omega
def poleDiv4Cap:Divisor (RatFunc L) (FiberX L (CurveK4 C hC)):=
 poleDivOfSet hC (Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0)
lemma poleDivOfSet_sub_eq_poleDiv4Cap:
  poleDivOfSet hC
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) -
  poleDivOfSet hC
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   poleDiv4Cap hC:=by
 let S₀:=Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 let S₁:=Support4Cap 1 1 1 2 1
 have h0₀:(0:Fin 4 →₀ ℕ)∈S₀:=zero_mem_Support4Cap _ _ _ _ _
 have h0₁:(0:Fin 4 →₀ ℕ)∈S₁:=zero_mem_Support4Cap _ _ _ _ _
 obtain⟨hset2,hset1⟩:=support4Cap_deg4Cap_sets hC.chamber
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
 unfold poleDiv4Cap
 abel
private lemma bivar_transpose_eval_and_deriv
  (u:FiberX L (CurveK4 C hC))
  (hu_trans:∀f:Polynomial (RatFunc L),f≠0 →
   Polynomial.aeval (R:=RatFunc L) u f≠0)
  (Q:Polynomial (Polynomial (RatFunc L))):
  let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   (Polynomial.aeval (R:=RatFunc L) u).toRingHom
  have hφu_inj:Function.Injective φu:=by
   rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
  let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=IsFractionRing.lift hφu_inj
  let zK:FiberX L (CurveK4 C hC):=
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L))
  let mDeg:ℕ:=Q.support.sup fun i=>(Q.coeff i).natDegree
  let Hpoly:Polynomial (Polynomial (RatFunc L)):=
   ∑k∈Finset.range (mDeg+1),
    Polynomial.monomial k (∑i∈Q.support,Polynomial.monomial i ((Q.coeff i).coeff k))
  let H:Polynomial (RatFunc (RatFunc L)):=
   Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
  Polynomial.eval₂ ιu zK H =
   Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q ∧
  Polynomial.aeval u (polyCoeffDer (polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Q) =
   Polynomial.eval₂ ιu zK H.derivative:=by
 intro φu hφu_inj ιu zK mDeg Hpoly H
 have hιu_poly:∀g:Polynomial (RatFunc L),
   ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) g) =
    Polynomial.aeval (R:=RatFunc L) u g:=fun g=>
  IsFractionRing.lift_algebraMap hφu_inj g
 have hC_eq:∀c:RatFunc L,
   algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) (Polynomial.C c) =
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c:=fun c=>by
  change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))
   (algebraMap (RatFunc L) (Polynomial (RatFunc L)) c)=_
  rw[←IsScalarTower.algebraMap_apply (RatFunc L) (Polynomial (RatFunc L))
   (FiberX L (CurveK4 C hC))]
 have hX_eq:algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) Polynomial.X=zK:=by
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
   (FiberX L (CurveK4 C hC))];rfl
 have hH_eval_eq:∀(r:Polynomial (Polynomial (RatFunc L))),
   Polynomial.eval₂ ιu zK (r.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) =
   ∑k∈r.support,Polynomial.aeval (R:=RatFunc L) u (r.coeff k)*zK^k:=fun r=>by
  rw[Polynomial.eval₂_map]
  conv_lhs=>rw[r.as_sum_support_C_mul_X_pow]
  change Polynomial.eval₂RingHom
   (ιu.comp (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) zK
   (∑x∈r.support,Polynomial.C (r.coeff x)*Polynomial.X^x)=_
  rw[map_sum]
  refine Finset.sum_congr rfl fun k _=> ?_
  change Polynomial.eval₂ _ zK (Polynomial.C (r.coeff k)*Polynomial.X^k)=_
  rw[Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow,RingHom.comp_apply,
   hιu_poly]
 have hH_supp:∀k∈Finset.range (mDeg+1),
   Hpoly.coeff k= ∑i∈Q.support,Polynomial.monomial i ((Q.coeff i).coeff k):=fun k hk=>by
  dsimp only[Hpoly]
  rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single k]
  · simp[Polynomial.lcoeff_apply]
  · intro j _ hjk;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hjk]
  · intro hnot;exact absurd hk hnot
 constructor
 · rw[hH_eval_eq Hpoly]
   have hQ_sum:Polynomial.eval₂
      (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q =
     ∑i∈Q.support,Polynomial.eval₂
      (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u
      (Polynomial.C (Q.coeff i)*Polynomial.X^i):=by
    conv_lhs=>rw[Q.as_sum_support_C_mul_X_pow]
    exact map_sum
     (Polynomial.eval₂RingHom (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u)
     _ _
   rw[hQ_sum]
   have hQ_exp: ∑i∈Q.support,Polynomial.eval₂
      (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u
      (Polynomial.C (Q.coeff i)*Polynomial.X^i) =
     ∑i∈Q.support, ∑k∈Finset.range (mDeg+1),
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) ((Q.coeff i).coeff k) *
       u^i*zK^k:=by
    refine Finset.sum_congr rfl fun i hi=> ?_
    rw[Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow]
    have hdeg_le:(Q.coeff i).natDegree≤ mDeg:=
     Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) hi
    conv_lhs=>rw[Polynomial.as_sum_range' (Q.coeff i) (mDeg+1) (Nat.lt_succ_of_le hdeg_le)]
    rw[map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _=> ?_
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hC_eq,hX_eq];ring
   rw[hQ_exp,Finset.sum_comm]
   have hH_sub:Hpoly.support⊆Finset.range (mDeg+1):=by
    intro k hk
    by_contra hnot
    have h0:Hpoly.coeff k=0:=by
     dsimp only[Hpoly]
     rw[←Polynomial.lcoeff_apply,map_sum]
     refine Finset.sum_eq_zero fun j hj=> ?_
     have hjk:j≠k:=fun h=>hnot (h ▸ hj)
     simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hjk]
    exact(Polynomial.mem_support_iff.mp hk) h0
   rw[Finset.sum_subset hH_sub (fun k _ hnot=>by
    rw[Polynomial.notMem_support_iff.mp hnot,map_zero,zero_mul])]
   refine Finset.sum_congr rfl fun k hk=> ?_
   rw[hH_supp k hk,map_sum,Finset.sum_mul]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[Polynomial.aeval_monomial]
 · have hH_der_eq:H.derivative =
     Hpoly.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))):=by
    dsimp only[H];rw[Polynomial.derivative_map]
   rw[hH_der_eq,hH_eval_eq Hpoly.derivative]
   have hLHS:Polynomial.aeval u
      (polyCoeffDer (polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Q) =
     ∑i∈Q.support, ∑k∈Finset.range (mDeg+1),
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) ((Q.coeff i).coeff k) *
       ((k:FiberX L (CurveK4 C hC))*zK^(k-1))*u^i:=by
    rw[Polynomial.aeval_def]
    have hsupp_sub:(polyCoeffDer (polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Q).support ⊆
      Q.support:=by
     intro i hi
     rw[Polynomial.mem_support_iff,coeff_polyCoeffDer] at hi
     rw[Polynomial.mem_support_iff]
     intro h0;exact hi (by rw[h0,map_zero])
    rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_subset hsupp_sub (fun i _ hnot=>by
     rw[Polynomial.notMem_support_iff.mp hnot,map_zero,zero_mul])]
    refine Finset.sum_congr rfl fun i hi=> ?_
    rw[coeff_polyCoeffDer]
    change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))
     (Q.coeff i).derivative*u^i=_
    have hdeg_le:(Q.coeff i).natDegree≤ mDeg:=
     Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) hi
    conv_lhs=>rw[Polynomial.as_sum_range' (Q.coeff i) (mDeg+1) (Nat.lt_succ_of_le hdeg_le)]
    rw[map_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _=> ?_
    rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow]
    cases k with
    | zero=>simp
    | succ k'=>
     simp only[Nat.add_sub_cancel,map_mul,map_pow,map_natCast]
     rw[hC_eq,hX_eq];ring
   rw[hLHS,Finset.sum_comm]
   have hHder_sub:Hpoly.derivative.support⊆Finset.range mDeg:=by
    intro k hk
    have hlt:k<Hpoly.natDegree:=by
     have:=Polynomial.le_natDegree_of_mem_supp k hk
     have h2:=Polynomial.natDegree_derivative_lt (p:=Hpoly) (by
      intro h0
      rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C] at hk;simp at hk)
     omega
    have hH_le:Hpoly.natDegree≤ mDeg:=by
     refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj=> ?_
     dsimp only[Hpoly]
     rw[←Polynomial.lcoeff_apply,map_sum]
     refine Finset.sum_eq_zero fun r hr=> ?_
     have hrj:r≠j:=by have:=Finset.mem_range.mp hr;omega
     simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hrj]
    exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hH_le)
   rw[Finset.sum_subset hHder_sub (fun k _ hnot=>by
    rw[Polynomial.notMem_support_iff.mp hnot,map_zero,zero_mul])]
   rw[Finset.sum_range_succ']
   simp only[Nat.cast_zero,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
   refine Finset.sum_congr rfl fun k hk=> ?_
   rw[Polynomial.coeff_derivative]
   have hk1:k+1∈Finset.range (mDeg+1):=
    Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hk) 1)
   rw[hH_supp (k+1) hk1,map_mul,map_add,map_natCast,map_one,map_sum,Finset.sum_mul,
    Finset.sum_mul]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[Polynomial.aeval_monomial,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one];ring
private lemma exists_separable_poly_for_z_over_u
  (u:FiberX L (CurveK4 C hC))
  (hu_trans:∀f:Polynomial (RatFunc L),f≠0 →
   Polynomial.aeval (R:=RatFunc L) u f≠0)
  (hDz_ne:(SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
    (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1 u≠0):
  let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   (Polynomial.aeval (R:=RatFunc L) u).toRingHom
  have hφu_inj:Function.Injective φu:=by
   rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
  let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=IsFractionRing.lift hφu_inj
  let zK:FiberX L (CurveK4 C hC):=
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L))
  ∃H:Polynomial (RatFunc (RatFunc L)),
   Polynomial.eval₂ ιu zK H=0∧Polynomial.eval₂ ιu zK H.derivative≠0:=by
 intro φu hφu_inj ιu zK
 let Dz:Derivation (RatFunc L) (FiberX L (CurveK4 C hC)) (FiberX L (CurveK4 C hC)):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1
 have hDz_base:∀e:RatFunc (RatFunc L),
   Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) e) =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (derRatFuncX (RatFunc L) e):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).2
 let p:Polynomial (RatFunc (RatFunc L)):=minpoly (RatFunc (RatFunc L)) u
 have hp_sep:p.Separable:=Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) u
 have hp_deriv_ne:Polynomial.aeval u p.derivative≠0:=
  hp_sep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc (RatFunc L)) u)
 have hclr:∀i:ℕ, ∃(num den:Polynomial (RatFunc L)),den≠0 ∧
   p.coeff i*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) den =
    algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) num:=fun i=>by
  obtain⟨⟨num,⟨den,hden⟩⟩,hEq⟩:=
   IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) (p.coeff i)
  exact⟨num,den,nonZeroDivisors.ne_zero hden,hEq⟩
 choose num den hden_ne hden_eq using hclr
 let D₀:Polynomial (RatFunc L):= ∏i∈p.support,den i
 have hD₀_ne:D₀≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hden_ne i
 let Q:Polynomial (Polynomial (RatFunc L)):=
  ∑i∈p.support,Polynomial.monomial i (num i * ∏j∈p.support.erase i,den j)
 have hQ_map:Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))) =
   Polynomial.C (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D₀)*p:=by
  ext i
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases hi:i∈p.support
  · dsimp only[Q]
    rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single i]
    · simp only[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,Finsupp.single_eq_same]
      have hD_sp:D₀=den i * ∏j∈p.support.erase i,den j:=
       (Finset.mul_prod_erase p.support den hi).symm
      have hmul1:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D₀*p.coeff i =
        (p.coeff i*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (den i)) *
         algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
          (∏j∈p.support.erase i,den j):=by
       rw[hD_sp,map_mul];ring
      rw[hmul1,hden_eq i, ←map_mul]
    · intro j _ hji;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hji]
    · intro hnot;exact absurd hi hnot
  · have hp0:p.coeff i=0:=Polynomial.notMem_support_iff.mp hi
    rw[hp0,mul_zero]
    dsimp only[Q]
    rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_zero]
    · exact map_zero _
    · intro j hj
      have hji:j≠i:=fun h=>hi (h ▸ hj)
      simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hji]
 have hD₀_K_ne:algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) D₀≠0:=by
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
   (FiberX L (CurveK4 C hC))]
  have hinj:Function.Injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))):=
   (injective_iff_map_eq_zero _).mpr fun r hr=>by
    by_contra hr0
    have h1:algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (r*r⁻¹)=0:=by
     rw[map_mul,hr,zero_mul]
    rw[@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hr0,map_one] at h1
    exact one_ne_zero h1
  exact(map_ne_zero_iff _ hinj).mpr
   ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc L))
    (RatFunc (RatFunc L)))).mpr hD₀_ne)
 have hQ_eval0:Polynomial.eval₂
   (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q=0:=by
  have h1:Polynomial.eval₂
     (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q =
    Polynomial.aeval u (Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))):=by
   rw[Polynomial.aeval_map_algebraMap];rfl
  rw[h1,hQ_map,map_mul,minpoly.aeval,mul_zero]
 obtain⟨hHz_eq_Q,hHder_eq⟩:=bivar_transpose_eval_and_deriv hC u hu_trans Q
 let mDeg:ℕ:=Q.support.sup fun i=>(Q.coeff i).natDegree
 let Hpoly:Polynomial (Polynomial (RatFunc L)):=
  ∑k∈Finset.range (mDeg+1),
   Polynomial.monomial k (∑i∈Q.support,Polynomial.monomial i ((Q.coeff i).coeff k))
 let H:Polynomial (RatFunc (RatFunc L)):=
  Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
 have hHz_zero:Polynomial.eval₂ ιu zK H=0:=hHz_eq_Q.trans hQ_eval0
 have hcomp_der:∀g:Polynomial (RatFunc L),
   Dz (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) g) =
    algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) g.derivative:=fun g=>by
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
   (FiberX L (CurveK4 C hC)),hDz_base,
   CurveFiberDeg7000.derRatFuncX_algebraMap_poly (RatFunc L) g,
   ←IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (FiberX L (CurveK4 C hC))]
 have hDzQ:Dz (Polynomial.eval₂
    (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q) =
   Polynomial.eval₂ ιu zK H.derivative +
   Polynomial.eval₂
    (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q.derivative*Dz u:=by
  have hchain:=SurfaceCanonical7000.derivation_aeval_eq
   (SurfaceCanonical7000.polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Dz hcomp_der Q u
  change Dz (Polynomial.aeval u Q)=_
  rw[hchain,hHder_eq];rfl
 have hQT_ne:Polynomial.eval₂
   (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q.derivative≠0:=by
  have h1:Polynomial.eval₂
     (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q.derivative =
    Polynomial.aeval u
     (Q.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))):=by
   rw[Polynomial.aeval_map_algebraMap];rfl
  rw[h1, ←Polynomial.derivative_map,hQ_map,Polynomial.derivative_C_mul,map_mul,
   Polynomial.aeval_C,
   ←IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (FiberX L (CurveK4 C hC))]
  exact mul_ne_zero hD₀_K_ne hp_deriv_ne
 refine⟨H,hHz_zero,fun h0=> ?_⟩
 rw[hQ_eval0,map_zero,h0,zero_add] at hDzQ
 exact mul_ne_zero hQT_ne hDz_ne hDzQ.symm
lemma isSeparable_over_element_of_derZ_ne_zero
  (u:FiberX L (CurveK4 C hC))
  (hu_trans:∀f:Polynomial (RatFunc L),f≠0 →
   Polynomial.aeval (R:=RatFunc L) u f≠0)
  (hDz_ne:(SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
    (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1 u≠0):
  let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   (Polynomial.aeval (R:=RatFunc L) u).toRingHom
  have hφu_inj:Function.Injective φu:=by
   rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
  let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   IsFractionRing.lift hφu_inj
  letI:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=ιu.toAlgebra
  FiniteDimensional (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) ∧
   Algebra.IsSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=by
 intro φu hφu_inj ιu
 let zK:FiberX L (CurveK4 C hC):=
  algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L))
 obtain⟨H,hHz_zero,hH_deriv_ne⟩:=exists_separable_poly_for_z_over_u hC u hu_trans hDz_ne
 let algU:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=ιu.toAlgebra
 have hH_ne0:H≠0:=fun h0=>by
  rw[h0,Polynomial.derivative_zero,Polynomial.eval₂_zero] at hH_deriv_ne;exact hH_deriv_ne rfl
 let:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=algU
 have hz_int:IsIntegral (RatFunc (RatFunc L)) zK:=
  isAlgebraic_iff_isIntegral.mp ⟨H,hH_ne0,hHz_zero⟩
 have hz_sep:(minpoly (RatFunc (RatFunc L)) zK).Separable:=by
  let mp:=minpoly (RatFunc (RatFunc L)) zK
  obtain⟨g,hg⟩:=minpoly.dvd (RatFunc (RatFunc L)) zK hHz_zero
  have hmp_deriv_ne:mp.derivative≠0:=by
   intro h0
   have h1:=congr_arg Polynomial.derivative hg
   rw[Polynomial.derivative_mul,h0,zero_mul,zero_add] at h1
   have h2:Polynomial.eval₂
      (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK H.derivative =
     Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK mp *
      Polynomial.eval₂
       (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK g.derivative:=by
    rw[h1,Polynomial.eval₂_mul]
   have hmp0:Polynomial.eval₂
     (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK mp=0:=
    minpoly.aeval (RatFunc (RatFunc L)) zK
   rw[hmp0,zero_mul] at h2
   exact hH_deriv_ne h2
  exact Bezoutian3Cap7000.CurveK.separable_of_irreducible_deriv_ne_zero
   (minpoly.irreducible hz_int) hmp_deriv_ne
 let E_zu:IntermediateField (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  IntermediateField.adjoin (RatFunc (RatFunc L)) ({zK}:Set (FiberX L (CurveK4 C hC)))
 have hF_in_Ezu:∀c:RatFunc L,
   (FiberX.instAlgebraBase (C:=L) (K:=CurveK4 C hC)).algebraMap c∈E_zu:=fun c=>by
  have heq:(FiberX.instAlgebraBase (C:=L) (K:=CurveK4 C hC)).algebraMap c =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c)):=by
   change _=ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c))
   rw[IsFractionRing.lift_algebraMap hφu_inj]
   change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c =
    Polynomial.aeval (R:=RatFunc L) u (Polynomial.C c)
   rw[Polynomial.aeval_C]
  rw[heq];exact E_zu.algebraMap_mem _
 have hFz_in_Ezu:∀r:RatFunc (RatFunc L),
   (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap r∈E_zu:=by
  intro r
  obtain⟨⟨a,s⟩,hrs⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) r
  have hs0:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1≠0:=
   fun h0=>nonZeroDivisors.ne_zero s.2 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
  have hpoly_in:∀q:Polynomial (RatFunc L),
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q)∈E_zu:=fun q=>by
   induction q using Polynomial.induction_on' with
   | add q₁ q₂ h₁ h₂=>rw[map_add,map_add];exact E_zu.add_mem h₁ h₂
   | monomial n c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
    have hX_zK:(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X)=zK:=rfl
    rw[hX_zK]
    exact E_zu.mul_mem (hF_in_Ezu c)
     (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton zK)) n)
  have hmul_E:=congr_arg (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap hrs
  rw[map_mul] at hmul_E
  have hs_K_ne:(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)≠0:=by
   intro h0
   have h1:=congr_arg (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
    (@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hs0)
   rw[map_mul,h0,zero_mul,map_one] at h1
   exact zero_ne_one h1
  have hr_div:(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap r =
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a) /
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1):=
   eq_div_of_mul_eq hs_K_ne hmul_E
  rw[hr_div]
  exact E_zu.div_mem (hpoly_in a) (hpoly_in s.1)
 have:FiniteDimensional (RatFunc (RatFunc L)) E_zu:=
  IntermediateField.adjoin.finiteDimensional hz_int
 have:Algebra.IsSeparable (RatFunc (RatFunc L)) E_zu:=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
   (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))).mpr hz_sep
 have:FiniteDimensional E_zu (FiberX L (CurveK4 C hC)):=by
  obtain⟨s,hs⟩:=
   @Module.Finite.fg_top (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).toModule
    (FiberX.instFiniteDimensional (C:=L) (K:=CurveK4 C hC))
  refine Module.Finite.of_fg_top ⟨s,eq_top_iff.mpr fun x _=> ?_⟩
  let:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
   FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)
  have hx:x∈Submodule.span (RatFunc (RatFunc L)) (s:Set (FiberX L (CurveK4 C hC))):=by
   rw[hs];trivial
  refine Submodule.span_induction
   (p:=fun y _=>y∈Submodule.span E_zu (s:Set (FiberX L (CurveK4 C hC))))
   (fun y hy=>Submodule.subset_span hy) (Submodule.zero_mem _)
   (fun _ _ _ _ ha hb=>Submodule.add_mem _ ha hb)
   (fun r y _ hy=> ?_) hx
  let rE:E_zu:=
   ⟨(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap r,hFz_in_Ezu r⟩
  change rE•y∈Submodule.span E_zu (s:Set (FiberX L (CurveK4 C hC)))
  exact Submodule.smul_mem _ rE hy
 have:Algebra.IsSeparable E_zu (FiberX L (CurveK4 C hC)):=by
  refine⟨fun x=> ?_⟩
  have hx_sep_z:(@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)) x).Separable:=
   @Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC))
    (FiberX.instIsSeparable (C:=L) (K:=CurveK4 C hC)) x
  let ιFz:RatFunc (RatFunc L) →+* E_zu:=
   (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap.codRestrict
    E_zu.toSubring hFz_in_Ezu
  let qE:Polynomial E_zu:=
   (@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)) x).map ιFz
  have hqE_sep:qE.Separable:=hx_sep_z.map
  have hqE_root:Polynomial.aeval x qE=0:=by
   dsimp only[qE]
   rw[Polynomial.aeval_def,Polynomial.eval₂_map]
   exact @minpoly.aeval (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)) x
  exact Polynomial.Separable.of_dvd hqE_sep (minpoly.dvd E_zu x hqE_root)
 exact⟨Module.Finite.trans E_zu (FiberX L (CurveK4 C hC)),
  Algebra.IsSeparable.trans (RatFunc (RatFunc L)) E_zu (FiberX L (CurveK4 C hC))⟩
private structure FiberOverElem(u:FiberX L (CurveK4 C hC))
  (_hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0) where
 val:FiberX L (CurveK4 C hC)
namespace FiberOverElem
private def equivFX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  FiberOverElem hC u hu ≃ FiberX L (CurveK4 C hC) where
 toFun:=FiberOverElem.val
 invFun:=FiberOverElem.mk
 left_inv _:=rfl
 right_inv _:=rfl
private instance instField {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Field (FiberOverElem hC u hu):=
 (equivFX hC u hu).field
private def ringEquivFX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  FiberOverElem hC u hu ≃+* FiberX L (CurveK4 C hC) where
 toFun:=FiberOverElem.val
 invFun:=FiberOverElem.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
private def ιuHom{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  RatFunc (RatFunc L) →+* FiberOverElem hC u hu:=
 let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
  (Polynomial.aeval (R:=RatFunc L) u).toRingHom
 have hφu_inj:Function.Injective φu:=by
  rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu f hf0 hf
 (ringEquivFX hC u hu).symm.toRingHom.comp (IsFractionRing.lift hφu_inj)
private instance instAlgebraRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 (ιuHom hC u hu).toAlgebra
private instance instAlgebraBase {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (RatFunc L) (FiberOverElem hC u hu):=
 ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
  (algebraMap (RatFunc L) (RatFunc (RatFunc L)))).toAlgebra
private instance instIsScalarTowerBaseRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (RatFunc L) (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun r x y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def r x,map_mul,
   mul_assoc]
  rfl⟩
private instance instAlgebraPoly {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (Polynomial (RatFunc L)) (FiberOverElem hC u hu):=
 ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
  (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra
private instance instIsScalarTowerBasePoly {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (RatFunc L) (Polynomial (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun r p y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  rfl⟩
private instance instIsScalarTowerPolyRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun p x y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def p x,map_mul,
   mul_assoc]
  rfl⟩
private instance instAlgebraInfty {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (InftyRing (RatFunc L)) (FiberOverElem hC u hu):=
 ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
  (algebraMap (InftyRing (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra
private instance instIsScalarTowerBaseInfty {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (RatFunc L) (InftyRing (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun r x y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  congr 1⟩
private instance instIsScalarTowerInftyRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (InftyRing (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun x r y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  rfl⟩
end FiberOverElem
private lemma evalFX_C_mul(r:BaseField)(q:Poly4):
  evalFX hC (MvPolynomial.C r*q)=(baseFieldEquivRatFunc r)•evalFX hC q:=by
 rw[map_mul,evalFX_C]
 exact(Algebra.smul_def (baseFieldEquivRatFunc r) (evalFX hC q)).symm
private def ιQMap(S:Set (Fin 4 →₀ ℕ)):
  (MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)) →+*
   FiberX L (CurveK4 C hC):=
 Ideal.Quotient.lift (C.comap (MvPolynomial.monomialMap BaseField S))
  ((evalFX hC).comp (MvPolynomial.monomialMap BaseField S).toRingHom)
  fun p hp=>by
   change evalFX hC (MvPolynomial.monomialMap BaseField S p)=0
   rw[←RingHom.mem_ker,ker_evalFX hC];exact hp
private lemma ιQMap_mk(S:Set (Fin 4 →₀ ℕ))(p:MvPolynomial S BaseField):
  ιQMap hC S (Ideal.Quotient.mk _ p)=evalFX hC (MvPolynomial.monomialMap BaseField S p):=rfl
private lemma ιQMap_injective(S:Set (Fin 4 →₀ ℕ)):Function.Injective (ιQMap hC S):=by
 rw[injective_iff_map_eq_zero]
 intro x hx
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
 rw[ιQMap_mk] at hx
 rw[Ideal.Quotient.eq_zero_iff_mem]
 change MvPolynomial.monomialMap BaseField S p∈C
 rw[←ker_evalFX hC];exact hx
private lemma ιQMap_smul(S:Set (Fin 4 →₀ ℕ))(r:BaseField)
  (x:MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)):
  ιQMap hC S (r•x)=(baseFieldEquivRatFunc r)•ιQMap hC S x:=by
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
 have hsm:r•Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) p =
   Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.C r*p):=by
  rw[←MvPolynomial.smul_eq_C_mul]
  exact(map_smul (Ideal.Quotient.mkₐ BaseField
   (C.comap (MvPolynomial.monomialMap BaseField S))) r p).symm
 rw[hsm,ιQMap_mk,ιQMap_mk,
  map_mul,MvPolynomial.monomialMap,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,
  evalFX_C_mul]
private def imgSubmod(S:Set (Fin 4 →₀ ℕ))(N:ℕ):
  Submodule (RatFunc L) (FiberX L (CurveK4 C hC)) where
 carrier:=ιQMap hC S ''
  (MvPolynomial.quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S)) N:Set _)
 add_mem':=by
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  exact⟨a+b,Submodule.add_mem _ ha hb,map_add (ιQMap hC S) a b⟩
 zero_mem':=⟨0,Submodule.zero_mem _,map_zero (ιQMap hC S)⟩
 smul_mem':=by
  rintro c _ ⟨a,ha,rfl⟩
  refine⟨(baseFieldEquivRatFunc.symm c)•a,Submodule.smul_mem _ _ ha, ?_⟩
  rw[ιQMap_smul,AlgEquiv.apply_symm_apply]
private lemma finrank_imgSubmod_eq_affineHilbertFunction(S:Set (Fin 4 →₀ ℕ))[Finite S](N:ℕ):
  MvPolynomial.affineHilbertFunction (C.comap (MvPolynomial.monomialMap BaseField S)) N =
   Module.finrank (RatFunc L) (imgSubmod hC S N):=by
 let I_S:=C.comap (MvPolynomial.monomialMap BaseField S)
 let ιQ:=ιQMap hC S
 have hιQ_inj:=ιQMap_injective hC S
 have hιQ_smul:=ιQMap_smul hC S
 unfold MvPolynomial.affineHilbertFunction
 let b:=Module.finBasis BaseField (MvPolynomial.quotientDegreeLE I_S N)
 let e:(imgSubmod hC S N) ≃ₗ[RatFunc L]
   (Fin (Module.finrank BaseField (MvPolynomial.quotientDegreeLE I_S N))→RatFunc L):=
  { toFun:=fun y i=>
     baseFieldEquivRatFunc (b.repr ⟨Classical.choose y.2,(Classical.choose_spec y.2).1⟩ i)
    invFun:=fun v=>⟨∑i,(v i)•ιQ (b i).1,Submodule.sum_mem _ fun i _=>
     Submodule.smul_mem _ (v i) ⟨(b i).1,(b i).2,rfl⟩⟩
    map_add':=fun y₁ y₂=>funext fun i=>by
     let a₁:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y₁.2,(Classical.choose_spec y₁.2).1⟩
     let a₂:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y₂.2,(Classical.choose_spec y₂.2).1⟩
     let a12:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose (y₁+y₂).2,(Classical.choose_spec (y₁+y₂).2).1⟩
     have heq:a12=a₁+a₂:=Subtype.ext (hιQ_inj (by
      rw[Submodule.coe_add,map_add,(Classical.choose_spec (y₁+y₂).2).2,
       (Classical.choose_spec y₁.2).2,(Classical.choose_spec y₂.2).2];rfl))
     change baseFieldEquivRatFunc (b.repr a12 i) =
      baseFieldEquivRatFunc (b.repr a₁ i)+baseFieldEquivRatFunc (b.repr a₂ i)
     rw[heq,map_add,Finsupp.add_apply,map_add]
    map_smul':=fun c y=>funext fun i=>by
     let a:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y.2,(Classical.choose_spec y.2).1⟩
     let ca:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose (c•y).2,(Classical.choose_spec (c•y).2).1⟩
     have heq:ca=(baseFieldEquivRatFunc.symm c)•a:=Subtype.ext (hιQ_inj (by
      rw[Submodule.coe_smul,(Classical.choose_spec (c•y).2).2,hιQ_smul,
       AlgEquiv.apply_symm_apply,(Classical.choose_spec y.2).2];rfl))
     change baseFieldEquivRatFunc (b.repr ca i)=c*baseFieldEquivRatFunc (b.repr a i)
     rw[heq,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,AlgEquiv.apply_symm_apply]
    left_inv:=fun y=>Subtype.ext (by
     let a:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y.2,(Classical.choose_spec y.2).1⟩
     change ∑i,(baseFieldEquivRatFunc (b.repr a i))•ιQ (b i).1=y.1
     have hspec:ιQ a.1=y.1:=(Classical.choose_spec y.2).2
     rw[←hspec]
     have ha_sum:a.1= ∑i,(b.repr a i)•(b i).1:=by
      have:=congr_arg Subtype.val (b.sum_repr a).symm
      rw[Submodule.coe_sum] at this
      exact this
     rw[ha_sum,map_sum]
     refine Finset.sum_congr rfl fun i _=>(hιQ_smul _ _).symm)
    right_inv:=fun v=>funext fun i=>by
     let a_sum:MvPolynomial.quotientDegreeLE I_S N:=
      ∑j,(baseFieldEquivRatFunc.symm (v j))•b j
     have hsum_img:ιQ a_sum.1= ∑j,(v j)•ιQ (b j).1:=by
      have ha_val:a_sum.1= ∑j,(baseFieldEquivRatFunc.symm (v j))•(b j).1:=by
       simp[a_sum]
      rw[ha_val,map_sum]
      refine Finset.sum_congr rfl fun j _=>by
       rw[hιQ_smul,AlgEquiv.apply_symm_apply]
     let y_v:imgSubmod hC S N:=⟨∑j,(v j)•ιQ (b j).1,Submodule.sum_mem _ fun j _=>
      Submodule.smul_mem _ (v j) ⟨(b j).1,(b j).2,rfl⟩⟩
     have heq:(⟨Classical.choose y_v.2,(Classical.choose_spec y_v.2).1⟩:
       MvPolynomial.quotientDegreeLE I_S N)=a_sum:=
      Subtype.ext (hιQ_inj ((Classical.choose_spec y_v.2).2.trans hsum_img.symm))
     change baseFieldEquivRatFunc
      (b.repr ⟨Classical.choose y_v.2,(Classical.choose_spec y_v.2).1⟩ i)=v i
     rw[heq]
     have hrepr_sum:b.repr a_sum= ∑j,b.repr ((baseFieldEquivRatFunc.symm (v j))•b j):=
      map_sum b.repr.toLinearMap _ _
     rw[hrepr_sum]
     change baseFieldEquivRatFunc ((Finsupp.applyAddHom i)
      (∑j,b.repr ((baseFieldEquivRatFunc.symm (v j))•b j)))=v i
     rw[map_sum,Finset.sum_eq_single i]
     · simp[AlgEquiv.apply_symm_apply]
     · intro j _ hji;simp[hji.symm]
     · intro hnot;exact absurd (Finset.mem_univ i) hnot }
 rw[e.finrank_eq,Module.finrank_fin_fun]
private lemma imgSubmod_le_rrSpace{S:Set (Fin 4 →₀ ℕ)} [Finite S](h0S:(0:Fin 4 →₀ ℕ)∈S)
  (N:ℕ):
  imgSubmod hC S N ≤
   rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•poleDivOfSet hC S):=by
 have hmon_nsmul:∀(n:ℕ), ∀m∈n•S,
   evalFX hC (MvPolynomial.monomial m 1) ∈
    rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((n:ℤ)•poleDivOfSet hC S):=fun n=>by
  induction n with
  | zero=>
   intro m hm
   rw[zero_nsmul,Set.mem_zero] at hm
   subst hm
   have h1:evalFX hC (MvPolynomial.monomial 0 (1:BaseField))=1:=by simp
   rw[h1,Nat.cast_zero,zero_smul]
   intro v;simp
  | succ k ih=>
   intro m hm
   rw[succ_nsmul] at hm
   obtain⟨m₁,hm₁,m₂,hm₂,rfl⟩:=Set.mem_add.mp hm
   have hmul:evalFX hC (MvPolynomial.monomial (m₁+m₂) (1:BaseField)) =
     evalFX hC (MvPolynomial.monomial m₁ 1)*evalFX hC (MvPolynomial.monomial m₂ 1):=by
    rw[←map_mul,MvPolynomial.monomial_mul_monomial,mul_one]
   rw[hmul,Nat.cast_succ,add_smul,one_smul]
   exact rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK4 C hC)) (ih m₁ hm₁)
    (monomial_mem_rrSpace_poleDivOfSet hC hm₂)
 rintro _ ⟨x,hx,rfl⟩
 obtain⟨p,hp_deg,rfl⟩:=MvPolynomial.mem_quotientDegreeLE.mp hx
 have hmem_nsmul:MvPolynomial.monomialMap BaseField S p ∈
   MvPolynomial.restrictSupport BaseField (N•S):=
  MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0S hp_deg
 let q:=MvPolynomial.monomialMap BaseField S p
 rw[ιQMap_mk]
 change evalFX hC q ∈
  rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•poleDivOfSet hC S)
 rw[q.as_sum,map_sum]
 refine Submodule.sum_mem _ fun m hm=> ?_
 rw[show MvPolynomial.monomial m (q.coeff m) =
   MvPolynomial.C (q.coeff m)*MvPolynomial.monomial m 1 from by
    rw[MvPolynomial.C_mul_monomial,mul_one],evalFX_C_mul]
 exact Submodule.smul_mem _ (baseFieldEquivRatFunc (q.coeff m)) (hmon_nsmul N m (hmem_nsmul hm))
private lemma exists_generic_separating_elem{S:Set (Fin 4 →₀ ℕ)} [Finite S]
  (h0S:(0:Fin 4 →₀ ℕ)∈S)(h3S:Finsupp.single (3:Fin 4) 1∈S):
  ∃u:FiberX L (CurveK4 C hC),
   u∈imgSubmod hC S 1 ∧
   poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) u=poleDivOfSet hC S ∧
   (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
    (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1 u≠0 ∧
   (∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):=by
 let Δ:=poleDivOfSet hC S
 let Dz:Derivation (RatFunc L) (FiberX L (CurveK4 C hC)) (FiberX L (CurveK4 C hC)):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1
 have hDz_base:∀e:RatFunc (RatFunc L),
   Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) e) =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (derRatFuncX (RatFunc L) e):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).2
 have hmon_in_img1:∀m∈S,evalFX hC (MvPolynomial.monomial m 1)∈imgSubmod hC S 1:=
  fun m hm=>
   ⟨Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.X ⟨m,hm⟩),
    MvPolynomial.mk_X_mem_quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S))
     ⟨m,hm⟩,
    by rw[ιQMap_mk,MvPolynomial.monomialMap_X]⟩
 let H_der:Submodule (RatFunc L) (imgSubmod hC S 1):=
  LinearMap.ker ((Dz.toLinearMap).comp (imgSubmod hC S 1).subtype)
 have hHder_proper:H_der≠ ⊤ := by
  intro htop
  have hz_in:evalFX hC (MvPolynomial.X (3:Fin 4))∈imgSubmod hC S 1:=by
   simpa[MvPolynomial.X] using hmon_in_img1 (Finsupp.single 3 1) h3S
  have h0:Dz (evalFX hC (MvPolynomial.X (3:Fin 4)))=0:=by
   have hmem:(⟨evalFX hC (MvPolynomial.X 3),hz_in⟩:imgSubmod hC S 1)∈H_der:=by
    rw[htop];trivial
   exact hmem
  rw[evalFX_X3,hDz_base,derRatFuncX_X,map_one] at h0
  exact one_ne_zero h0
 let H_pole:Place (RatFunc L) (FiberX L (CurveK4 C hC)) →
   Submodule (RatFunc L) (imgSubmod hC S 1):=
  fun v=>
   { carrier:={x | Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v x.1<WithZero.exp (Δ v)}
     add_mem':=fun {a b} ha hb=>
      (Valuation.map_add (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) _ _).trans_lt
       (max_lt ha hb)
     zero_mem':=by simp
     smul_mem':=fun c {a} ha=>
      (Place.val_smul_F (RatFunc L) (FiberX L (CurveK4 C hC)) v c a.1).trans_lt ha }
 have hHpole_proper:∀v∈Δ.support,H_pole v≠ ⊤ := fun v hv htop=>by
  have hpos:0<Δ v:=by
   have hne:=Finsupp.mem_support_iff.mp hv
   have hnn:=poleDivOfSet_nonneg hC S v
   rw[Finsupp.zero_apply] at hnn
   change 0<poleDivOfSet hC S v
   change poleDivOfSet hC S v≠0 at hne
   omega
  have hsup_pos:0<S.toFinite.toFinset.sup (fun m=>
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
   rw[show Δ v=poleDivOfSet hC S v from rfl,poleDivOfSet_apply] at hpos;omega
  obtain⟨m,hm,hm_eq⟩:∃m∈S.toFinite.toFinset,
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
     S.toFinite.toFinset.sup (fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=by
   have hne:S.toFinite.toFinset.Nonempty:=⟨0,S.toFinite.mem_toFinset.mpr h0S⟩
   obtain⟨m,hm,hmax⟩:=Finset.exists_max_image S.toFinite.toFinset
    (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hne
   exact⟨m,hm,le_antisymm
    (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm)
    (Finset.sup_le hmax)⟩
  have hm_S:m∈S:=S.toFinite.mem_toFinset.mp hm
  let x_m:imgSubmod hC S 1:=⟨evalFX hC (MvPolynomial.monomial m 1),hmon_in_img1 m hm_S⟩
  have hxm_val:x_m.1=evalFX hC (MvPolynomial.monomial m 1):=rfl
  have hlt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v x_m.1<WithZero.exp (Δ v):=by
   have hmem:x_m∈H_pole v:=by rw[htop];trivial
   exact hmem
  have hxm_ne:x_m.1≠0:=by
   intro h0
   have:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat=0:=by
    rw[←hxm_val,h0,place_ord_zero];simp
   omega
  have hord_m: -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v x_m.1=Δ v:=by
   rw[hxm_val,show Δ v=poleDivOfSet hC S v from rfl,poleDivOfSet_apply, ←hm_eq];omega
  have hval_m:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v x_m.1=WithZero.exp (Δ v):=by
   rw[←hord_m]
   unfold Place.ord
   rw[ite_eq_right hxm_ne,neg_neg,WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hxm_ne)]
  exact(lt_irrefl _) (hval_m ▸ hlt)
 let idxFin:Finset (Option (Place (RatFunc L) (FiberX L (CurveK4 C hC)))):=
  insert none (Δ.support.image some)
 let H_all:Option (Place (RatFunc L) (FiberX L (CurveK4 C hC))) →
   Submodule (RatFunc L) (imgSubmod hC S 1)
  | none=>H_der
  | some v=>H_pole v
 have hHall_proper:∀i∈idxFin,H_all i≠ ⊤ := fun i hi=>by
  rcases Finset.mem_insert.mp hi with rfl | hmem
  · exact hHder_proper
  · obtain⟨v,hv,rfl⟩:=Finset.mem_image.mp hmem
    exact hHpole_proper v hv
 have:Infinite (RatFunc L):=
  Infinite.of_injective (algebraMap L (RatFunc L)) (algebraMap L (RatFunc L)).injective
 obtain⟨uSub,hu_avoid⟩:=exists_notMem_biUnion_of_infinite idxFin H_all hHall_proper
 let u:FiberX L (CurveK4 C hC):=uSub.1
 have hu_Dz:Dz u≠0:=hu_avoid none (Finset.mem_insert_self none _)
 have hu0:u≠0:=fun h0=>hu_Dz (by rw[h0,map_zero])
 have hu_pole:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) u=Δ:=by
  ext v
  rw[poleDivElem_apply hu0 v]
  have hle_val:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u≤WithZero.exp (Δ v):=by
   have hmem_rr:=imgSubmod_le_rrSpace hC h0S 1 uSub.2
   rw[Nat.cast_one,one_smul] at hmem_rr
   exact hmem_rr v
  by_cases hv:v∈Δ.support
  · have hnot_lt:¬ Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u<WithZero.exp (Δ v):=
     hu_avoid (some v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hv))
    have hval_eq:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u=WithZero.exp (Δ v):=
     le_antisymm hle_val (not_lt.mp hnot_lt)
    have hord_u:Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v u= -Δ v:=by
     unfold Place.ord;rw[ite_eq_right hu0,hval_eq,WithZero.log_exp]
    have hnn:0≤Δ v:=poleDivOfSet_nonneg hC S v
    rw[hord_u,neg_neg,max_eq_right hnn]
  · have hΔ0:Δ v=0:=Finsupp.notMem_support_iff.mp hv
    rw[hΔ0] at hle_val ⊢
    have hord_nn:0≤Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v u:=by
     have:=(Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hu0 0).mp hle_val
     omega
    omega
 have hu_trans:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0:=by
  intro f hf0 hfu
  have hΔ0:Δ=0:=by
   rw[←hu_pole]
   ext v
   rw[poleDivElem_apply hu0 v,Finsupp.zero_apply]
   have hu_int:IsIntegral (RatFunc L) u:=isAlgebraic_iff_isIntegral.mp ⟨f,hf0,hfu⟩
   have hval_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u≤1:=by
    by_contra hgt
    have h1lt:1<Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u:=lt_of_not_ge hgt
    obtain⟨q,hq_mon,hq_ev⟩:=hu_int
    have hq_ev':q.aeval u=0:=hq_ev
    rw[Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ,
     hq_mon.coeff_natDegree,map_one,one_mul] at hq_ev'
    have hun_eq:u^q.natDegree =
      - ∑i∈Finset.range q.natDegree,
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i:=
     eq_neg_of_add_eq_zero_right hq_ev'
    have hval_un:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (u^q.natDegree) =
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=map_pow _ _ _
    have hterm_lt:∀i∈Finset.range q.natDegree,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=fun i hi=>by
     rw[map_mul,map_pow]
     have hc_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i))≤1:=by
      rcases eq_or_ne (q.coeff i) 0 with hc0 | hc0
      · simp[hc0]
      · rw[Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v hc0]
     have hpow_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^i <
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=
      pow_lt_pow_right₀ h1lt (Finset.mem_range.mp hi)
     exact(mul_le_of_le_one_left' hc_le).trans_lt hpow_lt
    have hsum_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (∑i∈Finset.range q.natDegree,
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=by
     have hfin:∀s:Finset ℕ,(∀i∈s,
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree) →
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (∑i∈s,algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=fun s=>by
      induction s using Finset.induction_on with
      | empty=>
       intro _;rw[Finset.sum_empty,map_zero]
       exact zero_lt_one.trans_le (one_le_pow₀ h1lt.le)
      | insert a s ha ih=>
       intro hall
       rw[Finset.sum_insert ha]
       exact(Valuation.map_add _ _ _).trans_lt (max_lt
        (hall a (Finset.mem_insert_self a s))
        (ih fun i hi=>hall i (Finset.mem_insert_of_mem hi)))
     exact hfin _ hterm_lt
    rw[hun_eq,Valuation.map_neg] at hval_un
    exact ne_of_lt hsum_lt hval_un
   have:=(Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hu0 0).mp
    (by rwa[WithZero.exp_zero])
   omega
  have hz_ne:evalFX hC (MvPolynomial.X (3:Fin 4))≠0:=by
   intro h0
   have hmem:MvPolynomial.X (3:Fin 4)∈C:=(ker_evalFX hC).symm ▸ h0
   exact hC.dom_z Polynomial.X Polynomial.X_ne_zero (by simpa using hmem)
  have hz_pole_le:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC))
    (evalFX hC (MvPolynomial.X (3:Fin 4)))≤Δ:=fun v=>by
   rw[poleDivElem_apply hz_ne v,
    show Δ v=poleDivOfSet hC S v from rfl,poleDivOfSet_apply]
   have hmem:Finsupp.single (3:Fin 4) 1∈S.toFinite.toFinset:=
    S.toFinite.mem_toFinset.mpr h3S
   have hle:=Finset.le_sup (f:=fun m'=>
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hmem
   have hX3:MvPolynomial.monomial (Finsupp.single (3:Fin 4) 1) (1:BaseField) =
     MvPolynomial.X 3:=rfl
   rw[hX3] at hle
   have hleZ:=Int.ofNat_le.mpr hle
   omega
  have hdeg_z:Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC))
     (evalFX hC (MvPolynomial.X (3:Fin 4)))) =
    (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):ℤ):=by
   rw[evalFX_X3,CurveRRConst7000.poleDivElem_X,
    CurveRR7000.deg_poleDivX (RatFunc L) (FiberX L (CurveK4 C hC))]
  have hdeg_le:=Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) hz_pole_le
  rw[hΔ0,Divisor.deg_zero,hdeg_z] at hdeg_le
  have hd_pos:1≤Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=by
   rw[FiberX.finrank_eq,CurveK4.finrank_K0_eq C hC];exact hC.deg_pos
  omega
 exact⟨u,uSub.2,hu_pole,hu_Dz,hu_trans⟩
private lemma transfer_fd_sep_of_ringEquiv{K₁ K₂:Type*} [Field K₁][Field K₂]
  (alg₁:Algebra (RatFunc (RatFunc L)) K₁)[Algebra (RatFunc (RatFunc L)) K₂](e:K₁ ≃+* K₂)
  (hcomm:∀r:RatFunc (RatFunc L),
   e (alg₁.algebraMap r)=algebraMap (RatFunc (RatFunc L)) K₂ r)
  (hfd: @FiniteDimensional (RatFunc (RatFunc L)) K₁ _ _ alg₁.toModule)
  (hsep: @Algebra.IsSeparable (RatFunc (RatFunc L)) K₁ _ _ alg₁):
  FiniteDimensional (RatFunc (RatFunc L)) K₂∧Algebra.IsSeparable (RatFunc (RatFunc L)) K₂:=by
 let:Algebra (RatFunc (RatFunc L)) K₁:=alg₁
 let eA:K₁ ≃ₐ[RatFunc (RatFunc L)] K₂:=
  { toRingEquiv:=e
    commutes':=hcomm }
 refine⟨eA.toLinearEquiv.finiteDimensional,⟨fun x=> ?_⟩⟩
 have hsep_x:(minpoly (RatFunc (RatFunc L)) (eA.symm x)).Separable:=
  Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (eA.symm x)
 have heq_mp:minpoly (RatFunc (RatFunc L)) (eA.symm x)=minpoly (RatFunc (RatFunc L)) x:=
  minpoly.algEquiv_eq eA.symm x
 change (minpoly (RatFunc (RatFunc L)) x).Separable
 rwa[←heq_mp]
private lemma affineHilbertFunction_lower_bound{S:Set (Fin 4 →₀ ℕ)} [Finite S]
  (h0S:(0:Fin 4 →₀ ℕ)∈S)(hsingleS:∀i:Fin 4,Finsupp.single i 1∈S):
  let eDeg:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet hC S)).toNat
  ∃M₁:ℕ, ∀N:ℕ,M₁≤N →
   (eDeg:ℚ)*((N:ℚ)-(M₁:ℚ)) ≤
    (MvPolynomial.affineHilbertFunction
     (C.comap (MvPolynomial.monomialMap BaseField S)) N:ℚ):=by
 intro eDeg
 let I_S:=C.comap (MvPolynomial.monomialMap BaseField S)
 let Δ:=poleDivOfSet hC S
 have hdeg_nonneg:0≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=by
  have h0:=Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet_nonneg hC S)
  rwa[Divisor.deg_zero] at h0
 have heDeg_cast:(eDeg:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=
  Int.toNat_of_nonneg hdeg_nonneg
 obtain⟨u,hu_img1,hu_pole,hu_Dz,hu_trans⟩:=
  exists_generic_separating_elem hC h0S (hsingleS 3)
 let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
  (Polynomial.aeval (R:=RatFunc L) u).toRingHom
 have hφu_inj:Function.Injective φu:=by
  rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
 let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=IsFractionRing.lift hφu_inj
 obtain⟨hfd_u,hsep_u⟩:=isSeparable_over_element_of_derZ_ne_zero hC u hu_trans hu_Dz
 let K_u:=FiberOverElem hC u hu_trans
 obtain⟨hfd_Ku,hsep_Ku⟩:=transfer_fd_sep_of_ringEquiv ιu.toAlgebra
  (FiberOverElem.ringEquivFX hC u hu_trans).symm (fun _=>rfl) hfd_u hsep_u
 have hfinrank_u:(Module.finrank (RatFunc (RatFunc L)) K_u:ℤ) =
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=by
  change (Module.finrank (RatFunc (RatFunc L)) K_u:ℤ) =
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet hC S)
  rw[←hu_pole]
  let eId:FiberX L (CurveK4 C hC) ≃ₐ[RatFunc L] K_u:=
   { toRingEquiv:=(FiberOverElem.ringEquivFX hC u hu_trans).symm
     commutes':=fun c=>(FiberOverElem.ringEquivFX hC u hu_trans).injective (by
      change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c =
       IsFractionRing.lift hφu_inj
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c))
      rw[IsFractionRing.lift_algebraMap hφu_inj]
      simp[φu]) }
  have hu_eq_X:eId u=algebraMap (RatFunc (RatFunc L)) K_u (RatFunc.X:RatFunc (RatFunc L)):=by
   apply(FiberOverElem.ringEquivFX hC u hu_trans).injective
   change u=IsFractionRing.lift hφu_inj
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X)
   rw[IsFractionRing.lift_algebraMap hφu_inj]
   simp[φu]
  exact(CurveRRConst7000.deg_poleDivElem_eq_finrank
   (F:=RatFunc L) (K₁:=FiberX L (CurveK4 C hC)) (K₂:=K_u) eId u hu_eq_X).symm
 have hfinrank_u_nat:Module.finrank (RatFunc (RatFunc L)) K_u=eDeg:=by omega
 have:Module.Free (RatFunc (RatFunc L)) K_u:=
  Module.Free.of_divisionRing (RatFunc (RatFunc L)) K_u
 let bU:=Module.finBasis (RatFunc (RatFunc L)) K_u
 have hfrac_KX:∀y:FiberX L (CurveK4 C hC),
   ∃(a s:Poly4),evalFX hC s≠0∧y*evalFX hC s=evalFX hC a:=by
  intro y
  obtain⟨g,hg⟩:=Ideal.Quotient.mk_surjective ((TameJung7000.toFX L (CurveK4 C hC)).symm y).val
  let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
  have:IsLocalization poly4SubmonoidZ Poly3Z:=isLocalization_poly3Z
  obtain⟨⟨a,⟨s,f,hf,rfl⟩⟩,hgs⟩:=IsLocalization.surj poly4SubmonoidZ g
  have hs_ne:evalFX hC (Polynomial.aeval (MvPolynomial.X 3) f)≠0:=by
   intro h0
   have hmem:Polynomial.aeval (MvPolynomial.X 3) f∈C:=by
    rw[←ker_evalFX hC];exact h0
   exact hC.dom_z f hf hmem
  refine⟨a,Polynomial.aeval (MvPolynomial.X 3) f,hs_ne, ?_⟩
  apply(TameJung7000.toFX L (CurveK4 C hC)).symm.injective
  rw[map_mul]
  apply CurveK4.equivQuot C hC |>.injective
  change ((TameJung7000.toFX L (CurveK4 C hC)).symm y).val *
    Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) f)) =
   Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z a)
  rw[←hg, ←map_mul]
  exact congr_arg (Ideal.Quotient.mk (C.map toPoly3Z)) hgs
 choose numB denB hdenB_ne hdenB_eq using
  fun j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u)=>hfrac_KX (bU j).val
 let gPoly:Poly4:= ∏j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),denB j
 have hg_ne:evalFX hC gPoly≠0:=by
  rw[map_prod];exact Finset.prod_ne_zero_iff.mpr fun j _=>hdenB_ne j
 have hw_in_range:∀j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
   ∃p:Poly4,evalFX hC p=evalFX hC gPoly*(bU j).val:=fun j=>by
  refine⟨numB j * ∏i∈Finset.univ.erase j,denB i, ?_⟩
  have hg_sp:gPoly=denB j * ∏i∈Finset.univ.erase j,denB i:=
   (Finset.mul_prod_erase Finset.univ denB (Finset.mem_univ j)).symm
  rw[hg_sp,map_mul,map_mul,mul_comm (evalFX hC (denB j)),mul_assoc,
   mul_comm (evalFX hC (denB j)),hdenB_eq j,mul_comm]
 choose pB hpB using hw_in_range
 have hlift_deg:∀j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
   ∃M:ℕ,evalFX hC (pB j)∈imgSubmod hC S M:=fun j=>by
  obtain⟨q,hq⟩:=MvPolynomial.monomialMap_surjective hsingleS (pB j)
  refine⟨q.totalDegree,Ideal.Quotient.mk I_S q,MvPolynomial.mk_mem_quotientDegreeLE le_rfl, ?_⟩
  rw[ιQMap_mk,hq]
 choose degB hdegB using hlift_deg
 let M₁:ℕ:=Finset.univ.sup degB
 have himg_mono:∀{a b:ℕ},a≤b→imgSubmod hC S a≤ imgSubmod hC S b:=
  fun hab _ ⟨x,hx,hEq⟩=>⟨x,MvPolynomial.quotientDegreeLE_mono I_S hab hx,hEq⟩
 have himg_mul:∀{a b:ℕ} {x y:FiberX L (CurveK4 C hC)},
   x∈imgSubmod hC S a→y∈imgSubmod hC S b→x*y∈imgSubmod hC S (a+b):=by
  rintro a b _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact⟨x*y,MvPolynomial.mul_mem_quotientDegreeLE hx hy,map_mul _ x y⟩
 have hu_pow_mem:∀k:ℕ,u^k∈imgSubmod hC S k:=fun k=>by
  induction k with
  | zero=>
   rw[pow_zero]
   exact⟨1,MvPolynomial.one_mem_quotientDegreeLE I_S 0,map_one _⟩
  | succ k ih=>
   rw[pow_succ];exact himg_mul ih hu_img1
 refine⟨M₁,fun N hMN=> ?_⟩
 rw[finrank_imgSubmod_eq_affineHilbertFunction hC S N]
 let K_span:=N-M₁
 let vec:Fin K_span×Fin (Module.finrank (RatFunc (RatFunc L)) K_u)→imgSubmod hC S N:=
  fun ⟨k,j⟩=>
   ⟨u^(k:ℕ)*(evalFX hC gPoly*(bU j).val),by
    have h1:u^(k:ℕ)∈imgSubmod hC S (k:ℕ):=hu_pow_mem k
    have h2:evalFX hC gPoly*(bU j).val∈imgSubmod hC S M₁:=by
     rw[←hpB j]
     exact himg_mono (Finset.le_sup (f:=degB) (Finset.mem_univ j)) (hdegB j)
    exact himg_mono (by omega) (himg_mul h1 h2)⟩
 have hli:LinearIndependent (RatFunc L) vec:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc
  have hval0: ∑p:Fin K_span×Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c p) *
     (u^(p.1:ℕ)*(evalFX hC gPoly*(bU p.2).val))=0:=by
   have h:=congr_arg Subtype.val hc
   simpa[vec,Algebra.smul_def] using h
  have hfact:evalFX hC gPoly * ∑j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    (∑k:Fin K_span,
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c (k,j))*u^(k:ℕ)) *
     (bU j).val=0:=by
   rw[←hval0,Finset.mul_sum,Fintype.sum_prod_type_right]
   refine Finset.sum_congr rfl fun j _=> ?_
   rw[Finset.sum_mul,Finset.mul_sum]
   refine Finset.sum_congr rfl fun k _=>by ring
  have hsum0: ∑j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    (∑k:Fin K_span,
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c (k,j))*u^(k:ℕ)) *
     (bU j).val=0:=
   (mul_eq_zero.mp hfact).resolve_left hg_ne
  let q:Fin (Module.finrank (RatFunc (RatFunc L)) K_u)→ Polynomial (RatFunc L):=fun j=>
   ∑k:Fin K_span,Polynomial.monomial (k:ℕ) (c (k,j))
  have hq_eval:∀j,(algebraMap (RatFunc (RatFunc L)) K_u
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val =
    ∑k:Fin K_span,
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c (k,j))*u^(k:ℕ):=fun j=>by
   change IsFractionRing.lift hφu_inj
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))=_
   rw[IsFractionRing.lift_algebraMap hφu_inj]
   change Polynomial.aeval (R:=RatFunc L) u (q j)=_
   dsimp only[q];rw[map_sum]
   refine Finset.sum_congr rfl fun k _=>by rw[Polynomial.aeval_monomial]
  have hlin_u: ∑j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))•bU j=0:=by
   apply(FiberOverElem.ringEquivFX hC u hu_trans).injective
   rw[map_sum,map_zero, ←hsum0]
   refine Finset.sum_congr rfl fun j _=> ?_
   change (algebraMap (RatFunc (RatFunc L)) K_u
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))*bU j).val=_
   change (algebraMap (RatFunc (RatFunc L)) K_u
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val*(bU j).val=_
   rw[hq_eval j]
  have hq_zero:=Fintype.linearIndependent_iff.mp bU.linearIndependent _ hlin_u
  intro ⟨k,j⟩
  have hqj0:q j=0:=
   (map_eq_zero_iff _
    (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mp (hq_zero j)
  have hcoeff:=congr_arg (fun f:Polynomial (RatFunc L)=>f.coeff (k:ℕ)) hqj0
  rw[Polynomial.coeff_zero] at hcoeff
  dsimp only[q] at hcoeff
  rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single k] at hcoeff
  · simpa[Polynomial.lcoeff_apply] using hcoeff
  · intro k' _ hk'k
    have hne:(k':ℕ)≠(k:ℕ):=fun h=>hk'k (Fin.ext h)
    simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hne]
  · intro hnot;exact absurd (Finset.mem_univ k) hnot
 have:FiniteDimensional (RatFunc L) (imgSubmod hC S N):=
  Submodule.finiteDimensional_of_le (imgSubmod_le_rrSpace hC h0S N)
 have hcard_le:=hli.fintype_card_le_finrank
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hfinrank_u_nat] at hcard_le
 have hnat:eDeg*(N-M₁)≤Module.finrank (RatFunc L) (imgSubmod hC S N):=by
  rwa[mul_comm] at hcard_le
 have hq:((eDeg*(N-M₁):ℕ):ℚ)≤(Module.finrank (RatFunc L) (imgSubmod hC S N):ℚ):=by
  exact_mod_cast hnat
 rwa[Nat.cast_mul,Nat.cast_sub hMN] at hq
theorem affineHilbertPolynomial_coeff_one_support4Cap{d t u w:ℕ}
  (hu:1≤u)(ht:1≤t)(hw:2≤w)(hd:1≤d):
  (MvPolynomial.affineHilbertPolynomial
   (C.comap (MvPolynomial.monomialMap BaseField (Support4Cap d t u w 1)))).coeff 1 =
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (poleDivOfSet hC (Support4Cap d t u w 1)):ℚ):=by
 let S:=Support4Cap d t u w 1
 let I_S:=C.comap (MvPolynomial.monomialMap BaseField S)
 let Δ:=poleDivOfSet hC S
 have h0S:(0:Fin 4 →₀ ℕ)∈S:=zero_mem_Support4Cap d t u w 1
 have hsingleS:∀i:Fin 4,Finsupp.single i 1∈S:=fun i=>by
  fin_cases i<;>simp[S,Support4Cap]<;>omega
 let:FiniteDimensional (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK4 C hC))):=
  ConstFiber.finiteDimensional_constField (RatFunc L) (FiberX L (CurveK4 C hC))
 let rConst:ℕ:=Module.finrank (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK4 C hC)))
 have hdeg_nonneg:0≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=by
  have h0:=Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet_nonneg hC S)
  rwa[Divisor.deg_zero] at h0
 let eDeg:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ).toNat
 have heDeg_cast:(eDeg:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=
  Int.toNat_of_nonneg hdeg_nonneg
 have hhi_bound:∀N:ℕ,(MvPolynomial.affineHilbertFunction I_S N:ℚ) ≤
   (eDeg:ℚ)*(N:ℚ)+(rConst:ℚ):=fun N=>by
  rw[finrank_imgSubmod_eq_affineHilbertFunction hC S N]
  have hle1:Module.finrank (RatFunc L) (imgSubmod hC S N) ≤
    Module.finrank (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•Δ)):=
   Submodule.finrank_mono (imgSubmod_le_rrSpace hC h0S N)
  have hle2:=finrank_rrSpace_le_deg_add_constRank
   (F:=RatFunc L) (K:=FiberX L (CurveK4 C hC)) (D:=(N:ℤ)•Δ)
   (smul_nonneg (Nat.cast_nonneg N) (poleDivOfSet_nonneg hC S))
  rw[Divisor.deg_smul, ←heDeg_cast] at hle2
  have hZ:(Module.finrank (RatFunc L) (imgSubmod hC S N):ℤ) ≤
    (eDeg:ℤ)*(N:ℤ)+(rConst:ℤ):=by
   have:(Module.finrank (RatFunc L) (imgSubmod hC S N):ℤ) ≤
     (Module.finrank (RatFunc L)
      (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•Δ)):ℤ):=
    Int.ofNat_le.mpr hle1
   linarith
  exact_mod_cast hZ
 obtain⟨M₁,hlo_bound⟩:=affineHilbertFunction_lower_bound hC h0S hsingleS
 obtain⟨N_hilb,hN_hilb⟩:=MvPolynomial.exists_eval_affineHilbertPolynomial I_S
 have hcoeff1:=poly_coeff_one_eq_of_linear_sandwich
  (MvPolynomial.affineHilbertPolynomial I_S) eDeg M₁ rConst (max N_hilb M₁)
  (fun N hN=>by
   rw[hN_hilb N (le_of_max_le_left hN)]
   exact hlo_bound N (le_of_max_le_right hN))
  (fun N hN=>by
   rw[hN_hilb N (le_of_max_le_left hN)]
   exact hhi_bound N)
 rw[hcoeff1, ←heDeg_cast]
 exact_mod_cast rfl
theorem deg4Cap_eq_poleDiv4Cap_deg:
  deg4Cap C L0 =
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
 unfold deg4Cap
 rw[affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   ←Int.cast_sub, ←Divisor.deg_sub,poleDivOfSet_sub_eq_poleDiv4Cap hC]
theorem one_le_deg_poleDiv4Cap:
  1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have:=hC.cap_pos;simp[Support4Cap];omega
 have hle:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤poleDiv4Cap hC:=fun v=>by
  rw[poleDivElem_apply hYk_ne v,poleDiv4Cap,poleDivOfSet_apply]
  have hm:=(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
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
   have:FiniteDimensional (RatFunc L) A0:=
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
end ForFixedCurve
end Deg4CapBridge
end
end Bezoutian4Cap7014
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

namespace ZeroVertDiff7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 CurveFiberDeg7000 SurfaceInter7000 TameJung7000
open Bezoutian3Cap7000 Koala7000.IsolatedJet22J
section ZeroVertDiffStructure
variable{L K:Type*} [Field L][IsAlgClosed L][Field K][Algebra L K]
 [Algebra (K0Field L) K][IsScalarTower L (K0Field L) K]
 [FiniteDimensional (K0Field L) K][Algebra.IsSeparable (K0Field L) K]
def ConstZField(L K:Type*)[Field L][Field K][Algebra L K][Algebra (K0Field L) K]:Type _:=
 constField (RatFunc L) (FiberZ L K)
namespace ConstZField
variable(L K:Type*)[Field L][Field K][Algebra L K][Algebra (K0Field L) K]
instance instField:Field (ConstZField L K):=
 inferInstanceAs (Field (constField (RatFunc L) (FiberZ L K)))
instance instAlgebraRatFunc:Algebra (RatFunc L) (ConstZField L K):=
 inferInstanceAs (Algebra (RatFunc L) (constField (RatFunc L) (FiberZ L K)))
instance instAlgebraL:Algebra L (ConstZField L K):=
 ((algebraMap (RatFunc L) (ConstZField L K)).comp (algebraMap L (RatFunc L))).toAlgebra
instance instIsScalarTowerLRatFunc:IsScalarTower L (RatFunc L) (ConstZField L K):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
instance instAlgebraPoly:Algebra L[X] (ConstZField L K):=
 ((algebraMap (RatFunc L) (ConstZField L K)).comp (algebraMap L[X] (RatFunc L))).toAlgebra
instance instIsScalarTowerPolyRatFunc:IsScalarTower L[X] (RatFunc L) (ConstZField L K):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
instance instIsScalarTowerLPoly:IsScalarTower L L[X] (ConstZField L K):=
 IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap (RatFunc L) (ConstZField L K) (algebraMap L (RatFunc L) c) =
   algebraMap (RatFunc L) (ConstZField L K) (algebraMap L[X] (RatFunc L) (algebraMap L L[X] c))
  rw[←IsScalarTower.algebraMap_apply L L[X] (RatFunc L)]
instance instAlgebraInfty:Algebra (InftyRing L) (ConstZField L K):=
 ((algebraMap (RatFunc L) (ConstZField L K)).comp (algebraMap (InftyRing L) (RatFunc L))).toAlgebra
instance instIsScalarTowerInftyRatFunc:IsScalarTower (InftyRing L) (RatFunc L) (ConstZField L K):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
instance instIsScalarTowerLInfty:IsScalarTower L (InftyRing L) (ConstZField L K):=
 IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap (RatFunc L) (ConstZField L K) (algebraMap L (RatFunc L) c) =
   algebraMap (RatFunc L) (ConstZField L K) (algebraMap (InftyRing L) (RatFunc L) (algebraMap L (InftyRing L) c))
  rw[←IsScalarTower.algebraMap_apply L (InftyRing L) (RatFunc L)]
instance instFiniteDimensional [FiniteDimensional (K0Field L) K]:
  FiniteDimensional (RatFunc L) (ConstZField L K):=
 ConstFiber.finiteDimensional_constField (RatFunc L) (FiberZ L K)
lemma finrank_le_K0[FiniteDimensional (K0Field L) K][Algebra.IsSeparable (K0Field L) K]:
  Module.finrank (RatFunc L) (ConstZField L K)≤Module.finrank (K0Field L) K:=by
 have hmul:=ConstFiber.finrank_constField_mul_constFiber (RatFunc L) (FiberZ L K)
 have hpos:1≤Module.finrank (RatFunc (constField (RatFunc L) (FiberZ L K)))
   (ConstFiber (RatFunc L) (FiberZ L K)):=Module.finrank_pos
 have hfz:Module.finrank (RatFunc (RatFunc L)) (FiberZ L K)=Module.finrank (K0Field L) K:=by
  change Module.finrank (K0Field L) (SwapK L K)=Module.finrank (K0Field L) K
  exact(SwapK.finrank_eq L K).2
 change Module.finrank (RatFunc L) (constField (RatFunc L) (FiberZ L K))≤_
 nlinarith
lemma isSeparable_of_tame[FiniteDimensional (K0Field L) K][Algebra.IsSeparable (K0Field L) K]
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L):
  Algebra.IsSeparable (RatFunc L) (ConstZField L K):=by
 have hchar:ringChar (RatFunc L)=ringChar L:=FiberX.ringChar_ratFunc L
 refine TameJung7000.isSeparable_of_finrank_lt_char ?_
 rw[hchar]
 rcases htame with h0 | hlt
 · exact Or.inl h0
 · exact Or.inr (lt_of_le_of_lt (finrank_le_K0 L K) hlt)
end ConstZField
private def fiberZEquivFX:FiberZ L K ≃+* FiberX L K:=
 RingEquiv.refl K
private def ratFuncConstZEquivFX
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0):
  RatFunc (ConstZField L K) ≃+* FiberX L K:=by
 have htameZ:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (FiberZ L K)<ringChar (RatFunc L):=by
  rw[FiberX.ringChar_ratFunc L]
  change ringChar L=0∨Module.finrank (K0Field L) (SwapK L K)<ringChar L
  rwa[(SwapK.finrank_eq L K).2]
 have hfin1:Module.finrank (RatFunc (constField (RatFunc L) (FiberZ L K)))
   (ConstFiber (RatFunc L) (FiberZ L K))=1:=
  ConstFiber.finrank_constFiber_eq_one_of_deg_diffDiv_eq_zero (RatFunc L) (FiberZ L K) htameZ hG0
 let f:RatFunc (ConstZField L K) →+* FiberX L K:=
  (fiberZEquivFX (L:=L) (K:=K)).toRingHom.comp
   (ratFuncConstToK (RatFunc L) (FiberZ L K)).toRingHom
 have hf_inj:Function.Injective f:=f.injective
 have hf_surj:Function.Surjective f:=by
  intro y
  let ψ:=Algebra.linearMap (RatFunc (constField (RatFunc L) (FiberZ L K)))
   (ConstFiber (RatFunc L) (FiberZ L K))
  have hψ_inj:Function.Injective ψ:=
   (algebraMap (RatFunc (constField (RatFunc L) (FiberZ L K)))
    (ConstFiber (RatFunc L) (FiberZ L K))).injective
  have hψ_surj:Function.Surjective ψ:=by
   have h:=LinearMap.finrank_range_add_finrank_ker ψ
   rw[LinearMap.ker_eq_bot.mpr hψ_inj,finrank_bot,add_zero,Module.finrank_self] at h
   have htop:LinearMap.range ψ= ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw[h,hfin1])
   exact LinearMap.range_eq_top.mp htop
  obtain⟨r,hr⟩:=hψ_surj (y:ConstFiber (RatFunc L) (FiberZ L K))
  exact⟨r,hr⟩
 exact RingEquiv.ofBijective f ⟨hf_inj,hf_surj⟩
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_X
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0):
  ratFuncConstZEquivFX htame hG0 RatFunc.X =
   algebraMap (RatFunc L) (FiberX L K) (RatFunc.X:RatFunc L):=by
 change (ratFuncConstToK (RatFunc L) (FiberZ L K) RatFunc.X:K) =
  algebraMap (K0Field L) K (K0Field.X0 L)
 rw[ratFuncConstToK_X]
 change algebraMap (K0Field L) (SwapK L K) (K0Field.z0 L)=algebraMap (K0Field L) K (K0Field.X0 L)
 exact SwapK.algebraMap_z0 L K
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_C_ratFunc
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (r:RatFunc L):
  ratFuncConstZEquivFX htame hG0 (RatFunc.C (algebraMap (RatFunc L) (ConstZField L K) r)) =
   algebraMap (RatFunc L) (FiberZ L K) r:=by
 change (ratFuncConstToK (RatFunc L) (FiberZ L K)
  (algebraMap (constField (RatFunc L) (FiberZ L K))
   (RatFunc (constField (RatFunc L) (FiberZ L K)))
   (algebraMap (RatFunc L) (constField (RatFunc L) (FiberZ L K)) r)):K)=_
 rw[(ratFuncConstToK (RatFunc L) (FiberZ L K)).commutes]
 rfl
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_C_z
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0):
  ratFuncConstZEquivFX htame hG0
    (RatFunc.C (algebraMap (RatFunc L) (ConstZField L K) (RatFunc.X:RatFunc L))) =
   algebraMap (RatFunc (RatFunc L)) (FiberX L K) (RatFunc.X:RatFunc (RatFunc L)):=by
 rw[ratFuncConstZEquivFX_C_ratFunc]
 change algebraMap (K0Field L) (SwapK L K) (K0Field.X0 L)=algebraMap (K0Field L) K (K0Field.z0 L)
 exact SwapK.algebraMap_X0 L K
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_C_L
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (c:L):
  ratFuncConstZEquivFX htame hG0 (RatFunc.C (algebraMap L (ConstZField L K) c)) =
   algebraMap (RatFunc L) (FiberX L K) (RatFunc.C c):=by
 have h1:algebraMap L (ConstZField L K) c =
   algebraMap (RatFunc L) (ConstZField L K) (RatFunc.C c):=rfl
 rw[h1,ratFuncConstZEquivFX_C_ratFunc]
 change algebraMap (K0Field L) (SwapK L K) (algebraMap L (K0Field L) c) =
  algebraMap (K0Field L) K (algebraMap L (K0Field L) c)
 change algebraMap (K0Field L) K ((swapK0 L) (algebraMap L (K0Field L) c))=_
 rw[(swapK0 L).commutes c]
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_mapPoly_L
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (p:L[X]):
  ratFuncConstZEquivFX htame hG0
    (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
     (p.map (algebraMap L (ConstZField L K)))) =
   algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) p):=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>simp only[Polynomial.map_add,map_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
   Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
   map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
   RatFunc.algebraMap_C,RatFunc.algebraMap_X,
   ratFuncConstZEquivFX_C_L,ratFuncConstZEquivFX_X]
private lemma val_sum_le_sup{R ι:Type*} [Ring R]
  (v:Valuation R (WithZero (Multiplicative ℤ)))(s:Finset ι)(f:ι→R):
  v (∑i∈s,f i)≤ s.sup fun i=>v (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a t ha ih=>
  rw[Finset.sum_insert ha,Finset.sup_insert]
  exact(v.map_add _ _).trans (max_le_max le_rfl ih)
private lemma withZero_inv_gt_one_of_lt_one{a:WithZero (Multiplicative ℤ)}
  (ha0:a≠0)(ha:a<1):1<a⁻¹:=by
 rw[←WithZero.exp_log ha0] at ha ⊢
 rw[←WithZero.exp_zero,WithZero.exp_lt_exp] at ha
 rw[←WithZero.exp_neg, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
private lemma withZero_div_le_one_iff{a b:WithZero (Multiplicative ℤ)}(hb0:b≠0):
  a/b≤1↔a≤b:=by
 rcases eq_or_ne a 0 with rfl | ha0
 · simp
 · rw[←WithZero.exp_log ha0, ←WithZero.exp_log hb0,div_eq_mul_inv,
    ←WithZero.exp_neg, ←WithZero.exp_add, ←WithZero.exp_zero,
    WithZero.exp_le_exp,WithZero.exp_le_exp]
   omega
private lemma withZero_div_lt_one_iff{a b:WithZero (Multiplicative ℤ)}(hb0:b≠0):
  a/b<1↔a<b:=by
 rcases eq_or_ne a 0 with rfl | ha0
 · simp[WithZero.pos_iff_ne_zero.mpr hb0]
 · rw[←WithZero.exp_log ha0, ←WithZero.exp_log hb0,div_eq_mul_inv,
    ←WithZero.exp_neg, ←WithZero.exp_add, ←WithZero.exp_zero,
    WithZero.exp_lt_exp,WithZero.exp_lt_exp]
   omega
private lemma withZero_mul_lt_mul_of_lt_of_le{a b c d:WithZero (Multiplicative ℤ)}
  (hab:a<b)(hcd:c≤d)(hd0:d≠0):a*c<b*d:=by
 have hb0:b≠0:=ne_of_gt (lt_of_le_of_lt bot_le hab)
 rcases eq_or_ne a 0 with rfl | ha0
 · rw[zero_mul];exact mul_pos (WithZero.pos_iff_ne_zero.mpr hb0) (WithZero.pos_iff_ne_zero.mpr hd0)
 rcases eq_or_ne c 0 with rfl | hc0
 · rw[mul_zero];exact mul_pos (WithZero.pos_iff_ne_zero.mpr hb0) (WithZero.pos_iff_ne_zero.mpr hd0)
 rw[←WithZero.exp_log ha0, ←WithZero.exp_log hb0,WithZero.exp_lt_exp] at hab
 rw[←WithZero.exp_log hc0, ←WithZero.exp_log hd0,WithZero.exp_le_exp] at hcd
 rw[←WithZero.exp_log ha0, ←WithZero.exp_log hb0, ←WithZero.exp_log hc0, ←WithZero.exp_log hd0,
  ←WithZero.exp_add, ←WithZero.exp_add,WithZero.exp_lt_exp]
 omega
private lemma ratFunc_C_ne_zero{E:Type*} [Field E]{c:E}(hc:c≠0):
  (RatFunc.C c:RatFunc E)≠0:=by
 rw[←RatFunc.algebraMap_C]
 exact(map_ne_zero_iff _ (IsFractionRing.injective E[X] (RatFunc E))).mpr
  (Polynomial.C_ne_zero.mpr hc)
section GaussValuation
variable{F':Type*} [Field F'][Algebra L F']
 [Algebra (RatFunc L) F'][IsScalarTower L (RatFunc L) F']
 [Algebra L[X] F'][IsScalarTower L[X] (RatFunc L) F'][IsScalarTower L L[X] F']
 [Algebra (InftyRing L) F'][IsScalarTower (InftyRing L) (RatFunc L) F']
 [IsScalarTower L (InftyRing L) F']
 [FiniteDimensional (RatFunc L) F'][Algebra.IsSeparable (RatFunc L) F']
def gaussVal(w:Place L F')(f:Polynomial F'):WithZero (Multiplicative ℤ):=
 f.support.sup fun j=>Place.val L F' w (f.coeff j)
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_zero(w:Place L F'):gaussVal w 0=0:=by
 simp[gaussVal]
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma coeff_le_gaussVal(w:Place L F')(f:Polynomial F')(j:ℕ):
  Place.val L F' w (f.coeff j)≤gaussVal w f:=by
 by_cases hj:j∈f.support
 · exact Finset.le_sup (f:=fun i=>Place.val L F' w (f.coeff i)) hj
 · rw[Polynomial.notMem_support_iff.mp hj,map_zero];exact bot_le
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_le_iff(w:Place L F')(f:Polynomial F')(γ:WithZero (Multiplicative ℤ)):
  gaussVal w f≤γ↔ ∀j:ℕ,Place.val L F' w (f.coeff j)≤γ:=by
 constructor
 · intro h j;exact le_trans (coeff_le_gaussVal w f j) h
 · intro h;exact Finset.sup_le fun j _=>h j
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_eq_zero_iff(w:Place L F')(f:Polynomial F'):
  gaussVal w f=0↔f=0:=by
 constructor
 · intro h
   ext j
   have hle:Place.val L F' w (f.coeff j)≤0:=h ▸ coeff_le_gaussVal w f j
   exact(Valuation.zero_iff _).mp (le_antisymm hle bot_le)
 · rintro rfl;exact gaussVal_zero w
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_C(w:Place L F')(c:F'):
  gaussVal w (Polynomial.C c)=Place.val L F' w c:=by
 apply le_antisymm
 · rw[gaussVal_le_iff]
   intro j
   rw[Polynomial.coeff_C]
   split_ifs with h
   · exact le_rfl
   · rw[map_zero];exact bot_le
 · simpa using coeff_le_gaussVal w (Polynomial.C c) 0
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_one(w:Place L F'):gaussVal w 1=1:=by
 rw[←Polynomial.C_1,gaussVal_C,map_one]
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_add_le(w:Place L F')(f g:Polynomial F'):
  gaussVal w (f+g)≤ max (gaussVal w f) (gaussVal w g):=by
 rw[gaussVal_le_iff]
 intro j
 rw[Polynomial.coeff_add]
 exact(Valuation.map_add (Place.val L F' w) _ _).trans
  (max_le_max (coeff_le_gaussVal w f j) (coeff_le_gaussVal w g j))
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_neg(w:Place L F')(f:Polynomial F'):
  gaussVal w (-f)=gaussVal w f:=by
 apply le_antisymm<;>(rw[gaussVal_le_iff];intro j)
 · rw[Polynomial.coeff_neg,Valuation.map_neg];exact coeff_le_gaussVal w f j
 · have h:=coeff_le_gaussVal w (-f) j
   rwa[Polynomial.coeff_neg,Valuation.map_neg] at h
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_sub_le(w:Place L F')(f g:Polynomial F'):
  gaussVal w (f-g)≤ max (gaussVal w f) (gaussVal w g):=by
 rw[sub_eq_add_neg, ←gaussVal_neg w g];exact gaussVal_add_le w f (-g)
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_exists_min_argmax(w:Place L F'){f:Polynomial F'}(hf:f≠0):
  ∃i₀:ℕ,Place.val L F' w (f.coeff i₀)=gaussVal w f ∧
   ∀i< i₀,Place.val L F' w (f.coeff i)<gaussVal w f:=by
 have hne:f.support.Nonempty:=Polynomial.support_nonempty.mpr hf
 obtain⟨j₀,hj₀_mem,hj₀_eq⟩:=Finset.exists_mem_eq_sup f.support hne
  (fun j=>Place.val L F' w (f.coeff j))
 have hex:∃n:ℕ,Place.val L F' w (f.coeff n)=gaussVal w f:=⟨j₀,hj₀_eq.symm⟩
 refine⟨Nat.find hex,Nat.find_spec hex,fun i hi=> ?_⟩
 exact lt_of_le_of_ne (coeff_le_gaussVal w f i) (Nat.find_min hex hi)
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_mul(w:Place L F')(f g:Polynomial F'):
  gaussVal w (f*g)=gaussVal w f*gaussVal w g:=by
 rcases eq_or_ne f 0 with rfl | hf0
 · simp[gaussVal_zero]
 rcases eq_or_ne g 0 with rfl | hg0
 · simp[gaussVal_zero]
 apply le_antisymm
 · rw[gaussVal_le_iff]
   intro k
   rw[Polynomial.coeff_mul]
   refine(val_sum_le_sup (Place.val L F' w) _ _).trans ?_
   refine Finset.sup_le fun ab _=> ?_
   rw[map_mul]
   exact mul_le_mul' (coeff_le_gaussVal w f ab.1) (coeff_le_gaussVal w g ab.2)
 · obtain⟨i₀,hi₀_eq,hi₀_min⟩:=gaussVal_exists_min_argmax w hf0
   obtain⟨j₀,hj₀_eq,hj₀_min⟩:=gaussVal_exists_min_argmax w hg0
   let S:=Finset.antidiagonal (i₀+j₀)
   have hmem:(i₀,j₀)∈S:=Finset.mem_antidiagonal.mpr rfl
   have hsplit:(f*g).coeff (i₀+j₀) =
     f.coeff i₀*g.coeff j₀ + ∑ab∈S.erase (i₀,j₀),f.coeff ab.1*g.coeff ab.2:=by
    rw[Polynomial.coeff_mul,Finset.add_sum_erase S (fun ab=>f.coeff ab.1*g.coeff ab.2) hmem]
   have hmain_pos:0<Place.val L F' w (f.coeff i₀*g.coeff j₀):=by
    rw[map_mul,hi₀_eq,hj₀_eq]
    exact mul_pos (WithZero.pos_iff_ne_zero.mpr (mt (gaussVal_eq_zero_iff w f).mp hf0))
     (WithZero.pos_iff_ne_zero.mpr (mt (gaussVal_eq_zero_iff w g).mp hg0))
   have hrest_lt:Place.val L F' w (∑ab∈S.erase (i₀,j₀),f.coeff ab.1*g.coeff ab.2) <
     Place.val L F' w (f.coeff i₀*g.coeff j₀):=by
    refine lt_of_le_of_lt (val_sum_le_sup (Place.val L F' w) _ _) ?_
    rw[Finset.sup_lt_iff hmain_pos]
    intro ab hab
    obtain⟨hne,hsum⟩:=Finset.mem_erase.mp hab
    rw[Finset.mem_antidiagonal] at hsum
    rw[map_mul,map_mul,hi₀_eq,hj₀_eq]
    have hgt:ab.1< i₀∨ab.2<j₀:=by
     by_contra hnot;push Not at hnot
     exact hne (Prod.ext (by omega) (by omega))
    rcases hgt with hlt | hlt
    · exact withZero_mul_lt_mul_of_lt_of_le (hi₀_min ab.1 hlt) (coeff_le_gaussVal w g ab.2)
       (mt (gaussVal_eq_zero_iff w g).mp hg0)
    · rw[mul_comm (Place.val L F' w (f.coeff ab.1)),mul_comm (gaussVal w f)]
      exact withZero_mul_lt_mul_of_lt_of_le (hj₀_min ab.2 hlt) (coeff_le_gaussVal w f ab.1)
       (mt (gaussVal_eq_zero_iff w f).mp hf0)
   have hcoeff_eq:Place.val L F' w ((f*g).coeff (i₀+j₀))=gaussVal w f*gaussVal w g:=by
    rw[hsplit,Valuation.map_add_of_distinct_val (Place.val L F' w) (ne_of_gt hrest_lt),
     max_eq_left (le_of_lt hrest_lt),map_mul,hi₀_eq,hj₀_eq]
   rw[←hcoeff_eq]
   exact coeff_le_gaussVal w (f*g) (i₀+j₀)
def gaussValuationPoly(w:Place L F'):Valuation (Polynomial F') (WithZero (Multiplicative ℤ)) where
 toFun:=gaussVal w
 map_zero':=gaussVal_zero w
 map_one':=gaussVal_one w
 map_mul':=gaussVal_mul w
 map_add_le_max':=gaussVal_add_le w
def gaussValuationRatFunc(w:Place L F'):Valuation (RatFunc F') (WithZero (Multiplicative ℤ)):=
 (gaussValuationPoly w).extendToLocalization
  (fun s hs=>by
   change gaussVal w s≠0
   exact mt (gaussVal_eq_zero_iff w s).mp (nonZeroDivisors.ne_zero hs))
  (RatFunc F')
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussValuationRatFunc_algebraMap(w:Place L F')(f:Polynomial F'):
  gaussValuationRatFunc w (algebraMap (Polynomial F') (RatFunc F') f)=gaussVal w f:=
 Valuation.extendToLocalization_apply_map_apply _ _ _ f
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (InftyRing L) F'] in
private lemma gaussValuationRatFunc_C(w:Place L F')(c:F'):
  gaussValuationRatFunc w (RatFunc.C c)=Place.val L F' w c:=by
 rw[←RatFunc.algebraMap_C,gaussValuationRatFunc_algebraMap,gaussVal_C]
omit [IsAlgClosed L] in
private lemma gaussVal_map_L(w:Place L F'){p:L[X]}(hp:p≠0):
  gaussVal w (p.map (algebraMap L F'))=1:=by
 apply le_antisymm
 · rw[gaussVal_le_iff]
   intro j
   rw[Polynomial.coeff_map]
   rcases eq_or_ne (p.coeff j) 0 with h0 | hne
   · rw[h0,map_zero,map_zero];exact bot_le
   · rw[Place.val_algebraMap_F L F' w hne]
 · obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr hp
   have hcoeff_ne:p.coeff j≠0:=Polynomial.mem_support_iff.mp hj
   have hle:=coeff_le_gaussVal w (p.map (algebraMap L F')) j
   rwa[Polynomial.coeff_map,Place.val_algebraMap_F L F' w hcoeff_ne] at hle
omit [IsAlgClosed L] in
private lemma gaussVal_eval_L_le(w:Place L F')(f:Polynomial F')(x₀:L):
  Place.val L F' w (f.eval (algebraMap L F' x₀))≤gaussVal w f:=by
 rw[Polynomial.eval_eq_sum_range]
 refine(val_sum_le_sup (Place.val L F' w) _ _).trans ?_
 refine Finset.sup_le fun j _=> ?_
 rw[map_mul,map_pow]
 have hx_le:Place.val L F' w (algebraMap L F' x₀)≤1:=by
  rcases eq_or_ne x₀ 0 with rfl | hx0
  · rw[map_zero,map_zero];exact bot_le
  · rw[Place.val_algebraMap_F L F' w hx0]
 have hpow_le:Place.val L F' w (algebraMap L F' x₀)^j≤1:=pow_le_one' hx_le j
 exact(mul_le_mul' (coeff_le_gaussVal w f j) hpow_le).trans (by rw[mul_one])
private lemma exists_L_sub_lt_one(w:Place L F'){c:F'}(hc:Place.val L F' w c≤1):
  ∃a:L,Place.val L F' w (c-algebraMap L F' a)<1:=by
 cases w with
 | inl v=>
  have hdeg1:Place.deg L F' (Sum.inl v)=1:=Place.deg_eq_one_of_isAlgClosed L F' (Sum.inl v)
  have:v.asIdeal.IsMaximal:=v.isMaximal
  let:Field (O_fin L F' ⧸ v.asIdeal):=Ideal.Quotient.field v.asIdeal
  have:FiniteDimensional L (O_fin L F' ⧸ v.asIdeal):=Place.finiteDimensional_residue L F' (Sum.inl v)
  have hsurj:Function.Surjective (algebraMap L (O_fin L F' ⧸ v.asIdeal)):=by
   have h:=LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap L (O_fin L F' ⧸ v.asIdeal))
   rw[LinearMap.ker_eq_bot.mpr (algebraMap L _).injective,finrank_bot,add_zero,Module.finrank_self] at h
   have htop:LinearMap.range (Algebra.linearMap L (O_fin L F' ⧸ v.asIdeal))= ⊤ :=
    Submodule.eq_top_of_finrank_eq (by change _=Place.deg L F' (Sum.inl v);rw[h,hdeg1])
   exact LinearMap.range_eq_top.mp htop
  obtain⟨num,den,hden_not,hc_eq⟩:=TameJung7000.dedekind_local_quotient_surj v hc
  have hden_q0:Ideal.Quotient.mk v.asIdeal den≠0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hden_not
  obtain⟨a,ha⟩:=hsurj (Ideal.Quotient.mk v.asIdeal num/Ideal.Quotient.mk v.asIdeal den)
  refine⟨a, ?_⟩
  have hmul_eq:Ideal.Quotient.mk v.asIdeal (num-algebraMap L (O_fin L F') a*den)=0:=by
   rw[map_sub,map_mul]
   have ha':Ideal.Quotient.mk v.asIdeal (algebraMap L (O_fin L F') a) =
     Ideal.Quotient.mk v.asIdeal num/Ideal.Quotient.mk v.asIdeal den:=ha
   rw[ha',div_mul_cancel₀ _ hden_q0,sub_self]
  have hmem:num-algebraMap L (O_fin L F') a*den∈v.asIdeal:=
   Ideal.Quotient.eq_zero_iff_mem.mp hmul_eq
  have hden0:algebraMap (O_fin L F') F' den≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective (O_fin L F') F')).mpr
    (fun h0=>hden_not (by rw[h0];exact v.asIdeal.zero_mem))
  have hden_val:v.valuation F' (algebraMap (O_fin L F') F' den)=1:=by
   rw[IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
   apply le_antisymm (v.intValuation_le_one den)
   by_contra hlt;push Not at hlt
   exact hden_not ((v.intValuation_lt_one_iff_mem den).mp hlt)
  have hrew:c-algebraMap L F' a =
    algebraMap (O_fin L F') F' (num-algebraMap L (O_fin L F') a*den) /
     algebraMap (O_fin L F') F' den:=by
   rw[hc_eq,map_sub,map_mul, ←IsScalarTower.algebraMap_apply L (O_fin L F') F']
   field_simp [hden0]
  change v.valuation F' (c-algebraMap L F' a)<1
  rw[hrew,map_div₀,hden_val,div_one,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
   IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact hmem
 | inr v=>
  have hdeg1:Place.deg L F' (Sum.inr v)=1:=Place.deg_eq_one_of_isAlgClosed L F' (Sum.inr v)
  have:v.asIdeal.IsMaximal:=v.isMaximal
  let:Field (O_inf L F' ⧸ v.asIdeal):=Ideal.Quotient.field v.asIdeal
  have:FiniteDimensional L (O_inf L F' ⧸ v.asIdeal):=Place.finiteDimensional_residue L F' (Sum.inr v)
  have hsurj:Function.Surjective (algebraMap L (O_inf L F' ⧸ v.asIdeal)):=by
   have h:=LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap L (O_inf L F' ⧸ v.asIdeal))
   rw[LinearMap.ker_eq_bot.mpr (algebraMap L _).injective,finrank_bot,add_zero,Module.finrank_self] at h
   have htop:LinearMap.range (Algebra.linearMap L (O_inf L F' ⧸ v.asIdeal))= ⊤ :=
    Submodule.eq_top_of_finrank_eq (by change _=Place.deg L F' (Sum.inr v);rw[h,hdeg1])
   exact LinearMap.range_eq_top.mp htop
  obtain⟨num,den,hden_not,hc_eq⟩:=TameJung7000.dedekind_local_quotient_surj v hc
  have hden_q0:Ideal.Quotient.mk v.asIdeal den≠0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hden_not
  obtain⟨a,ha⟩:=hsurj (Ideal.Quotient.mk v.asIdeal num/Ideal.Quotient.mk v.asIdeal den)
  refine⟨a, ?_⟩
  have hmul_eq:Ideal.Quotient.mk v.asIdeal (num-algebraMap L (O_inf L F') a*den)=0:=by
   rw[map_sub,map_mul]
   have ha':Ideal.Quotient.mk v.asIdeal (algebraMap L (O_inf L F') a) =
     Ideal.Quotient.mk v.asIdeal num/Ideal.Quotient.mk v.asIdeal den:=ha
   rw[ha',div_mul_cancel₀ _ hden_q0,sub_self]
  have hmem:num-algebraMap L (O_inf L F') a*den∈v.asIdeal:=
   Ideal.Quotient.eq_zero_iff_mem.mp hmul_eq
  have hden0:algebraMap (O_inf L F') F' den≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective (O_inf L F') F')).mpr
    (fun h0=>hden_not (by rw[h0];exact v.asIdeal.zero_mem))
  have hden_val:v.valuation F' (algebraMap (O_inf L F') F' den)=1:=by
   rw[IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
   apply le_antisymm (v.intValuation_le_one den)
   by_contra hlt;push Not at hlt
   exact hden_not ((v.intValuation_lt_one_iff_mem den).mp hlt)
  have hrew:c-algebraMap L F' a =
    algebraMap (O_inf L F') F' (num-algebraMap L (O_inf L F') a*den) /
     algebraMap (O_inf L F') F' den:=by
   rw[hc_eq,map_sub,map_mul, ←IsScalarTower.algebraMap_apply L (O_inf L F') F']
   field_simp [hden0]
  change v.valuation F' (c-algebraMap L F' a)<1
  rw[hrew,map_div₀,hden_val,div_one,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
   IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact hmem
private lemma exists_poly_L_sub_gaussVal_lt_one(w:Place L F'){f:Polynomial F'}
  (hf:gaussVal w f≤1):
  ∃p:L[X],gaussVal w (f-p.map (algebraMap L F'))<1:=by
 have hcoeff:∀j:ℕ, ∃a:L,Place.val L F' w (f.coeff j-algebraMap L F' a)<1:=fun j=>
  exists_L_sub_lt_one w (le_trans (coeff_le_gaussVal w f j) hf)
 choose a ha using hcoeff
 let p:L[X]:= ∑j∈f.support,Polynomial.monomial j (a j)
 refine⟨p, ?_⟩
 have hlt_all:∀j:ℕ,Place.val L F' w ((f-p.map (algebraMap L F')).coeff j)<1:=fun j=>by
  rw[Polynomial.coeff_sub,Polynomial.coeff_map]
  by_cases hj:j∈f.support
  · have hpj:p.coeff j=a j:=by
     dsimp only[p]
     rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single j]
     · simp[Polynomial.lcoeff_apply]
     · intro i _ hij;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hij]
     · intro hnot;exact absurd hj hnot
    rw[hpj];exact ha j
  · have hpj:p.coeff j=0:=by
     dsimp only[p]
     rw[←Polynomial.lcoeff_apply,map_sum]
     refine Finset.sum_eq_zero fun i hi=> ?_
     have hij:i≠j:=fun h=>hj (h ▸ hi)
     simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hij]
    rw[Polynomial.notMem_support_iff.mp hj,hpj,map_zero,sub_self,map_zero]
    exact zero_lt_one
 refine Finset.sup_lt_iff zero_lt_one |>.mpr fun j _=>hlt_all j
end GaussValuation
private lemma valuation_eq_of_valuationSubring_eq_of_uniformizer{E: Type*} [Field E]
    (v₁ v₂: Valuation E (WithZero (Multiplicative ℤ)))
    (hsub: v₁.valuationSubring= v₂.valuationSubring)
    {π₁ π₂: E}(hπ₁: v₁ π₁= WithZero.exp (-1))(hπ₂: v₂ π₂= WithZero.exp (-1)):
    ∀x: E, v₁ x= v₂ x:= by
  have hle_iff:∀x: E, v₁ x≤ 1↔v₂ x≤ 1:= fun x=>by
    have:= SetLike.ext_iff.mp hsub x
    simpa only[Valuation.mem_valuationSubring_iff] using this
  have hlt_iff:∀x: E, v₁ x < 1↔v₂ x < 1:= fun x=>by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · constructor
      · intro hlt
        have hle:= (hle_iff x).mp (le_of_lt hlt)
        refine lt_of_le_of_ne hle fun heq=> ?_
        have hinv: v₂ x⁻¹≤ 1:= by rw[map_inv₀, heq, inv_one]
        have hinv1:= (hle_iff x⁻¹).mpr hinv
        rw[map_inv₀] at hinv1
        have hgt:= withZero_inv_gt_one_of_lt_one ((Valuation.ne_zero_iff v₁).mpr hx0) hlt
        exact not_lt_of_ge hinv1 hgt
      · intro hlt
        have hle:= (hle_iff x).mpr (le_of_lt hlt)
        refine lt_of_le_of_ne hle fun heq=> ?_
        have hinv: v₁ x⁻¹≤ 1:= by rw[map_inv₀, heq, inv_one]
        have hinv2:= (hle_iff x⁻¹).mp hinv
        rw[map_inv₀] at hinv2
        have hgt:= withZero_inv_gt_one_of_lt_one ((Valuation.ne_zero_iff v₂).mpr hx0) hlt
        exact not_lt_of_ge hinv2 hgt
  have hlt_one_le_exp:∀{a: WithZero (Multiplicative ℤ)}, a < 1→ a≤ WithZero.exp (-1):= by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · exact bot_le
    · rw[←WithZero.exp_log ha0] at ha ⊢
      rw[←WithZero.exp_zero, WithZero.exp_lt_exp] at ha
      rw[WithZero.exp_le_exp];omega
  have hπ₁0: π₁≠ 0:= fun h0=>by rw[h0, map_zero] at hπ₁;exact WithZero.zero_ne_coe hπ₁
  have hπ₂0: π₂≠ 0:= fun h0=>by rw[h0, map_zero] at hπ₂;exact WithZero.zero_ne_coe hπ₂
  have hv₂_π₁: v₂ π₁= WithZero.exp (-1):= by
    have hlt2: v₂ π₁ < 1:= (hlt_iff π₁).mp (by rw[hπ₁, ←WithZero.exp_zero, WithZero.exp_lt_exp];omega)
    have hle1: v₂ π₁≤ WithZero.exp (-1):= hlt_one_le_exp hlt2
    have hlt1: v₁ π₂ < 1:= (hlt_iff π₂).mpr (by rw[hπ₂, ←WithZero.exp_zero, WithZero.exp_lt_exp];omega)
    have hle2: v₁ π₂≤ WithZero.exp (-1):= hlt_one_le_exp hlt1
    have hdiv1: v₁ (π₂ / π₁)≤ 1:= by
      rw[map_div₀, hπ₁]
      exact(withZero_div_le_one_iff WithZero.coe_ne_zero).mpr hle2
    have hdiv2: v₂ (π₂ / π₁)≤ 1:= (hle_iff _).mp hdiv1
    rw[map_div₀, hπ₂, withZero_div_le_one_iff ((Valuation.ne_zero_iff v₂).mpr hπ₁0)] at hdiv2
    exact le_antisymm hle1 hdiv2
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hv₁x0: v₁ x≠ 0:= (Valuation.ne_zero_iff v₁).mpr hx0
    let n: ℤ:= - WithZero.log (v₁ x)
    have hunit1: v₁ (x * π₁ ^ (-n))= 1:= by
      rw[map_mul, map_zpow₀, hπ₁, ←WithZero.exp_log hv₁x0, ←WithZero.exp_zsmul, ←WithZero.exp_add]
      change WithZero.exp (WithZero.log (v₁ x) + (-n) * (-1))= 1
      rw[show WithZero.log (v₁ x) + (-n) * (-1)= 0 by dsimp only[n];ring, WithZero.exp_zero]
    have hunit2: v₂ (x * π₁ ^ (-n))= 1:= by
      apply le_antisymm
      · exact(hle_iff _).mp (le_of_eq hunit1)
      · have hinv: v₂ (x * π₁ ^ (-n))⁻¹≤ 1:= (hle_iff _).mp (by rw[map_inv₀, hunit1, inv_one])
        rw[map_inv₀] at hinv
        by_contra hlt;push Not at hlt
        have hgt:= withZero_inv_gt_one_of_lt_one
          ((Valuation.ne_zero_iff v₂).mpr (mul_ne_zero hx0 (zpow_ne_zero _ hπ₁0))) hlt
        exact not_lt_of_ge hinv hgt
    rw[map_mul, map_zpow₀, hv₂_π₁, ←WithZero.exp_zsmul] at hunit2
    have hv₂_eq: v₂ x= WithZero.exp (-n):= by
      have hmul: v₂ x * WithZero.exp n= 1:= by
        change v₂ x * WithZero.exp ((-n) * (-1))= 1 at hunit2
        rwa[show(-n) * (-1: ℤ)= n by ring] at hunit2
      calc v₂ x= v₂ x * (WithZero.exp n * WithZero.exp (-n)):= by
            rw[←WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one]
        _= (v₂ x * WithZero.exp n) * WithZero.exp (-n):= (mul_assoc _ _ _).symm
        _= WithZero.exp (-n):= by rw[hmul, one_mul]
    rw[hv₂_eq, show -n= WithZero.log (v₁ x) by dsimp only[n];ring, WithZero.exp_log hv₁x0]
section GaussPlaces
variable[Algebra.IsSeparable (RatFunc L) (ConstZField L K)]
private def gaussValFX
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (w:Place L (ConstZField L K)):Valuation (FiberX L K) (WithZero (Multiplicative ℤ)):=
 (gaussValuationRatFunc w).comap (ratFuncConstZEquivFX htame hG0).symm.toRingHom
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussValFX_map_L_poly
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (w:Place L (ConstZField L K))(p:L[X])(hp:p≠0):
  gaussValFX htame hG0 w (algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) p))=1:=by
 change gaussValuationRatFunc w ((ratFuncConstZEquivFX htame hG0).symm
  (algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) p)))=1
 rw[←ratFuncConstZEquivFX_mapPoly_L htame hG0 p,(ratFuncConstZEquivFX htame hG0).symm_apply_apply,
  gaussValuationRatFunc_algebraMap,gaussVal_map_L w hp]
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussValFX_ratFunc_L
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (w:Place L (ConstZField L K))(r:RatFunc L)(hr:r≠0):
  gaussValFX htame hG0 w (algebraMap (RatFunc L) (FiberX L K) r)=1:=by
 obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective (A:=L[X]) r
 have hq0:q≠0:=nonZeroDivisors.ne_zero hq
 have hp0:p≠0:=fun h0=>hr (by rw[h0,map_zero,zero_div])
 rw[map_div₀,map_div₀,gaussValFX_map_L_poly htame hG0 w p hp0,
  gaussValFX_map_L_poly htame hG0 w q hq0,div_one]
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma exists_unique_gaussPlace
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (w:Place L (ConstZField L K)):
  ∃! v:Place (RatFunc L) (FiberX L K),
   (Place.val (RatFunc L) (FiberX L K) v).valuationSubring =
    (gaussValFX htame hG0 w).valuationSubring:=by
 refine SurfaceInter7000.exists_unique_place_of_valuationSubring (C:=RatFunc L) (L:=FiberX L K)
  (gaussValFX htame hG0 w).valuationSubring (fun r=> ?_) ?_
 · rw[Valuation.mem_valuationSubring_iff]
   rcases eq_or_ne r 0 with rfl | hr0
   · rw[map_zero,map_zero];exact bot_le
   · rw[gaussValFX_ratFunc_L htame hG0 w r hr0]
 · obtain⟨π,_,hπ_val⟩:=Place.exists_uniformizer L (ConstZField L K) w
   intro htop
   have hmem:ratFuncConstZEquivFX htame hG0 (RatFunc.C π⁻¹) ∈
     (gaussValFX htame hG0 w).valuationSubring:=by rw[htop];trivial
   rw[Valuation.mem_valuationSubring_iff] at hmem
   change gaussValuationRatFunc w ((ratFuncConstZEquivFX htame hG0).symm
    (ratFuncConstZEquivFX htame hG0 (RatFunc.C π⁻¹)))≤1 at hmem
   rw[(ratFuncConstZEquivFX htame hG0).symm_apply_apply,gaussValuationRatFunc_C,map_inv₀,
    hπ_val, ←WithZero.exp_neg,neg_neg, ←WithZero.exp_zero,WithZero.exp_le_exp] at hmem
   omega
private def gaussPlace
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (w:Place L (ConstZField L K)):Place (RatFunc L) (FiberX L K):=
 (exists_unique_gaussPlace htame hG0 w).choose
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_subring
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (w:Place L (ConstZField L K)):
  (Place.val (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w)).valuationSubring =
   (gaussValFX htame hG0 w).valuationSubring:=
 (exists_unique_gaussPlace htame hG0 w).choose_spec.1
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_val
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (w:Place L (ConstZField L K))(x:FiberX L K):
  Place.val (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w) x=gaussValFX htame hG0 w x:=by
 obtain⟨π₁,_,hπ₁⟩:=Place.exists_uniformizer (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w)
 obtain⟨π₂,_,hπ₂⟩:=Place.exists_uniformizer L (ConstZField L K) w
 have hπ₂':gaussValFX htame hG0 w (ratFuncConstZEquivFX htame hG0 (RatFunc.C π₂))=WithZero.exp (-1):=by
  change gaussValuationRatFunc w ((ratFuncConstZEquivFX htame hG0).symm
   (ratFuncConstZEquivFX htame hG0 (RatFunc.C π₂)))=WithZero.exp (-1)
  rw[(ratFuncConstZEquivFX htame hG0).symm_apply_apply,gaussValuationRatFunc_C,hπ₂]
 exact valuation_eq_of_valuationSubring_eq_of_uniformizer _ _ (gaussPlace_subring htame hG0 w) hπ₁ hπ₂' x
omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_injective
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0):
  Function.Injective (gaussPlace htame hG0):=fun w₁ w₂ h=>by
 have hsub:(Place.val L (ConstZField L K) w₁).valuationSubring =
   (Place.val L (ConstZField L K) w₂).valuationSubring:=by
  ext c
  simp only[Valuation.mem_valuationSubring_iff]
  have h1:=gaussPlace_val htame hG0 w₁ (ratFuncConstZEquivFX htame hG0 (RatFunc.C c))
  have h2:=gaussPlace_val htame hG0 w₂ (ratFuncConstZEquivFX htame hG0 (RatFunc.C c))
  rw[h] at h1
  have hEq:=h1.symm.trans h2
  change gaussValuationRatFunc w₁ ((ratFuncConstZEquivFX htame hG0).symm
    (ratFuncConstZEquivFX htame hG0 (RatFunc.C c))) =
   gaussValuationRatFunc w₂ ((ratFuncConstZEquivFX htame hG0).symm
    (ratFuncConstZEquivFX htame hG0 (RatFunc.C c))) at hEq
  simp only[(ratFuncConstZEquivFX htame hG0).symm_apply_apply,gaussValuationRatFunc_C] at hEq
  rw[hEq]
 have huniq:=SurfaceInter7000.exists_unique_place_of_valuationSubring (C:=L) (L:=ConstZField L K)
  (Place.val L (ConstZField L K) w₁).valuationSubring
  (fun a=>by
   rw[Valuation.mem_valuationSubring_iff]
   rcases eq_or_ne a 0 with rfl | ha0
   · rw[map_zero,map_zero];exact bot_le
   · rw[Place.val_algebraMap_F L (ConstZField L K) w₁ ha0])
  (fun htop=>by
   obtain⟨π,_,hπ⟩:=Place.exists_uniformizer L (ConstZField L K) w₁
   have hmem:π⁻¹∈(Place.val L (ConstZField L K) w₁).valuationSubring:=by rw[htop];trivial
   rw[Valuation.mem_valuationSubring_iff,map_inv₀,hπ, ←WithZero.exp_neg,neg_neg,
    ←WithZero.exp_zero,WithZero.exp_le_exp] at hmem
   omega)
 exact huniq.unique rfl hsub.symm
omit [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_res_approx
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (w:Place L (ConstZField L K))(x:FiberX L K)(hx:gaussValFX htame hG0 w x≤1):
  ∃r:RatFunc L,gaussValFX htame hG0 w (x-algebraMap (RatFunc L) (FiberX L K) r)<1:=by
 let φ:=ratFuncConstZEquivFX htame hG0
 obtain⟨f₀,g₀,hg₀_mem,hfg⟩:=IsFractionRing.div_surjective (A:=Polynomial (ConstZField L K)) (φ.symm x)
 have hg₀_ne:g₀≠0:=nonZeroDivisors.ne_zero hg₀_mem
 obtain⟨j₀,hj₀_eq,_⟩:=gaussVal_exists_min_argmax w hg₀_ne
 let c₀:ConstZField L K:=g₀.coeff j₀
 have hc₀_ne:c₀≠0:=fun h0=>by
  have:gaussVal w g₀=0:=by rw[←hj₀_eq,show g₀.coeff j₀=0 from h0,map_zero]
  exact hg₀_ne ((gaussVal_eq_zero_iff w g₀).mp this)
 let f₁:Polynomial (ConstZField L K):=Polynomial.C c₀⁻¹*f₀
 let g₁:Polynomial (ConstZField L K):=Polynomial.C c₀⁻¹*g₀
 have hg₁_val:gaussVal w g₁=1:=by
  dsimp only[g₁]
  rw[gaussVal_mul,gaussVal_C,map_inv₀, ←hj₀_eq,
   inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc₀_ne)]
 have hfg₁:φ.symm x=algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f₁ /
   algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g₁:=by
  have hc₀R:algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C c₀⁻¹)≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.C_ne_zero.mpr (inv_ne_zero hc₀_ne))
  have hg₀R:algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g₀≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₀_ne
  change φ.symm x =
   algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C c₀⁻¹*f₀) /
    algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C c₀⁻¹*g₀)
  rw[map_mul,map_mul,mul_div_mul_left _ _ hc₀R,hfg]
 have hf₁_le:gaussVal w f₁≤1:=by
  have hx':gaussValuationRatFunc w (φ.symm x)≤1:=hx
  rw[hfg₁,map_div₀,gaussValuationRatFunc_algebraMap,gaussValuationRatFunc_algebraMap,
   hg₁_val,div_one] at hx'
  exact hx'
 obtain⟨p,hp⟩:=exists_poly_L_sub_gaussVal_lt_one w hf₁_le
 obtain⟨q,hq⟩:=exists_poly_L_sub_gaussVal_lt_one w (le_of_eq hg₁_val)
 have hq_ne:q≠0:=fun h0=>by
  rw[h0,Polynomial.map_zero,sub_zero,hg₁_val] at hq;exact lt_irrefl 1 hq
 have hq_val:gaussVal w (q.map (algebraMap L (ConstZField L K)))=1:=gaussVal_map_L w hq_ne
 have hp_le:gaussVal w (p.map (algebraMap L (ConstZField L K)))≤1:=by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw[Polynomial.map_zero,gaussVal_zero];exact bot_le
  · rw[gaussVal_map_L w hp0]
 let r:RatFunc L:=algebraMap L[X] (RatFunc L) p/algebraMap L[X] (RatFunc L) q
 refine⟨r, ?_⟩
 change gaussValuationRatFunc w (φ.symm (x-algebraMap (RatFunc L) (FiberX L K) r))<1
 rw[map_sub]
 have hr_symm:φ.symm (algebraMap (RatFunc L) (FiberX L K) r) =
   algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (p.map (algebraMap L (ConstZField L K))) /
    algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (q.map (algebraMap L (ConstZField L K))):=by
  dsimp only[r]
  rw[map_div₀,map_div₀, ←ratFuncConstZEquivFX_mapPoly_L htame hG0 p,
   ←ratFuncConstZEquivFX_mapPoly_L htame hG0 q]
  change φ.symm (φ _)/φ.symm (φ _)=_
  rw[φ.symm_apply_apply,φ.symm_apply_apply]
 rw[hfg₁,hr_symm]
 have hg₁R:algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g₁≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (fun h0=>by
   rw[h0,gaussVal_zero] at hg₁_val;exact zero_ne_one hg₁_val)
 have hqR:algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
   (q.map (algebraMap L (ConstZField L K)))≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (fun h0=>by
   rw[h0,gaussVal_zero] at hq_val;exact zero_ne_one hq_val)
 let ι:=algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
 let pm:=p.map (algebraMap L (ConstZField L K))
 let qm:=q.map (algebraMap L (ConstZField L K))
 have hsub_eq:ι f₁/ι g₁-ι pm/ι qm =
   ι ((f₁-pm)*qm-pm*(g₁-qm))/ι (g₁*qm):=by
  have hnum:ι ((f₁-pm)*qm-pm*(g₁-qm)) =
    (ι f₁-ι pm)*ι qm-ι pm*(ι g₁-ι qm):=by
   rw[map_sub,map_mul,map_mul,map_sub,map_sub]
  have hden:ι (g₁*qm)=ι g₁*ι qm:=map_mul ι g₁ qm
  have hg₁R':ι g₁≠0:=hg₁R
  have hqR':ι qm≠0:=hqR
  rw[hnum,hden,div_sub_div _ _ hg₁R' hqR']
  congr 1;ring
 change gaussValuationRatFunc w (ι f₁/ι g₁-ι pm/ι qm)<1
 rw[hsub_eq,map_div₀]
 dsimp only[ι]
 rw[gaussValuationRatFunc_algebraMap,gaussValuationRatFunc_algebraMap,
  gaussVal_mul,hg₁_val,hq_val,mul_one,div_one]
 refine(gaussVal_sub_le w _ _).trans_lt (max_lt ?_ ?_)
 · rw[gaussVal_mul,hq_val,mul_one];exact hp
 · rw[gaussVal_mul]
   exact(mul_le_mul' hp_le le_rfl).trans_lt (by rw[one_mul];exact hq)
omit [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_deg_eq_one
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (w:Place L (ConstZField L K)):
  Place.deg (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w)=1:=by
 have hfd:=Place.finiteDimensional_residue (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w)
 cases hv:gaussPlace htame hG0 w with
 | inl v=>
  change Module.finrank (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal)=1
  have:v.asIdeal.IsMaximal:=v.isMaximal
  let:Field (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal):=Ideal.Quotient.field v.asIdeal
  have:FiniteDimensional (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal):=by
   simpa[hv] using hfd
  have hsurj:Function.Surjective (algebraMap (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal)):=by
   intro q
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
   have ha_le:gaussValFX htame hG0 w (algebraMap (O_fin (RatFunc L) (FiberX L K)) (FiberX L K) a)≤1:=by
    rw[←gaussPlace_val htame hG0 w,hv];exact v.valuation_le_one a
   obtain⟨r,hr⟩:=gaussPlace_res_approx htame hG0 w _ ha_le
   refine⟨r, ?_⟩
   rw[←sub_eq_zero]
   change Ideal.Quotient.mk v.asIdeal (algebraMap (RatFunc L) (O_fin (RatFunc L) (FiberX L K)) r) -
    Ideal.Quotient.mk v.asIdeal a=0
   rw[←map_sub,Ideal.Quotient.eq_zero_iff_mem, ←v.intValuation_lt_one_iff_mem,
    ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K:=FiberX L K)]
   change v.valuation (FiberX L K) (algebraMap (O_fin (RatFunc L) (FiberX L K)) (FiberX L K)
    (algebraMap (RatFunc L) (O_fin (RatFunc L) (FiberX L K)) r-a))<1
   rw[map_sub, ←IsScalarTower.algebraMap_apply (RatFunc L) (O_fin (RatFunc L) (FiberX L K)) (FiberX L K)]
   have hlt:v.valuation (FiberX L K)
     (algebraMap (O_fin (RatFunc L) (FiberX L K)) (FiberX L K) a -
      algebraMap (RatFunc L) (FiberX L K) r)<1:=by
    change Place.val (RatFunc L) (FiberX L K) (Sum.inl v) _<1
    rw[←hv,gaussPlace_val htame hG0 w];exact hr
   rwa[←Valuation.map_neg,neg_sub] at hlt
  have hinj:Function.Injective (Algebra.ofId (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal)):=
   (algebraMap (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal)).injective
  let e:RatFunc L ≃ₗ[RatFunc L] (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal):=
   (AlgEquiv.ofBijective (Algebra.ofId (RatFunc L) _) ⟨hinj,hsurj⟩).toLinearEquiv
  exact e.finrank_eq.symm.trans (Module.finrank_self _)
 | inr v=>
  change Module.finrank (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal)=1
  have:v.asIdeal.IsMaximal:=v.isMaximal
  let:Field (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal):=Ideal.Quotient.field v.asIdeal
  have:FiniteDimensional (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal):=by
   simpa[hv] using hfd
  have hsurj:Function.Surjective (algebraMap (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal)):=by
   intro q
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
   have ha_le:gaussValFX htame hG0 w (algebraMap (O_inf (RatFunc L) (FiberX L K)) (FiberX L K) a)≤1:=by
    rw[←gaussPlace_val htame hG0 w,hv];exact v.valuation_le_one a
   obtain⟨r,hr⟩:=gaussPlace_res_approx htame hG0 w _ ha_le
   refine⟨r, ?_⟩
   rw[←sub_eq_zero]
   change Ideal.Quotient.mk v.asIdeal (algebraMap (RatFunc L) (O_inf (RatFunc L) (FiberX L K)) r) -
    Ideal.Quotient.mk v.asIdeal a=0
   rw[←map_sub,Ideal.Quotient.eq_zero_iff_mem, ←v.intValuation_lt_one_iff_mem,
    ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K:=FiberX L K)]
   change v.valuation (FiberX L K) (algebraMap (O_inf (RatFunc L) (FiberX L K)) (FiberX L K)
    (algebraMap (RatFunc L) (O_inf (RatFunc L) (FiberX L K)) r-a))<1
   rw[map_sub, ←IsScalarTower.algebraMap_apply (RatFunc L) (O_inf (RatFunc L) (FiberX L K)) (FiberX L K)]
   have hlt:v.valuation (FiberX L K)
     (algebraMap (O_inf (RatFunc L) (FiberX L K)) (FiberX L K) a -
      algebraMap (RatFunc L) (FiberX L K) r)<1:=by
    change Place.val (RatFunc L) (FiberX L K) (Sum.inr v) _<1
    rw[←hv,gaussPlace_val htame hG0 w];exact hr
   rwa[←Valuation.map_neg,neg_sub] at hlt
  have hinj:Function.Injective (Algebra.ofId (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal)):=
   (algebraMap (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal)).injective
  let e:RatFunc L ≃ₗ[RatFunc L] (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal):=
   (AlgEquiv.ofBijective (Algebra.ofId (RatFunc L) _) ⟨hinj,hsurj⟩).toLinearEquiv
  exact e.finrank_eq.symm.trans (Module.finrank_self _)
omit [IsScalarTower L (K0Field L) K] in
private lemma eq_gaussPlace_of_nontriv
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (v:Place (RatFunc L) (FiberX L K))
  (hnontriv:∃c:ConstZField L K,c≠0 ∧
   Place.val (RatFunc L) (FiberX L K) v (ratFuncConstZEquivFX htame hG0 (RatFunc.C c))≠1):
  ∃w:Place L (ConstZField L K),v=gaussPlace htame hG0 w:=by
 let φ:=ratFuncConstZEquivFX htame hG0
 obtain⟨c₀,hc₀,hv_c₀⟩:=hnontriv
 let ιF':ConstZField L K →+* FiberX L K:=φ.toRingHom.comp RatFunc.C
 let V_FX:=(Place.val (RatFunc L) (FiberX L K) v).valuationSubring
 let W:ValuationSubring (ConstZField L K):=V_FX.comap ιF'
 have hL_W:∀a:L,algebraMap L (ConstZField L K) a∈W:=fun a=>by
  change Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C (algebraMap L (ConstZField L K) a)))≤1
  rw[ratFuncConstZEquivFX_C_L]
  rcases eq_or_ne a 0 with rfl | ha0
  · rw[map_zero,map_zero,map_zero];exact bot_le
  · rw[Place.val_algebraMap_F (RatFunc L) (FiberX L K) v (ratFunc_C_ne_zero ha0)]
 have hW_ne_top:W≠ ⊤ := fun htop=>by
  have h1:Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C c₀))≤1:=by
   have hm:c₀∈W:=by rw[htop];trivial
   exact hm
  have h2:Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C c₀⁻¹))≤1:=by
   have hm:c₀⁻¹∈W:=by rw[htop];trivial
   exact hm
  rw[map_inv₀,map_inv₀,map_inv₀] at h2
  have hge1:1≤Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C c₀)):=by
   by_contra hlt;push Not at hlt
   have hgt:=withZero_inv_gt_one_of_lt_one
    ((Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff φ φ.injective).mpr (ratFunc_C_ne_zero hc₀))) hlt
   exact not_lt_of_ge h2 hgt
  exact hv_c₀ (le_antisymm h1 hge1)
 obtain⟨w,hw_eq,_⟩:=SurfaceInter7000.exists_unique_place_of_valuationSubring (C:=L)
  (L:=ConstZField L K) W hL_W hW_ne_top
 refine⟨w, ?_⟩
 have hval_poly_unit:∀f:Polynomial (ConstZField L K),gaussVal w f=1 →
   Place.val (RatFunc L) (FiberX L K) v
    (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f))=1:=by
  intro f hf1
  obtain⟨p,hp⟩:=exists_poly_L_sub_gaussVal_lt_one w (le_of_eq hf1)
  have hp_ne:p≠0:=fun h0=>by
   rw[h0,Polynomial.map_zero,sub_zero,hf1] at hp;exact lt_irrefl 1 hp
  have hp_val1:Place.val (RatFunc L) (FiberX L K) v
    (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
     (p.map (algebraMap L (ConstZField L K)))))=1:=by
   rw[ratFuncConstZEquivFX_mapPoly_L]
   exact Place.val_algebraMap_F (RatFunc L) (FiberX L K) v
    ((map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp_ne)
  let diff:=f-p.map (algebraMap L (ConstZField L K))
  have hdiff_lt:Place.val (RatFunc L) (FiberX L K) v
    (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) diff))<1:=by
   have hsum:φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) diff) =
     ∑j∈diff.support,φ (RatFunc.C (diff.coeff j)) *
      (algebraMap (RatFunc L) (FiberX L K) (RatFunc.X:RatFunc L))^j:=by
    conv_lhs=>rw[Polynomial.as_sum_support_C_mul_X_pow diff]
    rw[map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _=> ?_
    rw[map_mul,map_pow,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
     ratFuncConstZEquivFX_X]
   rw[hsum]
   refine lt_of_le_of_lt (val_sum_le_sup _ _ _) ?_
   rw[Finset.sup_lt_iff zero_lt_one]
   intro j _
   rw[map_mul,map_pow,Place.val_algebraMap_F (RatFunc L) (FiberX L K) v RatFunc.X_ne_zero,
    one_pow,mul_one]
   have hj_lt:Place.val L (ConstZField L K) w (diff.coeff j)<1:=
    lt_of_le_of_lt (coeff_le_gaussVal w diff j) hp
   rcases eq_or_ne (diff.coeff j) 0 with h0 | hj0
   · rw[h0,map_zero,map_zero,map_zero];exact zero_lt_one
   · have hleW:diff.coeff j∈W:=by
      rw[←hw_eq,Valuation.mem_valuationSubring_iff];exact le_of_lt hj_lt
     have hnot_inv:(diff.coeff j)⁻¹∉W:=by
      rw[←hw_eq,Valuation.mem_valuationSubring_iff,map_inv₀]
      exact not_le_of_gt (withZero_inv_gt_one_of_lt_one ((Valuation.ne_zero_iff _).mpr hj0) hj_lt)
     refine lt_of_le_of_ne hleW fun heq=>hnot_inv ?_
     change Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C (diff.coeff j)⁻¹))≤1
     rw[map_inv₀,map_inv₀,map_inv₀,heq,inv_one]
  have hrew:φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f) =
    φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
     (p.map (algebraMap L (ConstZField L K)))) +
    φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) diff):=by
   rw[←map_add, ←map_add,show p.map (algebraMap L (ConstZField L K))+diff=f by dsimp only[diff];ring]
  rw[hrew,Valuation.map_add_of_distinct_val _ (ne_of_gt (by rw[hp_val1];exact hdiff_lt)),
   max_eq_left (le_of_lt (by rw[hp_val1];exact hdiff_lt)),hp_val1]
 have hsub_eq:V_FX=(gaussValFX htame hG0 w).valuationSubring:=by
  ext x
  simp only[V_FX,Valuation.mem_valuationSubring_iff]
  obtain⟨f₀,g₀,hg₀_mem,hfg⟩:=IsFractionRing.div_surjective (A:=Polynomial (ConstZField L K)) (φ.symm x)
  have hg₀_ne:g₀≠0:=nonZeroDivisors.ne_zero hg₀_mem
  rcases eq_or_ne f₀ 0 with rfl | hf₀_ne
  · have hx0:x=0:=φ.symm.injective (by rw[map_zero, ←hfg,map_zero,zero_div])
    rw[hx0,map_zero,map_zero]
  · obtain⟨i₀,hi₀_eq,_⟩:=gaussVal_exists_min_argmax w hf₀_ne
    obtain⟨j₀,hj₀_eq,_⟩:=gaussVal_exists_min_argmax w hg₀_ne
    let cf:ConstZField L K:=f₀.coeff i₀
    let cg:ConstZField L K:=g₀.coeff j₀
    have hcf0:cf≠0:=fun h0=>hf₀_ne ((gaussVal_eq_zero_iff w f₀).mp (by
     rw[←hi₀_eq,show f₀.coeff i₀=0 from h0,map_zero]))
    have hcg0:cg≠0:=fun h0=>hg₀_ne ((gaussVal_eq_zero_iff w g₀).mp (by
     rw[←hj₀_eq,show g₀.coeff j₀=0 from h0,map_zero]))
    have hf₁_u:gaussVal w (Polynomial.C cf⁻¹*f₀)=1:=by
     rw[gaussVal_mul,gaussVal_C,map_inv₀, ←hi₀_eq,
      inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hcf0)]
    have hg₁_u:gaussVal w (Polynomial.C cg⁻¹*g₀)=1:=by
     rw[gaussVal_mul,gaussVal_C,map_inv₀, ←hj₀_eq,
      inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hcg0)]
    have hx_decomp:x=φ (RatFunc.C (cf/cg)) *
      (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C cf⁻¹*f₀)) /
       φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C cg⁻¹*g₀))):=by
     apply φ.symm.injective
     rw[map_mul φ.symm,map_div₀ φ.symm,φ.symm_apply_apply,φ.symm_apply_apply,φ.symm_apply_apply, ←hfg]
     rw[map_mul,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C,map_div₀,map_inv₀,map_inv₀]
     have hcfR:RatFunc.C cf≠0:=ratFunc_C_ne_zero hcf0
     have hcgR:RatFunc.C cg≠0:=ratFunc_C_ne_zero hcg0
     have hg₀R:algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g₀≠0:=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₀_ne
     field_simp [hcfR,hcgR,hg₀R]
    have hLHS:Place.val (RatFunc L) (FiberX L K) v x =
      Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C (cf/cg))):=by
     conv_lhs=>rw[hx_decomp]
     rw[map_mul (Place.val (RatFunc L) (FiberX L K) v),
      map_div₀ (Place.val (RatFunc L) (FiberX L K) v),
      hval_poly_unit _ hf₁_u,hval_poly_unit _ hg₁_u,div_one,mul_one]
    have hRHS:gaussValFX htame hG0 w x=Place.val L (ConstZField L K) w (cf/cg):=by
     change gaussValuationRatFunc w (φ.symm x)=_
     rw[←hfg,map_div₀,gaussValuationRatFunc_algebraMap,gaussValuationRatFunc_algebraMap,
      ←hi₀_eq, ←hj₀_eq,map_div₀]
    rw[hLHS,hRHS]
    exact(SetLike.ext_iff.mp hw_eq (cf/cg)).symm
 exact(exists_unique_gaussPlace htame hG0 w).unique hsub_eq (gaussPlace_subring htame hG0 w)
end GaussPlaces
omit [IsScalarTower L (K0Field L) K] in
theorem zero_vert_diff_node_dichotomy
  (htame:ringChar L=0∨Module.finrank (K0Field L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K))=0)
  (yVal:FiberX L K)(hY0:yVal≠0)
  {ι:Type*}(Γ_C:Finset ι)(z_of:ι→ L)(hz_inj:Set.InjOn z_of Γ_C)
  (s_of:ι→ L[X])(v_of:ι→ Place (RatFunc L) (FiberX L K))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L K) (v_of γ)
    (algebraMap (RatFunc (RatFunc L)) (FiberX L K) RatFunc.X -
     algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ)))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L K) (v_of γ)
    (yVal-algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) (s_of γ)))<1)
  (x₀ w₀:L):
  ((Γ_C.filter fun γ=>(s_of γ).eval x₀=w₀).card:ℤ) ≤
    Divisor.deg (RatFunc L) (FiberX L K) (poleDivElem (RatFunc L) (FiberX L K) yVal) ∨
  ((Γ_C.filter fun γ=>(s_of γ).eval x₀≠w₀).card:ℤ) ≤
    Divisor.deg (RatFunc L) (FiberX L K) (poleDivElem (RatFunc L) (FiberX L K) yVal):=by
 let:Algebra.IsSeparable (RatFunc L) (ConstZField L K):=ConstZField.isSeparable_of_tame L K htame
 let φ:=ratFuncConstZEquivFX htame hG0
 let gp:=gaussPlace htame hG0
 have hgp_inj:Function.Injective gp:=gaussPlace_injective htame hG0

 obtain⟨P₀,Q₀,hQ₀_mem,hPQ₀⟩:=
  IsFractionRing.div_surjective (A:=Polynomial (ConstZField L K)) (φ.symm yVal)
 have hQ₀_ne:Q₀≠0:=nonZeroDivisors.ne_zero hQ₀_mem
 let g_gcd:Polynomial (ConstZField L K):=EuclideanDomain.gcd P₀ Q₀
 have hg_ne:g_gcd≠0:=fun h0=>hQ₀_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right P₀ Q₀))
 obtain⟨P,hP_eq⟩:=EuclideanDomain.gcd_dvd_left P₀ Q₀
 obtain⟨Q,hQ_eq⟩:=EuclideanDomain.gcd_dvd_right P₀ Q₀
 have hQ_ne:Q≠0:=fun h0=>hQ₀_ne (by rw[hQ_eq,h0,mul_zero])
 have hP_ne:P≠0:=fun h0=>hY0 (φ.symm.injective (by
  rw[map_zero, ←hPQ₀,hP_eq,h0,mul_zero,map_zero,zero_div]))
 have hcop:IsCoprime P Q:=by
  refine⟨EuclideanDomain.gcdA P₀ Q₀,EuclideanDomain.gcdB P₀ Q₀, ?_⟩
  apply mul_left_cancel₀ hg_ne
  have hbez:=EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀
  calc g_gcd*(EuclideanDomain.gcdA P₀ Q₀*P+EuclideanDomain.gcdB P₀ Q₀*Q)
    = (g_gcd*P)*EuclideanDomain.gcdA P₀ Q₀+(g_gcd*Q)*EuclideanDomain.gcdB P₀ Q₀:=by ring
   _=P₀*EuclideanDomain.gcdA P₀ Q₀+Q₀*EuclideanDomain.gcdB P₀ Q₀:=by rw[←hP_eq, ←hQ_eq]
   _=g_gcd:=hbez.symm
   _=g_gcd*1:=(mul_one _).symm
 have hY_eq:yVal=φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) P) /
   φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) Q):=by
  apply φ.symm.injective
  have hgR:algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g_gcd≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg_ne
  have hP_eq':P₀=g_gcd*P:=hP_eq
  have hQ_eq':Q₀=g_gcd*Q:=hQ_eq
  rw[map_div₀ φ.symm,φ.symm_apply_apply,φ.symm_apply_apply, ←hPQ₀]
  conv_lhs=>rw[hP_eq',hQ_eq']
  rw[map_mul,map_mul,mul_div_mul_left _ _ hgR]
 let φP:FiberX L K:=φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) P)
 let φQ:FiberX L K:=φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) Q)
 have hφP_ne:φP≠0:=(map_ne_zero_iff φ φ.injective).mpr
  ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hP_ne)
 have hφQ_ne:φQ≠0:=(map_ne_zero_iff φ φ.injective).mpr
  ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne)

 have hm_supp_fin:{w:Place L (ConstZField L K) |
   min (Place.ord (RatFunc L) (FiberX L K) (gp w) φP)
    (Place.ord (RatFunc L) (FiberX L K) (gp w) φQ)≠0}.Finite:=by
  have h1:=Place.finite_support (RatFunc L) (FiberX L K) φP hφP_ne
  have h2:=Place.finite_support (RatFunc L) (FiberX L K) φQ hφQ_ne
  refine Set.Finite.of_finite_image (f:=gp) ((h1.union h2).subset ?_)
   (fun _ _ _ _ h=>hgp_inj h)
  rintro _ ⟨w,hw,rfl⟩
  by_contra hnot
  rw[Set.mem_union] at hnot;push Not at hnot
  have hp0:Place.ord (RatFunc L) (FiberX L K) (gp w) φP=0:=by simpa using hnot.1
  have hq0:Place.ord (RatFunc L) (FiberX L K) (gp w) φQ=0:=by simpa using hnot.2
  exact hw (by rw[hp0,hq0,min_self])
 let mDiv:Divisor L (ConstZField L K):=
  Finsupp.onFinset hm_supp_fin.toFinset
   (fun w=>min (Place.ord (RatFunc L) (FiberX L K) (gp w) φP)
    (Place.ord (RatFunc L) (FiberX L K) (gp w) φQ))
   (fun w hw=>hm_supp_fin.mem_toFinset.mpr hw)
 have hmDiv_apply:∀w:Place L (ConstZField L K),mDiv w =
   min (Place.ord (RatFunc L) (FiberX L K) (gp w) φP)
    (Place.ord (RatFunc L) (FiberX L K) (gp w) φQ):=fun _=>rfl
 have hmDiv_exp:∀w:Place L (ConstZField L K),
   WithZero.exp (-mDiv w)=max (gaussVal w P) (gaussVal w Q):=fun w=>by
  have hvalP:Place.val (RatFunc L) (FiberX L K) (gp w) φP=gaussVal w P:=by
   rw[gaussPlace_val htame hG0 w];change gaussValuationRatFunc w (φ.symm (φ _))=_
   rw[φ.symm_apply_apply,gaussValuationRatFunc_algebraMap]
  have hvalQ:Place.val (RatFunc L) (FiberX L K) (gp w) φQ=gaussVal w Q:=by
   rw[gaussPlace_val htame hG0 w];change gaussValuationRatFunc w (φ.symm (φ _))=_
   rw[φ.symm_apply_apply,gaussValuationRatFunc_algebraMap]
  rw[←hvalP, ←hvalQ,Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) (gp w) hφP_ne,
   Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) (gp w) hφQ_ne,hmDiv_apply w]
  rcases le_total (Place.ord (RatFunc L) (FiberX L K) (gp w) φP)
    (Place.ord (RatFunc L) (FiberX L K) (gp w) φQ) with hle | hle
  · rw[min_eq_left hle,max_eq_left (WithZero.exp_le_exp.mpr (by omega))]
  · rw[min_eq_right hle,max_eq_right (WithZero.exp_le_exp.mpr (by omega))]

 have hdeg_Y_eq:Divisor.deg (RatFunc L) (FiberX L K) (poleDivElem (RatFunc L) (FiberX L K) yVal) =
   - Divisor.deg L (ConstZField L K) mDiv:=by
  let mPush:Divisor (RatFunc L) (FiberX L K):=mDiv.mapDomain gp
  have hdeg_mPush:Divisor.deg (RatFunc L) (FiberX L K) mPush=Divisor.deg L (ConstZField L K) mDiv:=by
   unfold Divisor.deg
   rw[Finsupp.sum_mapDomain_index_inj hgp_inj,Finsupp.sum,Finsupp.sum]
   refine Finset.sum_congr rfl fun w _=> ?_
   rw[gaussPlace_deg_eq_one htame hG0 w,Place.deg_eq_one_of_isAlgClosed L (ConstZField L K) w]
  have hdiv_eq:poleDivElem (RatFunc L) (FiberX L K) yVal =
    principalDiv (RatFunc L) (FiberX L K) φQ-mPush:=by
   ext v
   rw[Finsupp.sub_apply,poleDivElem_apply hY0 v,principalDiv_apply (RatFunc L) (FiberX L K) hφQ_ne v,
    hY_eq,Place.ord_div (RatFunc L) (FiberX L K) v hφP_ne hφQ_ne]
   by_cases hex:∃w:Place L (ConstZField L K),v=gp w
   · obtain⟨w,rfl⟩:=hex
     have hmPush_w:mPush (gp w)=mDiv w:=Finsupp.mapDomain_apply_of_injective hgp_inj mDiv w
     rw[hmPush_w,hmDiv_apply w]
     omega
   · have hmPush_0:mPush v=0:=by
      by_contra hne
      have hmem:v∈mPush.support:=Finsupp.mem_support_iff.mpr hne
      obtain⟨w,_,rfl⟩:=Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
      exact hex ⟨w,rfl⟩
     rw[hmPush_0,sub_zero]
     have hv_triv:∀c:ConstZField L K,c≠0 →
       Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C c))=1:=by
      intro c hc
      by_contra hne
      exact hex (eq_gaussPlace_of_nontriv htame hG0 v ⟨c,hc,hne⟩)
     have hv_poly_le:∀f:Polynomial (ConstZField L K),
       Place.val (RatFunc L) (FiberX L K) v
        (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f))≤1:=fun f=>by
      have hsum:φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f) =
        ∑j∈f.support,φ (RatFunc.C (f.coeff j)) *
         (algebraMap (RatFunc L) (FiberX L K) (RatFunc.X:RatFunc L))^j:=by
       conv_lhs=>rw[Polynomial.as_sum_support_C_mul_X_pow f]
       rw[map_sum,map_sum]
       refine Finset.sum_congr rfl fun j _=> ?_
       rw[map_mul,map_pow,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
        ratFuncConstZEquivFX_X]
      rw[hsum]
      refine(val_sum_le_sup _ _ _).trans (Finset.sup_le fun j _=> ?_)
      rw[map_mul,map_pow,Place.val_algebraMap_F (RatFunc L) (FiberX L K) v RatFunc.X_ne_zero,
       one_pow,mul_one]
      rcases eq_or_ne (f.coeff j) 0 with h0 | hj0
      · rw[h0,map_zero,map_zero,map_zero];exact bot_le
      · rw[hv_triv _ hj0]
     have hordP_nn:0≤Place.ord (RatFunc L) (FiberX L K) v φP:=by
      have h1:=hv_poly_le P
      rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) v hφP_ne,
       ←WithZero.exp_zero,WithZero.exp_le_exp] at h1
      omega
     have hordQ_nn:0≤Place.ord (RatFunc L) (FiberX L K) v φQ:=by
      have h1:=hv_poly_le Q
      rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) v hφQ_ne,
       ←WithZero.exp_zero,WithZero.exp_le_exp] at h1
      omega
     have hnot_both:¬ (0<Place.ord (RatFunc L) (FiberX L K) v φP ∧
       0<Place.ord (RatFunc L) (FiberX L K) v φQ):=by
      rintro ⟨hp_pos,hq_pos⟩
      obtain⟨A,B,hAB⟩:=hcop
      have h1_eq:(1:FiberX L K) =
        φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) A)*φP +
         φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) B)*φQ:=by
       dsimp only[φP,φQ]
       rw[←map_mul φ, ←map_mul φ, ←map_add φ, ←map_mul, ←map_mul, ←map_add,hAB,map_one,map_one]
      have hvP_lt:Place.val (RatFunc L) (FiberX L K) v φP<1:=by
       rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) v hφP_ne,
        ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
      have hvQ_lt:Place.val (RatFunc L) (FiberX L K) v φQ<1:=by
       rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) v hφQ_ne,
        ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
      have hlt1:Place.val (RatFunc L) (FiberX L K) v 1<1:=by
       rw[h1_eq]
       refine(Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
       · rw[map_mul]
         exact(mul_le_mul' (hv_poly_le A) le_rfl).trans_lt (by rw[one_mul];exact hvP_lt)
       · rw[map_mul]
         exact(mul_le_mul' (hv_poly_le B) le_rfl).trans_lt (by rw[one_mul];exact hvQ_lt)
      rw[map_one] at hlt1;exact lt_irrefl 1 hlt1
     omega
  rw[hdiv_eq,Divisor.deg_sub,deg_principalDiv (RatFunc L) (FiberX L K) hφQ_ne,zero_sub,hdeg_mPush]

 have hex_w:∀γ∈Γ_C, ∃w:Place L (ConstZField L K),v_of γ=gp w:=fun γ hγ=>by
  refine eq_gaussPlace_of_nontriv htame hG0 (v_of γ)
   ⟨algebraMap (RatFunc L) (ConstZField L K) (RatFunc.X-RatFunc.C (z_of γ)), ?_, ?_⟩
  · refine(map_ne_zero_iff _ (algebraMap (RatFunc L) (ConstZField L K)).injective).mpr ?_
    rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
    exact(map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr
     (Polynomial.X_sub_C_ne_zero (z_of γ))
  · have hrew:φ (RatFunc.C (algebraMap (RatFunc L) (ConstZField L K) (RatFunc.X-RatFunc.C (z_of γ)))) =
      algebraMap (RatFunc (RatFunc L)) (FiberX L K) RatFunc.X -
       algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ)):=by
     rw[map_sub,map_sub,map_sub,ratFuncConstZEquivFX_C_z]
     congr 1
     exact ratFuncConstZEquivFX_C_L htame hG0 (z_of γ)
    rw[hrew]
    exact ne_of_lt (hv_z γ hγ)
 let w_sub:{γ // γ∈Γ_C}→ Place L (ConstZField L K):=fun γ=>(hex_w γ.1 γ.2).choose
 have hw_sub_eq:∀γ:{γ // γ∈Γ_C},v_of γ.1=gp (w_sub γ):=
  fun γ=>(hex_w γ.1 γ.2).choose_spec
 have hw_sub_inj:Function.Injective w_sub:=fun γ₁ γ₂ hEq=>by
  apply Subtype.ext
  refine hz_inj γ₁.2 γ₂.2 ?_
  have hv_eq:v_of γ₁.1=v_of γ₂.1:=by rw[hw_sub_eq γ₁,hw_sub_eq γ₂,hEq]
  have h1:=hv_z γ₁.1 γ₁.2
  have h2:=hv_z γ₂.1 γ₂.2
  rw[←hv_eq] at h2
  have hdiff:Place.val (RatFunc L) (FiberX L K) (v_of γ₁.1)
    (algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₂.1-z_of γ₁.1)))<1:=by
   have hrew:algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₂.1-z_of γ₁.1)) =
     (algebraMap (RatFunc (RatFunc L)) (FiberX L K) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₁.1))) -
     (algebraMap (RatFunc (RatFunc L)) (FiberX L K) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₂.1))):=by
    rw[map_sub,map_sub];ring
   rw[hrew,sub_eq_add_neg]
   exact(Valuation.map_add _ _ _).trans_lt (max_lt h1 (by rw[Valuation.map_neg];exact h2))
  by_contra hne
  have h1':Place.val (RatFunc L) (FiberX L K) (v_of γ₁.1)
    (algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₂.1-z_of γ₁.1)))=1:=
   Place.val_algebraMap_F (RatFunc L) (FiberX L K) (v_of γ₁.1)
    (ratFunc_C_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
  rw[h1'] at hdiff;exact lt_irrefl 1 hdiff
 have hgauss_lt:∀γ:{γ // γ∈Γ_C},
   gaussVal (w_sub γ) (P-(s_of γ.1).map (algebraMap L (ConstZField L K))*Q) <
    WithZero.exp (-mDiv (w_sub γ)):=by
  intro γ
  have hY_lt:=hv_Y γ.1 γ.2
  rw[hw_sub_eq γ,gaussPlace_val htame hG0 (w_sub γ)] at hY_lt
  change gaussValuationRatFunc (w_sub γ)
    (φ.symm (yVal-algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) (s_of γ.1))))<1 at hY_lt
  have hrew:φ.symm (yVal-algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) (s_of γ.1))) =
    algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
      (P-(s_of γ.1).map (algebraMap L (ConstZField L K))*Q) /
     algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) Q:=by
   rw[map_sub,hY_eq,map_div₀,φ.symm_apply_apply,φ.symm_apply_apply,
    ←ratFuncConstZEquivFX_mapPoly_L htame hG0 (s_of γ.1),φ.symm_apply_apply,
    map_sub,map_mul]
   have hQR:algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) Q≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne
   field_simp [hQR]
  rw[hrew,map_div₀,gaussValuationRatFunc_algebraMap,gaussValuationRatFunc_algebraMap] at hY_lt
  have hQg_ne:gaussVal (w_sub γ) Q≠0:=
   mt (gaussVal_eq_zero_iff (w_sub γ) Q).mp hQ_ne
  have hltQ:gaussVal (w_sub γ) (P-(s_of γ.1).map (algebraMap L (ConstZField L K))*Q) <
    gaussVal (w_sub γ) Q:=(withZero_div_lt_one_iff hQg_ne).mp hY_lt
  rw[hmDiv_exp (w_sub γ)]
  exact lt_of_lt_of_le hltQ (le_max_right _ _)
 have hcount_from_elem:∀(e:ConstZField L K) (_he0:e≠0)
   (_hle_all:∀w:Place L (ConstZField L K),
    Place.val L (ConstZField L K) w e≤WithZero.exp (-mDiv w))
   (T:Finset {γ // γ∈Γ_C})
   (_hlt_T:∀γ∈T,Place.val L (ConstZField L K) (w_sub γ) e<WithZero.exp (-mDiv (w_sub γ))),
   (T.card:ℤ)≤ -Divisor.deg L (ConstZField L K) mDiv:=by
  intro e he0 hle_all T hlt_T
  let E_div:Divisor L (ConstZField L K):=principalDiv L (ConstZField L K) e-mDiv
  have hE_nn:∀w:Place L (ConstZField L K),0≤E_div w:=fun w=>by
   dsimp only[E_div]
   rw[Finsupp.sub_apply,principalDiv_apply L (ConstZField L K) he0 w]
   have h1:=hle_all w
   rw[Place.val_eq_exp_neg_ord L (ConstZField L K) w he0,WithZero.exp_le_exp] at h1
   omega
  have hE_ge1:∀γ∈T,1≤E_div (w_sub γ):=fun γ hγ=>by
   dsimp only[E_div]
   rw[Finsupp.sub_apply,principalDiv_apply L (ConstZField L K) he0 (w_sub γ)]
   have h1:=hlt_T γ hγ
   rw[Place.val_eq_exp_neg_ord L (ConstZField L K) (w_sub γ) he0,WithZero.exp_lt_exp] at h1
   omega
  have hdeg_E:Divisor.deg L (ConstZField L K) E_div= -Divisor.deg L (ConstZField L K) mDiv:=by
   dsimp only[E_div]
   rw[Divisor.deg_sub,deg_principalDiv L (ConstZField L K) he0,zero_sub]
  rw[←hdeg_E]
  unfold Divisor.deg
  rw[Finsupp.sum]
  have hsub_supp:T.image w_sub⊆E_div.support:=by
   intro w hw
   obtain⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hw
   exact Finsupp.mem_support_iff.mpr (by have:=hE_ge1 γ hγ;omega)
  calc (T.card:ℤ)
    = ((T.image w_sub).card:ℤ):=by rw[Finset.card_image_of_injective T hw_sub_inj]
   _= ∑_∈T.image w_sub,(1:ℤ):=by simp
   _≤ ∑w∈T.image w_sub,E_div w*(Place.deg L (ConstZField L K) w:ℤ):=by
     refine Finset.sum_le_sum fun w hw=> ?_
     obtain⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hw
     rw[Place.deg_eq_one_of_isAlgClosed L (ConstZField L K) (w_sub γ),Nat.cast_one,mul_one]
     exact hE_ge1 γ hγ
   _≤ ∑w∈E_div.support,E_div w*(Place.deg L (ConstZField L K) w:ℤ):=
     Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun w _ _=>
      mul_nonneg (hE_nn w) (Nat.cast_nonneg _)
 rw[hdeg_Y_eq]
 let val_R:ConstZField L K:=
  P.eval (algebraMap L (ConstZField L K) x₀) -
   algebraMap L (ConstZField L K) w₀*Q.eval (algebraMap L (ConstZField L K) x₀)
 by_cases hR0:val_R≠0
 · left
   let T:Finset {γ // γ∈Γ_C}:=Finset.univ.filter fun γ=>(s_of γ.1).eval x₀=w₀
   have hcard_eq:(Γ_C.filter fun γ=>(s_of γ).eval x₀=w₀).card=T.card:=by
    refine Finset.card_bij (fun γ hγ=>⟨γ,(Finset.mem_filter.mp hγ).1⟩) ?_ ?_ ?_
    · intro γ hγ;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hγ).2⟩
    · intro _ _ _ _ h;exact congr_arg Subtype.val h
    · intro γ hγ;exact⟨γ.1,Finset.mem_filter.mpr ⟨γ.2,(Finset.mem_filter.mp hγ).2⟩,rfl⟩
   rw[hcard_eq]
   refine hcount_from_elem val_R hR0 ?_ T ?_
   · intro w
     rw[hmDiv_exp w]
     have h1:Place.val L (ConstZField L K) w (P.eval (algebraMap L (ConstZField L K) x₀))≤gaussVal w P:=
      gaussVal_eval_L_le w P x₀
     have h2:Place.val L (ConstZField L K) w
       (algebraMap L (ConstZField L K) w₀*Q.eval (algebraMap L (ConstZField L K) x₀))≤gaussVal w Q:=by
      rw[map_mul]
      have hw₀_le:Place.val L (ConstZField L K) w (algebraMap L (ConstZField L K) w₀)≤1:=by
       rcases eq_or_ne w₀ 0 with rfl | hw0
       · rw[map_zero,map_zero];exact bot_le
       · rw[Place.val_algebraMap_F L (ConstZField L K) w hw0]
      exact(mul_le_mul' hw₀_le (gaussVal_eval_L_le w Q x₀)).trans (by rw[one_mul])
     change Place.val L (ConstZField L K) w (P.eval (algebraMap L (ConstZField L K) x₀) -
      algebraMap L (ConstZField L K) w₀*Q.eval (algebraMap L (ConstZField L K) x₀))≤_
     rw[sub_eq_add_neg]
     exact(Valuation.map_add _ _ _).trans
      (max_le (le_trans h1 (le_max_left _ _)) (by rw[Valuation.map_neg];exact le_trans h2 (le_max_right _ _)))
   · intro γ hγ
     have hev_eq:(s_of γ.1).eval x₀=w₀:=(Finset.mem_filter.mp hγ).2
     have hR_eq:val_R =
       (P-(s_of γ.1).map (algebraMap L (ConstZField L K))*Q).eval (algebraMap L (ConstZField L K) x₀):=by
      dsimp only[val_R]
      rw[Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_map_apply,hev_eq]
     rw[hR_eq]
     exact lt_of_le_of_lt (gaussVal_eval_L_le (w_sub γ) _ x₀) (hgauss_lt γ)
 · right
   push Not at hR0
   have hP_eval:P.eval (algebraMap L (ConstZField L K) x₀) =
     algebraMap L (ConstZField L K) w₀*Q.eval (algebraMap L (ConstZField L K) x₀):=
    sub_eq_zero.mp hR0
   have hQ_eval_ne:Q.eval (algebraMap L (ConstZField L K) x₀)≠0:=by
    intro hQ0
    obtain⟨A,B,hAB⟩:=hcop
    have hev:=congr_arg (Polynomial.eval (algebraMap L (ConstZField L K) x₀)) hAB
    rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_one,
     hP_eval,hQ0,mul_zero,mul_zero,mul_zero,add_zero] at hev
    exact zero_ne_one hev
   let T:Finset {γ // γ∈Γ_C}:=Finset.univ.filter fun γ=>(s_of γ.1).eval x₀≠w₀
   have hcard_eq:(Γ_C.filter fun γ=>(s_of γ).eval x₀≠w₀).card=T.card:=by
    refine Finset.card_bij (fun γ hγ=>⟨γ,(Finset.mem_filter.mp hγ).1⟩) ?_ ?_ ?_
    · intro γ hγ;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hγ).2⟩
    · intro _ _ _ _ h;exact congr_arg Subtype.val h
    · intro γ hγ;exact⟨γ.1,Finset.mem_filter.mpr ⟨γ.2,(Finset.mem_filter.mp hγ).2⟩,rfl⟩
   rw[hcard_eq]
   refine hcount_from_elem (Q.eval (algebraMap L (ConstZField L K) x₀)) hQ_eval_ne ?_ T ?_
   · intro w
     rw[hmDiv_exp w]
     exact le_trans (gaussVal_eval_L_le w Q x₀) (le_max_right _ _)
   · intro γ hγ
     have hne_w₀:(s_of γ.1).eval x₀≠w₀:=(Finset.mem_filter.mp hγ).2
     have hev_diff:(P-(s_of γ.1).map (algebraMap L (ConstZField L K))*Q).eval
        (algebraMap L (ConstZField L K) x₀) =
       algebraMap L (ConstZField L K) (w₀-(s_of γ.1).eval x₀) *
        Q.eval (algebraMap L (ConstZField L K) x₀):=by
      rw[Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_map_apply,hP_eval,map_sub];ring
     have hval_eq:Place.val L (ConstZField L K) (w_sub γ) (Q.eval (algebraMap L (ConstZField L K) x₀)) =
       Place.val L (ConstZField L K) (w_sub γ)
        ((P-(s_of γ.1).map (algebraMap L (ConstZField L K))*Q).eval
         (algebraMap L (ConstZField L K) x₀)):=by
      rw[hev_diff,map_mul,
       Place.val_algebraMap_F L (ConstZField L K) (w_sub γ) (sub_ne_zero.mpr (Ne.symm hne_w₀)),one_mul]
     rw[hval_eq]
     exact lt_of_le_of_lt (gaussVal_eval_L_le (w_sub γ) _ x₀) (hgauss_lt γ)
end ZeroVertDiffStructure
end
end ZeroVertDiff7000
