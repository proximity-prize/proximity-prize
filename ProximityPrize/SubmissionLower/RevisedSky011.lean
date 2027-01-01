import ProximityPrize.SubmissionLower.RevisedLegacyPart171
import ProximityPrize.SubmissionLower.LegacyPart172
import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.LegacyPart174
import ProximityPrize.SubmissionLower.Paired7101
import ProximityPrize.SubmissionLower.LegacyPart031
import Mathlib.RingTheory.Localization.FractionRing
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace RevisedBezoutian4Cap7014
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nae7 deg4Cap Support4Cap_finite zero_mem_Support4Cap na0u)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014)
open K1_14 (L)
open SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000 CurveFiberDeg7000 TameJung7000
open CurveRR7000 CurveRRConst7000 BezoutianSpan4Cap7014
open Bezoutian3Cap7000 (charP_L na3q ringChar_L charP_baseField charP_ratZ baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap ratZEquivRatFunc ratZEquivRatFunc_algebraMap_poly ratZEquivRatFunc_algebraMap_base ratZEquivRatFunc_X ratZEquivK0Field ratZEquivK0Field_z poly4SubmonoidZ toPoly3Z_aeval_X3 toPoly3Z_X_lt toPoly3Z_C embed3 proj3 naT3 toPoly3Z_coeff_eq toPoly3Z_injective isLocalization_poly3Z exists_notMem_biUnion_of_infinite finrank_rrSpace_le_deg_add_constRank poly_coeff_one_eq_of_linear_sandwich)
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
instance instFiniteDimensionalK0 : FiniteDimensional (K0Field L) (CurveK4 C hC) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RatZ) (M := CurveK4 C hC)
  refine Module.Finite.of_fg_top ⟨s, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span RatZ (s : Set (CurveK4 C hC)) := by rw [hs]; trivial
  refine Submodule.span_induction
    (p := fun y _ => y ∈ Submodule.span (K0Field L) (s : Set (CurveK4 C hC)))
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
    (fun r y _ hy => ?_) hx
  have hsmul : r • y = (ratZEquivK0Field r) • y := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change algebraMap RatZ (CurveK4 C hC) r * y =
      algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r)) * y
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
 exact Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char na3q hlt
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
     nae7 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2)= ⊤ := by
 have:(C.map toPoly3Z).IsMaximal:=isMaximal_map_toPoly3Z hC
 let:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 have:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 have:CharP RatZ p7000:=charP_ratZ
 have:Algebra.IsSeparable RatZ (Poly3Z ⧸ C.map toPoly3Z):=
  Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char na3q hC.deg_lt_p
 obtain⟨s,P,_,hs1,hs2,hs3,hs4,hP,hmin⟩:=hC.isolated
 have hspan_ratZ:=
  BezoutianSpan4Cap7014.nfj5 (C.map toPoly3Z) L0 s P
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
       nae7 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2))
  (by
   rintro _ ⟨α,hα,rfl⟩
   refine Submodule.subset_span ⟨α,hα, ?_⟩
   change TameJung7000.toFX L (CurveK4 C hC)
     (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 α) 1)) =
    TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm
     (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))))
   congr 1
   rw[CurveK4.fromPoly4_eq_mk_toPoly3Z,naT3];rfl)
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
 obtain⟨hset2,hset1⟩:=na0u hC.chamber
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
   clear * - hC this; omega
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
  clear * - hC hdeg_le hd_pos; omega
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
  clear * - hC hsupZ; omega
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
   clear * - hC hv0; omega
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
end RevisedBezoutian4Cap7014
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- QuartzBase -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
abbrev XField:=RatFunc L
abbrev Law:=MvPolynomial (Fin 4) XField
def jetDegree:Law→ℕ:=weightedTotalDegree ![1,1,0,0]
def physical(H:Polynomial K):XField:=algebraMap (Polynomial L) XField (liftPoly H)
def seed(z:K):XField:=RatFunc.C (algebraMap K L z)
def point(g:Decoders)(z:K):Fin 4→XField:=
 ![physical (g z),physical (Polynomial.derivative (g z)),seed z,seed (σ z)]
theorem physical_injective:Function.Injective physical:=by
 intro f g h
 apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
 exact RatFunc.algebraMap_injective L h
theorem seed_injective:Function.Injective seed:=by
 intro x y h
 exact(algebraMap K L).injective (RatFunc.C.injective h)
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
structure Input(r:I→K) (g:Decoders) (t:Finset K) (B V:Polynomial K)
  (F:Decoders)(a:ℕ)(w:K):Prop extends Chord r g t B V F a w where
 hits:∀z∈t,178295≤(marks r (g z)).card
 lower:a+953≤B.natDegree∧1075≤B.natDegree+a
 upper:B.natDegree≤a+5547
theorem Input.degree71(h:Input r g t B V F a w){z:K}(hz:z∈t):
  (g z).natDegree≤136618:=by
 have h₀:=h.degree z hz
 have h₁:=h.upper
 omega
theorem Input.fixedL(h:Input r g t B V F a w){z:K}(hz:z∈t):
  (liftPoly (g z)).map (frobenius L K1.p)=liftPoly (g z):=by
 rw[←K1_14.twist_lift]
 exact congrArg liftPoly (h.fixed z hz)
theorem Input.value_inj(h:Input r g t B V F a w):
  Set.InjOn (fun z=>point g z 0) t:=by
 intro x hx y hy he
 exact h.inj hx hy (physical_injective he)
def properCost(x b:ℕ):=(6*(9*b+1)*(2*x-1)+b-1)/b+4
def unbalanced(x A b:ℕ):ℕ:=
 properCost x b^3*b*A*(A+b)+2130706433*(A+b)*(2*b+1) +
  10^12+8*200200^2*x*b
inductive Fee:ℕ→ℕ→ℕ→ℕ→ Prop
| cubic {x a b:ℕ} (hx:x≤3) (ha:a≤500) (hb:b≤18):
  Fee x a b (397*10^12)
| cubic20 {x a b:ℕ} (hx:x≤3) (ha:a≤500) (hb:b≤20):
  Fee x a b (401*10^12)
| cubic30 {x a b:ℕ} (hx:x≤3) (ha:a≤750) (hb:b≤30):
  Fee x a b (1055*10^12)
| quartic {a b:ℕ} (ha:a≤500) (hb:b≤5):
  Fee 4 a b (1476*10^12)
| quartic20 {a b:ℕ} (ha:a≤500) (hb:b≤20):
  Fee 4 a b (9737*10^12)
| quartic30 {a b:ℕ} (ha:a≤750) (hb:b≤30):
  Fee 4 a b (23663*10^12)
| uneven {x a b A B:ℕ} (hx:3≤x) (hX:x≤6) (ha:a≤A)
  (hA:A≤30000)(hb:b≤B)(hB:B≤30)(hne:B<a):
  Fee x a b (unbalanced x A B)
def Counts(g:Decoders)(Γ:Finset K)(H:Law):Prop:=
 ∀z∈Γ,eval (point g z) H=0
def Direct:Prop:=
 ∀{r:I→K} {g:Decoders} {t:Finset K} {B V:Polynomial K} {F:Decoders}
  {a:ℕ}{w:K}{Γ:Finset K}{H:Law}{N:ℕ},
  Input r g t B V F a w→Γ⊆t→Irreducible H→degreeOf 1 H=1 →
  0<degreeOf 2 H→0<degreeOf 3 H →
  Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N→ Counts g Γ H→Γ.card≤N
end
/- QuartzNodes -/
section
open Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def SplitAt(r:I→K)(g:Decoders)(Γ:Finset K)(e:ℕ):Prop:=
 ∀i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card≤e ∨
  (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card≤e
theorem Input.mark_difference(h:Input r g t B V F a w)
  {z y:K}(hz:z∈t)(hy:y∈t)(hne:z≠y):
  41677≤(marks r (g z) \ marks r (g y)).card:=by
 have hp:(marks r (g z) ∩ marks r (g y)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (fun he=>hne (h.inj hz hy he))) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
   (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
 have hdeg:=hp.trans ((Polynomial.natDegree_sub_le ..).trans
  (max_le (h.degree71 hz) (h.degree71 hy)))
 have ha:=h.hits z hz
 have hs:=card_sdiff_add_card_inter (marks r (g z)) (marks r (g y))
 omega
theorem disagreement_sum(r:I→K)(g:Decoders)(Γ:Finset K):
  ∑z∈Γ, ∑y∈Γ,(marks r (g z) \ marks r (g y)).card =
   ∑i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card *
    (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card:=by
 let s (i:I) (z:K):Prop:=Polynomial.eval (P1.node i) (g z)=r i
 have hs (z y:K):(marks r (g z) \ marks r (g y)).card =
   ∑i:I,if s i z∧ ¬ s i y then 1 else 0:=by
  rw[←card_filter]
  exact congrArg Finset.card (by ext i;simp only[marks,mem_sdiff,mem_filter,mem_univ,true_and,s])
 simp_rw [hs]
 conv_lhs=>
  enter [2,z]
  rw[sum_comm]
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 have hm (z:K):(∑y∈Γ,if s i z∧ ¬ s i y then 1 else 0) =
   if s i z then (Γ.filter fun y=> ¬ s i y).card else 0:=by
  by_cases h:s i z
  · simp only[h,true_and,↓reduceIte,←card_filter]
  · simp[h]
 simp_rw [hm]
 rw[sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul]
theorem Input.dichotomy_compare(h:Input r g t B V F a w)(hΓ:Γ⊆t){e:ℕ}
  (he:2*e≤Γ.card)(hd:SplitAt r g Γ e):
  41677*(Γ.card*(Γ.card-1))≤262144*(e*(Γ.card-e)):=by
 have hlo:41677*(Γ.card*(Γ.card-1)) ≤
   ∑z∈Γ, ∑y∈Γ,(marks r (g z) \ marks r (g y)).card:=by
  calc
   _= ∑z∈Γ, ∑_y∈Γ.erase z,41677:=by
    have h1:∀z∈Γ, ∑_y∈Γ.erase z,41677=(Γ.card-1)*41677:=by
     intro z hz
     rw[sum_const,card_erase_of_mem hz,smul_eq_mul]
    rw[sum_congr rfl h1,sum_const,smul_eq_mul]
    ring
   _≤_:=by
    refine sum_le_sum fun z hz=> ?_
    refine le_trans ?_ (sum_le_sum_of_subset (erase_subset z Γ))
    refine sum_le_sum fun y hy=> ?_
    exact h.mark_difference (hΓ hz) (hΓ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
 rw[disagreement_sum] at hlo
 have hhi: ∑i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card *
   (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card ≤
   262144*(e*(Γ.card-e)):=by
  calc
   _≤ ∑_:I,e*(Γ.card-e):=by
    refine sum_le_sum fun i _=> ?_
    let c:=(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card
    let d:=(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card
    have hsum:c+d=Γ.card:=card_filter_add_card_filter_not _
    have hquad:∀x y:ℕ,x+y=Γ.card→x≤e→x*y≤e*(Γ.card-e):=by
     intro x y hxy hxe
     have hy:y=Γ.card-x:=by omega
     rw[hy]
     zify [show x≤Γ.card by omega,show e≤Γ.card by omega]
     nlinarith
    rcases hd i with h1|h2
    · exact hquad c d hsum h1
    · rw[mul_comm]
      exact hquad d c (by omega) h2
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 exact hlo.trans hhi
theorem Input.lt_seven(h:Input r g t B V F a w)(hΓ:Γ⊆t){e:ℕ}(he:1≤e)
  (hd:SplitAt r g Γ e):Γ.card<7*e:=by
 by_contra! hlarge
 have hcmp:7*e*(Γ.card-e)≤Γ.card*(Γ.card-1):=Nat.mul_le_mul hlarge (by omega)
 have hpos:0<e*(Γ.card-e):=Nat.mul_pos he (by omega)
 have hval:=(Nat.mul_le_mul_left 41677 hcmp).trans (h.dichotomy_compare hΓ (by omega) hd)
 rw[mul_assoc 7] at hval
 omega
end
/- QuartzPacket -/
section
open Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
namespace Curve
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala6971.Order2 (hasse2)
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.ShiftedBasis (shiftedGen)
structure Model where
 word:I→K
 overhead:ℤ
 shift:K
def Model.label(M:Model)(z:K):=z-M.shift
structure Agrees where
 support:Finset I
 agreement:178295≤ support.card
structure Mark(M:Model) (S:Polynomial K) where
 bad:Agrees
 scalar_degree:S=0∨(S.natDegree:ℤ)≤(131072:ℤ)-1+M.overhead
 scalar_hits:∀i∈bad.support,S.eval (P1.node i)=M.word i
structure Family(M:Model) (Γ:Finset K) where
 scalar:Decoders
 mark:∀z∈Γ,Mark M (scalar z)
 distinct:Set.InjOn scalar Γ
def model(r:I→K)(h:ℕ):Model:=⟨r,h,0⟩
def fromInput(h:Input r g t B V F a w):Family (model r (B.natDegree-a)) t where
 scalar:=g
 mark z hz:=
  { bad:=⟨marks r (g z),h.hits z hz⟩
    scalar_degree:=by
     right
     have h₀:=h.degree z hz
     have h₁:=h.lower
     simp only[model]
     omega
    scalar_hits:=fun i hi=>(Finset.mem_filter.mp hi).2 }
 distinct:=h.inj
structure Keep where
 first:Bool
 second:Bool
def full:Keep:=⟨true,true⟩
def first:Keep:=⟨true,false⟩
def value:Keep:=⟨false,false⟩
def Admissible(keep:Keep)(L0:Cap4):Prop:=
 (keep.first=true∨L0.2.1=0)∧(keep.second=true∨L0.2.2.1=0)
def selectedJet(keep:Keep)(M:Model){Γ:Finset K}
  (F:Family M Γ)(γ:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,if keep.first then ι sL.derivative else 0,if keep.second then ι (hasse2 sL) else 0,
  ι (Polynomial.C (algebraMap K L (M.label γ)))]
def jetPoint(M:Model){Γ:Finset K}(F:Family M Γ)(γ:K):=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),ι (Polynomial.C (algebraMap K L (M.label γ)))]
theorem eval_shift_selected(keep:Keep)(M:Model)
  {Γ:Finset K}(F:Family M Γ)(γ:K)(a b:L[X]×L[X])(d t:ℕ)
  (idx:ℕ×ℕ×ℕ×ℕ)(hc:(keep.first=true∨idx.2.2.1=0) ∧
   (keep.second=true∨idx.2.2.2=0)):
  MvPolynomial.aeval (selectedJet keep M F γ) (shiftedGen a b d t idx) =
   MvPolynomial.aeval (jetPoint M F γ) (shiftedGen a b d t idx):=by
 rcases hc with ⟨h₁|h₁,h₂|h₂⟩ <;>
  simp[selectedJet,jetPoint,shiftedGen,Koala7014.ShiftedBasis.linFormY,h₁,h₂]
end Curve
end
end Quartz72
end
/- QuartzZero -/
/- Adapted from ZeroVertDiff7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
namespace Quartz72.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)
open RevisedBezoutian4Cap7014
open Koala7000.IsolatedJet22J (Poly4 BaseField)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap_finite)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014)
lemma double_count_lt_seven_mul_7014 {ι : Type*} (Γ_C : Finset ι) (s_of : ι → L[X])
    (hs_inj : Set.InjOn s_of Γ_C)
    (hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136618)
    (nodeL : P1.I → L) (hnode_inj : Function.Injective nodeL)
    (wordL : P1.I → L)
    (hagree : ∀ γ ∈ Γ_C,
      178295 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card)
    (a : ℕ) (ha_pos : 1 ≤ a)
    (hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a) :
    Γ_C.card < 7 * a := by
  by_contra hge; push Not at hge
  let N : ℕ := Γ_C.card
  let A : ι → Finset P1.I := fun γ =>
    Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i
  let S : P1.I → Finset ι := fun i =>
    Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i
  have hdiff_ge : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C, γ₁ ≠ γ₂ → 41677 ≤ (A γ₁ \ A γ₂).card := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly : L[X] := s_of γ₁ - s_of γ₂
    have hd_ne : dPoly ≠ 0 := sub_ne_zero.mpr fun h => hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg : dPoly.natDegree ≤ 136618 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le : (A γ₁ ∩ A γ₂).card ≤ 136618 := by
      have hroots_sub : (A γ₁ ∩ A γ₂).image nodeL ⊆ dPoly.roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
        have h1 : (s_of γ₁).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₁).2
        have h2 : (s_of γ₂).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₂).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hd_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, h1, h2, sub_self]
      calc (A γ₁ ∩ A γ₂).card
          = ((A γ₁ ∩ A γ₂).image nodeL).card := (Finset.card_image_of_injective _ hnode_inj).symm
        _ ≤ dPoly.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ dPoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ dPoly.natDegree := Polynomial.card_roots' dPoly
        _ ≤ 136618 := hd_deg
    have hsplit : (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card = (A γ₁).card :=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1 : 178295 ≤ (A γ₁).card := hagree γ₁ hγ₁
    omega
  have hdouble : ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card =
      ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
    have hLHS : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C.erase γ₁,
        (A γ₁ \ A γ₂).card = ∑ i : P1.I,
          if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 := by
      intro γ₁ _ γ₂ _
      rw [← Finset.card_filter]
      exact congr_arg Finset.card (by
        ext i; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and])
    calc ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card
        = ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, ∑ i : P1.I,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun γ₁ hγ₁ => Finset.sum_congr rfl fun γ₂ hγ₂ => hLHS γ₁ hγ₁ γ₂ hγ₂
      _ = ∑ γ₁ ∈ Γ_C, ∑ i : P1.I, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : P1.I, ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : P1.I, (S i).card *
            (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ γ₁ ∈ Γ_C,
              (∑ γ₂ ∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i
                then 1 else 0) =
              if (s_of γ₁).eval (nodeL i) = wordL i then
                (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card else 0 := by
            intro γ₁ _
            split_ifs with h1
            · simp only [h1, true_and, ← Finset.card_filter]
              congr 1; ext γ₂
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hmem⟩, hne⟩; exact ⟨hmem, hne⟩
              · rintro ⟨hmem, hne⟩
                refine ⟨⟨fun hEq => hne (hEq ▸ h1), hmem⟩, hne⟩
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
  have hlo : 41677 * (N * (N - 1)) ≤
      ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card := by
    calc 41677 * (N * (N - 1))
        = ∑ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41677 := by
          have h1 : ∀ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41677 = (N - 1) * 41677 := fun γ₁ hγ₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card :=
          Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  have hhi : ∑ i : P1.I, (S i).card *
        (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤
      262144 * (a * (N - a)) := by
    have hcard_I : Fintype.card P1.I = 262144 := by
      rw [show Fintype.card P1.I = Fintype.card (Fin (2 ^ 18)) from rfl, Fintype.card_fin]
      norm_num
    have hterm : ∀ i : P1.I,
        (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a * (N - a) := by
      intro i
      let c := (S i).card
      let c' := (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
      have hsum : c + c' = N := Finset.card_filter_add_card_filter_not _
      have hquad : ∀ x y : ℕ, x + y = N → x ≤ a → x * y ≤ a * (N - a) := fun x y hxy hxa => by
        have hy : y = N - x := by omega
        rw [hy]
        zify [show x ≤ N by omega, show a ≤ N by omega]
        nlinarith
      rcases hdich i with h1 | h2
      · exact hquad c c' hsum h1
      · rw [mul_comm]; exact hquad c' c (by omega) h2
    calc ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
        ≤ ∑ _i : P1.I, a * (N - a) := Finset.sum_le_sum fun i _ => hterm i
      _ = Fintype.card P1.I * (a * (N - a)) := by simp
      _ = 262144 * (a * (N - a)) := by rw [hcard_I]
  have hcmp : 7 * a * (N - a) ≤ N * (N - 1) :=
    Nat.mul_le_mul hge (by omega)
  have hpos_prod : 1 ≤ a * (N - a) := by
    have : 1 ≤ N - a := by omega
    nlinarith
  have hfinal : 41677 * (7 * a * (N - a)) ≤ 262144 * (a * (N - a)) :=
    (Nat.mul_le_mul_left 41677 hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew : 41677 * (7 * a * (N - a)) = 291739 * (a * (N - a)) := by ring
  rw [hrew] at hfinal
  nlinarith
theorem card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero
  (M:Model){Γ:Finset K}
  (F:Family M Γ)
  (hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5547)
  {L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 178295 (131071+M.overhead.toNat) L0 C)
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
   (89/10:ℚ)*(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have:=hC.cap_pos;simp[Support4Cap];omega
 have hpoleY_le:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤poleDiv4Cap hC:=fun v=>by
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
  clear * - hC hsupZ; omega
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  one_le_deg_poleDiv4Cap hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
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
 have hs_deg:∀γ∈Γ_C,(s_of γ).natDegree≤136618:=fun γ hγ=>by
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
   178295≤(Finset.univ.filter fun i:P1.I=>(s_of γ).eval (nodeL i)=wordL i).card:=by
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
    clear * - hC this; omega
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
end Quartz72.Curve
end
section
set_option linter.all false
set_option Elab.async false
/-!
A lower degree bound for the evaluation of a spanning family.
Write m = d - t and λ = n + k - 2T. Use the two Popov forms only
to order s ≤ m. A power of Y through degree m can be corrected
modulo the s-th power of the matching divisor by subtracting a
polynomial of degree at most s in Y. Expand the correction in the
Popov basis and discard the polynomial parts of its coefficients.
Those parts already evaluate to multiples of the divisor. What
remains has degree at infinity at most sλ after division. The
original power has the same bound as soon as mk ≤ s(T + λ).
The small Popov family and the corrected powers span, so this
shortening preserves all the linear systems used on the curve.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Koala7014.ShiftedBasis.RevisedCompression
open Polynomial
open scoped Polynomial Classical
variable {L : Type*} [Field L]
local notation "F" => BaseField L
local notation "U" => Poly4 L
local notation "ι" => algebraMap L[X] (BaseField L)
def Short (z : F) (b : ℕ) : Prop :=
  ∃ d v : L[X], d ≠ 0 ∧ v.natDegree ≤ d.natDegree + b ∧ ι d * z = ι v
variable {b c : ℕ} {u v : BaseField L}
theorem small {x : L[X]} (h : x.natDegree ≤ b) : Short (ι x) b :=
  ⟨1,x,one_ne_zero,by simpa using h,by simp⟩
theorem Short.mul (hu : Short u b) (hv : Short v c) : Short (u*v) (b+c) := by
  obtain ⟨x,y,hx,hy,hu⟩ := hu
  obtain ⟨z,w,hz,hw,hv⟩ := hv
  refine ⟨x*z,y*w,mul_ne_zero hx hz,?_,?_⟩
  · rw [natDegree_mul hx hz]
    exact natDegree_mul_le.trans (by omega)
  rw [map_mul,map_mul,←hu,←hv]
  ring
theorem Short.add (hu : Short u b) (hv : Short v b) : Short (u+v) b := by
  obtain ⟨x,y,hx,hy,hu⟩ := hu
  obtain ⟨z,w,hz,hw,hv⟩ := hv
  refine ⟨x*z,y*z+x*w,mul_ne_zero hx hz,?_,?_⟩
  · rw [natDegree_mul hx hz]
    exact natDegree_add_le _ _ |>.trans (max_le (natDegree_mul_le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  rw [map_mul,map_add,map_mul,map_mul,←hu,←hv]
  ring
theorem Short.sub (hu : Short u b) (hv : Short v b) : Short (u-v) b := by
  rw [sub_eq_add_neg]
  obtain ⟨d,w,hd,hw,hv⟩ := hv
  exact hu.add ⟨d,-w,hd,by rwa [natDegree_neg],by rw [mul_neg,hv,map_neg]⟩
theorem Short.poly {x : L[X]} (h : Short (ι x) b) : x.natDegree ≤ b := by
  obtain ⟨d,w,hd,hw,h⟩ := h
  rw [← map_mul] at h
  have he : d*x=w := IsFractionRing.injective L[X] F h
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  rw [←he,natDegree_mul hd hx] at hw
  omega
theorem decompose (z : F) : ∃ q : L[X], Short (z-ι q) 0 := by
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective L[X] z
  have hn := nonZeroDivisors.ne_zero hy
  have hv : ι y ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr hn
  refine ⟨x / y,y,x % y,hn,natDegree_le_of_degree_le ?_,?_⟩
  · rw [Nat.add_zero]
    exact (degree_mod_lt _ hn).le.trans degree_le_natDegree
  rw [mul_sub,mul_div_cancel₀ _ hv,← map_mul,←map_sub]
  exact congrArg ι (by rw [sub_eq_iff_eq_add,EuclideanDomain.mod_add_div])
variable {ι₀ : Type*}
structure Evaluations (L : Type*) [Field L] (ι₀ : Type*) where
  use : ι₀ → Poly4 L →ₐ[BaseField L] BaseField L
  root : ι₀ → L[X]
  nonzero : ∀ i, root i ≠ 0
def Evaluations.atP (a : Evaluations L ι₀) (i : ι₀) (p : U) : F :=
  a.use i p / ι (a.root i)
def Evaluations.vanish (a : Evaluations L ι₀) (p : U) : Prop :=
  ∀ i, ∃ q : L[X], a.atP i p = ι q
def Evaluations.ready (a : Evaluations L ι₀) (h : ℕ) (p : U) : Prop :=
  a.vanish p ∧ ∀ i, Short (a.atP i p) h
variable {a : Evaluations L ι₀} {p q : Poly4 L} {h : ℕ}
@[simp] theorem eval_sum (a : Evaluations L ι₀) (i : ι₀) (p q : U) :
    a.atP i (p+q) = a.atP i p + a.atP i q := by simp [Evaluations.atP,add_div]
@[simp] theorem eval_sub (a : Evaluations L ι₀) (i : ι₀) (p q : U) :
    a.atP i (p-q) = a.atP i p - a.atP i q := by simp [Evaluations.atP,sub_div]
@[simp] theorem eval_smul (a : Evaluations L ι₀) (i : ι₀) (p : U) (x : F) :
    a.atP i (x • p) = x * a.atP i p := by simp [Evaluations.atP,smul_eq_mul,mul_div_assoc]
theorem Evaluations.vanish.add (hp : a.vanish p) (hq : a.vanish q) : a.vanish (p+q) := by
  intro i
  obtain ⟨x,hx⟩ := hp i
  obtain ⟨y,hy⟩ := hq i
  exact ⟨x+y,by rw [eval_sum,hx,hy,map_add]⟩
theorem Evaluations.vanish.sub (hp : a.vanish p) (hq : a.vanish q) : a.vanish (p-q) := by
  intro i
  obtain ⟨x,hx⟩ := hp i
  obtain ⟨y,hy⟩ := hq i
  exact ⟨x-y,by rw [eval_sub,hx,hy,map_sub]⟩
theorem Evaluations.vanish.smul (hp : a.vanish p) (x : L[X]) : a.vanish (ι x • p) := by
  intro i
  obtain ⟨y,hy⟩ := hp i
  exact ⟨x*y,by rw [eval_smul,hy,map_mul]⟩
theorem vzero : a.vanish 0 := fun _ => ⟨0,by simp [Evaluations.atP]⟩
theorem szero : Short (0:F) h := ⟨1,0,one_ne_zero,by simp,by simp⟩
theorem shorten {S : Set U} (hS : ∀ x ∈ S, a.ready h x)
    (hp : p ∈ Submodule.span F S) :
    ∃ r ∈ Submodule.span F S, a.vanish r ∧ ∀ i, Short (a.atP i (p-r)) h := by
  suffices hh : ∀ c : F, ∃ r ∈ Submodule.span F S, a.vanish r ∧
      ∀ i, Short (a.atP i (c • p-r)) h from by simpa using hh 1
  induction hp using Submodule.span_induction with
  | mem x hx =>
    intro c
    obtain ⟨q,hq⟩ := decompose c
    refine ⟨ι q • x,Submodule.smul_mem _ _ (Submodule.subset_span hx),
      (hS x hx).1.smul q,fun i => ?_⟩
    rw [←sub_smul,eval_smul]
    simpa using hq.mul ((hS x hx).2 i)
  | zero =>
    intro c
    exact ⟨0,Submodule.zero_mem _,vzero,fun i => by simpa [Evaluations.atP] using
      (szero (L:=L) (h:=h))⟩
  | add x y _ _ hx hy =>
    intro c
    obtain ⟨p,hp,hp',hp''⟩ := hx c
    obtain ⟨q,hq,hq',hq''⟩ := hy c
    refine ⟨p+q,Submodule.add_mem _ hp hq,hp'.add hq',fun i => ?_⟩
    rw [smul_add,add_sub_add_comm,eval_sum]
    exact (hp'' i).add (hq'' i)
  | smul b x _ hx =>
    intro c
    rw [← mul_smul]
    exact hx (c*b)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : Poly4 L)
def pairs (v w : L[X] × L[X]) (s : ℕ) : Finset U :=
  (shiftedIndex s 0 0 0).image (shiftedGen v w s 0)
def powers (L : Type*) [Field L] (d : ℕ) : Set (Poly4 L) :=
  {u | ∃ i ≤ d, u = (MvPolynomial.X 0)^i}
theorem base_coeff (x : L[X]) (i : ℕ) :
    linFormY (1,-x) ^ i = (Y-MvPolynomial.C (ι x))^i := by
  simp [linFormY,sub_eq_add_neg]
theorem pairs_span {r t : L[X] × L[X]} (hd : r.1*t.2-r.2*t.1 ≠ 0) (s : ℕ) :
    Submodule.span F (pairs r t s : Set U) = Submodule.span F (powers L s) := by
  have he : (pairs ((1,0) : L[X] × L[X]) (0,1) s : Set U) = powers L s := by
    ext x
    rw [pairs,Finset.mem_coe,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,j,k,l⟩,hi,rfl⟩
      simp only [mem_shiftedIndex,Nat.sub_zero] at hi
      have : j = 0 := by omega
      have : k = 0 := by omega
      have : l = 0 := by omega
      subst j k l
      exact ⟨i,hi.1,by simp [shiftedGen,linFormY]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(i,0,0,0),by simp [mem_shiftedIndex,hi],by simp [shiftedGen,linFormY]⟩
  rw [←he,pairs,pairs,shiftedGen_span_eq_support4Cap_span hd (Nat.zero_le _)]
  exact (shiftedGen_span_eq_support4Cap_span (a:=((1,0) : L[X] × L[X]))
    (b:=(0,1)) (by simp) (Nat.zero_le s)).symm
theorem shift_in_span (x : L[X]) {i s : ℕ} (hi : i ≤ s) :
    (Y - MvPolynomial.C (ι x))^i ∈ Submodule.span F (powers L s) := by
  rw [← pairs_span (r:=(1,-x)) (t:=(0,1)) (by simp)]
  have he : shiftedGen (1,-x) (0,1) s 0 (i,0,0,0) = (Y-MvPolynomial.C (ι x))^i := by
    simp [shiftedGen,linFormY,sub_eq_add_neg]
  exact Submodule.subset_span (Finset.mem_image.mpr
    ⟨_,by simp [mem_shiftedIndex,hi],he⟩)
theorem poly_eval (a : Evaluations L ι₀) {p : U}
    (hp : ∀ i, ∃ y, a.use i p = ι (a.root i * y)) : a.vanish p := by
  intro i
  obtain ⟨y,hy⟩ := hp i
  have hn := (map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr (a.nonzero i)
  exact ⟨y,by simp [Evaluations.atP,hy,hn]⟩
theorem shift_vanish {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s j : ℕ} (hx : ∀ i, a.root i ∣ (f i-x)^s) (hj : s ≤ j) (c : L[X]) :
    a.vanish (ι c • ((Y-MvPolynomial.C (ι x))^j)) := by
  apply poly_eval
  intro i
  obtain ⟨w,hw⟩ := (hx i).trans (pow_dvd_pow (f i-x) hj)
  have he : a.use i (MvPolynomial.C (ι x)) = ι x := (a.use i).commutes _
  refine ⟨w*c,?_⟩
  rw [←mul_assoc,←hw,map_mul,map_pow,map_sub,map_smul,smul_eq_mul,map_pow,map_sub,ha,he,mul_comm]
theorem bin_shift {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s : ℕ} (hx : ∀ i, a.root i ∣ (f i-x)^s) (n : ℕ) :
    ∃ z ∈ Submodule.span F (powers L s), a.vanish (Y^n-z) := by
  let c : ℕ → L[X] := fun j => x^(n-j)*n.choose j
  let term : ℕ → U := fun j => ι (c j) • ((Y-MvPolynomial.C (ι x))^j)
  have he : Y^n = ∑ j ∈ Finset.range (n+1), term j := by
    conv => lhs; arg 1; rw [←sub_add_cancel Y (MvPolynomial.C (ι x))]
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [term,c,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_natCast,map_pow]
    ring
  rw [he]
  generalize Finset.range (n+1) = t
  induction t using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,by simpa using (vzero (a:=a))⟩
  | @insert j t hj ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    rw [Finset.sum_insert hj]
    by_cases hj : s ≤ j
    · exact ⟨z,hz,by rw [add_sub_assoc]; exact (shift_vanish ha hx hj (c j)).add hz'⟩
    · exact ⟨term j+z,Submodule.add_mem _ (Submodule.smul_mem _ _
        (shift_in_span x (le_of_not_ge hj))) hz,by rwa [add_sub_add_left_eq_sub]⟩
theorem correct {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s : ℕ} (hx : ∀ i, a.root i ∣ (f i-x)^s)
    {r t : L[X] × L[X]} (hd : r.1*t.2-r.2*t.1 ≠ 0)
    (hs : ∀ z ∈ pairs r t s, a.ready h z)
    (n : ℕ) (hn : ∀ i, Short (a.atP i (Y^n)) h) :
    ∃ z ∈ Submodule.span F (powers L s), a.ready h (Y^n-z) := by
  obtain ⟨z,hz,hz'⟩ := bin_shift ha hx n
  rw [←pairs_span hd] at hz
  obtain ⟨v,hv,hv',hv''⟩ := shorten (S:=(pairs r t s : Set U)) hs hz
  refine ⟨z-v,?_,?_,?_⟩
  · rw [←pairs_span hd]
    exact Submodule.sub_mem _ hz hv
  · convert hz'.add hv' using 1
    ring
  intro i
  rw [eval_sub]
  exact (hn i).sub (hv'' i)
theorem compressed_powers {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s m : ℕ} (hm : s ≤ m) (hx : ∀ i, a.root i ∣ (f i-x)^s)
    {r t : L[X] × L[X]} (hd : r.1*t.2-r.2*t.1 ≠ 0)
    (hs : ∀ z ∈ pairs r t s, a.ready h z)
    (hn : ∀ n ≤ m, ∀ i, Short (a.atP i (Y^n)) h) :
    ∃ B : Finset U, (∀ z ∈ B, a.ready h z) ∧
       Submodule.span F (B : Set U) = Submodule.span F (powers L m) := by
  let G := pairs r t s
  have he : Submodule.span F (G : Set U) = Submodule.span F (powers L s) := pairs_span hd _
  have aux (i : Fin (m+1)) := correct ha hx hd hs i.val (hn i.val (by omega))
  choose z hz hy using aux
  let H : Fin (m+1) → U := fun i => Y^i.val-z i
  let B := G ∪ Finset.univ.image H
  refine ⟨B,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact hs p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hy i
  apply le_antisymm
  · have hs' : Submodule.span F (powers L s) ≤ Submodule.span F (powers L m) := by
      apply Submodule.span_mono
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨i,hi.trans hm,rfl⟩
    apply Submodule.span_le.mpr
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · apply hs'
      rw [←he]
      exact Submodule.subset_span hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.val,by omega,rfl⟩) (hs' (hz i))
  have hs' : Submodule.span F (powers L s) ≤ Submodule.span F (B : Set U) := by
    rw [←he]
    exact Submodule.span_mono fun p hp => Finset.mem_union_left _ hp
  apply Submodule.span_le.mpr
  rintro p ⟨i,hi,rfl⟩
  let j : Fin (m+1) := ⟨i,by omega⟩
  have hj : H j ∈ Submodule.span F (B : Set U) := Submodule.subset_span
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  exact (sub_add_cancel (Y^i) (z j)) ▸ (Submodule.add_mem _ hj (hs' (hz j)) :
    Y^i-z j+z j ∈ Submodule.span F (B : Set U))
def tailset (L : Type*) [Field L] (t u w : ℕ) : Finset (Poly4 L) :=
  (shiftedIndex t t u w).image (shiftedGen (1,0) (0,1) t t)
theorem span_mul {S : Set U} (N : Submodule F U) (x : U)
    (hx : ∀ q ∈ S, q*x ∈ N) (p : U) (hp : p ∈ Submodule.span F S) : p*x ∈ N := by
  induction hp using Submodule.span_induction with
  | mem q hq => exact hx _ hq
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact N.add_mem hy hz
  | smul c y _ hy => rw [smul_mul_assoc]; exact N.smul_mem c hy
theorem product_span {d t u w : ℕ} (htd : t ≤ d)
    {B : Finset U} (hB : Submodule.span F (B : Set U) = Submodule.span F (powers L (d-t))) :
    Submodule.span F (Finset.image₂ (· * ·) B (tailset L t u w) : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0) := by
  rw [←shiftedGen_span_eq_support4Cap_span (a:=((1,0) : L[X] × L[X]))
    (b:=(0,1)) (by simp) htd]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · intro p hp
    obtain ⟨z,hz,b,hb,rfl⟩ := Finset.mem_image₂.mp hp
    obtain ⟨⟨a,r,j,l⟩,ha,rfl⟩ := Finset.mem_image.mp hb
    simp only [mem_shiftedIndex] at ha
    have h : a = 0 := by omega
    subst a
    have hz' : z ∈ Submodule.span F (powers L (d-t)) := hB ▸ Submodule.subset_span hz
    refine span_mul _ _ ?_ _ hz'
    rintro q ⟨i,hi,rfl⟩
    exact Submodule.subset_span (Finset.mem_image.mpr
      ⟨(i,r,j,l),mem_shiftedIndex.mpr ⟨hi,ha.2⟩,by simp [shiftedGen,linFormY,mul_assoc]⟩)
  intro p hp
  obtain ⟨⟨i,r,j,l⟩,hi,rfl⟩ := Finset.mem_image.mp hp
  have hc := mem_shiftedIndex.mp hi
  have hi' : Y^i ∈ Submodule.span F (B : Set U) := by
    rw [hB]
    exact Submodule.subset_span ⟨i,hc.1,rfl⟩
  let v : U := shiftedGen (1,0) (0,1) t t (0,r,j,l)
  have hv : v ∈ tailset L t u w := Finset.mem_image.mpr
    ⟨(0,r,j,l),mem_shiftedIndex.mpr ⟨Nat.zero_le _,hc.2⟩,rfl⟩
  rw [show shiftedGen ((1,0) : L[X] × L[X]) (0,1) d t (i,r,j,l) = Y^i * v by
    simp [v,shiftedGen,linFormY,mul_assoc]]
  exact span_mul _ _ (fun q hq => Submodule.subset_span
    (Finset.mem_image₂.mpr ⟨q,hq,v,hv,rfl⟩)) _ hi'
theorem ready_of_eval {p : U} (a : Evaluations L ι₀)
    (hp : ∀ i, ∃ y : L[X], a.use i p = ι (a.root i * y) ∧ y.natDegree ≤ h) :
    a.ready h p := by
  refine ⟨poly_eval a fun i => ?_,fun i => ?_⟩
  · obtain ⟨y,hy,_⟩ := hp i
    exact ⟨y,hy⟩
  obtain ⟨y,hy,hd⟩ := hp i
  exact ⟨a.root i,a.root i*y,a.nonzero i,natDegree_mul_le.trans (Nat.add_le_add_left hd _),by
    simp [Evaluations.atP,hy,(map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr
      (a.nonzero i)]⟩
theorem Evaluations.ready.unwrap (hp : a.ready h p) (i : ι₀) :
    ∃ y : L[X], a.use i p = ι (a.root i * y) ∧ y.natDegree ≤ h := by
  obtain ⟨y,hy⟩ := hp.1 i
  refine ⟨y,?_,Short.poly (hy ▸ hp.2 i)⟩
  rw [map_mul,mul_comm]
  exact (div_eq_iff ((map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr
    (a.nonzero i))).mp hy
def jet (f : L[X]) (z : F) : U →ₐ[F] F :=
  MvPolynomial.aeval ![ι f,ι f.derivative,ι (hasseDeriv 2 f),z]
theorem tail_jet {t u w k : ℕ} (p : U) (hp : p ∈ tailset L t u w)
    (f : L[X]) (hf : f.natDegree ≤ k) (z : F) :
    ∃ q : L[X], jet f z p = ι q ∧ q.natDegree ≤ k*t := by
  obtain ⟨⟨a,r,j,l⟩,ha,rfl⟩ := Finset.mem_image.mp hp
  simp only [mem_shiftedIndex] at ha
  have h : a = 0 := by omega
  subst a
  refine ⟨f^r * f.derivative^j * (hasseDeriv 2 f)^l,?_,?_⟩
  · exact (shiftedGen_aeval_jet (1,0) (0,1) t t (0,r,j,l) f z).trans (by simp)
  have hj : f.derivative.natDegree ≤ k := by have := natDegree_derivative_le f; omega
  have hl : (hasseDeriv 2 f).natDegree ≤ k := by have := hasseDeriv2_natDegree_le f; omega
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add_right natDegree_mul_le _).trans
  rw [natDegree_pow,natDegree_pow,natDegree_pow]
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left r hf) (Nat.mul_le_mul_left j hj))
     (Nat.mul_le_mul_left l hl)).trans
  rw [←add_mul,←add_mul,mul_comm]
  exact Nat.mul_le_mul_left k ha.2.1
variable {n k T : ℕ} {node word : Fin n → L}
theorem compressed {s d t u w : ℕ} (hnode : Function.Injective node)
    (B : PopovBasis k node word) (hge : T ≤ rowWt k B.a)
    (htd : t ≤ d) (hs : s ≤ d-t) (hks : (d-t)*k ≤ s*(T+(n+k-2*T))) :
    ∃ M : Finset U, (Submodule.span F (M : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0)) ∧
      ∀ {S : Finset (Fin n)}, T ≤ S.card → ∀ {f : L[X]}, f.natDegree ≤ k →
      (∀ i ∈ S, f.eval (node i) = word i) → ∀ (z : F) (p : U), p ∈ M →
        ∃ q : L[X], jet f z p = ι (subVanishPoly node S ^ s * q) ∧
          q.natDegree ≤ (n+k-2*T)*s+k*t := by
  let I := {v : Finset (Fin n) × L[X] × F // T ≤ v.1.card ∧ v.2.1.natDegree ≤ k ∧
    ∀ i ∈ v.1, v.2.1.eval (node i) = word i}
  let a : Evaluations L I :=
    ⟨fun i => jet i.val.2.1 i.val.2.2,fun i => subVanishPoly node i.val.1 ^ s,
      fun i => pow_ne_zero _ (subVanishPoly_ne_zero _ _)⟩
  let f : I → L[X] := fun i => i.val.2.1
  have ha (i : I) : a.use i Y = ι (f i) := by simp [a,jet,f]
  have hx (i : I) : a.root i ∣ (f i-B.W)^s := by
    refine pow_dvd_pow_of_dvd (subVanishPoly_dvd_of_eval_eq_zero hnode ?_) s
    intro j hj
    rw [Polynomial.eval_sub,B.W_eval,show (f i).eval (node j) = word j from i.property.2.2 j hj,sub_self]
  have hb (p : U) (hp : p ∈ pairs B.a B.b s) : a.ready ((n+k-2*T)*s) p := by
    apply ready_of_eval
    intro v
    obtain ⟨⟨i,r,j,l⟩,hi,rfl⟩ := Finset.mem_image.mp hp
    have hc := mem_shiftedIndex.mp hi
    obtain ⟨q,hq,hq'⟩ := B.branchB_shifted_term_factor hnode hge v.property.1
      v.property.2.1 v.property.2.2 (d:=s) (t:=0) hc.1 hc.2.1
    refine ⟨q,?_,by simpa using hq'⟩
    exact (shiftedGen_aeval_jet B.a B.b s 0 (i,r,j,l) (f v) v.val.2.2).trans (congrArg ι hq)
  have hn (j : ℕ) (hj : j ≤ d-t) (i : I) : Short (a.atP i (Y^j)) ((n+k-2*T)*s) := by
    refine ⟨a.root i,(f i)^j,a.nonzero i,?_,?_⟩
    · change _ ≤ (subVanishPoly node i.val.1 ^ s).natDegree + _
      rw [natDegree_pow,natDegree_pow,subVanishPoly_natDegree]
      apply (Nat.mul_le_mul hj i.property.2.1).trans
      apply hks.trans
      rw [mul_add,mul_comm s (n+k-2*T)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ i.property.1) _
    rw [Evaluations.atP,map_pow (a.use i),ha,map_pow ι (f i),mul_comm]
    exact div_mul_cancel₀ _ ((map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr (a.nonzero i))
  obtain ⟨G,hG,hG'⟩ := compressed_powers ha hs hx B.det_ne_zero hb hn
  refine ⟨Finset.image₂ (· * ·) G (tailset L t u w),product_span htd hG',?_⟩
  intro S hS g hg hm z p hp
  obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_image₂.mp hp
  let i : I := ⟨(S,g,z),hS,hg,hm⟩
  obtain ⟨x,hx,hx'⟩ := (hG _ hb).unwrap i
  obtain ⟨y,hy,hy'⟩ := tail_jet c hc g hg z
  refine ⟨x*y,?_,natDegree_mul_le.trans (Nat.add_le_add hx' hy')⟩
  rw [map_mul,hy,←mul_assoc,map_mul]
  exact congrArg (· * ι y) hx
end Koala7014.ShiftedBasis.RevisedCompression
end
end
section
set_option Elab.async false
set_option linter.all false
/-!
Interpolation using a set of decoders of minimum total overlap.
For m+1 selected decoders, Cauchy–Schwarz bounds the sum of pairwise
overlaps from below. Exchanging a selected decoder with any outside
decoder cannot decrease that sum. This forces a large common divisor
in the evaluations of the Lagrange basis at every outside decoder.
On the selected decoders the evaluations have only one nonzero entry.
In either case dividing by the common factor leaves a short family.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Koala7014.ShiftedBasis.RevisedCompression
open Polynomial Finset
open scoped Polynomial Classical
variable{L α:Type*} [Field L]
local notation "F" => BaseField L
local notation "U" => Poly4 L
local notation "ι" => algebraMap L[X] (BaseField L)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : Poly4 L)
abbrev Bucket:=Finset (Fin 262144)
def shared(A:α→Bucket)(x y:α):=(A x ∩ A y).card
def load(A:α→Bucket)(s:Finset α)(x:α):= ∑y∈s,shared A x y
def energy(A:α→Bucket)(s:Finset α):= ∑x∈s,load A s x
variable{A:α→Bucket}{s Γ:Finset α}{x:α}{m:ℕ}
theorem shared_comm(A:α→Bucket)(x y:α):shared A x y=shared A y x:=by
 rw[shared,shared,inter_comm]
theorem energy_insert(hx:x∉s)(h:(A x).card=178295):
  energy A (insert x s)=178295+2*load A s x+energy A s:=by
 unfold energy load
 rw[sum_insert hx,sum_insert hx]
 have hs:shared A x x=178295:=by simp[shared,h]
 simp_rw [sum_insert hx]
 rw[sum_add_distrib,hs]
 have hsym: ∑y∈s,shared A y x= ∑y∈s,shared A x y:=
  sum_congr rfl fun y _=>shared_comm A y x
 rw[hsym]
 ring
theorem energy_lower(h:∀i∈s,(A i).card=178295):
  s.card*(s.card*121265)≤energy A s:=by
 let f (i:α) (j:Fin 262144):=if j∈A i then (1:ℕ) else 0
 let g (j:Fin 262144):= ∑i∈s,f i j
 have ha: ∑j,g j=s.card*178295:=by
  unfold g
  rw[sum_comm]
  have he (i) (hi:i∈s): ∑j,f i j=178295:=by simp[f,h i hi]
  rw[sum_congr rfl he,sum_const,smul_eq_mul]
 have hb: ∑j,g j^2=energy A s:=by
  simp only[sq,g,sum_mul,mul_sum]
  rw[sum_comm]
  refine sum_congr rfl fun i hi=> ?_
  rw[sum_comm]
  refine sum_congr rfl fun l hl=> ?_
  have he (j):f l j*f i j=if j∈A i ∩ A l then 1 else 0:=by
   by_cases hj:j∈A i<;>simp[f,hj]
  rw[sum_congr rfl (fun j _=>he j),sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter]
  rfl
 have hc:=sum_mul_sq_le_sq_mul_sq univ (fun _:Fin 262144=>(1:ℕ)) g
 simp only[one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin,ha,hb] at hc
 apply le_of_mul_le_mul_left _ (show(0:ℕ)<262144 by decide)
 nlinarith only[hc,sq_nonneg s.card]
/-- At minimum energy no exchange reduces the overlap. -/
theorem balanced_family(A:α→Bucket)(h:∀i∈Γ,(A i).card=178295)
  (hs:m+1≤Γ.card):
  ∃s⊆Γ,s.card=m+1∧ ∀z∈Γ,z∉s →
   s.card*121265≤83849+load A s z:=by
 obtain⟨s,hs,hmin⟩:=exists_min_image _ (energy A) (powersetCard_nonempty.mpr hs)
 obtain⟨hsub,hc⟩:=mem_powersetCard.mp hs
 refine⟨s,hsub,hc,fun z hz hzs=> ?_⟩
 have hle (i) (hi:i∈s):load A s i≤83849+load A s z:=by
  have hn:z∉s.erase i:=fun e=>hzs (mem_of_mem_erase e)
  have h₀:=hmin (insert z (s.erase i)) (mem_powersetCard.mpr
   ⟨insert_subset hz ((erase_subset i s).trans hsub),by
    rw[card_insert_of_notMem hn,card_erase_of_mem hi,hc];omega⟩)
  have h₁:=energy_insert (s:=s.erase i) (notMem_erase i s) (h i (hsub hi))
  rw[insert_erase hi] at h₁
  rw[h₁,energy_insert hn (h z hz)] at h₀
  have e (x):load A (s.erase i) x+shared A x i=load A s x:=
   sum_erase_add _ _ hi
  have e':shared A i i=178295:=by simp[shared,h i (hsub hi)]
  have hj:(A z ∪ A i).card≤262144:=by
   simpa only[Fintype.card_fin] using card_le_univ (A z ∪ A i)
  have hk:=card_union_add_card_inter (A z) (A i)
  rw[h z hz,h i (hsub hi)] at hk
  change (A z ∪ A i).card+shared A z i=_ at hk
  have:=e i
  have:=e z
  omega
 have ht:=(energy_lower (A:=A) fun i hi=>h i (hsub hi)).trans
  (sum_le_card_nsmul s _ _ hle)
 rw[smul_eq_mul] at ht
 exact le_of_mul_le_mul_left ht (by omega)
def cardPoly(v:α→F)(s:Finset α)(i:α):U:=
 ∏j∈s.erase i,(Y-MvPolynomial.C (v j))
theorem cardPoly_mem(v:α→F)(s:Finset α):
  (∏j∈s,(Y-MvPolynomial.C (v j)))∈Submodule.span F (powers L s.card):=by
 induction s using Finset.induction_on with
 | empty=>exact Submodule.subset_span ⟨0,by simp,by simp⟩
 | @insert i t hi ih=>
  rw[prod_insert hi,card_insert_of_notMem hi]
  let V:=Submodule.span F (powers L (t.card+1))
  have step {p:U} (hp:p∈Submodule.span F (powers L t.card)):
    (Y-MvPolynomial.C (v i))*p∈V:=by
   induction hp using Submodule.span_induction with
   | mem p hp=>
    obtain⟨j,hj,rfl⟩:=hp
    rw[sub_mul,←pow_succ',←MvPolynomial.smul_eq_C_mul]
    exact V.sub_mem (Submodule.subset_span ⟨j+1,by omega,rfl⟩)
     (V.smul_mem _ (Submodule.subset_span ⟨j,by omega,rfl⟩))
   | zero=>simp
   | add x y _ _ hx hy=>rw[mul_add];exact V.add_mem hx hy
   | smul a x _ hx=>rw[mul_smul_comm];exact V.smul_mem a hx
  exact step ih
theorem cards_span{v:α→F}(hv:Set.InjOn v s)(hc:s.card=m+1):
  Submodule.span F (s.image (cardPoly v s):Set U)=Submodule.span F (powers L m):=by
 refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
 · intro p hp
   obtain⟨i,hi,rfl⟩:=mem_image.mp hp
   simpa[cardPoly,card_erase_of_mem hi,hc] using cardPoly_mem v (s.erase i)
 rintro p ⟨i,hi,rfl⟩
 have hd:(Polynomial.X^i:Polynomial F).degree<(s.card:WithBot ℕ):=by
  rw[degree_X_pow,hc]
  exact_mod_cast (show i<m+1 by omega)
 let φ:Polynomial F →ₐ[F] U:=Polynomial.aeval Y
 have hv':(Y:U)^i=φ (Polynomial.X^i):=by simp[φ]
 rw[hv',Lagrange.eq_interpolate hv hd,Lagrange.interpolate_apply,map_sum]
 apply Submodule.sum_mem
 intro j hj
 rw[map_mul,Lagrange.basis,map_prod]
 simp only[Lagrange.basisDivisor,map_mul,map_sub,prod_mul_distrib]
 rw[←mul_assoc]
 simp only[φ,Polynomial.aeval_C,Polynomial.aeval_X,MvPolynomial.algebraMap_eq]
 rw[←map_prod,←map_mul,←MvPolynomial.smul_eq_C_mul]
 exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem (cardPoly v s) hj))
variable{k:ℕ}
theorem clear_common{D W:L[X]}(hd:D≠0)(hw:W≠0)(h:D.natDegree=178295)
  (hh:(m+1)*121265≤83849+W.natDegree):
  ∃g:L[X], ∀p:L[X],W∣D*p→p.natDegree≤ m*k →
   ∃q,p=g*q∧q.natDegree≤(k-121265)*m+140879:=by
 let c:=GCDMonoid.gcd W D
 obtain⟨g,hg⟩:c∣W:=gcd_dvd_left W D
 have hn:c≠0:=left_ne_zero_of_mul (hg ▸ hw)
 have hn':g≠0:=right_ne_zero_of_mul (hg ▸ hw)
 have hcg:W.natDegree=c.natDegree+g.natDegree:=by rw[hg,natDegree_mul hn hn']
 have hc:c.natDegree≤178295:=(natDegree_le_of_dvd (gcd_dvd_right W D) hd).trans h.le
 refine⟨g,fun p hp he=> ?_⟩
 have hq:W∣c*p:=dvd_gcd_mul_iff_dvd_mul.mpr hp
 rw[hg] at hq
 obtain⟨q,hq⟩:=(mul_dvd_mul_iff_left hn).mp hq
 refine⟨q,hq,?_⟩
 by_cases hq':q=0
 · simp[hq']
 rw[hq,natDegree_mul hn' hq'] at he
 have hr:m*k≤(k-121265)*m+121265*m:=by
  rw[←add_mul,mul_comm m]
  exact Nat.mul_le_mul_right m (by omega)
 clear * - hh hcg hc he hr; omega
theorem jet_card(v:α→ L[X])(i:α)(s:Finset α)(f:L[X])(z:F):
  jet f z (cardPoly (fun i=>ι (v i)) s i)=ι (∏j∈s.erase i,(f-v j)):=by
 simp[jet,cardPoly]
theorem point_factor(v:α→ L[X]){i:α}(hi:i∈s)(z:F):
  ∃g:L[X], ∀j∈s, ∃q:L[X],
   jet (v i) z (cardPoly (fun i=>ι (v i)) s j)=ι (g*q)∧q.natDegree≤0:=by
 refine⟨∏l∈s.erase i,(v i-v l),fun j hj=> ?_⟩
 rw[jet_card]
 by_cases h:i=j
 · subst j
   exact⟨1,by simp⟩
 refine⟨0,?_,by simp⟩
 rw[prod_eq_zero (mem_erase.mpr ⟨h,hi⟩) (sub_self _),mul_zero]
variable{v:α→ L[X]}{node word:Fin 262144→ L}
theorem shared_factor(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178295)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (hs:s⊆Γ)(hc:s.card=m+1){i:α}(hi:i∈Γ)
  (hu:s.card*121265≤83849+load A s i)(z:F):
  ∃g:L[X], ∀j∈s, ∃q:L[X],
   jet (v i) z (cardPoly (fun i=>ι (v i)) s j)=ι (g*q) ∧
    q.natDegree≤(k-121265)*m+140879:=by
 let D:=subVanishPoly node (A i)
 let f (j:α):=subVanishPoly node (A i ∩ A j)
 let W:= ∏j∈s,f j
 have hf (j:α) (_:j∈s):f j≠0:=subVanishPoly_ne_zero _ _
 have dw:W.natDegree=load A s i:=by
  unfold W
  rw[natDegree_prod s f hf]
  simp only[f,subVanishPoly_natDegree,load,shared]
 have dd:D.natDegree=178295:=by simp only[D,subVanishPoly_natDegree,hA i hi]
 obtain⟨g,hg⟩:=clear_common (k:=k) (m:=m) (show D≠0 from subVanishPoly_ne_zero _ _)
  (show W≠0 from prod_ne_zero_iff.mpr hf) dd (by rwa[dw,←hc])
 have hd (j) (hj:j∈s):f j∣v i-v j:=by
  refine subVanishPoly_dvd_of_eval_eq_zero hn fun l hl=> ?_
  rw[Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
 refine⟨g,fun j hj=> ?_⟩
 have hvg:f j∣D:=by
  unfold f D subVanishPoly
  exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
 have hw:W∣D * ∏l∈s.erase j,(v i-v l):=by
  unfold W
  rw[←mul_prod_erase s f hj]
  exact mul_dvd_mul hvg (prod_dvd_prod_of_dvd _ _ fun l hl=>hd l (mem_of_mem_erase hl))
 have hl:(∏l∈s.erase j,(v i-v l)).natDegree≤ m*k:=by
  apply(natDegree_prod_le _ _).trans
  have hu:=sum_le_card_nsmul (s.erase j) (fun l=>(v i-v l).natDegree) k
   (fun l hl=>natDegree_sub_le _ _ |>.trans
    (max_le (hk i hi) (hk l (hs (mem_of_mem_erase hl)))))
  rwa[card_erase_of_mem hj,hc,smul_eq_mul,Nat.add_sub_cancel] at hu
 obtain⟨q,hq,hq'⟩:=hg _ hw hl
 exact⟨q,by rw[jet_card,hq],hq'⟩
/-- Each basis element omits one of the selected polynomials. On an outside
label all products share the overlap factors, up to one copy of its locator.
At a selected label only one of the products can be nonzero. -/
theorem balanced_powers(m:ℕ)(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178295)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U)=Submodule.span F (powers L m)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121265)*m+140879:=by
 have ht:=IsFractionRing.injective L[X] F
 by_cases h:m+1≤Γ.card
 · obtain⟨s,hs,hc,hgood⟩:=balanced_family A hA h
   have hin:Set.InjOn (fun i=>ι (v i)) s:=
    fun i hi j hj hij=>hv (hs hi) (hs hj) (ht hij)
   refine⟨_,cards_span hin hc,fun i hi z=> ?_⟩
   by_cases hi':i∈s
   · obtain⟨g,hg⟩:=point_factor v hi' z
     refine⟨g,fun p hp=> ?_⟩
     obtain⟨j,hj,rfl⟩:=mem_image.mp hp
     obtain⟨q,hq,hl⟩:=hg j hj
     exact⟨q,hq,le_trans hl (Nat.zero_le _)⟩
   obtain⟨g,hg⟩:=shared_factor hn hA he hk hs hc hi (hgood i hi hi') z
   refine⟨g,fun p hp=> ?_⟩
   obtain⟨j,hj,rfl⟩:=mem_image.mp hp
   exact hg j hj
 obtain⟨s,hs,hc⟩:=Infinite.exists_superset_card_eq (Γ.image v) (m+1)
  (card_image_le.trans (by omega))
 have hin:Set.InjOn (fun x:L[X]=>ι x) s:=ht.injOn
 refine⟨_,cards_span hin hc,fun i hi z=> ?_⟩
 obtain⟨g,hg⟩:=point_factor (fun x:L[X]=>x) (hs (mem_image_of_mem v hi)) z
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨j,hj,rfl⟩:=mem_image.mp hp
 obtain⟨q,hq,hl⟩:=hg j hj
 exact⟨q,hq,le_trans hl (Nat.zero_le _)⟩
theorem balanced_unary{d t u w:ℕ}(htd:t≤d)
  (hn:Function.Injective node)(hA:∀i∈Γ,178295≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' Support4Cap d t u w 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121265)*(d-t)+140879+k*t:=by
 choose! A' hs hc using fun i hi=>exists_subset_card_eq (hA i hi)
 obtain⟨B,hB,huse⟩:=balanced_powers (d-t) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 refine⟨_,product_span (u:=u) (w:=w) htd hB,fun i hi z=> ?_⟩
 obtain⟨g,hg⟩:=huse i hi z
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
 obtain⟨q,hq,h₀⟩:=hg a ha
 obtain⟨r,hr,h₁⟩:=tail_jet _ hb _ (hk i hi) z
 refine⟨q*r,?_,natDegree_mul_le.trans (Nat.add_le_add h₀ h₁)⟩
 rw[map_mul,hq,hr,←map_mul,mul_assoc]
end Koala7014.ShiftedBasis.RevisedCompression
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000
noncomputable section
namespace Koala7014.ShiftedBasis.RevisedCompression
open Polynomial Finset
open scoped Polynomial Classical
variable{L α:Type*} [Field L]
local notation "F" => BaseField L
local notation "U" => Poly4 L
local notation "ι" => algebraMap L[X] (BaseField L)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : Poly4 L)
section LiftTail
variable{Γ:Finset α}{v:α→ L[X]}{k:ℕ}
private theorem binary_tail_spec{t u w:ℕ}{p:U}:
  p∈tailset L t u w↔ ∃a b c:ℕ,a+b+c≤t∧b+2*c≤w∧c≤u ∧
   p=Y^a*MvPolynomial.X 1^b*MvPolynomial.X 2^c:=by
 constructor
 · intro hp
   obtain⟨⟨i,a,b,c⟩,hi,rfl⟩:=Finset.mem_image.mp hp
   obtain⟨hi,hd,hw,hc⟩:=mem_shiftedIndex.mp hi
   change i≤t-t at hi
   have:i=0:=by omega
   subst i
   exact⟨a,b,c,hd,hw,hc,by simp[shiftedGen]⟩
 rintro ⟨a,b,c,hd,hw,hc,rfl⟩
 exact Finset.mem_image.mpr ⟨(0,a,b,c),mem_shiftedIndex.mpr
  ⟨Nat.zero_le _,hd,hw,hc⟩,by simp[shiftedGen]⟩
private theorem binary_tail_split{t u w:ℕ}{p:U}:
  p∈tailset L t u w↔ ∃r∈Finset.range (w+1),
   ∃q∈tailset L (t-u) 0 r, ∃h∈tailset L (min t u) u (w-r),q*h=p:=by
 constructor
 · intro hp
   obtain⟨a,b,c,hd,hw,hc,rfl⟩:=binary_tail_spec.mp hp
   let j:=min b (t-u)
   let i:=min a (t-u-j)
   have hj:j≤b:=min_le_left _ _
   have hi:i≤a:=min_le_left _ _
   have hs:i+j≤t-u:=by unfold i j;clear * -; omega
   have hr:(a-i)+(b-j)+c≤ min t u:=by unfold i j;clear * - hd hc hj hs; omega
   refine⟨j,Finset.mem_range.mpr (by omega),
    _,binary_tail_spec.mpr ⟨i,j,0,by omega,by omega,le_rfl,rfl⟩,
    _,binary_tail_spec.mpr ⟨a-i,b-j,c,hr,by omega,hc,rfl⟩,?_⟩
   conv_rhs=>rw[←Nat.add_sub_of_le hi,←Nat.add_sub_of_le hj]
   simp only[pow_add,pow_zero]
   ring
 rintro ⟨r,hr,q,hq,h,hh,rfl⟩
 obtain⟨a,b,c,hd,hw,hc,rfl⟩:=binary_tail_spec.mp hq
 obtain⟨e,f,g,hD,hW,hg,rfl⟩:=binary_tail_spec.mp hh
 have:=Finset.mem_range.mp hr
 exact binary_tail_spec.mpr ⟨a+e,b+f,c+g,by clear * - hd hc hD this; omega,by omega,by omega,by
  simp only[pow_add];ring⟩
theorem lift_binary{t u w R:ℕ}{B:ℕ→Finset U}
  (hB:∀r:ℕ,Submodule.span F (B r:Set U) =
   Submodule.span F (tailset L (t-u) 0 r:Set U))
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (huse:∀i∈Γ, ∀z:F, ∃g:L[X], ∀r:ℕ, ∀p∈B r, ∃q:L[X],
   jet (v i) z p=ι (g*q)∧q.natDegree≤R):
  ∃E:Finset U,Submodule.span F (E:Set U) =
   Submodule.span F (tailset L t u w:Set U) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈E, ∃q:L[X],
    jet (v i) z p=ι (g*q)∧q.natDegree≤R+k*min t u:=by
 let E:=(Finset.range (w+1)).biUnion fun r=>
  Finset.image₂ (· * ·) (B r) (tailset L (min t u) u (w-r))
 refine⟨E,?_,?_⟩
 · apply le_antisymm<;>apply Submodule.span_le.mpr
   · intro p hp
     obtain⟨r,hr,hm⟩:=Finset.mem_biUnion.mp hp
     obtain⟨q,hq,h,hh,rfl⟩:=Finset.mem_image₂.mp hm
     have hq':q∈Submodule.span F (tailset L (t-u) 0 r:Set U):=by
      rw[←hB r]
      exact Submodule.subset_span hq
     refine span_mul _ _ ?_ _ hq'
     exact fun z hz=>Submodule.subset_span
      (binary_tail_split.mpr ⟨r,hr,z,hz,h,hh,rfl⟩)
   intro p hp
   obtain⟨r,hr,q,hq,h,hh,rfl⟩:=binary_tail_split.mp hp
   have hq':q∈Submodule.span F (B r:Set U):=by
    rw[hB r]
    exact Submodule.subset_span hq
   refine span_mul _ _ ?_ _ hq'
   exact fun z hz=>Submodule.subset_span (Finset.mem_biUnion.mpr
    ⟨r,hr,Finset.mem_image₂.mpr ⟨z,hz,h,hh,rfl⟩⟩)
 intro i hi z
 obtain⟨g,hg⟩:=huse i hi z
 refine⟨g,?_⟩
 intro p hp
 obtain⟨r,_,hm⟩:=Finset.mem_biUnion.mp hp
 obtain⟨q,hq,h,hh,rfl⟩:=Finset.mem_image₂.mp hm
 obtain⟨a,ha,hd⟩:=hg r q hq
 obtain⟨b,hb,hD⟩:=tail_jet _ hh _ (hk i hi) z
 refine⟨a*b,?_,natDegree_mul_le.trans (Nat.add_le_add hd hD)⟩
 rw[map_mul,ha,hb,←map_mul,mul_assoc]
end LiftTail
section TwoRows
local notation "Z" => (MvPolynomial.X (1:Fin 4) : Poly4 L)
variable{β:Type*}{P v:β→ L[X]}{m r k:ℕ}
variable{s B T:Finset β}{i j:β}
def overlapVal(p a f:L[X])(b:Bool):L[X]:=
 if b then p*(f-a).derivative-p.derivative*(f-a) else p*(f-a)
def overlapRow(p a:L[X])(b:Bool):U:=
 if b then MvPolynomial.C (ι p)*(Z-MvPolynomial.C (ι a.derivative)) -
  MvPolynomial.C (ι p.derivative)*(Y-MvPolynomial.C (ι a))
 else MvPolynomial.C (ι p)*(Y-MvPolynomial.C (ι a))
def rowProd(P v:β→ L[X])(B T:Finset β):U:=
 ∏j∈B,overlapRow (P j) (v j) (decide (j∈T))
def valProd(P v:β→ L[X])(B T:Finset β)(f:L[X]):L[X]:=
 ∏j∈B,overlapVal (P j) (v j) f (decide (j∈T))
theorem jet_overlapRow(p a f:L[X])(z:F)(b:Bool):
  jet f z (overlapRow p a b)=ι (overlapVal p a f b):=by
 cases b<;>simp[jet,overlapRow,overlapVal]
theorem jet_rowProd(P v:β→ L[X])(B T:Finset β)(f:L[X])(z:F):
  jet f z (rowProd P v B T)=ι (valProd P v B T f):=by
 simp only[rowProd,valProd,map_prod,jet_overlapRow]
theorem overlap_dvd{p a f D:L[X]}(hp:D∣p)(hf:D∣f-a)(b:Bool):
  D^2∣overlapVal p a f b:=by
 obtain⟨p,rfl⟩:=hp
 obtain⟨q,hq⟩:=hf
 cases b
 · exact⟨p*q,by simp[overlapVal,hq];ring⟩
 exact⟨p*q.derivative-p.derivative*q,by simp[overlapVal,hq,derivative_mul];ring⟩
theorem overlap_height{p a f:L[X]}(hp:p.natDegree≤178295)
  (ha:a.natDegree≤k)(hf:f.natDegree≤k)(b:Bool):
  (overlapVal p a f b).natDegree≤k+178295:=by
 have h:=(natDegree_sub_le f a).trans (max_le hf ha)
 have hh:=natDegree_derivative_le (f-a)
 have hh':=natDegree_derivative_le p
 unfold overlapVal
 split
 · exact(natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (by clear * - hp hf h hh; omega)) (natDegree_mul_le.trans (by omega)))
 exact natDegree_mul_le.trans (by omega)
theorem overlap_self(p a:L[X])(b:Bool):overlapVal p a a b=0:=by
 simp[overlapVal]
theorem valProd_self(P v:β→ L[X])(B T:Finset β){a:β}(ha:a∈B):
  valProd P v B T (v a)=0:=prod_eq_zero ha (overlap_self _ _ _)
theorem valProd_edge(P v:β→ L[X])(B T:Finset β)(f:L[X])
  {j:β}(hj:j∈B)(hj':j∈T):
  overlapVal (P j) (v j) f false*valProd P v B T f =
   overlapVal (P j) (v j) f true*valProd P v B (T.erase j) f:=by
 have h:(∏a∈B.erase j,overlapVal (P a) (v a) f (decide (a∈T))) =
   ∏a∈B.erase j,overlapVal (P a) (v a) f (decide (a∈T.erase j)):=by
  apply prod_congr rfl
  intro a ha
  simp[(mem_erase.mp ha).1]
 unfold valProd
 rw[←mul_prod_erase _ _ hj, ←mul_prod_erase B
  (fun a=>overlapVal (P a) (v a) f (decide (a∈T.erase j))) hj,h]
 simp[hj',mul_left_comm]
theorem overlap_nonzero(hp:∀j∈s,P j≠0)(hv:Set.InjOn v (s:Set β))
  (hi:i∈s)(hj:j∈s.erase i):
  overlapVal (P j) (v j) (v i) false≠0:=by
 exact mul_ne_zero (hp j (mem_of_mem_erase hj))
  (sub_ne_zero.mpr (fun h=>(mem_erase.mp hj).1 (hv (mem_of_mem_erase hj) hi h.symm)))
theorem rowProd_insert_left(P v:β→ L[X])(hj:j∉B)(ht:T⊆B):
  rowProd P v (insert j B) T= overlapRow (P j) (v j) false*rowProd P v B T:=by
 have hn:j∉T:=fun h=>hj (ht h)
 simp[rowProd,prod_insert hj,hn]
theorem rowProd_insert_right(P v:β→ L[X])(hj:j∉B)(ht:j∉T):
  rowProd P v (insert j B) (insert j T) =
   overlapRow (P j) (v j) true*rowProd P v B T:=by
 unfold rowProd
 rw[prod_insert hj]
 simp only[mem_insert,eq_self_iff_true,true_or,decide_true]
 congr 1
 refine prod_congr rfl ?_
 intro a ha
 simp[show a≠j from fun e=>hj (e ▸ ha)]
def firstBox(L:Type*)[Field L](m r:ℕ):=
 Submodule.span (BaseField L) (tailset L m 0 r:Set (Poly4 L))
theorem first_monomial{a b:ℕ}(hd:a+b≤ m)(hr:b≤r):
  (Y:U)^a*Z^b∈firstBox L m r:=by
 exact Submodule.subset_span (Finset.mem_coe.mpr (binary_tail_spec.mpr
  ⟨a,b,0,by omega,by omega,le_rfl,by simp⟩))
theorem first_iff{p:U}:
  p∈tailset L m 0 r↔ ∃a b:ℕ,a+b≤ m∧b≤r∧p=Y^a*Z^b:=by
 rw[binary_tail_spec]
 constructor
 · rintro ⟨a,b,c,hd,hr,hc,rfl⟩
   have h:c=0:=by omega
   exact⟨a,b,by omega,by omega,by simp[h]⟩
 rintro ⟨a,b,hd,hr,rfl⟩
 exact⟨a,b,0,by omega,by omega,le_rfl,by simp⟩
theorem first_mul{a f:L[X]}{p:U}(hp:p∈firstBox L m r)
  (b:Bool){t:ℕ}(hr:r≤t)(hr':b=true→ r+1≤t):
  p*overlapRow a f b∈firstBox L (m+1) t:=by
 refine span_mul (firstBox L (m+1) t) _ ?_ p hp
 intro q hq
 obtain⟨i,j,hd,hj,rfl⟩:=first_iff.mp hq
 let V:=firstBox L (m+1) t
 have h₀:(Y:U)^i*Z^j∈V:=first_monomial (by omega) (by omega)
 have h₁:(Y:U)^i*Z^j*Y∈V:=by
  rw[mul_right_comm,←pow_succ]
  exact first_monomial (by omega) (by omega)
 have aux (c:F) (x:U) (hx:x∈V):MvPolynomial.C c*x∈V:=by
  rw[←MvPolynomial.smul_eq_C_mul]
  exact V.smul_mem _ hx
 have hY:(Y:U)^i*Z^j*(Y-MvPolynomial.C (ι f))∈V:=by
  rw[mul_sub,mul_comm _ (MvPolynomial.C _)]
  exact V.sub_mem h₁ (aux _ _ h₀)
 cases b
 · simp only[overlapRow,Bool.false_eq_true,ite_false]
   rw[mul_left_comm]
   exact aux _ _ hY
 have h₂:(Y:U)^i*Z^j*Z∈V:=by
  rw[mul_assoc,←pow_succ]
  exact first_monomial (by omega) (by have:=hr' rfl;omega)
 have hZ:(Y:U)^i*Z^j*(Z-MvPolynomial.C (ι f.derivative))∈V:=by
  rw[mul_sub,mul_comm _ (MvPolynomial.C _)]
  exact V.sub_mem h₂ (aux _ _ h₀)
 simp only[overlapRow,ite_true,mul_sub (Y^i*Z^j)]
 rw[mul_left_comm (Y^i*Z^j) (MvPolynomial.C (ι a)),
   mul_left_comm (Y^i*Z^j) (MvPolynomial.C (ι a.derivative))]
 exact V.sub_mem (aux _ _ hZ) (aux _ _ hY)
theorem rowProd_mem(P v:β→ L[X])(ht:T⊆B)(hr:T.card≤r):
  rowProd P v B T∈firstBox L B.card r:=by
 induction B using Finset.induction_on generalizing T r with
 | empty=>
  simpa[rowProd] using first_monomial (L:=L) (m:=0) (r:=r) (a:=0) (b:=0)
   (by omega) (by omega)
 | @insert j B hj ih=>
  rw[card_insert_of_notMem hj]
  by_cases h:j∈T
  · have ht':T.erase j⊆B:=by
     intro a ha
     exact(mem_insert.mp (ht (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
    have hp:=ih ht' (le_refl _)
    rw[←insert_erase h,rowProd_insert_right P v hj (notMem_erase j T),mul_comm]
    rw[←insert_erase h,card_insert_of_notMem (notMem_erase j T)] at hr
    exact first_mul hp true (by omega) (fun _=>hr)
  have ht':T⊆B:=by
   intro a ha
   exact(mem_insert.mp (ht ha)).resolve_left (by rintro rfl;contradiction)
  rw[rowProd_insert_left P v hj ht',mul_comm]
  exact first_mul (ih ht' hr) false le_rfl (by simp)
theorem row_cancel(M:Submodule F U){x:U}{a:L[X]}(ha:a≠0)
  (h:MvPolynomial.C (ι a)*x∈M):x∈M:=by
 have hz:ι a≠0:=(map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr ha
 rw[←MvPolynomial.smul_eq_C_mul] at h
 simpa only[smul_smul,inv_mul_cancel₀ hz,one_smul] using M.smul_mem (ι a)⁻¹ h
theorem row_scale(M:Submodule F U){x:U}(hx:x∈M)(a:L[X]):
  MvPolynomial.C (ι a)*x∈M:=by
 rw[←MvPolynomial.smul_eq_C_mul]
 exact M.smul_mem _ hx
theorem row_linear(M:Submodule F U){p:U}{a b c d:L[X]}
  (ha:a≠0)(hc:c≠0)(hbd:b≠d)
  (hi:p*overlapRow a b false∈M)(hj:p*overlapRow c d false∈M):
  p∈M∧p*Y∈M∧(p*overlapRow a b true∈M→p*Z∈M):=by
 have u:p*Y-MvPolynomial.C (ι b)*p∈M:=by
  apply row_cancel M ha
  convert hi using 1
  simp only[overlapRow,Bool.false_eq_true,ite_false]
  ring
 have v:p*Y-MvPolynomial.C (ι d)*p∈M:=by
  apply row_cancel M hc
  convert hj using 1
  simp only[overlapRow,Bool.false_eq_true,ite_false]
  ring
 have h:p∈M:=by
  apply row_cancel M (sub_ne_zero.mpr hbd)
  rw[map_sub,map_sub,sub_mul]
  convert M.sub_mem v u using 1
  abel
 have hy:p*Y∈M:=by
  simpa only[sub_add_cancel] using M.add_mem u (row_scale M h b)
 refine⟨h,hy,fun hz=> ?_⟩
 apply row_cancel M ha
 convert M.add_mem (M.add_mem hz (row_scale M u a.derivative))
  (row_scale M (row_scale M h b.derivative) a) using 1
 simp only[overlapRow,ite_true]
 ring
theorem row_generate(M:Submodule F U)(hv:Set.InjOn v (s:Set β))
  (hp:∀j∈s,P j≠0)(hs:s.card=m+1)
  {p:U}
  (h:∀B⊆s,B.card=m→ ∀T⊆B,T.card≤r→p*rowProd P v B T∈M)
  {a b:ℕ}(hd:a+b≤ m)(hb:b≤r):
  p*(Y^a*Z^b)∈M:=by
 induction m generalizing s p a b r with
 | zero=>
  have ha:a=0:=by omega
  have hb:b=0:=by omega
  simpa[ha,hb,rowProd] using h ∅ (empty_subset _) rfl ∅ (empty_subset _) (by simp)
 | succ m ih=>
  have hh {j:β} (hj:j∈s) {a' b':ℕ} (hd':a'+b'≤ m) (hb':b'≤r):
    p*(Y^a'*Z^b')*overlapRow (P j) (v j) false∈M:=by
   rw[mul_right_comm]
   refine ih (s:=s.erase j) (hv.mono (erase_subset j s)) (fun q hq=>hp q (mem_of_mem_erase hq))
    (by rw[card_erase_of_mem hj,hs];omega) ?_ hd' hb'
   intro B hB hcard T hT hTcard
   have hjB:j∉B:=fun u=>notMem_erase j s (hB u)
   have hsub:=insert_subset hj (hB.trans (erase_subset j s))
   have z:=h _ hsub (by rw[card_insert_of_notMem hjB,hcard]) T
    (hT.trans (subset_insert ..)) hTcard
   rwa[rowProd_insert_left P v hjB hT,←mul_assoc] at z
  have hz {j:β} (hj:j∈s) {a' b':ℕ} (hd':a'+b'≤ m) (hb':b'+1≤r):
    p*(Y^a'*Z^b')*overlapRow (P j) (v j) true∈M:=by
   rw[mul_right_comm]
   refine ih (s:=s.erase j) (r:=r-1) (hv.mono (erase_subset j s))
    (fun q hq=>hp q (mem_of_mem_erase hq))
    (by rw[card_erase_of_mem hj,hs];omega) ?_ hd' (by omega)
   intro B hB hcard T hT hTcard
   have hjB:j∉B:=fun u=>notMem_erase j s (hB u)
   have hjT:j∉T:=fun u=>hjB (hT u)
   have hsub:=insert_subset hj (hB.trans (erase_subset j s))
   have z:=h _ hsub (by rw[card_insert_of_notMem hjB,hcard]) _ (insert_subset_insert j hT)
    (by rw[card_insert_of_notMem hjT];omega)
   rwa[rowProd_insert_right P v hjB hjT,←mul_assoc] at z
  obtain⟨i,hi⟩:=card_pos.mp (show 0<s.card by omega)
  obtain⟨j,hj,hij⟩:=exists_mem_ne (show 1<s.card by omega) i
  have hne:v i≠v j:=fun e=>hij (hv hi hj e).symm
  have combine {a' b':ℕ} (hd':a'+b'≤ m) (hb':b'≤r):=
   row_linear M (hp i hi) (hp j hj) hne (hh hi hd' hb') (hh hj hd' hb')
  cases b with
  | succ b=>
   rw[pow_succ,←mul_assoc (Y^a:U),←mul_assoc]
   exact(combine (show a+b≤ m by omega) (by omega)).2.2 (hz hi (by omega) hb)
  | zero=>
   cases a with
   | zero=>exact(combine (show 0+0≤ m by omega) hb).1
   | succ a=>
    rw[pow_succ,mul_right_comm (Y^a:U),←mul_assoc]
    exact(combine (show a+0≤ m by omega) hb).2.1
local notation "S₂" => (MvPolynomial.X (2:Fin 4) : Poly4 L)
def pairRow(p a:L[X]):U:=
 (Y-MvPolynomial.C (ι a)) *
  (MvPolynomial.C (ι (p^2))*(S₂-MvPolynomial.C (ι (hasseDeriv 2 a))) -
   MvPolynomial.C (ι (p*p.derivative))*(Z-MvPolynomial.C (ι a.derivative)) +
   MvPolynomial.C (ι (p.derivative^2-p*hasseDeriv 2 p))*(Y-MvPolynomial.C (ι a)))
def pairProd(P v:β→ L[X])(s A:Finset β)(i j:β)(T T':Finset β):U:=
 (∏l∈A,pairRow (P l) (v l)) *
  rowProd P v ((s \ A).erase i) T*rowProd P v ((s \ A).erase j) T'
def pairBox(L:Type*)[Field L](m:ℕ):=
 Submodule.span (BaseField L) (tailset L (2*m) m (2*m):Set (Poly4 L))
/-- In the pair row the coefficient of the second derivative is the
first value row up to a scalar. The remaining terms use no second jet. -/
theorem pair_reshape(M:Submodule F U)(r f:L[X]){p:U}
  (h₀:p∈M)(h₁:p*Y∈M)(h₂:p*Z∈M)
  (h₃:p*Y*Y∈M)(h₄:p*Y*Z∈M):
  p*pairRow r f∈M↔
   MvPolynomial.C (ι (r^2))*(p*S₂*(Y-MvPolynomial.C (ι f)))∈M:=by
 let q:=p*(Y-MvPolynomial.C (ι f))
 have hq:q∈M:=by
  unfold q
  rw[mul_sub,mul_comm p (MvPolynomial.C _)]
  exact M.sub_mem h₁ (row_scale M h₀ f)
 have hr:q*(Y-MvPolynomial.C (ι f))∈M:=by
  have hy:q*Y∈M:=by
   unfold q
   rw[mul_right_comm,mul_sub,mul_comm _ (MvPolynomial.C _)]
   exact M.sub_mem h₃ (row_scale M h₁ f)
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem hy (row_scale M hq f)
 have ht:q*(Z-MvPolynomial.C (ι f.derivative))∈M:=by
  have hz:q*Z∈M:=by
   unfold q
   rw[mul_right_comm,mul_sub,mul_comm _ (MvPolynomial.C _)]
   exact M.sub_mem (by rwa[mul_right_comm]) (row_scale M h₂ f)
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem hz (row_scale M hq f.derivative)
 have eq:p*pairRow r f =
   MvPolynomial.C (ι (r^2))*(p*S₂*(Y-MvPolynomial.C (ι f))) +
   (MvPolynomial.C (ι (r.derivative^2-r*hasseDeriv 2 r)) *
     (q*(Y-MvPolynomial.C (ι f))) -
    MvPolynomial.C (ι (r*r.derivative))*(q*(Z-MvPolynomial.C (ι f.derivative))) -
    MvPolynomial.C (ι (r^2))*(MvPolynomial.C (ι (hasseDeriv 2 f))*q)):=by
  unfold pairRow q
  ring
 rw[eq]
 exact M.add_mem_iff_left (M.sub_mem (M.sub_mem (row_scale _ hr _) (row_scale _ ht _))
   (row_scale _ (row_scale _ hq _) _))
def pairMono(L:Type*)[Field L](a b c:ℕ):Poly4 L:=
 MvPolynomial.X (0:Fin 4)^a*MvPolynomial.X (1:Fin 4)^b*MvPolynomial.X (2:Fin 4)^c
theorem pairMono_y(a b c:ℕ):pairMono L a b c*Y=pairMono L (a+1) b c:=by
 unfold pairMono
 rw[pow_succ];ring
theorem pairMono_z(a b c:ℕ):pairMono L a b c*Z=pairMono L a (b+1) c:=by
 unfold pairMono
 rw[pow_succ];ring
theorem pairMono_s(a b c:ℕ):pairMono L a b c*S₂=pairMono L a b (c+1):=by
 unfold pairMono
 rw[pow_succ,mul_assoc]
theorem pairMono_mem{a b c:ℕ}(ha:a+b+c≤2*m)(hb:b+2*c≤2*m)
  (hc:c≤ m):pairMono L a b c∈pairBox L m:=
 Submodule.subset_span (mem_coe.mpr (binary_tail_spec.mpr ⟨a,b,c,ha,hb,hc,rfl⟩))
theorem pairRow_mul(d f:L[X]){p:U}(h:p∈pairBox L m):
  p*pairRow d f∈pairBox L (m+1):=by
 refine span_mul _ _ ?_ _ h
 intro x hx
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=binary_tail_spec.mp hx
 change pairMono L a b c*pairRow d f∈pairBox L (m+1)
 have gen {u v e:ℕ} (ha:u+v+e≤2*(m+1)) (hb:v+2*e≤2*(m+1))
   (he:e≤ m+1):=pairMono_mem (L:=L) ha hb he
 apply(pair_reshape (pairBox L (m+1)) d f (p:=pairMono L a b c) (gen (by omega) (by omega) (by omega))
  (by rw[pairMono_y];exact gen (by omega) (by omega) (by omega))
  (by rw[pairMono_z];exact gen (by omega) (by omega) (by omega))
  (by rw[pairMono_y,pairMono_y];exact gen (by omega) (by omega) (by omega))
  (by rw[pairMono_y,pairMono_z];exact gen (by omega) (by omega) (by omega))).mpr
 apply row_scale
 rw[mul_sub,mul_comm _ (MvPolynomial.C _),pairMono_s,pairMono_y]
 exact(pairBox _ _).sub_mem (gen (by omega) (by omega) (by omega))
  (row_scale _ (gen (by omega) (by omega) (by omega)) _)
theorem pair_empty_factor(P v:β→ L[X])(hs:s.card=m+1)(hi:i∈s)
  (T:Finset β):rowProd P v (s.erase i) T∈firstBox L m m:=by
 have e:(s.erase i).card=m:=by rw[card_erase_of_mem hi,hs];omega
 have eq:rowProd P v (s.erase i) T=rowProd P v (s.erase i) (T ∩ s.erase i):=by
  apply prod_congr rfl
  intro j hj
  simp[hj]
 rw[eq]
 have h:=rowProd_mem P v (show T ∩ s.erase i⊆s.erase i from inter_subset_right)
  (card_le_card inter_subset_right)
 rwa[e] at h
theorem pair_empty_mul{p q:U}(hp:p∈firstBox L m m)(hq:q∈firstBox L m m):
  p*q∈pairBox L m:=by
 refine span_mul _ _ ?_ _ hp
 intro x hx
 obtain⟨a,b,hd,_,rfl⟩:=first_iff.mp hx
 rw[mul_comm]
 refine span_mul _ _ ?_ _ hq
 intro y hy
 obtain⟨a',b',hd',_,rfl⟩:=first_iff.mp hy
 rw[mul_mul_mul_comm,←pow_add,←pow_add]
 simpa only[pairMono,pow_zero,mul_one] using
  pairMono_mem (L:=L) (a:=a'+a) (b:=b'+b) (c:=0) (m:=m) (by omega) (by omega) (by omega)
theorem pair_sdiff(s A:Finset β)(i:β):
  s \ insert i A=(s.erase i) \ A:=by
 ext j
 simp only[mem_sdiff,mem_insert,mem_erase]
 tauto
theorem pair_insert(P v:β→ L[X]){A:Finset β}{l:β}(hl:l∉A)
  (i j:β)(T T':Finset β):
  pairProd P v s (insert l A) i j T T' =
   pairRow (P l) (v l)*pairProd P v (s.erase l) A i j T T':=by
 simp only[pairProd,prod_insert hl,pair_sdiff,mul_assoc]
theorem pairProd_mem(P v:β→ L[X])(hs:s.card=m+1){A:Finset β}
  (ha:A⊆s)(hi:i∈s \ A)(hj:j∈s \ A)(T T':Finset β):
  pairProd P v s A i j T T'∈pairBox L m:=by
 induction A using Finset.induction_on generalizing s m with
 | empty=>
  rw[sdiff_empty] at hi hj
  simpa[pairProd] using pair_empty_mul (pair_empty_factor P v hs hi T)
   (pair_empty_factor P v hs hj T')
 | @insert l A hl ih=>
  obtain⟨hl',ha⟩:=insert_subset_iff.mp ha
  rw[pair_sdiff] at hi hj
  have hsub:A⊆s.erase l:=fun j hj=>
   mem_erase.mpr ⟨fun e=>hl (e ▸ hj),ha hj⟩
  have he:(s.erase l).card=m:=by rw[card_erase_of_mem hl',hs];omega
  have hm:=card_pos.mpr (show(s.erase l).Nonempty from ⟨i,(mem_sdiff.mp hi).1⟩)
  cases m with
  | zero=>omega
  | succ m=>
   rw[pair_insert P v hl,mul_comm]
   exact pairRow_mul _ _ (ih he hsub hi hj)
theorem row_generate_erase(M:Submodule F U)(hv:Set.InjOn v (s:Set β))
  (hp:∀j∈s,P j≠0)(hs:s.card=m+1)
  {p:U}(h:∀i∈s, ∀T:Finset β,p*rowProd P v (s.erase i) T∈M)
  {a b:ℕ}(hd:a+b≤ m):p*(Y^a*Z^b)∈M:=by
 refine row_generate M hv hp hs (r:=b) ?_ hd le_rfl
 intro B hB hc T ht hr
 have he:∃i∈s,i∉B:=by
  by_contra! hn
  have hsub:s⊆B:=fun i hi=>hn i hi
  have:=card_le_card hsub
  omega
 obtain⟨i,hi,hn⟩:=he
 have eq:B=s.erase i:=by
  refine eq_of_subset_of_card_le ?_ (by rw[card_erase_of_mem hi,hs,hc];omega)
  exact fun j hj=>mem_erase.mpr ⟨fun e=>hn (e ▸ hj),hB hj⟩
 subst B
 exact h i hi T
theorem pair_generate_zero(M:Submodule F U)(hv:Set.InjOn v (s:Set β))
  (hp:∀j∈s,P j≠0)(hs:s.card=m+1)
  {p:U}
  (h:∀A⊆s, ∀i∈s \ A, ∀j∈s \ A, ∀T T':Finset β,p*pairProd P v s A i j T T'∈M)
  {a b:ℕ}(hd:a+b≤2*m):
  p*pairMono L a b 0∈M:=by
 let i:=min a m
 let j:=min b (m-i)
 have hi:i≤a:=min_le_left _ _
 have hj:j≤b:=min_le_left _ _
 have h₁:i+j≤ m:=by unfold j i;clear * -; omega
 have h₂:a-i+(b-j)≤ m:=by unfold j i;clear * - hd hi; omega
 have eq:pairMono L a b 0=(Y^i*Z^j)*(Y^(a-i)*Z^(b-j)):=by
  unfold pairMono
  rw[pow_zero,mul_one,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
 rw[eq,←mul_assoc]
 refine row_generate_erase M hv hp hs ?_ h₂
 intro l hl T
 rw[mul_right_comm]
 refine row_generate_erase M hv hp hs ?_ h₁
 intro k hk T'
 simpa only[pairProd,prod_empty,one_mul,sdiff_empty,mul_assoc] using
  h ∅ (empty_subset _) l (by simpa using hl) k (by simpa using hk) T T'
theorem pair_generate_mono(M:Submodule F U)(hv:Set.InjOn v (s:Set β))
  (hp:∀j∈s,P j≠0)(hs:s.card=m+1)
  {p:U}
  (h:∀A⊆s, ∀i∈s \ A, ∀j∈s \ A, ∀T T':Finset β,p*pairProd P v s A i j T T'∈M)
  {a b c:ℕ}(ha:a+b+c≤2*m)(hb:b+2*c≤2*m)(hc:c≤ m):
  p*pairMono L a b c∈M:=by
 induction c generalizing s p a b m with
 | zero=>exact pair_generate_zero M hv hp hs h (by omega)
 | succ c ih=>
  cases m with
  | zero=>omega
  | succ m=>
   let u:=a-1
   let q:=p*pairMono L u b c
   have hu:u+b+c≤2*m:=by unfold u;omega
   have h₀:q∈M:=ih hv hp hs h (by omega) (by omega) (by omega)
   have h₁:q*Y∈M:=by
    unfold q
    rw[mul_assoc p,pairMono_y]
    exact ih hv hp hs h (by omega) (by omega) (by omega)
   have h₂:q*Z∈M:=by
    unfold q
    rw[mul_assoc p,pairMono_z]
    exact ih hv hp hs h (by omega) (by omega) (by omega)
   have h₃:q*Y*Y∈M:=by
    unfold q
    rw[mul_assoc p,pairMono_y,mul_assoc,pairMono_y]
    exact ih hv hp hs h (by omega) (by omega) (by omega)
   have h₄:q*Y*Z∈M:=by
    unfold q
    rw[mul_assoc p,pairMono_y,mul_assoc,pairMono_z]
    exact ih hv hp hs h (by omega) (by omega) (by omega)
   have part {l:β} (hl:l∈s):q*S₂*overlapRow 1 (v l) false∈M:=by
    simp only[overlapRow,Bool.false_eq_true,ite_false,map_one,one_mul]
    apply row_cancel M (pow_ne_zero 2 (hp _ hl))
    apply(pair_reshape M (P l) (v l) h₀ h₁ h₂ h₃ h₄).mp
    unfold q
    rw[mul_right_comm]
    refine ih (s:=s.erase l) (hv.mono (erase_subset l s))
     (fun i hi=>hp i (mem_of_mem_erase hi))
     (by rw[card_erase_of_mem hl,hs];omega) ?_ hu (by omega) (by omega)
    intro A ha' i hi j hj T T'
    have hn:l∉A:=fun t=>notMem_erase l s (ha' t)
    have he:=h (insert l A) (insert_subset hl (ha'.trans (erase_subset l s)))
     i (by rwa[pair_sdiff]) j (by rwa[pair_sdiff]) T T'
    rwa[pair_insert P v hn,←mul_assoc] at he
   obtain⟨i,hi⟩:=card_pos.mp (show 0<s.card by omega)
   obtain⟨j,hj,hij⟩:=exists_mem_ne (show 1<s.card by omega) i
   have hne:v i≠v j:=fun e=>hij (hv hi hj e).symm
   have hr:=row_linear M one_ne_zero one_ne_zero hne (part hi) (part hj)
   by_cases hpos:a=0
   · have he:u=a:=by unfold u;omega
     have hz:=hr.1
     unfold q at hz
     rwa[mul_assoc p,pairMono_s,he] at hz
   have he:u+1=a:=by unfold u;omega
   have hz:=hr.2.1
   unfold q at hz
   rwa[mul_assoc p,pairMono_s,mul_assoc,pairMono_y,he] at hz
theorem pair_generate(M:Submodule F U)
  (hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)
  (h:∀A⊆s, ∀i∈s \ A, ∀j∈s \ A, ∀T T':Finset β,pairProd P v s A i j T T'∈M):
  (tailset L (2*m) m (2*m):Set U)⊆M:=by
 intro p hp'
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=binary_tail_spec.mp hp'
 have g:=pair_generate_mono M hv hp hs (p:=1)
  (fun A hA i hi j hj T T'=>by simpa only[one_mul] using h A hA i hi j hj T T') ha hb hc
 rw[one_mul] at g
 exact g
def pairedVal(p a f:L[X]):L[X]:=
 (f-a)*(p^2*hasseDeriv 2 (f-a)-(p*p.derivative)*(f-a).derivative +
  (p.derivative^2-p*hasseDeriv 2 p)*(f-a))
theorem pairRow_jet(p a f:L[X])(z:F):
  jet f z (pairRow p a)=ι (pairedVal p a f):=by
 simp[jet,pairRow,pairedVal]
theorem pairedVal_self(p a:L[X]):pairedVal p a a=0:=by
 simp[pairedVal]
theorem pairedVal_dvd{p a f D:L[X]}(hp:D∣p)(hf:D∣f-a):
  D^4∣pairedVal p a f:=by
 have hm (b c:L[X]):hasseDeriv 2 (b*c) =
   b*hasseDeriv 2 c+b.derivative*c.derivative+hasseDeriv 2 b*c:=by
  rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only[sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,
   hasseDeriv_zero,hasseDeriv_one,LinearMap.id_apply]
 obtain⟨p,rfl⟩:=hp
 obtain⟨u,hu⟩:=hf
 refine⟨u*(p^2*hasseDeriv 2 u-p*p.derivative*u.derivative +
  (p.derivative^2-p*hasseDeriv 2 p)*u),?_⟩
 simp only[pairedVal,hu,hm,derivative_mul]
 ring
theorem pairedVal_height{p a f:L[X]}(hp:p.natDegree≤178295)
  (ha:a.natDegree≤k)(hf:f.natDegree≤k):
  (pairedVal p a f).natDegree≤2*(k+178295):=by
 have h₀:=(natDegree_sub_le f a).trans (max_le hf ha)
 have h₁:=natDegree_derivative_le (f-a)
 have h₂:=natDegree_hasseDeriv_le (f-a) 2
 have g₁:=natDegree_derivative_le p
 have g₂:=natDegree_hasseDeriv_le p 2
 have h₃:(p^2).natDegree≤356590:=by rw[natDegree_pow];omega
 have g₃:(p.derivative^2).natDegree≤356590:=by rw[natDegree_pow];clear * - hp g₁; omega
 have g₄:(p*p.derivative).natDegree≤356590:=natDegree_mul_le.trans (by omega)
 have g₅:(p.derivative^2-p*hasseDeriv 2 p).natDegree≤356590:=
  (natDegree_sub_le ..).trans (max_le g₃ (natDegree_mul_le.trans (by omega)))
 refine natDegree_mul_le.trans ?_
 have h₄:(p^2*hasseDeriv 2 (f-a)-(p*p.derivative)*(f-a).derivative +
   (p.derivative^2-p*hasseDeriv 2 p)*(f-a)).natDegree≤356590+k:=by
  refine(natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)
  all_goals exact natDegree_mul_le.trans (by omega)
 omega
def pairValue(P v:β→ L[X])(s A:Finset β)(i j:β)(T T':Finset β)(f:L[X]):L[X]:=
 (∏l∈A,pairedVal (P l) (v l) f) *
  valProd P v ((s \ A).erase i) T f*valProd P v ((s \ A).erase j) T' f
theorem pairProd_jet(P v:β→ L[X])(s A:Finset β)(i j:β)(T T':Finset β)
  (f:L[X])(z:F):
  jet f z (pairProd P v s A i j T T')=ι (pairValue P v s A i j T T' f):=by
 simp only[pairProd,pairValue,map_prod,map_mul,pairRow_jet,jet_rowProd]
theorem pairValue_zero{A:Finset β}{a:β}(ha:a∈s)(hne:a≠i∨a≠j)
  (P v:β→ L[X])(T T':Finset β):
  pairValue P v s A i j T T' (v a)=0:=by
 unfold pairValue
 by_cases h:a∈A
 · rw[prod_eq_zero h (pairedVal_self _ _),zero_mul,zero_mul]
 have hu:=mem_sdiff.mpr ⟨ha,h⟩
 rcases hne with hi|hj
 · rw[valProd_self _ _ _ _ (mem_erase.mpr ⟨hi,hu⟩),mul_zero,zero_mul]
 rw[valProd_self _ _ _ _ (mem_erase.mpr ⟨hj,hu⟩),mul_zero]
theorem pairValue_dvd{A:Finset β}{f D:L[X]}{b:β→ L[X]}
  (ha:A⊆s)(hi:i∈s \ A)(hj:j∈s \ A)
  (h₀:∀l∈s,b l∣D)(h₁:∀l∈s,b l∣P l)
  (h₂:∀l∈s,b l∣f-v l)(T T':Finset β):
  (∏l∈s,b l)^4∣D^4*pairValue P v s A i j T T' f:=by
 have hs {l:β} (hl:l∈s \ A):=(mem_sdiff.mp hl).1
 have hc {a:β} (h:a∈s \ A) (R:Finset β):
   (∏l∈s \ A,b l)^2∣D^2*valProd P v ((s \ A).erase a) R f:=by
  unfold valProd
  rw[←mul_prod_erase _ b h,mul_pow,←Finset.prod_pow]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (h₀ a (hs h)) 2)
   (prod_dvd_prod_of_dvd _ _ fun l hl=>overlap_dvd (h₁ l (hs (mem_of_mem_erase hl)))
    (h₂ l (hs (mem_of_mem_erase hl))) _)
 have hd:(∏l∈A,b l)^4∣ ∏l∈A,pairedVal (P l) (v l) f:=by
  rw[←Finset.prod_pow]
  exact prod_dvd_prod_of_dvd _ _ fun l hl=>pairedVal_dvd (h₁ l (ha hl)) (h₂ l (ha hl))
 have h:=mul_dvd_mul (mul_dvd_mul (hc hi T) (hc hj T')) hd
 refine dvd_trans ?_ (dvd_trans h ?_)
 · rw[←prod_sdiff ha,mul_pow,show(4:ℕ)=2+2 from rfl,pow_add]
 unfold pairValue
 exact dvd_of_eq (by ring)
theorem pairValue_height{A:Finset β}{f:L[X]}(ha:A⊆s)
  (hi:i∈s \ A)(hj:j∈s \ A)(hc:s.card=m+1)
  (hp:∀l∈s,(P l).natDegree≤178295)(hv:∀l∈s,(v l).natDegree≤k)
  (hf:f.natDegree≤k)(T T':Finset β):
  (pairValue P v s A i j T T' f).natDegree≤2*m*(k+178295):=by
 have hs {l:β} (hl:l∈s \ A):=(mem_sdiff.mp hl).1
 have he {a:β} (hu:a∈s \ A) (R:Finset β):
   (valProd P v ((s \ A).erase a) R f).natDegree≤(m-A.card)*(k+178295):=by
  unfold valProd
  apply(natDegree_prod_le _ _).trans
  have h:=sum_le_card_nsmul ((s \ A).erase a)
   (fun l=>(overlapVal (P l) (v l) f (decide (l∈R))).natDegree)
   (k+178295) (fun l hl=>overlap_height (hp l (hs (mem_of_mem_erase hl)))
    (hv l (hs (mem_of_mem_erase hl))) hf _)
  rwa[card_erase_of_mem hu,card_sdiff_of_subset ha,hc,
   show m+1-A.card-1=m-A.card by omega,smul_eq_mul] at h
 have hd:(∏l∈A,pairedVal (P l) (v l) f).natDegree≤A.card*(2*(k+178295)):=by
  apply(natDegree_prod_le _ _).trans
  simpa only[smul_eq_mul] using sum_le_card_nsmul A
   (fun l=>(pairedVal (P l) (v l) f).natDegree)
   (2*(k+178295)) (fun l hl=>pairedVal_height (hp l (ha hl)) (hv l (ha hl)) hf)
 have hu:0<(s \ A).card:=card_pos.mpr ⟨i,hi⟩
 rw[card_sdiff_of_subset ha,hc] at hu
 refine natDegree_mul_le.trans ((Nat.add_le_add
  (natDegree_mul_le.trans (Nat.add_le_add hd (he hi T))) (he hj T')).trans ?_)
 have heq:A.card+(m-A.card)=m:=by omega
 nlinarith only[congrArg (fun n=>n*(k+178295)) heq]
/-- The first and third coefficients obtained after clearing denominators in h/P. -/
def plainRow(a:L[X]):U:=Y-MvPolynomial.C (ι a)
def cubicRow(p a:L[X]):U:=
 MvPolynomial.C (ι (p^2))*(S₂-MvPolynomial.C (ι (hasseDeriv 2 a))) -
  MvPolynomial.C (ι (p*p.derivative))*(Z-MvPolynomial.C (ι a.derivative)) +
  MvPolynomial.C (ι (p.derivative^2-p*hasseDeriv 2 p))*(Y-MvPolynomial.C (ι a))
theorem cubicRow_iff(M:Submodule F U)(p a:L[X]){q:U}
  (h₀:q∈M)(h₁:q*Y∈M)(h₂:q*Z∈M):
  q*cubicRow p a∈M↔MvPolynomial.C (ι (p^2))*(q*S₂)∈M:=by
 have hy:q*(Y-MvPolynomial.C (ι a))∈M:=by
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem h₁ (row_scale M h₀ _)
 have hz:q*(Z-MvPolynomial.C (ι a.derivative))∈M:=by
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem h₂ (row_scale M h₀ _)
 have he:q*cubicRow p a =
   MvPolynomial.C (ι (p^2))*(q*S₂) +
   (MvPolynomial.C (ι (p.derivative^2-p*hasseDeriv 2 p)) *
     (q*(Y-MvPolynomial.C (ι a))) -
    MvPolynomial.C (ι (p*p.derivative))*(q*(Z-MvPolynomial.C (ι a.derivative))) -
    MvPolynomial.C (ι (p^2))*(MvPolynomial.C (ι (hasseDeriv 2 a))*q)):=by
  unfold cubicRow
  ring
 rw[he]
 exact M.add_mem_iff_left (M.sub_mem (M.sub_mem (row_scale _ hy _) (row_scale _ hz _))
   (row_scale _ (row_scale _ h₀ _) _))
theorem overlapRow_mem(M:Submodule F U)(p a:L[X]){q:U}
  (h₀:q∈M)(h₁:q*Y∈M)(h₂:q*Z∈M)(b:Bool):
  q*overlapRow p a b∈M:=by
 have hy:q*(Y-MvPolynomial.C (ι a))∈M:=by
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem h₁ (row_scale M h₀ _)
 have hz:q*(Z-MvPolynomial.C (ι a.derivative))∈M:=by
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem h₂ (row_scale M h₀ _)
 cases b
 · convert row_scale M hy p using 1
   simp only[overlapRow,Bool.false_eq_true,ite_false]
   ring
 convert M.sub_mem (row_scale M hz p) (row_scale M hy p.derivative) using 1
 simp only[overlapRow,ite_true]
 ring
/-- A product at one centre is generated by its value representative and
products meeting a second centre. All scalar operations here are in the span. -/
theorem cross_swap(M:Submodule F U){q:U}{p a r b:L[X]}
  (hp:p≠0)(hr:r≠0)(hab:a≠b)
  (h₀:q*overlapRow p a false*overlapRow p a false∈M)
  (h₂:∀u v:Bool,q*overlapRow p a u*overlapRow r b v∈M)
  (h₃:q*plainRow a*cubicRow r b∈M):
  (∀u v:Bool,q*overlapRow p a u*overlapRow p a v∈M)∧q*pairRow p a∈M:=by
 have aux {u:Bool} (h:q*overlapRow p a u*overlapRow p a false∈M):=
  row_linear M hr hp hab.symm (h₂ u false) h
 obtain⟨ht,hY,hZ⟩:=aux h₀
 have hd (u:Bool):q*overlapRow p a u*overlapRow p a false∈M:=by
  rw[mul_right_comm]
  exact overlapRow_mem M _ _ ht hY (hZ (h₂ false true)) u
 constructor
 · intro u v
   obtain⟨hx,hy,hz⟩:=aux (hd u)
   exact overlapRow_mem M _ _ hx hy (hz (h₂ u true)) v
 let t:=q*plainRow a
 have eq:MvPolynomial.C (ι p)*t=q*overlapRow p a false:=by
  simp only[t,plainRow,overlapRow,Bool.false_eq_true,ite_false]
  ring
 have h₄:t∈M:=row_cancel M hp (eq.symm ▸ ht)
 have h₅:t*Y∈M:=row_cancel M hp (by rw[←mul_assoc,eq];exact hY)
 have h₆:t*Z∈M:=row_cancel M hp (by rw[←mul_assoc,eq];exact hZ (h₂ false true))
 have h₇:=row_cancel M (pow_ne_zero 2 hr) ((cubicRow_iff M r b h₄ h₅ h₆).mp h₃)
 change q*(plainRow a*cubicRow p a)∈M
 rw[←mul_assoc]
 exact(cubicRow_iff M p a h₄ h₅ h₆).mpr (row_scale M h₇ _)
theorem cross_overlap_one(p a:L[X])(b:Bool):
  overlapRow p a b∈firstBox L 1 1:=by
 have h:=overlapRow_mem (firstBox L 1 1) p a (q:=1)
  (by simpa using (first_monomial (L:=L) (m:=1) (r:=1) (a:=0) (b:=0) Dp Dp))
  (by simpa using (first_monomial (L:=L) (m:=1) (r:=1) (a:=1) (b:=0) Dp Dp))
  (by simpa using (first_monomial (L:=L) (m:=1) (r:=1) (a:=0) (b:=1) Dp Dp)) b
 rwa[one_mul] at h
theorem cross_cubic_one(a r b:L[X]):plainRow a*cubicRow r b∈pairBox L 1:=by
 have gen {i j k:ℕ} (h:i+j+k≤2) (h':j+2*k≤2):
   pairMono L i j k∈pairBox L 1:=
  pairMono_mem h h' (by omega)
 have hm {i j k:ℕ} (h:i+j+k≤1) (h':j+2*k≤2):
   plainRow a*pairMono L i j k∈pairBox L 1:=by
  rw[plainRow,sub_mul,mul_comm (Y:U),pairMono_y]
  exact(pairBox L 1).sub_mem (gen (by omega) h') (row_scale _ (gen (by omega) h') _)
 apply(cubicRow_iff _ _ _
  (by simpa[pairMono] using hm (i:=0) (j:=0) (k:=0) Dp Dp)
  (by simpa[pairMono] using hm (i:=1) (j:=0) (k:=0) Dp Dp)
  (by simpa[pairMono] using hm (i:=0) (j:=1) (k:=0) Dp Dp)).mpr
 apply row_scale
 simpa[pairMono] using hm (i:=0) (j:=0) (k:=1) Dp Dp
theorem cross_mul{p q:U}(hp:p∈pairBox L m)(hq:q∈pairBox L 1):
  p*q∈pairBox L (m+1):=by
 refine span_mul _ _ ?_ _ hp
 intro x hx
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=binary_tail_spec.mp hx
 rw[mul_comm]
 refine span_mul _ _ ?_ _ hq
 intro y hy
 obtain⟨e,f,g,he,hf,hg,rfl⟩:=binary_tail_spec.mp hy
 refine Submodule.subset_span (binary_tail_spec.mpr
  ⟨e+a,f+b,g+c,by omega,by omega,by omega,by simp only[pow_add];ring⟩)
theorem cubic_dvd{D p a f:L[X]}(hp:D∣p)(hf:D∣f-a):
  D^3∣p^2*hasseDeriv 2 (f-a)-p*p.derivative*(f-a).derivative +
   (p.derivative^2-p*hasseDeriv 2 p)*(f-a):=by
 have hm (b c:L[X]):hasseDeriv 2 (b*c) =
   b*hasseDeriv 2 c+b.derivative*c.derivative+hasseDeriv 2 b*c:=by
  rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only[sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,
   hasseDeriv_zero,hasseDeriv_one,LinearMap.id_apply]
 obtain⟨p,rfl⟩:=hp
 obtain⟨u,hu⟩:=hf
 refine⟨p^2*hasseDeriv 2 u-p*p.derivative*u.derivative +
  (p.derivative^2-p*hasseDeriv 2 p)*u,?_⟩
 simp only[hu,hm,derivative_mul]
 ring
/-- Multiplicity one at the first centre and three at the second, or two at each. -/
def crossRow(p a r b:L[X]):Option (Bool×Bool)→U
 | none=>plainRow a*cubicRow r b
 | some (u,v)=>overlapRow p a u*overlapRow r b v
def crossVal(p a r b f:L[X]):Option (Bool×Bool)→ L[X]
 | none=>(f-a)*(r^2*hasseDeriv 2 (f-b)-r*r.derivative*(f-b).derivative +
  (r.derivative^2-r*hasseDeriv 2 r)*(f-b))
 | some (u,v)=>overlapVal p a f u*overlapVal r b f v
theorem crossRow_jet(p a r b f:L[X])(z:F)(t:Option (Bool×Bool)):
  jet f z (crossRow p a r b t)=ι (crossVal p a r b f t):=by
 rcases t with _|⟨u,v⟩
 · simp[jet,crossRow,crossVal,cubicRow,plainRow]
 simp only[crossRow,crossVal,map_mul,jet_overlapRow]
theorem crossRow_box(p a r b:L[X])(t:Option (Bool×Bool)):
  crossRow p a r b t∈pairBox L 1:=by
 rcases t with _|⟨u,v⟩
 · exact cross_cubic_one a r b
 exact pair_empty_mul (cross_overlap_one _ _ _) (cross_overlap_one _ _ _)
theorem crossVal_left(p a r b:L[X])(t:Option (Bool×Bool)):
  crossVal p a r b a t=0:=by
 rcases t with _|⟨u,v⟩<;>simp[crossVal,overlap_self]
theorem crossVal_right(p a r b:L[X])(t:Option (Bool×Bool)):
  crossVal p a r b b t=0:=by
 rcases t with _|⟨u,v⟩<;>simp[crossVal,overlap_self]
theorem crossVal_height{p a r b f:L[X]}
  (hp:p.natDegree≤178295)(ha:a.natDegree≤k)
  (hr:r.natDegree≤178295)(hb:b.natDegree≤k)(hf:f.natDegree≤k)
  (t:Option (Bool×Bool)):
  (crossVal p a r b f t).natDegree≤2*(k+178295):=by
 rcases t with _|⟨u,v⟩
 · have h₀:=(natDegree_sub_le f b).trans (max_le hf hb)
   have h₁:=natDegree_derivative_le (f-b)
   have h₂:=natDegree_hasseDeriv_le (f-b) 2
   have g₁:=natDegree_derivative_le r
   have g₂:=natDegree_hasseDeriv_le r 2
   have h₃:(r^2).natDegree≤356590:=by rw[natDegree_pow];omega
   have g₃:(r.derivative^2).natDegree≤356590:=by rw[natDegree_pow];clear * - hr g₁; omega
   have g₄:(r*r.derivative).natDegree≤356590:=natDegree_mul_le.trans (by clear * - hr g₁; omega)
   have g₅:(r.derivative^2-r*hasseDeriv 2 r).natDegree≤356590:=
    (natDegree_sub_le ..).trans (max_le g₃ (natDegree_mul_le.trans (by omega)))
   have h₄:(r^2*hasseDeriv 2 (f-b)-r*r.derivative*(f-b).derivative +
     (r.derivative^2-r*hasseDeriv 2 r)*(f-b)).natDegree≤356590+k:=by
    refine(natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)
    all_goals exact natDegree_mul_le.trans (by omega)
   rw[crossVal]
   have h₅:=(natDegree_sub_le f a).trans (max_le hf ha)
   exact natDegree_mul_le.trans (by omega)
 rw[crossVal,two_mul]
 exact natDegree_mul_le.trans (Nat.add_le_add
  (overlap_height hp ha hf u) (overlap_height hr hb hf v))
theorem crossVal_four{D p a f:L[X]}(hp:D∣p)(ha:D∣f-a)
  (t:Option (Bool×Bool)):D^4∣crossVal p a p a f t:=by
 rcases t with _|⟨u,v⟩
 · exact pairedVal_dvd hp ha
 rw[crossVal,show(4:ℕ)=2+2 from rfl,pow_add]
 exact mul_dvd_mul (overlap_dvd hp ha u) (overlap_dvd hp ha v)
theorem crossVal_dvd{B D V p a r b f:L[X]}(hp:B∣p)(ha:B∣f-a)
  (hr:V∣r)(hb:V∣f-b)(h₀:B∣D)(h₁:V∣D)
  (t:Option (Bool×Bool)):(B*V)^4∣D^4*crossVal p a r b f t:=by
 rcases t with _|⟨u,v⟩
 · have he:=mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₀ 3) h₁)
    (mul_dvd_mul ha (cubic_dvd hr hb))
   rw[crossVal,show(B*V)^4=(B^3*V)*(B*V^3) by ring,show D^4=D^3*D by ring]
   exact he
 have he:=mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₀ 2) (pow_dvd_pow_of_dvd h₁ 2))
  (mul_dvd_mul (overlap_dvd hp ha u) (overlap_dvd hr hb v))
 rw[crossVal,show(B*V)^4=(B^2*V^2)*(B^2*V^2) by ring,show D^4=D^2*D^2 by ring]
 exact he
def pairedWord(P v:β→ L[X])(B:Finset β)(u:β→Option (Bool×Bool)):U:=
 ∏l∈B,crossRow (P l) (v l) (P l) (v l) (u l)
theorem pairedWord_box(P v:β→ L[X])(B:Finset β)(u:β→Option (Bool×Bool)):
  pairedWord P v B u∈pairBox L B.card:=by
 induction B using Finset.induction_on with
 | empty=>
  simpa[pairMono,pairedWord] using
   (pairMono_mem (L:=L) (m:=0) (a:=0) (b:=0) (c:=0) Dp Dp Dp)
 | @insert l B hl ih=>
  rw[pairedWord,prod_insert hl,mul_comm,card_insert_of_notMem hl]
  exact cross_mul ih (crossRow_box _ _ _ _ _)
theorem pairedWord_eq(P v:β→ L[X]){A:Finset β}(ha:A⊆s)(hi:i∈s \ A)
  (T T':Finset β):
  pairProd P v s A i i T T' =
   pairedWord P v (s.erase i) (fun l=>
    if l∈A then none else some (decide (l∈T),decide (l∈T'))):=by
 have hsub:A⊆s.erase i:=by
  intro l hl
  exact mem_erase.mpr ⟨by rintro rfl;exact(mem_sdiff.mp hi).2 hl,ha hl⟩
 have he:(s.erase i) \ A=(s \ A).erase i:=by ext;simp[and_assoc]
 rw[pairedWord,←prod_sdiff hsub,he]
 unfold pairProd rowProd
 rw[mul_assoc,←Finset.prod_mul_distrib,mul_comm]
 refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
 · intro l hl
   simp only[if_neg (mem_sdiff.mp (mem_of_mem_erase hl)).2,crossRow]
 intro l hl
 rw[if_pos hl]
 rfl
theorem pairedWord_zero(P v:β→ L[X])(B:Finset β)(u:β→Option (Bool×Bool))
  {a:β}(ha:a∈B)(z:F):jet (v a) z (pairedWord P v B u)=0:=by
 rw[pairedWord,map_prod]
 exact prod_eq_zero ha (by rw[crossRow_jet,crossVal_left,map_zero])
theorem pairedWord_eval{f:L[X]}{b:β→ L[X]}
  (hp:∀j∈B,(P j).natDegree≤178295)(hv:∀j∈B,(v j).natDegree≤k)
  (hf:f.natDegree≤k)(h₁:∀l∈B,b l∣P l)(h₂:∀l∈B,b l∣f-v l)
  (u:β→Option (Bool×Bool))(z:F):
  ∃q:L[X],jet f z (pairedWord P v B u)=ι q∧(∏l∈B,b l)^4∣q ∧
   q.natDegree≤B.card*(2*(k+178295)):=by
 let c l:=crossVal (P l) (v l) (P l) (v l) f (u l)
 refine⟨∏l∈B,c l,?_,?_,?_⟩
 · simp only[pairedWord,c,map_prod,crossRow_jet]
 · rw[←Finset.prod_pow]
   exact prod_dvd_prod_of_dvd _ _ fun l hl=>crossVal_four (h₁ l hl) (h₂ l hl) _
 apply(natDegree_prod_le _ _).trans
 simpa only[smul_eq_mul] using sum_le_card_nsmul B (fun l=>(c l).natDegree)
  (2*(k+178295)) (fun l hl=>crossVal_height (hp l hl) (hv l hl) (hp l hl) (hv l hl) hf _)
section CrossSupport
variable{R:ℕ}{f g:L[X]}{v₀ g₀:α→ L[X]}{Γ:Finset α}
/-- A site is either a centre or comes with its locator and the full family of
common divisors. The latter are uniform over all admissible cross products. -/
def crossSite(P v:β→ L[X])(s:Finset β)(m R k:ℕ)(f g:L[X]):Prop:=
 (∃a∈s,f=v a∧g=pairValue P v s ∅ a a ∅ ∅ f) ∨
 ((∀l∈s,(P l).natDegree≤178295)∧(∀l∈s,(v l).natDegree≤k) ∧
  f.natDegree≤k∧ ∃(D:L[X]) (b:β→ L[X]),
   (∀l∈s,b l∣D)∧(∀l∈s,b l∣P l)∧(∀l∈s,b l∣f-v l) ∧
   ∀p:L[X],(∏l∈s,b l)^4∣D^4*p→p.natDegree≤2*m*(k+178295) →
    ∃q,p=g*q∧q.natDegree≤R)
theorem crossSite_ordinary(h:crossSite P v s m R k f g)(hs:s.card=m+1)
  {A:Finset β}(ha:A⊆s)(hi:i∈s \ A)(hj:j∈s \ A)
  (T T':Finset β)(he:i≠j∨(A=∅ ∧ T=∅ ∧ T'=∅)):
  ∃q,pairValue P v s A i j T T' f=g*q∧q.natDegree≤R:=by
 rcases h with ⟨a,ha',rfl,rfl⟩|⟨hp,hv,hf,D,b,h₀,h₁,h₂,hg⟩
 · by_cases e:a≠i∨a≠j
   · exact⟨0,by rw[pairValue_zero ha' e,mul_zero];simp⟩
   push Not at e
   obtain⟨rfl,rfl⟩:=e
   obtain⟨rfl,rfl,rfl⟩:=he.resolve_left (not_not.mpr rfl)
   exact⟨1,by simp⟩
 exact hg _ (pairValue_dvd ha hi hj h₀ h₁ h₂ _ _)
  (pairValue_height ha hi hj hs hp hv hf _ _)
theorem crossSite_split(h:crossSite P v s m R k f g)(hs:s.card=m+1)
  (hi:i∈s)(hl:j∈s.erase i)(u:β→Option (Bool×Bool))
  (t:Option (Bool×Bool))(z:F):
  ∃q:L[X],jet f z (pairedWord P v ((s.erase i).erase j) u *
   crossRow (P j) (v j) (P i) (v i) t)=ι (g*q)∧q.natDegree≤R:=by
 rw[map_mul,crossRow_jet]
 rcases h with ⟨a,ha,rfl,rfl⟩|⟨hp,hv,hf,D,b,h₀,h₁,h₂,hg⟩
 · refine⟨0,?_,by simp⟩
   by_cases h:a=i
   · subst a
     rw[crossVal_right,map_zero,mul_zero,mul_zero,map_zero]
   by_cases e:a=j
   · subst a
     rw[crossVal_left,map_zero,mul_zero,mul_zero,map_zero]
   rw[pairedWord_zero P v _ u (mem_erase.mpr ⟨e,mem_erase.mpr ⟨h,ha⟩⟩),
    zero_mul,mul_zero,map_zero]
 have hin:=mem_of_mem_erase hl
 have he:=(erase_subset j (s.erase i)).trans (erase_subset i s)
 obtain⟨q,hq,hb,hd⟩:=pairedWord_eval
  (fun l hl=>hp l (he hl)) (fun l hl=>hv l (he hl)) hf
  (fun l hl=>h₁ l (he hl)) (fun l hl=>h₂ l (he hl)) u z
 let c:=crossVal (P j) (v j) (P i) (v i) f t
 have hw:(∏l∈s,b l)^4∣D^4*(q*c):=by
  have h₃:=crossVal_dvd (h₁ j hin) (h₂ j hin) (h₁ i hi) (h₂ i hi) (h₀ j hin) (h₀ i hi) t
  have h₄:=mul_dvd_mul h₃ hb
  rw[←mul_prod_erase s b hi,←mul_prod_erase (s.erase i) b hl,
   ←mul_assoc,mul_comm (b i),mul_pow]
  convert h₄ using 1
  unfold c
  ring
 have hd':(q*c).natDegree≤2*m*(k+178295):=by
  have hh:0<(s.erase i).card:=card_pos.mpr ⟨j,hl⟩
  have hc:c.natDegree≤2*(k+178295):=
   crossVal_height (hp j hin) (hv j hin) (hp i hi) (hv i hi) hf t
  have e:((s.erase i).erase j).card+1=m:=by
   rw[card_erase_of_mem hl]
   rw[card_erase_of_mem hi,hs] at hh ⊢
   omega
  refine natDegree_mul_le.trans ((Nat.add_le_add hd hc).trans ?_)
  rw[←Nat.succ_mul,Nat.succ_eq_add_one,e]
  exact le_of_eq (by ring)
 obtain⟨p,he',hl'⟩:=hg _ hw hd'
 refine⟨p,?_,hl'⟩
 rw[hq,←map_mul,←he']
def crossFamily(v₀ g₀:α→ L[X])(Γ:Finset α)(m b:ℕ):Set U:=
 {p | p∈pairBox L m∧ ∀a∈Γ, ∀z:F, ∃q:L[X],
  jet (v₀ a) z p=ι (g₀ a*q)∧q.natDegree≤b}
theorem cross_span(hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)
  (hcov:∀a∈Γ,crossSite P v s m R k (v₀ a) (g₀ a)):
  (tailset L (2*m) m (2*m):Set U) ⊆
   Submodule.span F (crossFamily v₀ g₀ Γ m R):=by
 let M:=Submodule.span F (crossFamily v₀ g₀ Γ m R)
 have hraw {A:Finset β} (ha:A⊆s) {i j:β} (hi:i∈s \ A) (hj:j∈s \ A)
   (T T':Finset β)(he:i≠j∨(A=∅ ∧ T=∅ ∧ T'=∅)):
   pairProd P v s A i j T T'∈M:=by
  refine Submodule.subset_span ⟨pairProd_mem P v hs ha hi hj T T',?_⟩
  intro a ha' z
  obtain⟨q,hq,hd⟩:=crossSite_ordinary (hcov a ha') hs ha hi hj T T' he
  exact⟨q,by rw[pairProd_jet,hq],hd⟩
 refine pair_generate M hv hp hs ?_
 intro A ha i hi j hj T T'
 by_cases hn:i=j
 swap
 · exact hraw ha hi hj T T' (Or.inl hn)
 subst j
 rw[pairedWord_eq P v ha hi T T']
 have hi':=(mem_sdiff.mp hi).1
 have horig:pairedWord P v (s.erase i) (fun _=>some (false,false))∈M:=by
  have he:i∈s \ (∅ : Finset β):=by simpa using hi'
  have h:=hraw (empty_subset _) he he ∅ ∅ (Or.inr ⟨rfl,rfl,rfl⟩)
  rw[pairedWord_eq P v (empty_subset _) he] at h
  simpa using h
 have hgen (rowSubset18:Finset β) (hx:rowSubset18⊆s.erase i) (u:β→Option (Bool×Bool))
   (hu:∀l∈s.erase i,l∉rowSubset18→u l=some (false,false)):
   pairedWord P v (s.erase i) u∈M:=by
  induction rowSubset18 using Finset.induction_on generalizing u with
  | empty=>
   suffices h:pairedWord P v (s.erase i) u =
     pairedWord P v (s.erase i) (fun _=>some (false,false)) by rwa[h]
   exact prod_congr rfl fun l hl=>by rw[hu l hl (notMem_empty _)]
  | @insert l rowSubset18 hl ih=>
   obtain⟨hl',hx'⟩:=insert_subset_iff.mp hx
   let B:=(s.erase i).erase l
   let q:=pairedWord P v B u
   have hs':B.card+1=m:=by
    have hh:=card_pos.mpr (show(s.erase i).Nonempty from ⟨l,hl'⟩)
    unfold B
    rw[card_erase_of_mem hl']
    rw[card_erase_of_mem hi',hs] at hh ⊢
    omega
   have hsplit (t:Option (Bool×Bool)):q*crossRow (P l) (v l) (P i) (v i) t∈M:=by
    refine Submodule.subset_span ⟨?_,fun a h z=>crossSite_split (hcov a h) hs hi' hl' u t z⟩
    have hh:=cross_mul (pairedWord_box P v B u) (crossRow_box (P l) (v l) (P i) (v i) t)
    rw[hs'] at hh
    exact hh
   let u':=fun j=>if j=l then some (false,false) else u j
   have hb:=ih hx' u' (by
    intro j hj hh
    unfold u'
    split
    · rfl
    next hn=>exact hu _ hj (by simp[hn,hh]))
   have hEq:pairedWord P v B u'=q:=by
    refine prod_congr rfl fun j hj=> ?_
    have hn:j≠l:=(mem_erase.mp hj).1
    simp[u',hn]
   have he (t:β→Option (Bool×Bool)):
     pairedWord P v (s.erase i) t=pairedWord P v B t *
      crossRow (P l) (v l) (P l) (v l) (t l):=by
    rw[pairedWord,←mul_prod_erase _ _ hl',mul_comm]
    rfl
   rw[he,hEq,show u' l=some (false,false) by simp[u'],crossRow,←mul_assoc] at hb
   have hl'':=mem_of_mem_erase hl'
   have hne:v l≠v i:=fun e=>(mem_erase.mp hl').1 (hv hl'' hi' e)
   obtain⟨h₂,h₃⟩:=cross_swap M (hp _ hl'') (hp _ hi') hne hb
    (fun c d=>by simpa only[crossRow,mul_assoc] using hsplit (some (c,d)))
    (by simpa only[crossRow,mul_assoc] using hsplit none)
   rw[he]
   rcases u l with _|⟨a,b⟩
   · exact h₃
   rw[crossRow,←mul_assoc]
   exact h₂ a b
 exact hgen _ (Subset.refl _) _ (fun _ h h'=>False.elim (h' h))
theorem cross_abstract(hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)(hcov:∀a∈Γ, ∃g,crossSite P v s m R k (v₀ a) g):
  ∃E:Finset U,Submodule.span F (E:Set U)=pairBox L m ∧
   ∀a∈Γ, ∀z:F, ∃g:L[X], ∀p∈E, ∃q:L[X],
    jet (v₀ a) z p=ι (g*q)∧q.natDegree≤R:=by
 choose! g hg using hcov
 obtain⟨E,hE,ht⟩:=
  Submodule.subset_span_finite_of_subset_span (cross_span hv hp hs hg)
 refine⟨E,le_antisymm (Submodule.span_le.mpr (fun _ h=>(hE h).1))
    (Submodule.span_le.mpr ht),?_⟩
 exact fun a ha z=>⟨g a,fun p hp=>(hE hp).2 a ha z⟩
end CrossSupport
variable{R:ℕ}{f g:L[X]}
def coveredRows(P v:β→ L[X])(s:Finset β)(R k:ℕ)(f g:L[X]):=
 (∃a∈s,f=v a∧g=valProd P v (s.erase a) ∅ f) ∨
 ((∀a∈s, ∀j∈s, ∀b,
   (overlapVal (P j) (v j) (v a) b).natDegree≤k+178295) ∧
  ∀a∈s, ∀T:Finset β, ∃q,valProd P v (s.erase a) T f=g*q ∧
    q.natDegree≤R)
theorem covered_centre(h:coveredRows P v s R k f g)(hi:i∈s):
  ∃q,valProd P v (s.erase i) ∅ f=g*q∧q.natDegree≤R+(k+178295):=by
 rcases h with ⟨a,ha,rfl,rfl⟩|⟨_,h⟩
 · by_cases hi':a=i
   · subst i
     exact⟨1,by simp⟩
   exact⟨0,by rw[valProd_self P v _ _ (mem_erase.mpr ⟨hi',ha⟩),mul_zero];simp⟩
 obtain⟨q,hq,hd⟩:=h i hi ∅
 exact⟨q,hq,by omega⟩
def rowEdge(P v:β→ L[X])(s T:Finset β)(i j:β):=
 MvPolynomial.C (ι (overlapVal (P j) (v j) (v i) false))*rowProd P v (s.erase i) T -
 MvPolynomial.C (ι (overlapVal (P j) (v j) (v i) true))*rowProd P v (s.erase i) (T.erase j)
theorem covered_edge(h:coveredRows P v s R k f g)(hi:i∈s)
  (hj:j∈s.erase i)(ht:j∈T)(z:F):
  ∃q,jet f z (rowEdge P v s T i j)=ι (g*q)∧q.natDegree≤R+(k+178295):=by
 simp only[rowEdge,map_sub,map_mul,jet_rowProd]
 simp only[jet,MvPolynomial.aeval_C,
  Algebra.algebraMap_self,RingHom.id_apply]
 rcases h with ⟨a,ha,rfl,rfl⟩|⟨hb,h⟩
 · refine⟨0,?_,by simp⟩
   by_cases hi':a=i
   · subst i
     rw[←map_mul,←map_mul,valProd_edge P v _ _ _ hj ht,sub_self,map_zero,mul_zero]
   rw[valProd_self P v _ T (mem_erase.mpr ⟨hi',ha⟩),
     valProd_self P v _ (T.erase j) (mem_erase.mpr ⟨hi',ha⟩)]
   simp
 obtain⟨q,hq,hd⟩:=h i hi T
 obtain⟨q',hq',hd'⟩:=h i hi (T.erase j)
 refine⟨q*overlapVal (P j) (v j) (v i) false-q'*overlapVal (P j) (v j) (v i) true,?_,?_⟩
 · rw[hq,hq']
   simp only[map_mul,map_sub]
   ring
 exact(natDegree_sub_le ..).trans (max_le
  (natDegree_mul_le.trans (Nat.add_le_add hd (hb i hi j (mem_of_mem_erase hj) false)))
  (natDegree_mul_le.trans (Nat.add_le_add hd' (hb i hi j (mem_of_mem_erase hj) true))))
variable{v₀ g₀:α→ L[X]}{Γ:Finset α}
def usableRows(v₀ g₀:α→ L[X])(Γ:Finset α)(m r b:ℕ):Set U:=
 {p | p∈firstBox L m r∧ ∀a∈Γ, ∀z:F, ∃q:L[X],
  jet (v₀ a) z p=ι (g₀ a*q)∧q.natDegree≤b}
theorem rows_span(hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)
  (hcov:∀a∈Γ,coveredRows P v s R k (v₀ a) (g₀ a))(r:ℕ):
  (tailset L m 0 r:Set U) ⊆
   Submodule.span F (usableRows v₀ g₀ Γ m r (R+(k+178295))):=by
 let M:=Submodule.span F (usableRows v₀ g₀ Γ m r (R+(k+178295)))
 have hraw {i:β} (hi:i∈s) {T:Finset β} (hT:T⊆s.erase i)
   (hr:T.card≤r):rowProd P v (s.erase i) T∈firstBox L m r:=by
  have e:(s.erase i).card=m:=by rw[card_erase_of_mem hi,hs];omega
  simpa only[e] using rowProd_mem P v hT hr
 have hgen {i:β} (hi:i∈s) {T:Finset β} (hT:T⊆s.erase i)
   (hr:T.card≤r):rowProd P v (s.erase i) T∈M:=by
  induction T using Finset.induction_on with
  | empty=>
   refine Submodule.subset_span ⟨hraw hi hT hr,?_⟩
   intro a ha z
   rw[jet_rowProd]
   obtain⟨q,hq,hd⟩:=covered_centre (hcov a ha) hi
   exact⟨q,congrArg ι hq,hd⟩
  | @insert j T hj ih=>
   obtain⟨hj',ht⟩:=insert_subset_iff.mp hT
   have hr':T.card≤r:=by rw[card_insert_of_notMem hj] at hr;omega
   have he:rowEdge P v s (insert j T) i j∈M:=by
    refine Submodule.subset_span ⟨?_,fun a ha=>covered_edge (hcov a ha) hi hj' (mem_insert_self ..)⟩
    rw[rowEdge,erase_insert hj]
    exact(firstBox L m r).sub_mem (row_scale _ (hraw hi hT hr) _) (row_scale _ (hraw hi ht hr') _)
   apply row_cancel M (overlap_nonzero hp hv hi hj')
   rw[rowEdge,erase_insert hj] at he
   simpa only[sub_add_cancel] using M.add_mem he
    (row_scale _ (ih ht hr') (overlapVal (P j) (v j) (v i) true))
 intro p hp'
 obtain⟨a,b,h₁,h₂,rfl⟩:=first_iff.mp hp'
 rw[←one_mul ((Y:U)^a*Z^b)]
 refine row_generate M hv hp hs ?_ h₁ h₂
 intro B hB hc T ht hr
 have he:∃i∈s,i∉B:=by
  by_contra! hn
  have hsub:s⊆B:=fun i hi=>hn i hi
  have:=card_le_card hsub
  omega
 obtain⟨i,hi,hn⟩:=he
 have eq:B=s.erase i:=by
  refine eq_of_subset_of_card_le ?_ (by rw[card_erase_of_mem hi,hs,hc];omega)
  exact fun j hj=>mem_erase.mpr ⟨fun e=>hn (e ▸ hj),hB hj⟩
 subst B
 rw[one_mul]
 exact hgen hi ht hr
theorem binary_abstract(hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)
  (hcov:∀a∈Γ, ∃g,coveredRows P v s R k (v₀ a) g):
  ∃B:ℕ→Finset U,
   (∀r,Submodule.span F (B r:Set U)=firstBox L m r) ∧
   ∀a∈Γ, ∀z:F, ∃g:L[X], ∀r:ℕ, ∀p∈B r, ∃q:L[X],
    jet (v₀ a) z p=ι (g*q)∧q.natDegree≤R+(k+178295):=by
 choose! g hg using hcov
 have hs' (r:ℕ):=
  Submodule.subset_span_finite_of_subset_span (rows_span hv hp hs hg r)
 choose B hB ht using hs'
 refine⟨B,fun r=>le_antisymm (Submodule.span_le.mpr (fun _ h=>(hB r h).1))
    (Submodule.span_le.mpr (ht r)),?_⟩
 exact fun a ha z=>⟨g a,fun r p hp=>(hB r hp).2 a ha z⟩
theorem clear_common_sq{D W:L[X]}(hd:D≠0)(hw:W≠0)(h:D.natDegree=178295)
  (hh:(m+1)*121265≤83849+W.natDegree):
  ∃g:L[X], ∀p:L[X],W^2∣D^2*p→p.natDegree≤ m*(k+178295) →
   ∃q,p=g*q∧q.natDegree≤(k+178295-2*121265)*m+2*140879:=by
 let c:=GCDMonoid.gcd (W^2) (D^2)
 obtain⟨g,hg⟩:c∣W^2:=gcd_dvd_left _ _
 have hww:=pow_ne_zero 2 hw
 have hn:c≠0:=left_ne_zero_of_mul (hg ▸ hww)
 have hn':g≠0:=right_ne_zero_of_mul (hg ▸ hww)
 have hcg:(W^2).natDegree=c.natDegree+g.natDegree:=by rw[hg,natDegree_mul hn hn']
 have hc:c.natDegree≤(D^2).natDegree:=
  natDegree_le_of_dvd (gcd_dvd_right (W^2) (D^2)) (pow_ne_zero 2 hd)
 rw[natDegree_pow] at hcg hc
 refine⟨g,fun p hp he=> ?_⟩
 have hq:W^2∣c*p:=dvd_gcd_mul_iff_dvd_mul.mpr hp
 rw[hg] at hq
 obtain⟨q,hq⟩:=(mul_dvd_mul_iff_left hn).mp hq
 refine⟨q,hq,?_⟩
 by_cases hq':q=0
 · simp[hq']
 rw[hq,natDegree_mul hn' hq'] at he
 have hr:m*(k+178295)≤(k+178295-2*121265)*m+(2*121265)*m:=by
  rw[←add_mul,mul_comm m]
  exact Nat.mul_le_mul_right m (by omega)
 omega
end TwoRows
variable{A:α→Bucket}{s Γ:Finset α}{m k:ℕ}
variable{v:α→ L[X]}{node word:Fin 262144→ L}
def binaryPole(node:Fin 262144→ L)(A:α→Bucket)(j:α):L[X]:=
 subVanishPoly node (A j)
theorem binary_outside(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178295)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (hs:s⊆Γ)(hc:s.card=m+1){i:α}(hi:i∈Γ)
  (hu:s.card*121265≤83849+load A s i):
  ∃g,coveredRows (binaryPole node A) v s ((k+178295-2*121265)*m+2*140879) k (v i) g:=by
 let D:=subVanishPoly node (A i)
 let f (j:α):=subVanishPoly node (A i ∩ A j)
 let W:= ∏j∈s,f j
 have hf (j:α) (_:j∈s):f j≠0:=subVanishPoly_ne_zero _ _
 have dw:W.natDegree=load A s i:=by
  unfold W
  rw[natDegree_prod s f hf]
  simp only[f,subVanishPoly_natDegree,load,shared]
 have dd:D.natDegree=178295:=by simp only[D,subVanishPoly_natDegree,hA i hi]
 obtain⟨g,hg⟩:=clear_common_sq (k:=k) (m:=m) (show D≠0 from subVanishPoly_ne_zero _ _)
  (show W≠0 from prod_ne_zero_iff.mpr hf) dd (by rwa[dw,←hc])
 have hd (j) (hj:j∈s):f j∣v i-v j:=by
  refine subVanishPoly_dvd_of_eval_eq_zero hn fun l hl=> ?_
  rw[Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
 have hdeg (j) (hj:j∈s):(binaryPole node A j).natDegree≤178295:=by
  simp only[binaryPole,subVanishPoly_natDegree,hA j (hs hj),le_refl]
 refine⟨g,Or.inr ⟨fun a ha j hj=>overlap_height (hdeg j hj) (hk j (hs hj)) (hk a (hs ha)),?_⟩⟩
 intro j hj T
 apply hg
 · have hvg:f j∣D:=by
    unfold f D subVanishPoly
    exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
   have hfg (l):f l∣binaryPole node A l:=by
    unfold f binaryPole subVanishPoly
    exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_right
   unfold W valProd
   rw[←mul_prod_erase s f hj,mul_pow,←Finset.prod_pow]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd hvg 2)
    (prod_dvd_prod_of_dvd _ _ fun l hl=>overlap_dvd (hfg l) (hd l (mem_of_mem_erase hl)) _)
 unfold valProd
 apply(natDegree_prod_le _ _).trans
 have ht:=sum_le_card_nsmul (s.erase j)
  (fun l=>(overlapVal (binaryPole node A l) (v l) (v i) (decide (l∈T))).natDegree)
  (k+178295) (fun l hl=>overlap_height (hdeg l (mem_of_mem_erase hl))
   (hk l (hs (mem_of_mem_erase hl))) (hk i hi) _)
 rwa[card_erase_of_mem hj,hc,smul_eq_mul,Nat.add_sub_cancel] at ht
theorem binary_frame(m:ℕ)(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178295)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:ℕ→Finset U,
   (∀r,Submodule.span F (B r:Set U)=firstBox L m r) ∧
   ∀a∈Γ, ∀z:F, ∃g:L[X], ∀r:ℕ, ∀p∈B r, ∃q:L[X],
    jet (v a) z p=ι (g*q) ∧
     q.natDegree≤(k+178295-2*121265)*m+2*140879+(k+178295):=by
 by_cases h:m+1≤Γ.card
 · obtain⟨s,hs,hc,hgood⟩:=balanced_family A hA h
   refine binary_abstract (P:=binaryPole node A) (hv.mono hs)
    (fun j hj=>subVanishPoly_ne_zero _ _) hc ?_
   intro i hi
   by_cases hi':i∈s
   · exact⟨_,Or.inl ⟨i,hi',rfl,rfl⟩⟩
   exact binary_outside hn hA he hk hs hc hi (hgood i hi hi')
 obtain⟨s,hs,hc⟩:=Infinite.exists_superset_card_eq (Γ.image v) (m+1)
  (card_image_le.trans (by omega))
 refine binary_abstract (v:=id) (P:=fun _=>1) (Function.injective_id.injOn)
  (fun _ _=>one_ne_zero) hc ?_
 exact fun i hi=>⟨_,Or.inl ⟨v i,hs (mem_image_of_mem v hi),rfl,rfl⟩⟩
theorem pair_common_four{D W:L[X]}(hd:D≠0)(hw:W≠0)(h:D.natDegree=178295)
  (hh:(m+1)*121265≤83849+W.natDegree):
  ∃g:L[X], ∀p:L[X],W^4∣D^4*p→p.natDegree≤2*m*(k+178295) →
   ∃q,p=g*q∧q.natDegree≤(k+178295-2*121265)*(2*m)+4*140879:=by
 let c:=GCDMonoid.gcd (W^4) (D^4)
 obtain⟨g,hg⟩:c∣W^4:=gcd_dvd_left _ _
 have hww:=pow_ne_zero 4 hw
 have hn:c≠0:=left_ne_zero_of_mul (hg ▸ hww)
 have hn':g≠0:=right_ne_zero_of_mul (hg ▸ hww)
 have hcg:(W^4).natDegree=c.natDegree+g.natDegree:=by rw[hg,natDegree_mul hn hn']
 have hc:c.natDegree≤(D^4).natDegree:=
  natDegree_le_of_dvd (gcd_dvd_right (W^4) (D^4)) (pow_ne_zero 4 hd)
 rw[natDegree_pow] at hcg hc
 refine⟨g,fun p hp he=> ?_⟩
 have hq:W^4∣c*p:=dvd_gcd_mul_iff_dvd_mul.mpr hp
 rw[hg] at hq
 obtain⟨q,hq⟩:=(mul_dvd_mul_iff_left hn).mp hq
 refine⟨q,hq,?_⟩
 by_cases hq':q=0
 · simp[hq']
 rw[hq,natDegree_mul hn' hq'] at he
 have hr:2*m*(k+178295)≤(k+178295-2*121265)*(2*m)+(2*121265)*(2*m):=by
  rw[←add_mul,mul_comm (2*m)]
  exact Nat.mul_le_mul_right (2*m) (by omega)
 omega
theorem pair_outside(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178295)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (hs:s⊆Γ)(hc:s.card=m+1){i:α}(hi:i∈Γ)
  (hu:s.card*121265≤83849+load A s i):
  ∃g,crossSite (binaryPole node A) v s m ((k+178295-2*121265)*(2*m)+4*140879) k (v i) g:=by
 let D:=subVanishPoly node (A i)
 let f (j:α):=subVanishPoly node (A i ∩ A j)
 let W:= ∏j∈s,f j
 have hf (j:α) (_:j∈s):f j≠0:=subVanishPoly_ne_zero _ _
 have dw:W.natDegree=load A s i:=by
  unfold W
  rw[natDegree_prod s f hf]
  simp only[f,subVanishPoly_natDegree,load,shared]
 have dd:D.natDegree=178295:=by simp only[D,subVanishPoly_natDegree,hA i hi]
 obtain⟨g,hg⟩:=pair_common_four (k:=k) (m:=m) (show D≠0 from subVanishPoly_ne_zero _ _)
  (show W≠0 from prod_ne_zero_iff.mpr hf) dd (by rwa[dw,←hc])
 have hd (j) (hj:j∈s):f j∣v i-v j:=by
  refine subVanishPoly_dvd_of_eval_eq_zero hn fun l hl=> ?_
  rw[Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
 have hdeg (j) (hj:j∈s):(binaryPole node A j).natDegree≤178295:=by
  simp only[binaryPole,subVanishPoly_natDegree,hA j (hs hj),le_refl]
 have hv (j) (hj:j∈s):=hk j (hs hj)
 have hvg (j) (_:j∈s):f j∣D:=by
  unfold f D subVanishPoly
  exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
 have hfg (j) (_:j∈s):f j∣binaryPole node A j:=by
  unfold f binaryPole subVanishPoly
  exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_right
 exact⟨g,Or.inr ⟨hdeg,hv,hk i hi,D,f,hvg,hfg,hd,hg⟩⟩
theorem pair_frame(m:ℕ)(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178295)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃E:Finset U,Submodule.span F (E:Set U)=pairBox L m ∧
   ∀a∈Γ, ∀z:F, ∃g:L[X], ∀p∈E, ∃q:L[X],
    jet (v a) z p=ι (g*q) ∧
     q.natDegree≤(k+178295-2*121265)*(2*m)+4*140879:=by
 by_cases h:m+1≤Γ.card
 · obtain⟨s,hs,hc,hgood⟩:=balanced_family A hA h
   refine cross_abstract (k:=k) (P:=binaryPole node A) (hv.mono hs)
    (fun j hj=>subVanishPoly_ne_zero _ _) hc ?_
   intro i hi
   by_cases hi':i∈s
   · exact⟨_,Or.inl ⟨i,hi',rfl,rfl⟩⟩
   exact pair_outside hn hA he hk hs hc hi (hgood i hi hi')
 obtain⟨s,hs,hc⟩:=Infinite.exists_superset_card_eq (Γ.image v) (m+1)
  (card_image_le.trans (by omega))
 refine cross_abstract (k:=k) (v:=id) (P:=fun _=>1) (Function.injective_id.injOn)
  (fun _ _=>one_ne_zero) hc ?_
 exact fun i hi=>⟨_,Or.inl ⟨v i,hs (mem_image_of_mem v hi),rfl,rfl⟩⟩
theorem row_tensor_span{B E H:Finset U}
  (h:Submodule.span F (E:Set U)=Submodule.span F (H:Set U)):
  Submodule.span F (Finset.image₂ (· * ·) B E:Set U) =
   Submodule.span F (Finset.image₂ (· * ·) B H:Set U):=by
 have mono (V W:Finset U) (e:Submodule.span F (V:Set U)=Submodule.span F (W:Set U)):
   Submodule.span F (Finset.image₂ (· * ·) B V:Set U) ≤
   Submodule.span F (Finset.image₂ (· * ·) B W:Set U):=by
  apply Submodule.span_le.mpr
  intro p hp
  obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
  have hb':b∈Submodule.span F (W:Set U):=e ▸ Submodule.subset_span hb
  rw[mul_comm]
  refine span_mul _ _ ?_ _ hb'
  intro q hq
  rw[mul_comm]
  exact Submodule.subset_span (Finset.mem_image₂.mpr ⟨a,ha,q,hq,rfl⟩)
 exact le_antisymm (mono _ _ h) (mono _ _ h.symm)
/-- Choose the shorter of the direct tail and the basis built from
products of the two contact rows. The common factor for the latter
is independent of the derivative budget. -/
theorem balanced_binary{d t u w:ℕ}(htd:t≤d)
  (hn:Function.Injective node)(hA:∀i∈Γ,178295≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' Support4Cap d t u w 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121265)*(d-t)+140879 +
     min (k*t) ((k+178295-2*121265)*(t-u)+2*140879+(k+178295)+k*min t u):=by
 by_cases cmp:k*t≤(k+178295-2*121265)*(t-u)+2*140879+(k+178295)+k*min t u
 · rw[min_eq_left cmp]
   exact balanced_unary htd hn hA he hv hk
 rw[min_eq_right (le_of_not_ge cmp)]
 choose! A' hs hc using fun i hi=>exists_subset_card_eq (hA i hi)
 obtain⟨B,hB,huse⟩:=balanced_powers (d-t) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 obtain⟨H,hH,huse'⟩:=binary_frame (t-u) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 obtain⟨E,hE,huse''⟩:=lift_binary (t:=t) (u:=u) (w:=w) hH hk huse'
 refine⟨Finset.image₂ (· * ·) B E,(row_tensor_span hE).trans (product_span htd hB),?_⟩
 intro i hi z
 obtain⟨g,hg⟩:=huse i hi z
 obtain⟨g',hg'⟩:=huse'' i hi z
 refine⟨g*g',fun p hp=> ?_⟩
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
 obtain⟨q,hq,h₀⟩:=hg a ha
 obtain⟨r,hr,h₁⟩:=hg' b hb
 refine⟨q*r,?_,natDegree_mul_le.trans (Nat.add_le_add h₀ h₁)⟩
 rw[map_mul,hq,hr,←map_mul,mul_mul_mul_comm]
theorem pair_tail_eq{t u:ℕ}(ht:2*u≤t):
  Finset.image₂ (· * ·) (tailset L (t-2*u) 0 (t-2*u)) (tailset L (2*u) u (2*u)) =
   tailset L t u t:=by
 ext p
 constructor
 · intro hp
   obtain⟨x,hx,y,hy,rfl⟩:=Finset.mem_image₂.mp hp
   obtain⟨a,b,ha,hb,rfl⟩:=first_iff.mp hx
   obtain⟨i,j,c,hi,hj,hc,rfl⟩:=binary_tail_spec.mp hy
   refine binary_tail_spec.mpr ⟨a+i,b+j,c,by omega,by omega,hc,?_⟩
   rw[pow_add,pow_add]
   ring
 intro hp
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=binary_tail_spec.mp hp
 let j:=min b (2*u-2*c)
 let i:=min a (2*u-c-j)
 have hj:j≤b:=min_le_left _ _
 have hi:i≤a:=min_le_left _ _
 have he:a-i+(b-j)≤t-2*u:=by unfold i j;clear * - ht ha hb hc hj; omega
 refine Finset.mem_image₂.mpr ⟨_,first_iff.mpr ⟨a-i,b-j,he,by omega,rfl⟩,
  _,binary_tail_spec.mpr ⟨i,j,c,by unfold i j;omega,by unfold j;clear * - ht hc hj hi; omega,hc,rfl⟩,?_⟩
 rw[←mul_assoc,mul_mul_mul_comm,←pow_add,←pow_add,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]
theorem balanced_pair{d t u:ℕ}(htd:t≤d)(ht:2*u≤t)
  (hn:Function.Injective node)(hA:∀i∈Γ,178295≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' Support4Cap d t u t 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121265)*(d-t)+140879 +
     ((k+178295-2*121265)*(2*u)+4*140879+k*(t-2*u)):=by
 choose! A' hs hc using fun i hi=>exists_subset_card_eq (hA i hi)
 obtain⟨B,hB,huse⟩:=balanced_powers (d-t) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 obtain⟨E,hE,huse'⟩:=pair_frame u hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 unfold pairBox at hE
 let H:=Finset.image₂ (· * ·) (tailset L (t-2*u) 0 (t-2*u)) E
 have hH:Submodule.span F (H:Set U)=Submodule.span F (tailset L t u t:Set U):=by
  unfold H
  rw[row_tensor_span hE,pair_tail_eq ht]
 refine⟨Finset.image₂ (· * ·) B H,(row_tensor_span hH).trans (product_span htd hB),?_⟩
 intro i hi z
 obtain⟨g,hg⟩:=huse i hi z
 obtain⟨g',hg'⟩:=huse' i hi z
 refine⟨g*g',fun p hp=> ?_⟩
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
 obtain⟨e,he',f,hf,rfl⟩:=Finset.mem_image₂.mp hb
 obtain⟨q,hq,h₀⟩:=hg a ha
 obtain⟨r,hr,h₁⟩:=hg' f hf
 obtain⟨l,hl,h₂⟩:=tail_jet _ he' _ (hk i hi) z
 refine⟨q*(r*l),?_,natDegree_mul_le.trans (Nat.add_le_add h₀
  (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)))⟩
 rw[map_mul,map_mul,hq,hr,hl,←map_mul,←map_mul]
 congr 1
 ring
theorem balanced{d t u w:ℕ}(htd:t≤d)
  (hn:Function.Injective node)(hA:∀i∈Γ,178295≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' Support4Cap d t u w 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121265)*(d-t)+140879 +
     (let b:=min (k*t) ((k+178295-2*121265)*(t-u)+2*140879+(k+178295)+k*min t u)
      if w=t∧2*u≤t∧t≤2*u+1 then
       min b ((k+178295-2*121265)*(2*u)+4*140879+k*(t-2*u))
      else b):=by
 by_cases h:w=t∧2*u≤t∧t≤2*u+1
 · simp only[if_pos h]
   by_cases cmp:min (k*t) ((k+178295-2*121265)*(t-u)+2*140879+(k+178295)+k*min t u) ≤
     (k+178295-2*121265)*(2*u)+4*140879+k*(t-2*u)
   · rw[min_eq_left cmp]
     exact balanced_binary htd hn hA he hv hk
   rw[min_eq_right (le_of_not_ge cmp),h.1]
   exact balanced_pair htd h.2.1 hn hA he hv hk
 simp only[if_neg h]
 exact balanced_binary htd hn hA he hv hk
end Koala7014.ShiftedBasis.RevisedCompression
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzLifts -/
namespace Quartz72.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nae7 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1 scaled_max_le_Kcost1)
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
lemma fieldHom_injective{E₁ E₂:Type*} [Field E₁][Field E₂](f:E₁ →+* E₂):
  Function.Injective f:=fun a b h=>by
 by_contra hne
 have h1:=congr_arg f (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
 rw[map_mul,map_sub,map_one,h,sub_self,zero_mul] at h1
 exact zero_ne_one h1
lemma exists_finPlace_of_jetPoint{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)
  (pt:Fin 4→BaseField)
  (hpt_vanish:∀f∈C,MvPolynomial.aeval pt f=0)
  (zL:L)(hpt3:pt 3=algebraMap (Polynomial L) BaseField (Polynomial.C zL)):
  ∃v:IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
   v.asIdeal.under (RatFunc L)[X] =
    Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]) ∧
   (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1) ∧
   (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC))
    (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
     (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)))<1):=by
 let ev:Poly4 →+* BaseField:=(MvPolynomial.aeval pt).toRingHom
 have hev_congr:∀p q:Poly4,evalFX hC p=evalFX hC q→ev p=ev q:=fun p q hEq=>by
  have hsub:p-q∈C:=by
   rw[←ker_evalFX hC,RingHom.mem_ker,map_sub,hEq,sub_self]
  have h0:ev (p-q)=0:=hpt_vanish (p-q) hsub
  rw[map_sub] at h0
  exact sub_eq_zero.mp h0
 let A:Subring (FiberX L (CurveK4 C hC)):=(evalFX hC).range
 let φ_pt:A →+* BaseField:=
  { toFun:=fun x=>ev x.2.choose
    map_one':=by
     have hEq:evalFX hC (1:A).2.choose=evalFX hC 1:=by
      rw[(1:A).2.choose_spec,map_one];rfl
     rw[hev_congr _ 1 hEq,map_one]
    map_mul':=fun x y=>by
     have hEq:evalFX hC (x*y).2.choose=evalFX hC (x.2.choose*y.2.choose):=by
      rw[(x*y).2.choose_spec,map_mul,x.2.choose_spec,y.2.choose_spec];rfl
     rw[hev_congr _ _ hEq,map_mul]
    map_zero':=by
     have hEq:evalFX hC (0:A).2.choose=evalFX hC 0:=by
      rw[(0:A).2.choose_spec,map_zero];rfl
     rw[hev_congr _ 0 hEq,map_zero]
    map_add':=fun x y=>by
     have hEq:evalFX hC (x+y).2.choose=evalFX hC (x.2.choose+y.2.choose):=by
      rw[(x+y).2.choose_spec,map_add,x.2.choose_spec,y.2.choose_spec];rfl
     rw[hev_congr _ _ hEq,map_add] }
 have hφ_eval:∀p:Poly4,φ_pt ⟨evalFX hC p,⟨p,rfl⟩⟩=ev p:=fun p=>
  hev_congr _ p (⟨p,rfl⟩:∃q,evalFX hC q=evalFX hC p).choose_spec
 let I:Ideal A:=RingHom.ker φ_pt
 have hI_ne_top:I≠ ⊤ := fun htop=>by
  have h1:(1:A)∈I:=by rw[htop];trivial
  rw[RingHom.mem_ker,map_one] at h1
  exact one_ne_zero h1
 obtain⟨V,hA_le_V,hI_nonunits⟩:=
  Ideal.image_subset_nonunits_valuationSubring (K:=FiberX L (CurveK4 C hC)) I hI_ne_top
 have hPoly4_V:∀p:Poly4,evalFX hC p∈V:=fun p=>hA_le_V ⟨p,rfl⟩
 have hRF_V:∀r:RatFunc L,algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) r∈V:=
  fun r=>by
   have hEq:algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) r =
     evalFX hC (MvPolynomial.C (baseFieldEquivRatFunc.symm r)):=by
    rw[evalFX_C,AlgEquiv.apply_symm_apply]
   rw[hEq];exact hPoly4_V _
 have hsub_nonunits:∀p:Poly4,
   evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
     (baseFieldEquivRatFunc (MvPolynomial.aeval pt p))∈V.nonunits:=fun p=>by
  let q:Poly4:=p-MvPolynomial.C (MvPolynomial.aeval pt p)
  have hq_eq:evalFX hC q =
    evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
     (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)):=by
   dsimp only[q];rw[map_sub,evalFX_C]
  rw[←hq_eq]
  refine hI_nonunits ⟨⟨evalFX hC q,⟨q,rfl⟩⟩, ?_,rfl⟩
  show φ_pt ⟨evalFX hC q,⟨q,rfl⟩⟩=0
  rw[hφ_eval q]
  change MvPolynomial.aeval pt (p-MvPolynomial.C (MvPolynomial.aeval pt p))=0
  rw[map_sub,MvPolynomial.aeval_C,Algebra.algebraMap_self,RingHom.id_apply,sub_self]
 have hbase_zL:baseFieldEquivRatFunc (pt 3)=RatFunc.C zL:=by
  rw[hpt3,baseFieldEquivRatFunc_algebraMap];rfl
 have hz_nonunits:
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
   algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)∈V.nonunits:=by
  have h:=hsub_nonunits (MvPolynomial.X (3:Fin 4))
  rwa[evalFX_X3 hC,MvPolynomial.aeval_X,hbase_zL] at h
 have hz_diff_ne:
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L)) -
   algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)≠0:=by
  have hrew:
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L)) -
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (RatFunc.X-RatFunc.C (RatFunc.C zL)):=by
   rw[map_sub];congr 1
  rw[hrew]
  refine(map_ne_zero_iff _
   (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))))).mpr ?_
  rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
  exact(map_ne_zero_iff _ (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
   (Polynomial.X_sub_C_ne_zero (RatFunc.C zL))
 have hV_ne_top:V≠ ⊤ := fun htop=>by
  have hlt1:V.valuation (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))<1:=hz_nonunits
  have hinvV:(algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))⁻¹∈V:=by
   rw[htop];trivial
  have hinv_le1:V.valuation
    (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))⁻¹≤1:=
   V.valuation_le_one ⟨_,hinvV⟩
  have hmul:=mul_le_mul' (le_refl (V.valuation
   (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)))) hinv_le1
  rw[←map_mul,mul_inv_cancel₀ hz_diff_ne,map_one,mul_one] at hmul
  exact not_le_of_gt hlt1 hmul
 obtain⟨P,hP_eq,_⟩:=
  SurfaceInter7000.exists_unique_place_of_valuationSubring (C:=RatFunc L)
   (L:=FiberX L (CurveK4 C hC)) V hRF_V hV_ne_top
 cases hP_case:P with
 | inr w=>
  exfalso
  have hz_in_V:
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (RatFunc.X:RatFunc (RatFunc L))∈V:=by
   rw[←evalFX_X3 hC];exact hPoly4_V (MvPolynomial.X 3)
  rw[←hP_eq,hP_case,Valuation.mem_valuationSubring_iff] at hz_in_V
  have hX0:
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (RatFunc.X:RatFunc (RatFunc L))≠0:=
   (map_ne_zero_iff _
    (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))))).mpr
    RatFunc.X_ne_zero
  have hp:=congr_arg (fun D:Divisor (RatFunc L) (FiberX L (CurveK4 C hC))=>D (Sum.inr w))
   (poleDivElem_X (F:=RatFunc L) (K:=FiberX L (CurveK4 C hC)))
  rw[poleDivElem_apply hX0,poleDivX_inr] at hp
  have hram:=Place.ramificationIdx_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w)
  change 1≤w.asIdeal.ramificationIdx (InftyRing (RatFunc L)) at hram
  have hord_neg:Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w)
    (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X)<0:=by clear * - hC hp hram; omega
  rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w) hX0,
   ←WithZero.exp_zero,WithZero.exp_le_exp] at hz_in_V
  clear * - hC hz_in_V hord_neg; omega
 | inl v=>
  rw[hP_case] at hP_eq
  have hval_le_iff:
    ∀x:FiberX L (CurveK4 C hC),v.valuation (FiberX L (CurveK4 C hC)) x≤1↔x∈V:=
   fun x=>by rw[←hP_eq];exact(Valuation.mem_valuationSubring_iff _ x).symm
  have hval_lt_of_nonunits:∀x:FiberX L (CurveK4 C hC),
    x∈V.nonunits→v.valuation (FiberX L (CurveK4 C hC)) x<1:=fun x hx=>by
   have hxV:x∈V:=V.nonunits_subset hx
   have hle:v.valuation (FiberX L (CurveK4 C hC)) x≤1:=(hval_le_iff x).mpr hxV
   refine lt_of_le_of_ne hle fun heq=> ?_
   have hx0:x≠0:=fun h0=>by rw[h0,map_zero] at heq;exact zero_ne_one heq
   have hinvV:x⁻¹∈V:=(hval_le_iff x⁻¹).mp (by rw[map_inv₀,heq,inv_one])
   have hlt1:V.valuation x<1:=hx
   have hinv_le1:V.valuation x⁻¹≤1:=V.valuation_le_one ⟨x⁻¹,hinvV⟩
   have hmul:=mul_le_mul' (le_refl (V.valuation x)) hinv_le1
   rw[←map_mul,mul_inv_cancel₀ hx0,map_one,mul_one] at hmul
   exact not_le_of_gt hlt1 hmul
  have hunder:v.asIdeal.under (RatFunc L)[X] =
    Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]):=by
   have hirr:Irreducible (Polynomial.X-Polynomial.C (RatFunc.C zL):(RatFunc L)[X]):=
    Polynomial.irreducible_X_sub_C (RatFunc.C zL)
   have hmax:(Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:
     Set (RatFunc L)[X])).IsMaximal:=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
   have hmem:Polynomial.X-Polynomial.C (RatFunc.C zL)∈v.asIdeal.under (RatFunc L)[X]:=by
    rw[Ideal.mem_comap, ←v.intValuation_lt_one_iff_mem,
     ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap
      (K:=FiberX L (CurveK4 C hC))]
    change v.valuation (FiberX L (CurveK4 C hC))
     (algebraMap (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) (FiberX L (CurveK4 C hC))
      (algebraMap (RatFunc L)[X] (O_fin (RatFunc L) (FiberX L (CurveK4 C hC)))
       (Polynomial.X-Polynomial.C (RatFunc.C zL))))<1
    rw[←IsScalarTower.algebraMap_apply (RatFunc L)[X]
     (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) (FiberX L (CurveK4 C hC)),map_sub]
    have hXeq:algebraMap (RatFunc L)[X] (FiberX L (CurveK4 C hC)) Polynomial.X =
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X:=by
     rw[IsScalarTower.algebraMap_apply (RatFunc L)[X] (RatFunc (RatFunc L))
      (FiberX L (CurveK4 C hC))]
     rfl
    have hCeq:
      algebraMap (RatFunc L)[X] (FiberX L (CurveK4 C hC)) (Polynomial.C (RatFunc.C zL)) =
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL):=
     (IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc L)[X]
      (FiberX L (CurveK4 C hC)) (RatFunc.C zL)).symm
    rw[hXeq,hCeq]
    exact hval_lt_of_nonunits _ hz_nonunits
   have hle:Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]) ≤
     v.asIdeal.under (RatFunc L)[X]:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
   have hne_top:v.asIdeal.under (RatFunc L)[X]≠ ⊤ := fun htop=>
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal
     (show(1:O_fin (RatFunc L) (FiberX L (CurveK4 C hC)))∈v.asIdeal from by
      have h1:(1:(RatFunc L)[X])∈v.asIdeal.under (RatFunc L)[X]:=by
       rw[htop];trivial
      simpa using h1) isUnit_one)
   exact(hmax.eq_of_le hne_top hle).symm
  exact⟨v,hunder,fun p=>(hval_le_iff _).mpr (hPoly4_V p),
   fun p=>hval_lt_of_nonunits _ (hsub_nonunits p)⟩
lemma toFX_aeval_Xk{K':Type*} [Field K'][Algebra L K']
  [Algebra (K0Field L) K'][IsScalarTower L (K0Field L) K'](p:Polynomial L):
  toFX L K' (Polynomial.aeval (R:=L) (Xk L K') p) =
   algebraMap (RatFunc L) (FiberX L K') (algebraMap (Polynomial L) (RatFunc L) p):=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,map_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
   Polynomial.aeval_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
   RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  congr 1
  · rw[IsScalarTower.algebraMap_apply L (K0Field L) K'];rfl
lemma residue_eq_aeval_of_place_val_lt{K':Type*} [Field K'][Algebra L K']
  [Algebra (K0Field L) K'][IsScalarTower L (K0Field L) K']
  [FiniteDimensional (K0Field L) K'][Algebra.IsSeparable (K0Field L) K']
  (S:SmoothProjSurface L K')(hnoX:NoBasePt S (Xk L K'))
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D })
  (x:K')(p:Polynomial L)
  (hx_le:Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D) (toFX L K' x)≤1)
  (hlt:Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
   (toFX L K' x-algebraMap (RatFunc L) (FiberX L K') (algebraMap L[X] (RatFunc L) p))<1):
  ∃(hxD:x∈D.1.1) (hXD:Xk L K'∈D.1.1),
   IsLocalRing.residue D.1.1 ⟨x,hxD⟩ =
    Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K',hXD⟩) p:=by
 have hxD:x∈D.1.1:=by
  have hsub:=horizPrimeDivEquivPlace_subring S hnoX D
  have hm:x∈dvrValuationSubring D.1.1:=by rw[hsub];exact hx_le
  exact hm
 have hXD:Xk L K'∈D.1.1:=by
  have h:=D.2 (RatFunc.X:RatFunc L)
  rwa[baseHomX_X] at h
 refine⟨hxD,hXD, ?_⟩
 let aX:D.1.1:=⟨Xk L K',hXD⟩
 have haeval_val:(Polynomial.aeval (R:=L) aX p).1=Polynomial.aeval (R:=L) (Xk L K') p:=
  (Polynomial.aeval_algHom_apply D.1.1.val aX p).symm
 have hdiff_in_D:x-Polynomial.aeval (R:=L) (Xk L K') p∈D.1.1:=by
  rw[←haeval_val];exact D.1.1.sub_mem hxD (Polynomial.aeval aX p).2
 have hdiff_max:
   (⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1)∈IsLocalRing.maximalIdeal D.1.1:=by
  by_cases h0:x-Polynomial.aeval (R:=L) (Xk L K') p=0
  · have hsub0:(⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1)=0:=
     Subtype.ext (by change x-(Polynomial.aeval (R:=L) aX p).1=0;rw[haeval_val];exact h0)
    rw[hsub0];exact(IsLocalRing.maximalIdeal D.1.1).zero_mem
  · have hord_pos:0<S.ordVal D.1 (x-Polynomial.aeval (R:=L) (Xk L K') p):=by
     rw[horizPrimeDivEquivPlace_ord S hnoX D]
     have hfx0:toFX L K' (x-Polynomial.aeval (R:=L) (Xk L K') p)≠0:=
      (map_ne_zero_iff (toFX L K') (toFX L K').injective).mpr h0
     have hlt':Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
       (toFX L K' (x-Polynomial.aeval (R:=L) (Xk L K') p))<1:=by
      rw[map_sub,toFX_aeval_Xk];exact hlt
     rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K') _ hfx0,
      ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt'
     omega
    have hmem_m:=((dvrOrd_pos_iff D.1.1 h0).mp hord_pos).2
    have hEq_sub:(⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1) =
      ⟨x-Polynomial.aeval (R:=L) (Xk L K') p,hdiff_in_D⟩:=
     Subtype.ext (by change x-(Polynomial.aeval (R:=L) aX p).1=_;rw[haeval_val])
    rwa[hEq_sub]
 rw[←sub_eq_zero]
 have hres_aeval:∀q:Polynomial L,
   Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
    IsLocalRing.residue D.1.1 (Polynomial.aeval (R:=L) aX q):=fun q=>by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_X,
    map_mul,map_pow]
   rfl
 rw[hres_aeval p, ←map_sub]
 exact(IsLocalRing.residue_eq_zero_iff _).mpr hdiff_max
lemma residue_aeval_ne_zero_of_ne_zero{K':Type*} [Field K'][Algebra L K']
  [Algebra (K0Field L) K'][IsScalarTower L (K0Field L) K']
  [FiniteDimensional (K0Field L) K'][Algebra.IsSeparable (K0Field L) K']
  (S:SmoothProjSurface L K')
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D })
  (p:Polynomial L)(hp:p≠0)(hXD:Xk L K'∈D.1.1):
  Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K',hXD⟩) p≠0:=by
 let r:RatFunc L:=algebraMap L[X] (RatFunc L) p
 have hr0:r≠0:=(map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp
 have hmem_r:baseHomX L K' r∈D.1.1:=D.2 r
 have hmem_rinv:baseHomX L K' r⁻¹∈D.1.1:=D.2 r⁻¹
 have hprod:(⟨baseHomX L K' r,hmem_r⟩:D.1.1)*⟨baseHomX L K' r⁻¹,hmem_rinv⟩=1:=by
  apply Subtype.ext
  change baseHomX L K' r*baseHomX L K' r⁻¹=1
  rw[←map_mul,mul_inv_cancel₀ hr0,map_one]
 have hres_ne:IsLocalRing.residue D.1.1 ⟨baseHomX L K' r,hmem_r⟩≠0:=fun h0=>by
  have h1:=congr_arg (IsLocalRing.residue D.1.1) hprod
  rw[map_mul,map_one,h0,zero_mul] at h1
  exact zero_ne_one h1
 let aX:D.1.1:=⟨Xk L K',hXD⟩
 have hres_aeval:∀q:Polynomial L,
   Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
    IsLocalRing.residue D.1.1 (Polynomial.aeval (R:=L) aX q):=fun q=>by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_X,
    map_mul,map_pow]
   rfl
 have haeval_eq:Polynomial.aeval (R:=L) aX p=⟨baseHomX L K' r,hmem_r⟩:=by
  apply Subtype.ext
  change D.1.1.val (Polynomial.aeval (R:=L) aX p)=baseHomX L K' (algebraMap L[X] (RatFunc L) p)
  rw[←Polynomial.aeval_algHom_apply D.1.1.val aX p,baseHomX_poly]
  rfl
 rw[hres_aeval p,haeval_eq]
 exact hres_ne
def mobile4CapFinset{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):Finset (CurveK4 C hC):=
 (((Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset).image
  fun m=>CurveK4.fromPoly4 C hC (MvPolynomial.monomial m (1:BaseField))).filter (· ≠ 0)
lemma exists_exp_of_mem_mobile4CapFinset{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){x:CurveK4 C hC}(hx:x∈mobile4CapFinset hC):
  ∃e∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
   x=CurveK4.fromPoly4 C hC (MvPolynomial.monomial e (1:BaseField)):=by
 obtain⟨e,he,hEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
 exact⟨e,(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp he,hEq.symm⟩
lemma mobile4Cap_spans_FX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  Submodule.span (RatFunc (RatFunc L))
   (((mobile4CapFinset hC).image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
    Set (FiberX L (CurveK4 C hC)))= ⊤ := by
 rw[eq_top_iff, ←support4Cap3_spans_curveK hC]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 dsimp only
 by_cases hm0:CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) (1:BaseField))=0
 · rw[hm0,map_zero]
   exact Submodule.zero_mem _
 · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
   refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨embed3 m, ?_,rfl⟩,hm0⟩
   refine(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr ?_
   simpa[Support4Cap,nae7,embed3] using hm
lemma mobile4Cap_missing_lifts_bound(keep:Keep)
  (M:Model){Γ:Finset K}(F:Family M Γ)
  {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}(hC:IsolatedCurve22J_7014 T k L0 C)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberX L (CurveK4 C hC))) ≤
   2*Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=by
 dsimp only
 let S_fin:=mobile4CapFinset hC
 have hS_rr_FX:((S_fin.image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
   Set (FiberX L (CurveK4 C hC))) ⊆
   (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):
    Set (FiberX L (CurveK4 C hC))):=by
  rintro _ hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_mobile4CapFinset hC hx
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
   (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hb_span,mobile4Cap_spans_FX hC])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  (Module.finrank_eq_card_basis b_basis).symm
 let e_b:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) ≃ b:=
  (Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) →
   FiberX L (CurveK4 C hC):=
  fun i=>(e_b i:FiberX L (CurveK4 C hC))
 have hs_exp:∀i, ∃e∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
   s i=evalFX hC (MvPolynomial.monomial e (1:BaseField)):=fun i=>by
  have hmem:s i∈S_fin.image (toFX L (CurveK4 C hC)):=Finset.mem_coe.mp (hb_sub (e_b i).2)
  obtain⟨x,hx,hEq⟩:=Finset.mem_image.mp hmem
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_mobile4CapFinset hC hx
  exact⟨e,he,hEq.symm⟩
 let mkZ:K→RatFunc L:=fun γ=>RatFunc.C (algebraMap K L (M.label γ))
 have hmkZ_inj:Function.Injective mkZ:=fun γ₁ γ₂ h=>by
  have h1:Polynomial.C (algebraMap K L (M.label γ₁)) =
    Polynomial.C (algebraMap K L (M.label γ₂)):=
   IsFractionRing.injective L[X] (RatFunc L) h
  have h2:M.label γ₁=M.label γ₂:=(algebraMap K L).injective (Polynomial.C_injective h1)
  unfold Model.label at h2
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
   have hΔ_nn:0≤poleDiv4Cap hC (Sum.inl (v_of γ)):=poleDivOfSet_nonneg hC _ _
   by_cases hΔ0:poleDiv4Cap hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨baseFieldEquivRatFunc
        (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.monomial e (1:BaseField))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rwa[hT_card] at hbound
end
/- QuartzMobile -/
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
abbrev ShortFrame(L0:Cap4) (Q:Finset Poly4):Prop:=
 Submodule.span BaseField (Q:Set Poly4) =
  Submodule.span BaseField ((fun m=>MvPolynomial.monomial m (1:BaseField)) ''
   Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0)
lemma ShortFrame.one{L0:Cap4}{Q:Finset Poly4}(h:ShortFrame L0 Q):
  (1:Poly4)∈Submodule.span BaseField (Q:Set Poly4):=by
 rw[h]
 refine Submodule.subset_span ⟨0, ?_, ?_⟩
 · simp[Koala7014.ShiftedBasis.Support4Cap]
 · exact(congr_fun (MvPolynomial.monomial_zero' (R:=BaseField) (σ:=Fin 4)) 1).trans
    (map_one MvPolynomial.C)
lemma ShortFrame.exists_nonzero{L0:Cap4}{Q:Finset Poly4}(h:ShortFrame L0 Q)
  (x:Fin 4→BaseField):
  ∃P∈Q,MvPolynomial.aeval x P≠0:=by
 by_contra! h0
 have hh:MvPolynomial.aeval x (1:Poly4)=0:=by
  refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval x p=0)
   (fun p hp=>h0 p hp) (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c p _ hp=>by rw[map_smul,hp,smul_zero]) h.one
 exact one_ne_zero ((map_one _).symm.trans hh)
lemma ShortFrame.selected{L0:Cap4}{Q:Finset Poly4}(h:ShortFrame L0 Q)
  (htd:L0.2.1≤L0.1){keep:Keep}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family M Γ)(γ:K)
  (P:Poly4)(hP:P∈Q):
  MvPolynomial.aeval (selectedJet keep M F γ) P=MvPolynomial.aeval (jetPoint M F γ) P:=by
 have hm:P∈Submodule.span BaseField (Q:Set Poly4):=Submodule.subset_span hP
 rw[h,←shiftedGen_span_eq_support4Cap_span (a:=((1,0):L[X]×L[X]))
  (b:=(0,1)) (by simp) htd] at hm
 refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval (selectedJet keep M F γ) p =
  MvPolynomial.aeval (jetPoint M F γ) p) ?_ (by simp)
  (fun _ _ _ _ hx hy=>by rw[map_add,map_add,hx,hy])
  (fun c p _ hp=>by rw[map_smul,map_smul,hp]) hm
 intro p hp
 obtain⟨idx,hidx,rfl⟩:=Finset.mem_image.mp hp
 obtain⟨_,hjl,_,hl⟩:=mem_shiftedIndex.mp hidx
 exact eval_shift_selected keep M F γ _ _ _ _ _
  ⟨hk.1.imp_right (fun h=>by omega),hk.2.imp_right (fun h=>by omega)⟩
lemma ShortFrame.sup_val{L0:Cap4}{Q:Finset Poly4}
  {E Γ₀:Type*} [Field E][Algebra BaseField E][LinearOrderedCommGroupWithZero Γ₀]
  (v:Valuation E Γ₀)(hv_const:∀c:BaseField,c≠0→v (algebraMap BaseField E c)=1)
  (φ:Poly4 →ₐ[BaseField] E)(h:ShortFrame L0 Q):
  Q.sup (fun p=>v (φ p)) =
   ((Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
    (fun m=>MvPolynomial.monomial m (1:BaseField))).sup (fun p=>v (φ p)):=by
 apply Koala7014.ShiftedBasis.sup_val_eq_of_span_eq v hv_const φ
 rw[h,Finset.coe_image,Set.Finite.coe_toFinset]
theorem short_frame{h:ℕ}
  {nodeL wordL:Fin (2^18)→ L}(hnode:Function.Injective nodeL)
  {L0:Cap4}(htd:L0.2.1≤L0.1){keep:Keep}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family M Γ){Γ_C:Finset K}(hs:Γ_C⊆Γ)
  (hd:∀γ∈Γ_C,(liftPoly (F.scalar γ)).natDegree≤131071+h)
  (he:∀(γ:K)(hγ:γ∈Γ_C),
   let S:Finset (Fin (2^18)):=(F.mark γ (hs hγ)).bad.support
   178295≤S.card∧ ∀i∈S,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i):
  ∃Q:Finset Poly4,ShortFrame L0 Q ∧
   ∀γ∈Γ_C, ∃g:L[X], ∀p∈Q, ∃q:L[X],
    q.natDegree≤lamMode1 178295 (131071+h) L0 ∧
    MvPolynomial.aeval (selectedJet keep M F γ) p=algebraMap L[X] BaseField (g*q):=by
 let A (γ:K):Finset (Fin 262144):=
  if hγ:γ∈Γ_C then (F.mark γ (hs hγ)).bad.support else ∅
 have ha (γ:K) (hγ:γ∈Γ_C):178295≤(A γ).card:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).1
 have hv:Set.InjOn (fun γ=>liftPoly (F.scalar γ)) Γ_C:=by
  intro x hx y hy e
  exact F.distinct (hs hx) (hs hy) (Polynomial.map_injective (algebraMap K L)
   (algebraMap K L).injective e)
 have he' (γ:K) (hγ:γ∈Γ_C):
   ∀i∈A γ,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).2
 obtain⟨Q,hQ,huse⟩:=Koala7014.ShiftedBasis.RevisedCompression.balanced
  (u:=L0.2.2.1) (w:=L0.2.2.2) htd hnode ha he' hv hd
 refine⟨Q,hQ,fun γ hγ=> ?_⟩
 obtain⟨g,hg⟩:=huse γ hγ
  (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨q,hq,hq'⟩:=hg p hp
 refine⟨q,hq',?_⟩
 rw[ShortFrame.selected (L0:=L0) hQ htd hk M F γ p hp]
 exact hq
def shiftedMobileFinset{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(Q:Finset Poly4):Finset (CurveK4 C hC):=
 ((Q).image (CurveK4.fromPoly4 C hC)).filter (· ≠ 0)
lemma shiftedMobileFinset_ne_zero{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(Q:Finset Poly4){x:CurveK4 C hC}
  (hx:x∈shiftedMobileFinset hC Q):x≠0:=
 (Finset.mem_filter.mp hx).2
lemma shiftedMobileFinset_nonempty{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  (shiftedMobileFinset hC Q).Nonempty:=by
 by_contra hemp
 rw[Finset.not_nonempty_iff_eq_empty] at hemp
 have hall0:∀p∈Q,CurveK4.fromPoly4 C hC p=0:=by
  intro p hp
  by_contra hne
  have hmem:CurveK4.fromPoly4 C hC p∈shiftedMobileFinset hC Q:=
   Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hne⟩
  rw[hemp] at hmem
  exact Finset.notMem_empty _ hmem
 have h1_mem:(1:Poly4)∈Submodule.span BaseField (Q:Set Poly4):=
  ShortFrame.one hdet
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
lemma mobileDivCurve_shifted_eq_poleDiv4Cap{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  let S_fin:=shiftedMobileFinset hC Q
  let hne:(S_fin.image (toFX L (CurveK4 C hC))).Nonempty:=
   (shiftedMobileFinset_nonempty hC hdet).image _
  mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
   (S_fin.image (toFX L (CurveK4 C hC))) hne=poleDiv4Cap hC:=by
 dsimp only
 let S_fin:=shiftedMobileFinset hC Q
 have hneS:S_fin.Nonempty:=shiftedMobileFinset_nonempty hC hdet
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
 have hsup_eq:=ShortFrame.sup_val
  (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) hv_const φ hdet
 let dL:ℤ:=mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
  (S_fin.image (toFX L (CurveK4 C hC))) hne v
 let dR:ℤ:=poleDiv4Cap hC v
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
    have hx0:x≠0:=shiftedMobileFinset_ne_zero hC Q hx_S
    obtain⟨p,hp_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
    have hev_ne:evalFX hC p≠0:=
     (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hx0
    have hdL_eq:dL= -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p):=hy_eq
    rw[hdL_eq, ←Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne]
    exact Finset.le_sup (f:=fun q=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC q)) hp_poly
 have hRHS:((Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
   (fun m=>MvPolynomial.monomial m (1:BaseField))).sup
   (fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
   WithZero.exp dR:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hp
    have hm_sh:=(Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp hm
    have hm_bz:m∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=
     ⟨hm_sh.2.2.2.2,hm_sh.2.2.1,hm_sh.2.1,hm_sh.2.2.2.1,hm_sh.1⟩
    exact monomial_mem_rrSpace_poleDivOfSet hC hm_bz v
  · by_cases hd0:dR=0
    · rw[hd0,WithZero.exp_zero]
      have h0_mem:MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField) ∈
        (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
         (fun m=>MvPolynomial.monomial m (1:BaseField)):=
       Finset.mem_image.mpr ⟨0,
        (Koala7014.ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr
         (by simp[Koala7014.ShiftedBasis.Support4Cap]),rfl⟩
      have h1:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField)))=1:=by
       have:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField))=1:=by simp
       rw[this,map_one]
      rw[←h1]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC p)) h0_mem
    · have hnn:0≤dR:=poleDivOfSet_nonneg hC _ v
      have hpos:0<(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m=>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
         (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
       dsimp only[dR] at hd0 hnn;rw[poleDiv4Cap,poleDivOfSet_apply] at hd0 hnn;omega
      have hneM:(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.Nonempty:=
       ⟨0,(Support4Cap_finite _ _ _ _ _).mem_toFinset.mpr (zero_mem_Support4Cap _ _ _ _ _)⟩
      obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image
       (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset
       (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hneM
      have hm_eq:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
        (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m'=>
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
       dsimp only[dR];rw[poleDiv4Cap,poleDivOfSet_apply, ←hm_eq];clear * - hC hpos hm_eq; omega
      have hm_bz:=(Support4Cap_finite _ _ _ _ _).mem_toFinset.mp hm_fin
      have hm_sh:m∈Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=
       ⟨hm_bz.2.2.2.2,hm_bz.2.2.1,hm_bz.2.1,hm_bz.2.2.2.1,hm_bz.1⟩
      have hmem_img:MvPolynomial.monomial m (1:BaseField) ∈
        (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
         (fun m'=>MvPolynomial.monomial m' (1:BaseField)):=
       Finset.mem_image.mpr ⟨m,
        (Koala7014.ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr hm_sh,rfl⟩
      rw[hdR_eq, ←Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hm_ne]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC p)) hmem_img
 have hexp_eq:WithZero.exp dL=WithZero.exp dR:=by
  rw[←hLHS, ←hRHS]
  exact hsup_eq
 exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma shiftedMobile_spans_FX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  Submodule.span (RatFunc (RatFunc L))
   (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC)))= ⊤ := by
 rw[eq_top_iff, ←support4Cap3_spans_curveK hC]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 have hm_sh:embed3 m∈Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have h1:=hm.1;have h2:=hm.2.1;have h3:=hm.2.2.1;have h4:=hm.2.2.2
  refine⟨?_, ?_, ?_, ?_, ?_⟩<;>simp[embed3]
  · exact h4
  · exact h2
  · exact h1
  · exact h3
 have hmem_span:MvPolynomial.monomial (embed3 m) (1:BaseField) ∈
   Submodule.span BaseField (Q:Set Poly4):=by
  rw[hdet]
  exact Submodule.subset_span ⟨embed3 m,hm_sh,rfl⟩
 change evalFX hC (MvPolynomial.monomial (embed3 m) (1:BaseField))∈_
 refine Submodule.span_induction
  (p:=fun q _=>evalFX hC q∈Submodule.span (RatFunc (RatFunc L))
   (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)):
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
lemma shiftedMobile_spans_FZ{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=shiftedMobileFinset hC Q
  Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))):Finset (FiberZ L (CurveK4 C hC))):
    Set (FiberZ L (CurveK4 C hC)))= ⊤ := by
 dsimp only
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=shiftedMobileFinset hC Q
 let eXZ:FiberX L (CurveK4 C hC) ≃+* FiberZ L (CurveK4 C hC):=RingEquiv.refl (CurveK4 C hC)
 rw[eq_top_iff]
 intro y _
 have hy_mem:eXZ.symm y∈Submodule.span (RatFunc (RatFunc L))
   (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC))):=by
  rw[shiftedMobile_spans_FX hC hdet];trivial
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
    rw[hr',naW1]
   rw[hsmul]
   exact Submodule.smul_mem _ r' hz) hy_mem
 rwa[eXZ.apply_symm_apply] at hmem
lemma shiftedMobile_Z_bound{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=shiftedMobileFinset hC Q
  let hneZ:(S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty:=
   (shiftedMobileFinset_nonempty hC hdet).image _
  let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
   (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
  0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z ∧
  Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) ≤
   2*Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=by
 dsimp only
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=shiftedMobileFinset hC Q
 have hneS:(shiftedMobileFinset hC Q).Nonempty:=shiftedMobileFinset_nonempty hC hdet
 let S_Z:Finset (FiberZ L (CurveK4 C hC)):=S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))
 have hneZ:S_Z.Nonempty:=hneS.image _
 let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_Z hneZ
 obtain⟨m₀,hm₀⟩:=hneS
 have hm₀_ne:m₀≠0:=shiftedMobileFinset_ne_zero hC Q hm₀
 let y₀:FiberZ L (CurveK4 C hC):=toFX L (SwapK L (CurveK4 C hC)) m₀
 have hy₀_mem:y₀∈S_Z:=Finset.mem_image_of_mem _ hm₀
 have hy₀_ne:y₀≠0:=
  (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
   (toFX L (SwapK L (CurveK4 C hC))).injective).mpr hm₀_ne
 have hS_Z_ne:∀y∈S_Z,y≠0:=fun y hy=>by
  obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hy
  exact(map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
   (toFX L (SwapK L (CurveK4 C hC))).injective).mpr (shiftedMobileFinset_ne_zero hC Q hm)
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
    clear * - hC hne_div hmem hle hmax hd; omega
  · refine Finset.sup'_le _ _ fun u hu=> ?_
    obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    rw[hord_div y hy]
    refine max_le ?_ ?_
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy₀_mem
      clear * - hC hneZ hy₀_mem hle; omega
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy
      clear * - hC hneZ hy hle; omega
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
    clear * - hC hne_div hneZ hu_fin hle; omega
 have hS_div_spans:Submodule.span (RatFunc (RatFunc L))
   (S_div:Set (FiberZ L (CurveK4 C hC)))= ⊤ := by
  rw[eq_top_iff]
  intro z _
  have hzy₀:z*y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_Z:Set (FiberZ L (CurveK4 C hC))):=by
   rw[shiftedMobile_spans_FZ hC hdet];trivial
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
end
end Quartz72.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCurve -/
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
namespace Quartz72.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nae7 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1 scaled_max_le_Kcost1)
lemma positive_different(keep:Keep)
  (M:Model){Γ:Finset K}(F:Family M Γ)
  (hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5547)
  {L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 178295 (131071+M.overhead.toNat) L0 C)
  (hkeep:Admissible keep L0)
  (hG_pos:0<Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))))
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (selectedJet keep M F γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p)))<1):
  let k_deg:ℕ:=131071+M.overhead.toNat
  let ε:ℚ:=1-(1000*(lamMode1 178295 k_deg L0:ℚ))/(129*(p7000:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(lamMode1 178295 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  one_le_deg_poleDiv4Cap hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 let nodeL:Fin (2^18)→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective nodeL:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:Fin (2^18)→ L:=fun i=>algebraMap K L (M.word i)
 have hsL_deg:∀γ∈Γ_C,(liftPoly (F.scalar γ)).natDegree≤k_deg:=fun γ hγ=>by
  dsimp only[liftPoly,k_deg]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];clear * - hoh_lo hoh_hi hC; omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.overhead at hle
    clear * - hoh_lo hoh_hi hC hle; omega
 have hsL_match:∀(γ:K) (hγ:γ∈Γ_C),
   let S_γ:Finset (Fin (2^18)):=(F.mark γ (hΓ_sub hγ)).bad.support
   178295≤S_γ.card∧ ∀i∈S_γ,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i:=by
  intro γ hγ
  refine⟨(F.mark γ (hΓ_sub hγ)).bad.agreement,fun i hi=> ?_⟩
  dsimp only[liftPoly,nodeL,wordL]
  rw[Polynomial.eval_map_apply,(F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
 · obtain⟨Q,hdet,hB_factor⟩:=short_frame (h:=M.overhead.toNat)
    hnode_inj hC.chamber.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
   let S_fin:=shiftedMobileFinset hC Q
   have hne_S:S_fin.Nonempty:=shiftedMobileFinset_nonempty hC hdet
   have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>shiftedMobileFinset_ne_zero hC Q hm
   have hmiss_bound:=mobile4Cap_missing_lifts_bound keep M F hC Γ_C v_of hv_under hv_le hv_lt
   obtain⟨hb0_nn,hG_le⟩:=shiftedMobile_Z_bound hC hdet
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
    rw[hAB_eq,CurveK4.finrank_K0_eq C hC];have:=hC.deg_pos;clear * - hC hdet hne_S this; omega
   have hG_S_pos:0< inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S):=by
    rw[hRB_eq];exact hG_pos
   have hDA_le:inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivX S)≤(a:ℤ):=by
    rw[mobileDiv_inter_poleDivX S hnoX S_fin hne_S,
     mobileDivCurve_shifted_eq_poleDiv4Cap hC hdet,ha_cast]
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
        (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
        RatFunc.C (z_of γ):=by
       rw[MvPolynomial.aeval_X]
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
      clear * - hC hdet hne_S hlt; omega
    · rw[inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
       Equiv.apply_symm_apply,hdeg1];rfl
   have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
     (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
     (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (CurveK4 C hC)∈(C_i γ).1),
      q.natDegree≤lamMode1 178295 k_deg L0 ∧
      IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
       Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK4 C hC),hXC⟩)
        (g*q)):=by
    intro γ hγ
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    obtain⟨g,factors⟩:=hB_factor γ hγC
    refine⟨g, ?_, ?_⟩
    · obtain⟨P_idx,hidx,hp'⟩:=ShortFrame.exists_nonzero hdet (selectedJet keep M F γ)
      obtain⟨q,_,hev_eq⟩:=factors P_idx hidx
      let p:=g*q
      have hp_ne:p≠0:=by
       intro h0
       apply hp'
       exact hev_eq.trans ((congrArg (algebraMap L[X] BaseField) h0).trans (map_zero _))
      let m₀:CurveK4 C hC:=CurveK4.fromPoly4 C hC P_idx
      have hm₀_ne:m₀≠0:=by
       intro h0
       have hmemC:P_idx∈C:=by
        rw[←CurveK4.ker_fromPoly4 C hC,RingHom.mem_ker];exact h0
       have hev0:MvPolynomial.aeval (selectedJet keep M F γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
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
    ·
     intro m hm
     obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
     obtain⟨q,hq_deg,hev_eq⟩:=factors P_idx hP_poly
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
   have heps_char:1000*lamMode1 178295 k_deg L0<129*ringChar L:=by
    rw[ringChar_L];exact hC.eps_pos
   have hcore:=core_mode1_surface_bound hnoX hnoZ (CurveK4.tame_K0 C hC) hnef hAA hBB hAB_pos
    hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (lamMode1 178295 k_deg L0)
    heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
   rw[hcard_split,ringChar_L] at hcore
   rw[←ha_cast]
   dsimp only[k_deg,ε] at hcore ⊢
   simpa using hcore
theorem selected_jet(keep:Keep):
 ∀(M:Model) {Γ:Finset K}
  (F:Family M Γ),
  0≤M.overhead→M.overhead≤5547 →
  ∀(L0:Cap4) (C:Ideal Poly4),
   (Admissible keep L0) →
   IsolatedCurve22J_7014 178295 (131071+M.overhead.toNat) L0 C →
   ∀(Γ_C:Finset K),
    Γ_C⊆Γ →
    (∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (selectedJet keep M F γ) f=0) →
    ((10000*Γ_C.card:ℕ):ℚ) ≤
     (Kcost1 178295 (131071+M.overhead.toNat) L0:ℚ)*deg4Cap C L0:=by
 intro M Γ F hoh_lo hoh_hi L0 C hkeep hC Γ_C hΓ_sub hΓ_vanish
 by_cases hΓ_empty:Γ_C= ∅
 · rw[hΓ_empty,Finset.card_empty,mul_zero,Nat.cast_zero]
   have hdeg_nn:(0:ℚ)≤deg4Cap C L0:=by
    rw[deg4Cap_eq_poleDiv4Cap_deg hC]
    have:=one_le_deg_poleDiv4Cap hC
    exact_mod_cast (show(0:ℤ)≤_ by omega)
   exact mul_nonneg (Nat.cast_nonneg _) hdeg_nn
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC))
     (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p)))<1):=
  fun γ hγ=>exists_finPlace_of_jetPoint hC (selectedJet keep M F γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) rfl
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
    (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(lamMode1 178295 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have hdeg_nn:(0:ℚ) ≤
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
  have:=one_le_deg_poleDiv4Cap hC
  exact_mod_cast (show(0:ℤ)≤_ by omega)
 have hG_nn:0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK4 C hC)) P) (Nat.cast_nonneg _)
 have hmain_bound:(Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
  by_cases hG0:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC)))=0
  · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
      (evalFX hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
     have h3:baseFieldEquivRatFunc
       (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
       RatFunc.C (algebraMap K L (M.label γ)):=by
      rw[MvPolynomial.aeval_X]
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
       (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R:=BaseField) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X]
      change baseFieldEquivRatFunc
       (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))=_
      exact baseFieldEquivRatFunc_algebraMap _
     rw[h0] at h;exact h
    have h89:=card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact positive_different keep M F hoh_lo hoh_hi hC hkeep
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish v_of hv_under hv_le hv_lt
 rw[deg4Cap_eq_poleDiv4Cap_deg hC]
 have hK:=scaled_max_le_Kcost1 178295 k_deg L0 hC.eps_pos
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(Kcost1 178295 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end
end Quartz72.Curve
/- QuartzBridge -/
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
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 deg4Cap)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
def point4(keep:Keep)(g:Decoders)(z:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (g z)
 ![ι sL,if keep.first then ι sL.derivative else 0,
  if keep.second then ι (Polynomial.hasseDeriv 2 sL) else 0,
  ι (Polynomial.C (algebraMap K L z))]
theorem fromInput_jet(h:Input r g t B V F a w)(keep:Keep)(z:K):
  selectedJet keep _ (fromInput h) z=point4 keep g z:=by
 simp only[selectedJet,fromInput,model,Model.label,sub_zero]
 rfl
theorem label_inj(keep:Keep)(g:Decoders):
  Function.Injective (fun z=>point4 keep g z 3):=by
 intro x y h
 apply(algebraMap K L).injective
 apply Polynomial.C_injective
 exact IsFractionRing.injective (Polynomial L) BaseField h
theorem decoder_inj(h:Input r g t B V F a w)(keep:Keep):
  Set.InjOn (fun z=>point4 keep g z 0) t:=by
 intro x hx y hy hxy
 apply h.inj hx hy
 apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
 exact IsFractionRing.injective (Polynomial L) BaseField hxy
theorem retune{T k T' k':ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)
  (heps:1000*lamMode1 T' k' L0<129*p7000):
  IsolatedCurve22J_7014 T' k' L0 C:=
 ⟨hC.isPrime,hC.chamber,hC.cap_pos,heps,hC.dom_z,hC.dom_Y,hC.fin_over_z,
  hC.deg_pos,hC.deg_lt_p,hC.isolated⟩
theorem eps_old{k:ℕ}{L0:Cap4}(heps:1000*lamMode1 178295 k L0<129*p7000):
  1000*lamMode1 179108 k L0<129*p7000:=by
 exact heps
theorem lam_mono{T k k':ℕ}{L0:Cap4}(hk:k≤k'):
  lamMode1 T k L0≤lamMode1 T k' L0:=by
 unfold lamMode1
 dsimp only
 split_ifs<;>gcongr
theorem cost_low{T k:ℕ}{L0:Cap4}(hlam:lamMode1 T k L0≤18720360):
  1000*lamMode1 T k L0<129*p7000∧Kcost1 T k L0≤89000:=by
 constructor
 · change _<274861129857
   omega
 unfold Kcost1
 dsimp only
 apply max_le le_rfl
 set a:=129*p7000-1000*lamMode1 T k L0
 have ha:256140769857≤a:=by
  change 256140769857≤274861129857-_
  omega
 have ha0:0<a:=by omega
 rw[Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
 change 40000*274861129857*(274861129857+a)+a*a-1≤_
 have h2:40000*274861129857*(274861129857+a)≤89000*(a*a):=by
  nlinarith only[ha,sq_nonneg (a-256140769857),Nat.sub_add_cancel ha]
 clear * - ha h2; omega
theorem value_cost{d k:ℕ}(hd:d≤700)(hk:k≤136618):
  1000*lamMode1 178295 k (d,0,0,0)<129*p7000 ∧
  Kcost1 178295 k (d,0,0,0)≤89000:=by
 apply cost_low
 apply(lam_mono hk).trans
 change 15353*(d-0)+140879+136618*0≤18720360
 omega
end Curve
open Curve
theorem Input.isolated(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (keep:Keep){L0:Cap4}{C:Ideal Poly4}(hk:Admissible keep L0)
  (hC:IsolatedCurve22J_7014 178295 (131071+(B.natDegree-a)) L0 C)
  (hv:∀z∈Γ, ∀f∈C,eval (point4 keep g z) f=0):
  ((10000*Γ.card:ℕ):ℚ) ≤
   (Kcost1 178295 (131071+(B.natDegree-a)) L0:ℚ)*deg4Cap C L0:=by
 have hm:(model r (B.natDegree-a)).overhead.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).overhead:=by simp[model]
 have ht:(model r (B.natDegree-a)).overhead≤5547:=by
  have:=h.upper
  simp only[model]
  omega
 have hc:=selected_jet keep _ (fromInput h) hs ht L0 C hk
 rw[hm] at hc
 refine hc hC Γ hΓ ?_
 intro z hz f hf
 rw[fromInput_jet]
 exact hv z hz f hf
end Quartz72
end
namespace Quartz72.Census
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nae7 deg4Cap Support4Cap_finite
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
/- QuartzCensus -/
section
structure Core(C:Ideal Poly4):Prop where
 isPrime:C.IsPrime
 dom_z:∀f:Polynomial BaseField,f≠0 →
  Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f∉C
 dom_Y:∀f:Polynomial BaseField,f≠0 →
  Polynomial.aeval (MvPolynomial.X (0:Fin 4)) f∉C
 fin_over_z:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
 deg_pos:1≤Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
 deg_lt_p:Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)<p7000
def Spans(C:Ideal Poly4)(S:Set (Fin 3 →₀ ℕ)):Prop:=
 Submodule.span RatZ ((fun m=>Ideal.Quotient.mk (C.map toPoly3Z)
  (MvPolynomial.monomial m (1:RatZ))) '' S)= ⊤
def Rectangle(d a:ℕ):Set (Fin 3 →₀ ℕ):=
 {m | m 0≤d∧m 1≤a∧m 2=0}
def Slice(s:Cap4):Set (Fin 3 →₀ ℕ):=
 nae7 s.1 s.2.1 s.2.2.1 s.2.2.2
abbrev Witness(C:Ideal Poly4) (D:ℕ):=
 IsolatedCurve22J_7014 0 0 (D,D,D,2*D) C
def rectPoint(g:Decoders)(z:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 ![ι (liftPoly (g z)),ι (Polynomial.C (algebraMap K L (σ z))),0,
  ι (Polynomial.C (algebraMap K L z))]
def PoleBound(C:Ideal Poly4)(i:Fin 4)(n:ℕ):Prop:=
 ∀D (hC:Witness C D),Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
  (poleDivOfSet hC ({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ)))≤(n:ℤ)
end
/- QuartzWitness -/
section
open Bezoutian3Cap7000 (poly4SubmonoidZ isLocalization_poly3Z)
variable{C:Ideal Poly4}{P J:Ideal Poly3Z}
lemma Core.prime(h:Core C):(C.map toPoly3Z).IsPrime:=by
 let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=isLocalization_poly3Z
 have hdisj:Disjoint (poly4SubmonoidZ:Set Poly4) (C:Set Poly4):=by
  rw[Set.disjoint_left]
  rintro _ ⟨f,hf,rfl⟩ hm
  exact h.dom_z f hf hm
 exact IsLocalization.isPrime_of_isPrime_disjoint poly4SubmonoidZ Poly3Z C h.isPrime hdisj
lemma integral_coordinates{R:Type} [Field R]{P:Ideal (MvPolynomial (Fin 3) R)}(h:P.IsPrime)
  (hi:∀i:Fin 3,IsIntegral R (Ideal.Quotient.mk P (MvPolynomial.X i))):
  P.IsMaximal:=by
 let _:P.IsPrime:=h
 let _:IsDomain (MvPolynomial (Fin 3) R ⧸ P):=Ideal.Quotient.isDomain _
 have ha:Algebra.IsIntegral R (MvPolynomial (Fin 3) R ⧸ P):=by
  constructor
  intro x
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C a=>
   change IsIntegral R (algebraMap R (MvPolynomial (Fin 3) R ⧸ P) a)
   exact isIntegral_algebraMap
  | add f g hf hg=>rw[map_add];exact hf.add hg
  | mul_X f i hf=>rw[map_mul];exact hf.mul (hi i)
 have hinj:Function.Injective (algebraMap R (MvPolynomial (Fin 3) R ⧸ P)):=RingHom.injective _
 have hf:IsField (MvPolynomial (Fin 3) R ⧸ P):=
  (Algebra.IsIntegral.isField_iff_isField (R:=R) (S:=MvPolynomial (Fin 3) R ⧸ P) hinj).mp
   (Field.toIsField R)
 exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hf
lemma quotient_aeval(P:Ideal Poly3Z)(i:Fin 3)(f:Polynomial RatZ):
  Polynomial.aeval (MvPolynomial.X i) f∈P↔
   Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) f=0:=by
 rw[←Ideal.Quotient.eq_zero_iff_mem]
 exact Iff.of_eq (congrArg (fun x=>x=0)
  (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ RatZ P) (MvPolynomial.X i) f).symm)
lemma Core.relations(h:Core C):
  ∃R:Fin 3→ Poly3Z,(Ideal.span {R 0,R 1,R 2}).IsMinimalPrime (C.map toPoly3Z):=by
 let I:=C.map toPoly3Z
 have hi:I.IsPrime:=h.prime
 let _:Module.Finite RatZ (Poly3Z ⧸ I):=h.fin_over_z
 have ha:Algebra.IsIntegral RatZ (Poly3Z ⧸ I):=Algebra.IsIntegral.of_finite RatZ _
 have hc (i:Fin 3):∃f:Polynomial RatZ,f.Monic ∧
   Polynomial.aeval (MvPolynomial.X i) f∈I:=by
  obtain⟨f,hf,he⟩:=ha.isIntegral (Ideal.Quotient.mk I (MvPolynomial.X i))
  exact⟨f,hf,(quotient_aeval I i f).mpr he⟩
 choose f hf hmem using hc
 let R:Fin 3→ Poly3Z:=fun i=>Polynomial.aeval (MvPolynomial.X i) (f i)
 have hs:Ideal.span {R 0,R 1,R 2}≤I:=by
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl|rfl)
  · exact hmem _
  · exact hmem _
  · exact hmem _
 refine⟨R,⟨hi,hs⟩,?_⟩
 intro J hJ hJI
 have hm:J.IsMaximal:=by
  refine integral_coordinates hJ.1 fun i=>⟨f i,hf i,(quotient_aeval J i _).mp ?_⟩
  apply hJ.2
  exact Ideal.subset_span (show R i∈({R 0,R 1,R 2}:Set Poly3Z) by fin_cases i<;>simp)
 exact(hm.eq_of_le hi.ne_top hJI).ge
lemma Core.witness(h:Core C):∃D,Witness C D:=by
 obtain⟨R,hr⟩:=h.relations
 let B:=Finset.univ.sup fun i=>(R i).support.sup fun d=>d 0+d 1+d 2
 let D:=3*B+1
 let cap:Cap4:=(B,B,B,2*B)
 refine⟨D,h.isPrime,?_,?_,?_,h.dom_z,h.dom_Y,h.fin_over_z,h.deg_pos,h.deg_lt_p,
  fun _=>cap,R,?_,?_,?_,?_,?_,?_,hr⟩
 · simp only[Chamber4];omega
 · unfold D;omega
 · simp[lamMode1,p7000]
 · intro i;simp only[Chamber4,cap];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · intro i d hd
   have hb:d 0+d 1+d 2≤B:=
    le_trans (Finset.le_sup (f:=fun d:Fin 3 →₀ ℕ=>d 0+d 1+d 2) hd)
     (Finset.le_sup (f:=fun i=>(R i).support.sup fun d=>d 0+d 1+d 2) (Finset.mem_univ i))
   change d 2≤B∧d 1+d 2≤B∧d 1+2*d 2≤2*B∧d 0+d 1+d 2≤B
   clear * - hb; omega
end
end
end Quartz72.Census
/- QuartzAtlas -/
namespace Quartz72.Census
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nae7 deg4Cap Support4Cap_finite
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
open Bezoutian3Cap7000 (naT3 ratZEquivRatFunc ratZEquivK0Field)
structure Window where
 support:Set (Fin 4 →₀ ℕ)
 finite:support.Finite
 zero:0∈support
 value:Finsupp.single 0 1∈support
namespace Window
variable(W:Window){C:Ideal Poly4}{D:ℕ}
instance:Finite W.support:=W.finite.to_subtype
def front:Set (Fin 3 →₀ ℕ):={m | embed3 m∈W.support}
def terms:Finset Poly4:=W.finite.toFinset.image
 (fun m=>MvPolynomial.monomial m (1:BaseField))
def generates(Q:Finset Poly4):Prop:=
 Submodule.span BaseField (Q:Set Poly4) =
  Submodule.span BaseField (W.terms:Set Poly4)
theorem term_mem{m:Fin 4 →₀ ℕ}(hm:m∈W.support):
  MvPolynomial.monomial m (1:BaseField)∈W.terms:=
 Finset.mem_image_of_mem _ (W.finite.mem_toFinset.mpr hm)
theorem one_mem{Q:Finset Poly4}(he:W.generates Q):
  (1:Poly4)∈Submodule.span BaseField (Q:Set Poly4):=by
 rw[he]
 exact Submodule.subset_span (by simpa using W.term_mem W.zero)
theorem spans_curve(hC:Witness C D)(hspan_ratZ:Spans C W.front):
  Submodule.span (RatFunc (RatFunc L))
   ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
    (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
     W.front)= ⊤ := by
 have:(C.map toPoly3Z).IsMaximal:=isMaximal_map_toPoly3Z hC
 let:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 have:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 unfold Spans at hspan_ratZ
 rw[eq_top_iff]
 intro x _
 let xQ:Poly3Z ⧸ C.map toPoly3Z:=
  CurveK4.toQuotEquiv C hC ((TameJung7000.toFX L (CurveK4 C hC)).symm x)
 have hx_mem:xQ∈Submodule.span RatZ
   ((fun α=>Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))) ''
    W.front):=by
  rw[hspan_ratZ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun y _=>
   TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y) ∈
    Submodule.span (RatFunc (RatFunc L))
     ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
      (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
       W.front))
  (by
   rintro _ ⟨α,hα,rfl⟩
   refine Submodule.subset_span ⟨α,hα, ?_⟩
   change TameJung7000.toFX L (CurveK4 C hC)
     (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 α) 1)) =
    TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm
     (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))))
   congr 1
   rw[CurveK4.fromPoly4_eq_mk_toPoly3Z,naT3];rfl)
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
def pole(hC:Witness C D):Divisor (RatFunc L) (FiberX L (CurveK4 C hC)):=
 poleDivOfSet hC W.support
def weight(hC:Witness C D):ℤ:=
 Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)
end Window
end
end Quartz72.Census
end
