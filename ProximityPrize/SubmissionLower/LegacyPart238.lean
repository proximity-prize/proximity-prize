-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart236
import ProximityPrize.SubmissionLower.LegacyPart237
set_option linter.all false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra
open RetainedRestrictionTorus MarkedEvaluation
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct

private abbrev tc_L_f : Field L := inferInstance
private abbrev tc_L_cr : CommRing L := inferInstance
private abbrev tc_L_sr : Semiring L := inferInstance
private abbrev tc_CF_f : Field ChartField := inferInstance
private abbrev tc_CF_cr : CommRing ChartField := inferInstance
private abbrev tc_CF_sr : Semiring ChartField := inferInstance
private abbrev tc_PL_cr : CommRing (Polynomial L) := inferInstance
private abbrev tc_PL_r : Ring (Polynomial L) := inferInstance
private abbrev tc_PL_sr : Semiring (Polynomial L) := inferInstance
private abbrev tc_LL_cr : CommRing (LineEuler.Laurent L) := inferInstance
private abbrev tc_LL_r : Ring (LineEuler.Laurent L) := inferInstance
private abbrev tc_LL_sr : Semiring (LineEuler.Laurent L) := inferInstance
private abbrev tc_Ax_cr (E : Type) [Field E] [Algebra ChartField E] (j : Bool) (z : L) : CommRing (Axis E j z) := inferInstance
private abbrev tc_Ax_r (E : Type) [Field E] [Algebra ChartField E] (j : Bool) (z : L) : Ring (Axis E j z) := inferInstance
private abbrev tc_Ax_sr (E : Type) [Field E] [Algebra ChartField E] (j : Bool) (z : L) : Semiring (Axis E j z) := inferInstance
private abbrev tc_Ax_acg (E : Type) [Field E] [Algebra ChartField E] (j : Bool) (z : L) : AddCommGroup (Axis E j z) := inferInstance
private abbrev tc_Ax_acm (E : Type) [Field E] [Algebra ChartField E] (j : Bool) (z : L) : AddCommMonoid (Axis E j z) := inferInstance
private abbrev tc_Ax_algL (E : Type) [Field E] [Algebra ChartField E] (j : Bool) (z : L) : Algebra L (Axis E j z) := inferInstance
private abbrev tc_Ax_modL (E : Type) [Field E] [Algebra ChartField E] (j : Bool) (z : L) : Module L (Axis E j z) := inferInstance
private abbrev tc_Tor_cr (E : Type) [Field E] [Algebra ChartField E] : CommRing (Tor E) := inferInstance
private abbrev tc_Tor_r (E : Type) [Field E] [Algebra ChartField E] : Ring (Tor E) := inferInstance
private abbrev tc_Tor_sr (E : Type) [Field E] [Algebra ChartField E] : Semiring (Tor E) := inferInstance
private abbrev tc_Tor_acg (E : Type) [Field E] [Algebra ChartField E] : AddCommGroup (Tor E) := inferInstance
private abbrev tc_Tor_acm (E : Type) [Field E] [Algebra ChartField E] : AddCommMonoid (Tor E) := inferInstance
private abbrev tc_Tor_algL (E : Type) [Field E] [Algebra ChartField E] : Algebra L (Tor E) := inferInstance
private abbrev tc_Tor_modL (E : Type) [Field E] [Algebra ChartField E] : Module L (Tor E) := inferInstance
attribute [local instance 1500] tc_L_f tc_L_cr tc_L_sr tc_CF_f tc_CF_cr tc_CF_sr tc_PL_cr tc_PL_r tc_PL_sr tc_LL_cr tc_LL_r tc_LL_sr tc_Ax_cr tc_Ax_r tc_Ax_sr tc_Ax_acg tc_Ax_acm tc_Ax_algL tc_Ax_modL tc_Tor_cr tc_Tor_r tc_Tor_sr tc_Tor_acg tc_Tor_acm tc_Tor_algL tc_Tor_modL
variable {E : Type} [Field E] [Algebra ChartField E]
local instance multiplesAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
def chartSubring (b:Bool) (z:L) : Subring (Axis E true z) where
  carrier := chartImage E true z b
  zero_mem' := (chartImage E true z b).zero_mem
  one_mem' := ⟨1,isIntegral_one,map_one (Ideal.Quotient.mk (axisIdeal E true z))⟩
  add_mem' := (chartImage E true z b).add_mem
  mul_mem' := by
    rintro _ _ ⟨u,iu,rfl⟩ ⟨v,iv,rfl⟩
    exact ⟨u*v,iu.mul iv,map_mul (Ideal.Quotient.mk (axisIdeal E true z)) _ _⟩
  neg_mem' := (chartImage E true z b).neg_mem
theorem chart_poly_mem [FiniteDimensional ChartField E] (b:Bool) (z:L) (nz:z≠0) (h:(Polynomial L)) :
    polyMap E true z b h∈chartImage E true z b := by
  let : Algebra (Plane L) E := axisPlaneAlgebra b
  let e := axisFibreData (E:=E) b z nz
  refine (e.property.2.2 _).mp ⟨baseMap E z h,?_⟩
  exact axisFibreData_scalar b z nz h
theorem marked_axis_multiple [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
    (z:L) (nz:z≠0) (η:AxisGeneric (E:=E) z)
    (h d : (Polynomial L)) (a:ℕ) (degree:h.natDegree≤a) (unit:d.eval 0≠0)
    (finite : ∃ v∈chartImage E true z false,
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z false h)*η)
    (infinity : ∃ v∈chartImage E true z true,
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z true d)*η) :
    ∃ v:Axis E true z,FibreSection (E:=E) a z v ∧
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z false h)*η := by
  let U := Axis E true z
  let V := AxisGeneric (E:=E) z
  let Af := chartSubring (E:=E) false z
  let Ai := chartSubring (E:=E) true z
  let ρ := axisToGeneric (E:=E) z
  let ι := ρ.comp (algebraMap L U)
  let xu : Vˣ := Units.map ρ.toMonoidHom (axisX (E:=E) z)
  let φf : Af→+*V := ρ.comp Af.subtype
  let φi : Ai→+*V := ρ.comp Ai.subtype
  let poly := (polyMap E true z true).codRestrict Ai (fun h=>chart_poly_mem true z nz h)
  let : Algebra (Polynomial L) Ai := poly.toAlgebra
  have ev (b:Bool) (p:(Polynomial L)) :
      ρ (polyMap E true z b p)=p.eval₂ ι (if b then (↑xu⁻¹:V) else ↑xu) := by
    rw [axis_polyEval,Polynomial.hom_eval₂]
    cases b <;> rfl
  have scal (p:(Polynomial L)) : φi (algebraMap (Polynomial L) Ai p)=p.eval₂ ι (↑xu⁻¹) := ev true p
  have common (u:Af) : ∃ n:ℕ,∃ v:Ai,φi v=(↑xu⁻¹:V)^n*φf u := by
    let S := Submonoid.powers (Polynomial.X:(Polynomial L))
    let : Module (Polynomial L) U := Module.compHom U (chartEmbedding (k:=L) true).toRingHom
    let nmap := nativeMap E true z true
    let : IsLocalizedModule S nmap := native_localization E true z nz true
    obtain ⟨⟨v,p⟩,rel⟩ := IsLocalizedModule.surj S nmap (u:U)
    obtain ⟨n,pn⟩ := p.property
    let y : Ai := ⟨v.val,v.property⟩
    refine ⟨n,y,?_⟩
    change axisLaurent E true z (chartEmbedding true (p:(Polynomial L)))*(u:U)=v.val at rel
    have axisPow : axisLaurent E true z (chartEmbedding true (p:(Polynomial L)))=((↑(axisX (E:=E) z)⁻¹:U)^n) := by
      rw [show axisLaurent E true z (chartEmbedding true (p:(Polynomial L)))=polyMap E true z true p from
        DFunLike.congr_fun (signed_chart E true z true) _]
      rw [←pn,map_pow,axis_polyEval]
      exact congrArg (·^n) (eval₂_X _ _)
    rw [axisPow] at rel
    have mapped := congrArg ρ rel
    rw [map_mul,map_pow] at mapped
    exact mapped.symm
  obtain ⟨vf,vfm,vfeq⟩ := finite
  obtain ⟨vi,vim,vieq⟩ := infinity
  have fin : ∃ u:Af,φf u=h.eval₂ ι (xu:V)*η :=
    ⟨⟨vf,vfm⟩,vfeq.trans (congrArg (·*η) (ev false h))⟩
  have inf : ∃ u:Ai,φi u=d.eval₂ ι (↑xu⁻¹)*η :=
    ⟨⟨vi,vim⟩,vieq.trans (congrArg (·*η) (ev true d))⟩
  obtain ⟨u,v,ueq,veq⟩ := marked_multiple_two_charts ι xu φf φi scal common η d unit inf h a degree fin
  have target : (v:U)=((↑(axisX (E:=E) z)⁻¹:U)^a)*(u:U) := by
    apply axisToGeneric_injective z nz
    rw [map_mul,map_pow]
    exact veq
  have umf : (u:U)∈chartImage E true z false := u.property
  have vmi : (v:U)∈chartImage E true z true := v.property
  exact ⟨(u:U),fibreSection_of_chart_pair (E:=E) a z (u:U) umf (target ▸ vmi),
    ueq.trans (congrArg (·*η) (ev false h).symm)⟩
end
end Lower6960.CollisionMarked
end

section
section Merged_R6960CollisionMarkedAxisWord
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra Module
open RetainedRestrictionTorus
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
attribute [local instance 1500] tc_L_f tc_L_cr tc_L_sr tc_CF_f tc_CF_cr tc_CF_sr tc_PL_cr tc_PL_r tc_PL_sr tc_LL_cr tc_LL_r tc_LL_sr tc_Ax_cr tc_Ax_r tc_Ax_sr tc_Ax_acg tc_Ax_acm tc_Ax_algL tc_Ax_modL tc_Tor_cr tc_Tor_r tc_Tor_sr tc_Tor_acg tc_Tor_acm tc_Tor_algL tc_Tor_modL
variable {E : Type} [Field E] [Algebra ChartField E]
local instance wordAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
local instance wordFibreRing [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (sliceIdeal E z)
private def relocatedPowerBasis (b:PowerBasis ChartField E) :
    let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
    PowerBasis (FractionRing (Plane L)) E := by
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let m := axisFractionBasis (E:=E) false b.basis
  exact { gen := b.gen, dim := b.dim, basis := m.val
          basis_eq_pow := fun i=>(m.property i).trans (b.basis_eq_pow i) }
def axisScaledOrdinate (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0) (g:E)
    (root : let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval g (projectedRaw P)=0) : Tor E := by
  let : Algebra (Plane L) E := axisPlaneAlgebra false
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := axisPlaneTower false
  exact intoTorus E (reference true false)
    (axisPlaneOrder false (scaledRoot (projectedRaw P) g pn root))
def axisScaledWord (P:CurvatureSquares.Ordinate) (z:L) (S:(Polynomial L)) : Tor E :=
  along E true false ((projectedRaw P).leadingCoeff.eval (C z)*S)
theorem actual_axis_projector [FiniteDimensional ChartField E] (p:ℕ)
    [CharP (FractionRing (Polynomial L)) p]
    (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0)
    (large:2≤P.natDegree) (small:P.natDegree<p)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root : let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (z:L) (nz:z≠0) (S:(Polynomial L)) (mark:RetainedCompression.MarkedFiber P z S) :
    ∃ η:AxisGeneric (E:=E) z, IsReduced (AxisGeneric (E:=E) z) ∧ η^2=η ∧ η≠0 ∧
      axisToGeneric (E:=E) z (red E true z
        (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S))*η=0 := by
  let : Algebra (Plane L) E := axisPlaneAlgebra false
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := axisPlaneTower false
  let c := relocatedPowerBasis b
  let : FiniteDimensional (FractionRing (Plane L)) E := Module.Finite.of_basis c.basis
  let G := axisGenericData (E:=E) false z nz
  let q := (projectedRaw P).integralNormalization.map (genericFibreBase z)
  let g := G.val
  obtain ⟨e,H,_,sep,_,_,_,_,idem,nonzero,_,kills⟩ :=
    projected_word_sheet p P large small c dim root z S mark
  let η := g (e (AdjoinRoot.mk q H))
  have r : IsReduced (AdjoinRoot q) := separable_adjoinRoot_reduced q sep
  let f := g.symm.trans e.toRingEquiv.symm
  have redV : IsReduced (AxisGeneric (E:=E) z) := by
    constructor
    intro x hx
    apply f.injective
    rw [map_zero]
    exact r.eq_zero _ (hx.map f.toRingHom)
  refine ⟨η,redV,?_,fun h=>nonzero (g.map_eq_zero_iff.mp h),?_⟩
  · exact (map_pow g _ 2).symm.trans (congrArg g idem)
  let y := (projectedRaw P).leadingCoeff.eval (C z)*S
  let U := Axis E true z
  let V := FibreGeneric (E:=E) z
  let K := FractionRing (Polynomial L)
  let a := scaledRoot (projectedRaw P) b.gen pn root
  let φ := axisFibreData (E:=E) false z nz
  have wordVal : genericFibreBase z (projectedRaw P).leadingCoeff*RetainedCompression.incl S=
      algebraMap (Polynomial L) K y := by
    rw [map_mul]
    rfl
  have kills' : ((1 ⊗ₜ[(Polynomial L)] quotientMap E z a : V)-algebraMap (Polynomial L) V y)*
      e (AdjoinRoot.mk q H)=0 := by
    rw [wordVal] at kills
    exact kills
  have mapped := congrArg g kills'
  rw [map_mul,map_sub,map_zero,G.property.1,axisGenericData_scalar,φ.property.2.1] at mapped
  change (axisToGeneric (E:=E) z (red E true z (axisScaledOrdinate P pn b.gen root))-
    axisToGeneric (E:=E) z (red E true z (axisScaledWord P z S)))*η=0 at mapped
  change axisToGeneric (E:=E) z (Ideal.Quotient.mk (axisIdeal E true z)
    (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S))*η=0
  rw [map_sub,map_sub]
  exact mapped
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisWord
section Merged_R6960CollisionMarkedAxisFamily
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass RetainedRestrictionTorus MarkedEvaluation Polynomial
open CollisionTame Finset Module
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
open Lower6960.CollisionMarked (chart_poly_mem chartSubring)
variable {E : Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
  [Algebra.IsSeparable ChartField E]
local instance familyAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
theorem actual_axis_marked_family (p:ℕ) [CharP L p] [CharP (FractionRing (Polynomial L)) p]
    (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0)
    (large:2≤P.natDegree) (small:P.natDegree<p)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root : let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (z:L) (nz:z≠0) (S:(Polynomial L)) (mark:RetainedCompression.MarkedFiber P z S) (s:ℕ)
    (δf δi:Plane L) (nf:δf≠0) (ni:δi≠0)
    (df:axisDiscriminant (E:=E) false=Ideal.span {δf})
    (di:axisDiscriminant (E:=E) true=Ideal.span {δi})
    [DecidableEq L]
    (gi:(Bivariate.swap δi).trailingCoeff.eval z≠0) :
    (branchProduct (Bivariate.swap δf)).map (evalRingHom z)≠0 ∧
    ∃ d:(Polynomial L), d≠0 ∧ d^2∣δf.eval (C z) ∧
      (∀ x∈d.roots,2≤((branchProduct (Bivariate.swap δf)).map (evalRingHom z)).rootMultiplicity x) ∧
      ∃ v:Fin (s+1-d.natDegree)→Axis E true z,
        LinearIndependent L v ∧
        (∀i,FibreSection (E:=E) s z (v i)) ∧
        ∀i,red E true z (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S)*v i=0 := by
  classical
  let U := Axis E true z
  let V := AxisGeneric (E:=E) z
  let ρ := axisToGeneric (E:=E) z
  obtain ⟨η,reduced,idem,nonzero,kills⟩ := actual_axis_projector p P pn large small b dim root z nz S mark
  let : IsReduced V := reduced
  have size : finrank ChartField E<p := by rw [b.finrank,dim]; exact small
  obtain ⟨gf,d,dn,dsquare,dsupport,clearF⟩ := actual_axis_finite_index (E:=E) p size z nz δf nf df
  obtain ⟨D,d0,clearI⟩ := actual_axis_infinity_index (E:=E) p size z nz δi ni di gi
  let J := Fin (s+1-d.natDegree)
  let h (i:J) : (Polynomial L) := d*Polynomial.X^i.val
  have degree (i:J) : (h i).natDegree≤s := by
    unfold h
    rw [natDegree_mul dn (pow_ne_zero _ Polynomial.X_ne_zero),natDegree_X_pow]
    have lt := i.isLt
    change i.val<s+1-d.natDegree at lt
    omega
  obtain ⟨a,am,ae⟩ := clearF η idem
  have clear_prod (i:J) : ∃ v∈chartImage E true z false,
      ρ v=ρ (polyMap E true z false (h i))*η := by
    let c := polyMap E true z false (Polynomial.X^i.val)
    refine ⟨c*a,(Lower6960.CollisionMarked.chartSubring (E:=E) false z).mul_mem
      (Lower6960.CollisionMarked.chart_poly_mem false z nz _) am,?_⟩
    rw [map_mul,ae]
    change ρ (polyMap E true z false (Polynomial.X^i.val))*_=
      ρ (polyMap E true z false (d*Polynomial.X^i.val))*η
    rw [map_mul,map_mul]
    ring
  choose v vreg vvalue using fun i:J=>marked_axis_multiple z nz η (h i) D s (degree i) d0
    (clear_prod i) (clearI η idem)
  refine ⟨gf,d,dn,dsquare,dsupport,v,?_,vreg,?_⟩
  · have units_poly (w:(Polynomial L)) (wne:w≠0) : IsUnit (ρ (polyMap E true z false w)) := by
      let : Algebra (Plane L) E := axisPlaneAlgebra false
      let R := (Polynomial L)
      let K := FractionRing R
      let W := FibreGeneric (E:=E) z
      let e := (axisGenericData (E:=E) false z nz).val
      rw [←axisGenericData_scalar (E:=E) false z nz w]
      have wu := IsUnit.mk0 (algebraMap R K w) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr wne)
      change IsUnit (e (algebraMap R W w))
      rw [IsScalarTower.algebraMap_apply R K W]
      let jW : K→+*W := Algebra.TensorProduct.includeLeftRingHom (R:=R) (A:=K) (B:=Fiber E z)
      have out : IsUnit ((e.toRingHom.comp jW) (algebraMap R K w)) := RingHom.isUnit_map (e.toRingHom.comp jW) wu
      exact out
    apply Fintype.linearIndependent_iff.mpr
    intro c zero i
    let H : (Polynomial L) := ∑ j:J,Polynomial.monomial j.val (c j)
    let f : (Polynomial L)→+*V := ρ.comp (polyMap E true z false)
    have HC (q:L) : f (C q)=ρ (algebraMap L U q) := by
      change ρ (polyMap E true z false (C q))=_
      rw [axis_polyEval,eval₂_C]
    have eq : f (d*H)*η=0 := by
      have mapped := congrArg ρ zero
      rw [map_sum,map_zero] at mapped
      unfold H
      rw [mul_sum,map_sum,Finset.sum_mul]
      apply Eq.trans _ mapped
      apply Finset.sum_congr rfl
      intro j _
      rw [←C_mul_X_pow_eq_monomial]
      have changePoly : d*(C (c j)*Polynomial.X^j.val)=C (c j)*h j := by dsimp [h]; ring
      rw [changePoly,map_mul,HC]
      change ρ (algebraMap L U (c j))*ρ (polyMap E true z false (h j))*η =
        ρ (algebraMap L U (c j)*v j)
      rw [map_mul ρ,show ρ (v j)=ρ (polyMap E true z false (h j))*η from vvalue j]
      ring
    have Hzero : H=0 := by
      by_contra Hn
      have u : IsUnit (f (d*H)) := units_poly _ (mul_ne_zero dn Hn)
      obtain ⟨u,hu⟩ := u
      have k := congrArg (fun x:V=>(↑u⁻¹:V)*x) eq
      rw [mul_zero,←mul_assoc,←hu,Units.inv_mul,one_mul] at k
      exact nonzero k
    have c0 := congrArg (fun f:(Polynomial L)=>f.coeff i.val) Hzero
    simp only [H,Polynomial.finsetSum_coeff,coeff_monomial,Finsupp.single_apply,←Fin.ext_iff,coeff_zero] at c0
    have val : (∑ j:J, if j=i then c j else 0)=c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ ne; simp [ne]
      · simp
    exact val.symm.trans c0
  · intro i
    apply axisToGeneric_injective z nz
    rw [map_mul,map_zero,vvalue]
    calc _ = (ρ (red E true z (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S))*η)*
          ρ (polyMap E true z false (h i)) := by ring
         _ = _ := by rw [kills,zero_mul]
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisFamily
end

section
section Merged_R6960CollisionMarkedGlobalSum
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial LaurentPolynomial CollisionTame Finset
open scoped Polynomial BigOperators
private theorem overlap_degree_one {R:Type} [CommRing R] [IsDomain R]
    (δf δi:(Polynomial R)) (nf:δf≠0) (c:R) (m:ℤ)
    (overlap:δf.toLaurent=LaurentPolynomial.C c*T m*invert δi.toLaurent) :
    (δf.natDegree:ℤ)≤m := by
  let n : ℤ := δf.natDegree
  have left : δf.toLaurent.coeff n≠0 := Finsupp.mem_support_iff.mp (by
    rw [support_coeff_toLaurent]
    exact Finset.mem_map.mpr ⟨_,natDegree_mem_support_of_nonzero nf,rfl⟩)
  by_contra! bad
  change m<n at bad
  have right : δi.toLaurent.coeff (-(n-m))=0 := by
    apply Finsupp.notMem_support_iff.mp
    rw [support_coeff_toLaurent]
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    change (j:ℤ)=-(n-m) at hj
    omega
  have eq := congrArg (fun f:LaurentPolynomial R=>f.coeff n) overlap
  rw [←single_eq_C_mul_T,AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (n-m) (by intro v _; omega),
    invert_apply,right,mul_zero] at eq
  exact left eq
theorem plane_overlap_degree_caps {k:Type} [Field k]
    (δf δi:(Polynomial (Polynomial k))) (nf:δf≠0) (c:k) (cn:c≠0) (m:ℤ)
    (overlap:δf.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δi.toLaurent) :
    (δf.natDegree:ℤ)≤m ∧ (δi.natDegree:ℤ)≤m := by
  refine ⟨overlap_degree_one δf δi nf (C c) m overlap,?_⟩
  have ni : δi≠0 := by
    rintro rfl
    apply nf
    exact Polynomial.toLaurent_injective (by simpa only [map_zero,mul_zero] using overlap)
  have moved := congrArg (invert (R:=(Polynomial k))) overlap
  rw [map_mul,map_mul,invert_C,invert_T,involutive_invert] at moved
  have mirror : δi.toLaurent=LaurentPolynomial.C (Polynomial.C c⁻¹)*T m*invert δf.toLaurent := by
    rw [moved]
    calc _ = (LaurentPolynomial.C (Polynomial.C c⁻¹) * LaurentPolynomial.C (Polynomial.C c)) *
              (T m * T (-m)) * δi.toLaurent := by
                 rw [←map_mul,←map_mul,inv_mul_cancel₀ cn,map_one,map_one,←T_add,add_neg_cancel,T_zero,one_mul,one_mul]
         _ = _ := by ring
  exact overlap_degree_one δi δf ni (C c⁻¹) m mirror
theorem plane_degree_from_line_transition {k:Type} [Field k]
    (δf δi:(Polynomial (Polynomial k))) (nf:δf≠0) (c:k) (cn:c≠0) (m:ℤ)
    (overlap:δf.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δi.toLaurent)
    (z:k) (good:δf.map (evalRingHom z)≠0)
    (df di:(Polynomial k)) (af:Associated df (δf.map (evalRingHom z))) (ai:Associated di (δi.map (evalRingHom z)))
    (G:LaurentPolynomial k) (unit:IsUnit G) (trace:invert di.toLaurent=G^2*df.toLaurent)
    (s:ℕ) (measure:G.degree=((-(s:ℤ):ℤ):WithBot ℤ)) :
    δf.natDegree≤2*s ∧ δi.natDegree≤2*s := by
  obtain ⟨d,gdeg,exponent⟩ := overlap_transition_exponent δf δi c cn m overlap
    (evalRingHom z) good df di af ai G unit trace
  have d_eq := WithBot.coe_injective (gdeg.symm.trans measure)
  obtain ⟨f,i⟩ := plane_overlap_degree_caps δf δi nf c cn m overlap
  omega
theorem native_index_sum {k:Type} [Field k] [IsAlgClosed k] [DecidableEq k]
    (p:ℕ) [CharP (FractionRing (Polynomial k)) p]
    (δ:(Polynomial (Polynomial k))) (nz:δ≠0) (s t:ℕ)
    (xc:CurvatureSquares.height δ≤2*s) (zc:δ.natDegree≤2*t) (tame:2*s<p)
    (U:Finset k) (idx:k→(Polynomial k))
    (good:∀z∈U,(branchProduct (Bivariate.swap δ)).map (evalRingHom z)≠0)
    (support:∀z∈U,∀x∈(idx z).roots,
      2≤((branchProduct (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x)
    (square:∀ z∈U,(idx z)^2∣δ.eval (Polynomial.C z)) :
    (∑ z∈U,(idx z).natDegree)≤8*s*t := by
  let D := Bivariate.swap δ
  have nD : D≠0 := (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
  have xD : D.natDegree≤2*s := xc
  have zD : CurvatureSquares.height D≤2*t := by
    change (Bivariate.swap (Bivariate.swap δ)).natDegree≤2*t
    rwa [Bivariate.swap_swap_apply]
  have small : (branchProduct D).natDegree<p :=
    (natDegree_le_of_dvd (branch_dvd D nD) nD).trans_lt (xD.trans_lt tame)
  have sep := BranchCollisions.tame_separable p (branch_squarefree D) small
  apply branch_index_of_discriminant D nD sep U good idx support ?_ xD zD
  intro z hz
  have eq : δ.eval (Polynomial.C z)=D.map (evalRingHom z) := by
    simpa only [D,Bivariate.swap_swap_apply] using RetainedCompression.eval_swap D z
  exact eq ▸ square z hz
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedGlobalSum
section Merged_R6960MarkedActualCount
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open CollisionMarked NormalizedFiber RetainedRestrictionTorus RetainedSurfaceClass
open RetainedTwistedRestriction Polynomial Finset Algebra Module Submodule
open scoped Polynomial BigOperators Lower6960.MarkedEvaluation Lower6960.RetainedSurfaceClass
open Lower6960.RetainedSurfaceClass (finite_along)
attribute [local instance 1500] tc_L_f tc_L_cr tc_L_sr tc_CF_f tc_CF_cr tc_CF_sr tc_PL_cr tc_PL_r tc_PL_sr tc_LL_cr tc_LL_r tc_LL_sr tc_Ax_cr tc_Ax_r tc_Ax_sr tc_Ax_acg tc_Ax_acm tc_Ax_algL tc_Ax_modL tc_Tor_cr tc_Tor_r tc_Tor_sr tc_Tor_acg tc_Tor_acm tc_Tor_algL tc_Tor_modL
variable {E:Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
local notation "aE" => algebraMap ChartField E
theorem actual_good_count (p:ℕ) [CharP L p] [CharP Scalar p] [DecidableEq L]
    (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0) (lo:2≤P.natDegree) (hi:P.natDegree<p)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root:let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (s t:ℕ) (positive:0<s) (tame:2*s<p) (surface:Budget E (s-1) (s+s*t))
    (δf δi:Plane L) (nf:δf≠0) (ni:δi≠0)
    (df:axisDiscriminant (E:=E) false=Ideal.span {δf}) (di:axisDiscriminant (E:=E) true=Ideal.span {δi})
    (xc:CurvatureSquares.height δf≤2*s) (zc:δf.natDegree≤2*t)
    (U:Finset L) (nz:∀z∈U,z≠0) (words:L → Polynomial L) (mark:∀z∈U,RetainedCompression.MarkedFiber P z (words z))
    (boundary:∀z∈U,(Bivariate.swap δi).trailingCoeff.eval z≠0)
    (vertical:∀(m:ℕ)(v:Fin m→E),(∀j,controlled E (s-1) U (v j))→
      finrank Scalar (span Scalar (Set.range v))+s≤P.natDegree*s) :
    U.card≤9*P.natDegree*t+P.natDegree*(P.natDegree-1) := by
  classical
  let ord:=axisScaledOrdinate P pn b.gen root
  let word (z:L):Tor E:=axisScaledWord P z (words z)
  have one (z:U):=(actual_axis_marked_family (E:=E) p P pn lo hi b dim root z.val (nz _ z.property) (words z)
    (mark _ z.property) (s-1) δf δi nf ni df di (boundary _ z.property))
  choose good d dn square support v indep reg kills using one
  let index (z:L):(Polynomial L):=if hz:z∈U then d ⟨z,hz⟩ else 1
  have sum:=native_index_sum p δf nf s t xc zc tame U index (fun z hz=>good ⟨z,hz⟩)
    (fun z hz=>by rw [show index z=d ⟨z,hz⟩ from dif_pos hz];exact support ⟨z,hz⟩)
    (fun z hz=>by rw [show index z=d ⟨z,hz⟩ from dif_pos hz];exact square ⟨z,hz⟩)
  let J (z:U):=Fin (s-1+1-(d z).natDegree)
  obtain ⟨m,f,li,columns,lifts⟩:=family_from_fibres (E:=E) (s-1) (s+s*t) surface U nz J v reg indep ord word kills
  let raw:=projectedRaw P
  let a:=planeFinite raw.leadingCoeff
  have scale : (ord:E)=aE a*b.gen := rfl
  have aa : Function.Injective planeFinite:=Subtype.val_injective.comp (oriented true false).injective
  have an : a≠0 := (map_ne_zero_iff _ aa).mpr (leadingCoeff_ne_zero.mpr pn)
  have rr : raw.eval₂ ((algebraMap ChartField E).comp planeFinite) b.gen=0 := root
  have scaledRoot : raw.integralNormalization.eval₂ ((algebraMap ChartField E).comp planeFinite) (ord:E)=0 := by
    let j:Plane L→+*E:=(algebraMap ChartField E).comp planeFinite
    letI := j.toAlgebra
    exact integralNormalization_aeval_eq_zero (z:=b.gen) (show aeval b.gen raw=0 from rr)
      (fun a h=>((algebraMap ChartField E).injective.comp aa) (h.trans (map_zero j).symm))
  have wordBase (z:L) (_:z∈U):∃w:ChartField,(word z:E)=aE w := by
    let w:=raw.leadingCoeff.eval (C z)*words z
    refine ⟨planeFinite (C w),?_⟩
    have eq:=Lower6960.RetainedSurfaceClass.finite_along E true false w
    exact congrArg (fun v:Tor E=>(v:E)) eq.symm
  obtain ⟨r,poles,rank,dimBound,orbit⟩:=native_norm f li (s-1) U nz ord word columns b
    (Algebra.IsSeparable.isSeparable ChartField b.gen) a an scale raw.integralNormalization scaledRoot
    (fun z hz=>normalized_fibre_separable z P _ p (by omega) hi (mark z hz)) wordBase
  have rle := vertical m f (fun j=>(columns j).1)
  rw [←rank] at rle
  let loss:=∑z∈U,(index z).natDegree
  have localSize :
      U.card*s≤loss+∑z:U,Fintype.card (J z) := by
    rw [show U.card*s=∑z:U,s from (by simp)]
    have together := Finset.sum_le_sum (s:=Finset.univ) (fun (z:U) _=>
      show s≤(index z.val).natDegree+Fintype.card (J z) from by
        rw [show index z.val=d z from dif_pos z.property]
        change s≤(d z).natDegree+Fintype.card (Fin (s-1+1-(d z).natDegree))
        rw [Fintype.card_fin];omega)
    rw [Finset.sum_add_distrib] at together
    have matched : ∑ z:U,(index z.val).natDegree=loss := by
      change ∑ z∈U.attach,(index z.val).natDegree=_
      exact Finset.sum_attach U (fun a=>(index a).natDegree)
    rwa [matched] at together
  rw [dim] at orbit
  rw [Fintype.card_fin] at dimBound
  apply price (loss:=loss) (obstructions:=s+s*t) (ordinary:=s) (meromorphic:=m) (rank:=r) (pole:=poles)
    positive (by omega) rle sum le_rfl le_rfl _ dimBound orbit
  omega
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedActualCount
end
