import ProximityPrize.SubmissionLower.LegacyPart228
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Polynomial.Quotient

section PackCrossingCharts
set_option linter.all false
set_option Elab.async false
section GroupLegacyPart229
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960RetainedCrossingBasis
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedCrossingBasis
open Algebra Module
open scoped TensorProduct BigOperators
variable {A F E : Type*} [CommRing A]
  [Field F] [Algebra A F] [IsFractionRing A F] [Field E]
  [Algebra A E] [Algebra F E] [IsScalarTower A F E]
abbrev Order (A E : Type*) [CommRing A] [Field E] [Algebra A E] := integralClosure A E
theorem normal_frame (A F E : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Field E] [Algebra A E] [Algebra F E]
    [IsScalarTower A F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    ∃ b : Basis (Fin (finrank F E)) F E, (∀ i, IsIntegral A (b i)) ∧
      ∃ d : A, d≠0 ∧ ∀ x : Order A E, ∀ i, ∃ c : A,
        algebraMap A F c=algebraMap A F d * b.repr (x:E) i := by
  classical
  obtain ⟨S,b,hb⟩:=FiniteDimensional.exists_is_basis_integral A F E
  let e := (Fintype.equivFin S).trans (finCongr (finrank_eq_card_basis b).symm)
  let B:=b.reindex e
  have ib (i) : IsIntegral A (B i) := by simpa [B] using hb (e.symm i)
  obtain ⟨d,nd,hd⟩:=exists_integral_multiples A F (Finset.univ.image B.traceDual)
  refine ⟨B,ib,d,nd,fun x i => ?_⟩
  have it:=isIntegral_trace (L:=F) ((hd (B.traceDual i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).mul x.property)
  have eq : trace F E ((d • B.traceDual i)*(x:E))=algebraMap A F d*B.repr (x:E) i := by
    have co:=B.traceDual.traceDual_repr_apply (x:E) i
    rw [Basis.traceDual_traceDual,traceForm_apply] at co
    rw [smul_mul_assoc,←IsScalarTower.algebraMap_smul F,map_smul,smul_eq_mul,mul_comm (B.traceDual i),←co]
  exact IsIntegrallyClosed.isIntegral_iff.mp (eq ▸ it)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem frame_maps (b : Basis ι F E) (ib : ∀ i,IsIntegral A (b i)) (d : A)
    (coords : ∀ x : Order A E, ∀ i, ∃ c : A,
        algebraMap A F c=algebraMap A F d*b.repr (x:E) i) :
    ∃ toOrder : (ι→A) →ₗ[A] Order A E, ∃ back : Order A E →ₗ[A] (ι→A),
      (∀ i,toOrder (Pi.single i 1)=⟨b i,ib i⟩) ∧
      back.comp toOrder=d • LinearMap.id ∧ toOrder.comp back=d • LinearMap.id := by
  classical
  let inj:=IsFractionRing.injective A F
  choose c hc using coords
  let back : Order A E →ₗ[A] (ι→A) :=
    { toFun:=c
      map_add':=by
        intro u v; ext i; apply inj
        simp only [hc,map_add,Pi.add_apply,Subalgebra.coe_add,Finsupp.add_apply,mul_add]
      map_smul':=by
        intro r u; ext i; apply inj
        change algebraMap A F (c (r • u) i)=algebraMap A F (r*c u i)
        rw [hc,map_mul,hc]
        change _*b.repr (r • (u:E)) i=_
        rw [←IsScalarTower.algebraMap_smul F r (u:E),map_smul,Finsupp.smul_apply,smul_eq_mul]
        ring }
  let vec (i:ι) : Order A E := ⟨b i,ib i⟩
  let synth := (Pi.basisFun A ι).constr A vec
  have synth_eq (v : ι→A) : synth v=∑i,v i • vec i := by
    simp [synth,Basis.constr_apply_fintype]
  have std (i : ι) : synth (Pi.single i 1)=vec i := by
    rw [←Pi.basisFun_apply]
    exact Basis.constr_basis ..
  refine ⟨synth,back,std,?_,?_⟩
  · apply (Pi.basisFun A ι).ext
    intro i
    rw [Pi.basisFun_apply]
    change back (synth (Pi.single i 1))=d • Pi.single i 1
    rw [std]
    funext j
    apply inj
    change algebraMap A F (c (vec i) j)=algebraMap A F (d * (Pi.single i (1:A) : ι→A) j)
    rw [hc,map_mul]
    simp [vec,Basis.repr_self,Pi.single_apply,Finsupp.single_apply,eq_comm]
  · apply LinearMap.ext
    intro u
    apply Subtype.ext
    change (synth (c u):E)=d • (u:E)
    rw [synth_eq,←IsScalarTower.algebraMap_smul F d (u:E)]
    push_cast
    calc ∑ i, c u i • (b i) = ∑ i, (algebraMap A F d*b.repr (u:E) i) • b i := by
           apply Finset.sum_congr rfl
           intro i _
           rw [←IsScalarTower.algebraMap_smul F, hc]
         _ = _ := by simp only [mul_smul,←Finset.smul_sum,b.sum_repr]
theorem specialized_basis (b : Basis ι F E) (ib : ∀ i,IsIntegral A (b i)) (d : A)
    (coords : ∀ x : Order A E, ∀ i, ∃ c : A,
        algebraMap A F c=algebraMap A F d*b.repr (x:E) i)
    (k : Type*) [Field k] [Algebra A k] (unit : algebraMap A k d≠0) :
    ∃ B : Basis ι k (k ⊗[A] Order A E), ∀ i,B i=1 ⊗ₜ[A] (⟨b i,ib i⟩ : Order A E) := by
  obtain ⟨front,back,standard,left,right⟩:=frame_maps b ib d coords
  let f:=front.baseChange k
  let g:=back.baseChange k
  have l (x) : g (f x)=algebraMap A k d • x := by
    have eq := congrArg (LinearMap.baseChange k) left
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_smul,LinearMap.baseChange_id] at eq
    simpa [f,g,algebraMap_smul] using LinearMap.congr_fun eq x
  have r (x) : f (g x)=algebraMap A k d • x := by
    have eq := congrArg (LinearMap.baseChange k) right
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_smul,LinearMap.baseChange_id] at eq
    simpa [f,g,algebraMap_smul] using LinearMap.congr_fun eq x
  let equiv := LinearEquiv.ofBijective f (show Function.Bijective f from ⟨
    fun x y eq => by
      have v := congrArg g eq; rw [l,l] at v
      exact (smul_right_injective _ unit) v,
    fun x => ⟨(algebraMap A k d)⁻¹ • g x,by rw [map_smul,r,inv_smul_smul₀ unit]⟩⟩)
  refine ⟨((Pi.basisFun A ι).baseChange k).map equiv,fun i=>?_⟩
  change f (((Pi.basisFun A ι).baseChange k) i)=_
  rw [Basis.baseChange_apply,Pi.basisFun_apply]
  change 1 ⊗ₜ[A] front (Pi.single i 1)=_
  rw [standard]
end Lower6960.RetainedCrossingBasis
end
end Merged_R6960RetainedCrossingBasis
section Merged_R6960RetainedCrossingTrace
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedCrossingBasis
open Algebra Module Matrix
open scoped TensorProduct BigOperators
variable {A F E k ι : Type*} [CommRing A] [Field F] [Field E] [Field k]
  [Algebra A F] [Algebra F E] [Algebra A E] [IsScalarTower A F E] [Algebra A k]
  [Fintype ι] [DecidableEq ι]
private theorem specialized_coordinates (b : Basis ι F E) (ib : ∀ i,IsIntegral A (b i))
    (B : Basis ι k (k ⊗[A] Order A E)) (val : ∀ i,B i=1 ⊗ₜ[A] (⟨b i,ib i⟩ : Order A E))
    (d : A) (x : Order A E) (c : ι→A)
    (coord : ∀ i, algebraMap A F (c i)=algebraMap A F d*b.repr (x:E) i) (i : ι) :
    algebraMap A k d * B.repr (1 ⊗ₜ[A] x) i=algebraMap A k (c i) := by
  let v (i:ι) : Order A E := ⟨b i,ib i⟩
  have before : d • x=∑ i,c i • v i := by
    apply Subtype.ext
    change d • (x:E)=_
    push_cast
    rw [←IsScalarTower.algebraMap_smul F d (x:E)]
    calc _ = ∑ i,(algebraMap A F d*b.repr (x:E) i) • b i := by
               simp only [mul_smul,←Finset.smul_sum,b.sum_repr]
         _ = _ := by
               apply Finset.sum_congr rfl
               intro j _
               rw [←coord,algebraMap_smul]
  have after : algebraMap A k d • (1 ⊗ₜ[A] x) = ∑ j, algebraMap A k (c j) • B j := by
    simpa only [TensorProduct.tmul_sum,TensorProduct.tmul_smul,algebraMap_smul,val,v] using
      congrArg (fun y : Order A E => (1:k) ⊗ₜ[A] y) before
  simpa only [B.repr_self,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true] using congrArg (fun y => B.repr y i) after
theorem specialize_trace [IsDomain A] [IsFractionRing A F]
    (b : Basis ι F E) (ib : ∀ i,IsIntegral A (b i))
    (B : Basis ι k (k ⊗[A] Order A E)) (val : ∀ i,B i=1 ⊗ₜ[A] (⟨b i,ib i⟩ : Order A E))
    (d : A) (dn : algebraMap A k d≠0)
    (coords : ∀ x : Order A E, ∀ j, ∃ c : A,algebraMap A F c=algebraMap A F d*b.repr (x:E) j)
    (x : Order A E) (t : A) (ht : algebraMap A F t=trace F E x.val) :
    algebraMap A k t=trace k (k ⊗[A] Order A E) (1 ⊗ₜ[A] x) := by
  let v (i:ι) : Order A E := ⟨b i,ib i⟩
  choose C hc using fun i j=>coords (x*v i) j
  have before : d*t=∑ i,C i i := by
    apply IsFractionRing.injective A F
    rw [map_mul,ht,trace_eq_matrix_trace b,Matrix.trace,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Matrix.diag,Algebra.leftMulMatrix_eq_repr_mul,Subalgebra.coe_mul,v] using (hc i i).symm
  apply mul_left_cancel₀ dn
  rw [←map_mul,before,map_sum,trace_eq_matrix_trace B,Matrix.trace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag,Algebra.leftMulMatrix_eq_repr_mul]
  change algebraMap A k (C i i)=algebraMap A k d*B.repr ((1 ⊗ₜ[A] x)*B i) i
  rw [val,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  exact (specialized_coordinates b ib B val d (x*v i) (C i) (hc i) i).symm
end Lower6960.RetainedCrossingBasis
end
end Merged_R6960RetainedCrossingTrace
section Merged_R6960RetainedGoodCrossing
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedCrossingBasis
open Module Algebra Matrix Polynomial
open scoped TensorProduct BigOperators Polynomial
private theorem reduced_of_discriminant {k S ι : Type*} [Field k] [CommRing S] [Algebra k S]
    [Fintype ι] [DecidableEq ι] (b : Basis ι k S) (nz : discr k b≠0) : IsReduced S := by
  have inj : Function.Injective (traceMatrix k b).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  constructor
  intro x nil
  apply b.equivFun.injective
  apply inj
  rw [map_zero,Matrix.mulVec_zero,traceMatrix_of_basis_mulVec]
  ext i
  exact (Algebra.isNilpotent_trace_of_isNilpotent (R:=k) ((Commute.all x (b i)).isNilpotent_mul_right nil)).eq_zero
theorem good_open (A F E : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Field E] [Algebra A E] [Algebra F E]
    [IsScalarTower A F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    ∃ guard : A, guard≠0 ∧ ∀ (k : Type) [Field k] (φ : A →+* k), φ guard≠0 →
      letI := φ.toAlgebra
      Nonempty (Basis (Fin (finrank F E)) k (k ⊗[A] Order A E)) ∧ IsReduced (k ⊗[A] Order A E) := by
  classical
  obtain ⟨b,ib,d,dn,coords⟩:=normal_frame A F E
  have tr (i j) : ∃ t:A,algebraMap A F t=trace F E (b i*b j) :=
    IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_trace ((ib i).mul (ib j)))
  choose entries spec using tr
  let G : Matrix (Fin (finrank F E)) (Fin (finrank F E)) A := entries
  have generic : G.map (algebraMap A F) = traceMatrix F b := by
    ext i j; exact spec i j
  have disc : G.det≠0 := by
    intro eq
    apply discr_not_zero_of_basis F b
    rw [discr_def,←generic]
    exact ((algebraMap A F).map_det G).symm.trans (eq ▸ map_zero _)
  refine ⟨d*G.det,mul_ne_zero dn disc,fun k _ φ good => ?_⟩
  let := φ.toAlgebra
  rw [map_mul] at good
  have ud : algebraMap A k d≠0 := left_ne_zero_of_mul good
  obtain ⟨B,specB⟩:=specialized_basis b ib d coords k ud
  refine ⟨⟨B⟩,reduced_of_discriminant B ?_⟩
  have eq : G.map φ=traceMatrix k B := by
    ext i j
    rw [Matrix.map_apply,traceMatrix_apply,traceForm_apply,specB,specB,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    exact specialize_trace b ib B specB d ud coords
      (⟨b i,ib i⟩*⟨b j,ib j⟩) (entries i j) (spec i j)
  rw [discr_def,←eq]
  exact (φ.map_det G) ▸ right_ne_zero_of_mul good
open K1_14 (L)
open MonicChart (ChartField Scalar)
open MonicFourChartDescent (baseChart)
open MonicChartProbes (planeEquiv)
open scoped Lower6960.MonicChartProbes
open RetainedCompression (Curve ordinate view)
open Lower6960.MonicChart (root_finrank)
end Lower6960.RetainedCrossingBasis
end
end Merged_R6960RetainedGoodCrossing
section Merged_R6960RetainedAxisResidues
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedRestrictionTorus
open K1_14 (L)
open ChartSections (Chart)
open MonicChart (ChartField)
open MonicFourChartDescent MonicChartProbes ChartOverlapTests MonicChartLaurent
open Polynomial
open Lower6960.RetainedRestrictionTorus (linear)
open scoped Polynomial
def coordinate (zAxis : Bool) : ChartField := if zAxis then scalarCoordinate else RatFunc.X
def axisBit (s : Chart) (zAxis : Bool) : Bool := if zAxis then s.2 else s.1
def localFrame (s : Chart) (zAxis : Bool) : ChartField :=
  if axisBit s zAxis then coordinate zAxis else 1
def divisor (zAxis : Bool) (c:L) : ChartField := coordinate zAxis-constants c
theorem coord_ne (j : Bool) : coordinate j≠0 := by cases j <;> simp [coordinate,scalar_ne,RatFunc.X_ne_zero]
theorem localFrame_ne (s : Chart) (j : Bool) : localFrame s j≠0 := by
  unfold localFrame; split <;> first | exact one_ne_zero | exact coord_ne _
theorem divisor_ne (j : Bool) (c:L) : divisor j c≠0 := by
  have nz:RetainedLineRestriction.lines c c≠0 := by
    have := MonicChartProbes.planeMap_injective (false,false)
    let a:PlaneConstants.Plane L:=Polynomial.X-C (C c)
    let b:PlaneConstants.Plane L:=C (Polynomial.X-C c)
    have h:= (map_ne_zero_iff _ this).mpr (mul_ne_zero (X_sub_C_ne_zero (C c))
      (C_ne_zero.mpr (X_sub_C_ne_zero c)))
    simpa [RetainedLineRestriction.lines,chartCoordinate] using h
  cases j
  · exact left_ne_zero_of_mul nz
  · exact right_ne_zero_of_mul nz
theorem xcut_value (s : Chart) (c:L) : (xcut s c : ChartField) = divisor false c/localFrame s false := by
  change planeMap s ((Lower6960.RetainedRestrictionTorus.linear s.1 c).map C)=_
  unfold Lower6960.RetainedRestrictionTorus.linear
  by_cases h:s.1=true <;> simp [h,map_sub,map_mul,divisor,localFrame,coordinate,axisBit,
    chartCoordinate,sub_mul,RatFunc.X_ne_zero,div_eq_mul_inv]
theorem zcut_value (s : Chart) (c:L) : (zcut s c : ChartField) = divisor true c/localFrame s true := by
  change planeMap s (C (Lower6960.RetainedRestrictionTorus.linear s.2 c))=_
  unfold Lower6960.RetainedRestrictionTorus.linear
  by_cases h:s.2=true <;> simp [h,map_sub,map_mul,divisor,localFrame,coordinate,axisBit,
    chartCoordinate,sub_mul,scalar_ne,div_eq_mul_inv]
theorem base_torus (s : Chart) : baseChart s≤torus :=
  (into_cleared _ (edge s s)).trans (to_torus s s)
theorem torus_coordinate (j : Bool) (b : Bool) : chartCoordinate b (coordinate j)∈torus := by
  apply base_torus (b,b)
  cases j <;> apply Subring.subset_closure <;> simp [coordinate]
theorem torus_frame (s : Chart) (j : Bool) : localFrame s j∈torus ∧ (localFrame s j)⁻¹∈torus := by
  unfold localFrame
  split
  · exact ⟨torus_coordinate j false,torus_coordinate j true⟩
  · simp
theorem chart_constant (s : Chart) (c:L) : constants c∈baseChart s :=
  Subring.subset_closure (Or.inl ⟨c,rfl⟩)
variable {E : Type*} [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def Congruent (j : Bool) (c : L) (u v : E) : Prop :=
  ∃ r : E, IsIntegral torus r ∧ u-v=ι (divisor j c)*r
theorem Congruent.refl (j : Bool) (c : L) (u : E) : Congruent j c u u := ⟨0,isIntegral_zero,by simp⟩
theorem Congruent.symm {j c} {u v:E} (h : Congruent j c u v) : Congruent j c v u := by
  obtain ⟨r,hr,eq⟩:=h; exact ⟨-r,hr.neg,by rw [mul_neg,←eq,neg_sub]⟩
theorem Congruent.trans {j c} {u v w:E} (h : Congruent j c u v) (h' : Congruent j c v w) :
    Congruent j c u w := by
  obtain ⟨a,ia,eq⟩:=h; obtain ⟨b,ib,eq'⟩:=h'
  exact ⟨a+b,ia.add ib,by rw [mul_add,←eq,←eq']; abel⟩
theorem Congruent.sub {j c} {u v w h:E} (a : Congruent j c u v) (b : Congruent j c w h) :
    Congruent j c (u-w) (v-h) := by
  obtain ⟨r,ir,ea⟩:=a; obtain ⟨q,iq,eb⟩:=b
  exact ⟨r-q,ir.sub iq,by rw [mul_sub,←ea,←eb]; abel⟩
private theorem local_int {s : Chart} {a : ChartField} (ha:a∈baseChart s) : IsIntegral (baseChart s) (ι a : E) :=
  isIntegral_algebraMap (x:=(⟨a,ha⟩:baseChart s))
private theorem torus_int {a : ChartField} (ha:a∈torus) : IsIntegral torus (ι a : E) :=
  isIntegral_algebraMap (x:=(⟨a,ha⟩:torus))
theorem line_representative (j : Bool) (c : L) (nc : c≠0) (s t : Chart)
    (parallel : axisBit s (!j)=axisBit t (!j)) (y : E) (regular : IsIntegral (overlapRing s t) y) :
    ∃ v:E,IsIntegral (baseChart s) v ∧ Congruent j c y v := by
  let A:=baseChart s
  let g:=edge s t
  let val : L:=if axisBit s j=axisBit t j then 1 else if axisBit s j then c⁻¹ else c
  have vn : val≠0 := by dsimp only [val]; split <;> first | exact one_ne_zero | split <;> simp [nc]
  have valMem:=chart_constant s val
  let cv:A:=⟨constants val,valMem⟩
  obtain ⟨n,cleared⟩:=localize_integral A _ g (edge_ne s t) le_rfl y regular
  obtain ⟨q,factor⟩: g-cv∣g^n-cv^n := sub_dvd_pow_sub_pow _ _ _
  have unitval : ι (constants val)≠(0:E) :=
    (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr ((map_ne_zero_iff _ constants.injective).mpr vn)
  have step : ∃ r : ChartField,r∈torus ∧ boundary s t-constants val=divisor j c*r := by
    by_cases same : axisBit s j=axisBit t j
    · refine ⟨0,torus.zero_mem,?_⟩
      cases j <;> simp_all [boundary,axisBit,val]
    · have eq : boundary s t=chartCoordinate (axisBit s j) (coordinate j) := by
        cases j <;> simp_all [axisBit,boundary,coordinate]
      rw [eq]
      have vv : val = if axisBit s j then c⁻¹ else c := by simp only [val,same,ite_false]
      rw [vv]
      by_cases neg : axisBit s j=true
      · refine ⟨-(coordinate j)⁻¹*constants c⁻¹,torus.mul_mem (torus.neg_mem (torus_coordinate j true))
          (base_torus s (chart_constant s c⁻¹)),?_⟩
        simp only [neg,ite_true,chartCoordinate,map_inv₀,divisor]
        field_simp [coord_ne j, (map_ne_zero_iff _ constants.injective).mpr nc]
        <;> ring
      · exact ⟨1,torus.one_mem,by simp [neg,chartCoordinate,divisor]⟩
  obtain ⟨r,ir,eq⟩:=step
  let b:=ι (constants val)
  let G:=ι (boundary s t)
  have inv : IsIntegral A (b⁻¹) := by
    have h : IsIntegral A (ι (constants val⁻¹)):=local_int (chart_constant s val⁻¹)
    simpa [b] using h
  refine ⟨b⁻¹^n*(G^n*y),(inv.pow n).mul cleared,?_⟩
  have it:= order_mono (to_torus s t) regular
  have iq : IsIntegral torus (ι (q:ChartField)) := torus_int (base_torus s q.property)
  refine ⟨-(b⁻¹^n*(ι r*ι (q:ChartField))*y),
    (((order_mono (base_torus s) (inv.pow n)).mul ((torus_int ir).mul iq)).mul it).neg,?_⟩
  have eq' : G-b=ι (divisor j c)*ι r := by simpa only [map_sub,map_mul,G,b] using congrArg ι eq
  have powers : G^n-b^n=(G-b)*ι (q:ChartField) := by
    have mapped:=congrArg (fun v:A=>ι (v:ChartField)) factor
    change ι ((boundary s t)^n-(constants val)^n) = ι ((boundary s t-constants val)*(q:ChartField)) at mapped
    simpa only [map_pow,map_sub,map_mul,G,b] using mapped
  have cancel : b⁻¹^n*b^n=1 := by rw [←mul_pow,inv_mul_cancel₀ unitval,one_pow]
  calc y-b⁻¹^n*(G^n*y) = -(b⁻¹^n*((G^n-b^n)*y)) := by linear_combination -y*cancel
       _ = _ := by rw [powers,eq']; ring
end Lower6960.RetainedRestrictionTorus
end
end Merged_R6960RetainedAxisResidues
section Merged_R6960RetainedPairedResidues
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Lower6960.RetainedRestrictionTorus
open MonicChart (ChartField)
open K1_14 (L)
open MonicFourChartDescent ChartSections MonicChartLaurent ChartOverlapTests Polynomial
open RetainedCompression (Curve ordinate view height)
open scoped Polynomial
variable {E : Type*} [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def Matched (x z : L) (u v:E) : Prop := ∃ a b:E,IsIntegral torus a ∧ IsIntegral torus b ∧
  u-v=ι (divisor false x)*a+ι (divisor true z)*b
theorem frame_integral (s : Chart) (j : Bool) :
    IsIntegral torus (ι (localFrame s j) : E) ∧ IsIntegral torus (ι (localFrame s j)⁻¹ : E) := by
  have p:=torus_frame s j
  exact ⟨isIntegral_algebraMap (x:=(⟨_,p.1⟩:torus)),isIntegral_algebraMap (x:=(⟨_,p.2⟩:torus))⟩
def reference (j bit : Bool) : Chart := if j then (bit,false) else (false,bit)
def LineData (j : Bool) (c:L) (u:Chart→E) (v:Bool→E) : Prop :=
  (∀ b, IsIntegral (baseChart (reference j b)) (v b)) ∧
  Congruent j c (u (false,false)-u (reference j true)) (v false-v true)
end Lower6960.RetainedRestrictionTorus
end
end Merged_R6960RetainedPairedResidues
end
end GroupLegacyPart229

section GroupLegacyPart230
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960RetainedNodalIndex
noncomputable section
namespace Lower6960.RetainedNodalIndex
open Module LinearMap Submodule
variable {k M N U V C : Type*} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup C] [Module k C]
def boundaries (d₁ : M→ₗ[k]U) (d₂ : N→ₗ[k]V) (x : M→ₗ[k]C) (z : N→ₗ[k]C) :
    Submodule k (U×V) :=
  (LinearMap.ker (x.coprod (-z))).map (d₁.prodMap d₂)
private theorem representative (d : M→ₗ[k]U) :
    ∃ p : U→ₗ[k]M, ∀ x∈d.range, d (p x)=x := by
  obtain ⟨r,hr⟩:=d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨q,hq⟩:=d.range.exists_isCompl
  refine ⟨r.comp (d.range.projectionOnto q hq),fun x hx=>?_⟩
  have l:=LinearMap.congr_fun hr (⟨x,hx⟩ : d.range)
  rw [comp_apply,projectionOnto_apply_of_mem_left hq hx]
  exact congrArg Subtype.val l
theorem dimension (d₁ : M→ₗ[k]U) (d₂ : N→ₗ[k]V) (x : M→ₗ[k]C) (z : N→ₗ[k]C)
    [FiniteDimensional k (U ⧸ d₁.range)] [FiniteDimensional k (V ⧸ d₂.range)] [FiniteDimensional k C] :
    let B := boundaries d₁ d₂ x z
    let W := d₁.ker.map x ⊔ d₂.ker.map z
    FiniteDimensional k ((U×V) ⧸ B) ∧
      finrank k ((U×V) ⧸ B)+finrank k W ≤
        finrank k (U ⧸ d₁.range)+finrank k (V ⧸ d₂.range)+finrank k C := by
  let B:=boundaries d₁ d₂ x z
  let W:=d₁.ker.map x ⊔ d₂.ker.map z
  let J:=x.coprod (-z)
  obtain ⟨p,hp⟩:=representative d₁
  obtain ⟨q,hq⟩:=representative d₂
  let pick:=p.prodMap q
  let h: (U×V) →ₗ[k] ((U ⧸ d₁.range)×(V ⧸ d₂.range))×(C ⧸ W) :=
    (d₁.range.mkQ.prodMap d₂.range.mkQ).prod (W.mkQ.comp (J.comp pick))
  have kernel : h.ker=B := by
    ext e
    rcases e with ⟨u,v⟩
    have calc_ker : (u,v)∈h.ker ↔ u∈d₁.range ∧ v∈d₂.range ∧ x (p u)-z (q v)∈W := by
      change ((d₁.range.mkQ u,d₂.range.mkQ v),W.mkQ (x (p u)+ -z (q v)))=0 ↔ _
      simp only [Prod.mk_eq_zero,←sub_eq_add_neg,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,and_assoc]
    rw [calc_ker]
    constructor
    · rintro ⟨hu,hv,hj⟩
      obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,eq⟩:=Submodule.mem_sup.mp hj
      refine ⟨(p u-a,q v+b),?_,?_⟩
      · change x (p u-a)+(-z) (q v+b)=0
        rw [map_sub,LinearMap.neg_apply,map_add]
        calc _ = (x (p u)-z (q v))-(x a+z b) := by abel
             _ = 0 := sub_eq_zero.mpr eq.symm
      · change (d₁ (p u-a),d₂ (q v+b))=(u,v)
        rw [map_sub,map_add,mem_ker.mp ha,mem_ker.mp hb,hp u hu,hq v hv,sub_zero,add_zero]
    · rintro ⟨⟨a,b⟩,join,eq⟩
      obtain ⟨rfl,rfl⟩: d₁ a=u ∧ d₂ b=v :=
        ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
      change x a+(-z) b=0 at join
      have ju : x a=z b := sub_eq_zero.mp (by simpa only [LinearMap.neg_apply,←sub_eq_add_neg] using join)
      have h₁ : p (d₁ a)-a∈d₁.ker := by rw [mem_ker,map_sub,hp _ ⟨a,rfl⟩,sub_self]
      have h₂ : b-q (d₂ b)∈d₂.ker := by rw [mem_ker,map_sub,hq _ ⟨b,rfl⟩,sub_self]
      refine ⟨⟨a,rfl⟩,⟨b,rfl⟩,Submodule.mem_sup.mpr ⟨_,⟨_,h₁,rfl⟩,_,⟨_,h₂,rfl⟩,?_⟩⟩
      rw [map_sub,map_sub,ju]; abel
  let e:=((Submodule.quotEquivOfEq B h.ker kernel.symm).trans h.quotKerEquivRange)
  have : FiniteDimensional k ((U×V) ⧸ B) := FiniteDimensional.of_injective e.toLinearMap e.injective
  have bound:=Submodule.finrank_le h.range
  rw [←e.finrank_eq,Module.finrank_prod,Module.finrank_prod] at bound
  refine ⟨inferInstance,?_⟩
  change finrank k ((U×V) ⧸ B)+finrank k W ≤ _
  have eq:=W.finrank_quotient_add_finrank
  omega
end Lower6960.RetainedNodalIndex
end
end Merged_R6960RetainedNodalIndex
section Merged_R6960RetainedSurfaceClass
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedSurfaceClass
open ChartSections (Chart)
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent MonicChartLaurent RetainedRestrictionTorus ChartOverlapTests
open Module Submodule LinearMap Polynomial
open scoped Polynomial Lower6960.MonicChartLaurent
variable (E : Type) [Field E] [Algebra ChartField E]
abbrev Tor := integralClosure torus E
private def constantsTor : L →+* Tor E :=
  ((algebraMap (↥torus) (Tor E)).comp (constants.codRestrict torus
    (fun c=>base_torus (false,false) (chart_constant _ c))))
scoped instance constantAlgebra : Algebra L (Tor E) := (constantsTor E).toAlgebra
open scoped Lower6960.RetainedSurfaceClass
private def scalar (a:ChartField) (reg:a∈torus) : Tor E :=
  algebraMap (↥torus) (Tor E) ⟨a,reg⟩
def cut (j : Bool) (c:L) : Tor E := scalar E (divisor j c) (torus.sub_mem
  (torus_coordinate j false) (base_torus (false,false) (chart_constant _ c)))
def axisIdeal (j:Bool) (c:L) : Ideal (Tor E) := Ideal.span {cut E j c}
abbrev Axis (j:Bool) (c:L) := (Tor E) ⧸ axisIdeal E j c
abbrev Crossing (x z:L) := Tor E ⧸ (axisIdeal E false x ⊔ axisIdeal E true z)
abbrev red (j:Bool) (c:L) : Tor E →ₗ[L] Axis E j c :=
  (Ideal.Quotient.mkₐ L (axisIdeal E j c)).toLinearMap
def crossingX (x z:L) : Axis E false x →ₗ[L] Crossing E x z :=
  (Ideal.Quotient.factorₐ L (show axisIdeal E false x ≤ axisIdeal E false x ⊔ axisIdeal E true z from le_sup_left)).toLinearMap
def crossingZ (x z:L) : Axis E true z →ₗ[L] Crossing E x z :=
  (Ideal.Quotient.factorₐ L (show axisIdeal E true z ≤ axisIdeal E false x ⊔ axisIdeal E true z from le_sup_right)).toLinearMap
def chartSpace (s:Chart) : Submodule L (Tor E) where
  carrier:={u | IsIntegral (baseChart s) (u:E)}
  zero_mem' := isIntegral_zero
  add_mem' a b:=a.add b
  smul_mem' r _ hu:=
    (isIntegral_algebraMap (A:=E) (x:=(⟨_,chart_constant s r⟩:baseChart s))).mul hu
def chartImage (j:Bool) (c:L) (bit:Bool) :=
  (chartSpace E (reference j bit)).map (red E j c)
def difference (j:Bool) (c:L) :
    (chartImage E j c false × chartImage E j c true) →ₗ[L] Axis E j c :=
  (chartImage E j c false).subtype.coprod (-(chartImage E j c true).subtype)
def evalX (x z:L) := (crossingX E x z).comp
  ((chartImage E false x false).subtype.comp (LinearMap.fst L (chartImage E false x false) (chartImage E false x true)))
def evalZ (x z:L) := (crossingZ E x z).comp
  ((chartImage E true z false).subtype.comp (LinearMap.fst L (chartImage E true z false) (chartImage E true z true)))
abbrev Paired (x z:L) := (Axis E false x × Axis E true z) ⧸
  RetainedNodalIndex.boundaries (difference E false x) (difference E true z) (evalX E x z) (evalZ E x z)
def potentials : Submodule L (Chart→Tor E) where
  carrier := {u | ∀ s t, IsIntegral (overlapRing s t) ((u s:E)-(u t:E))}
  zero_mem' := fun s t=>by simpa using (isIntegral_zero (B:=E) (R:=overlapRing s t))
  add_mem' {u v} hu hv s t := by
    change IsIntegral _ (((u s:E)+v s)-((u t:E)+v t))
    convert (hu s t).add (hv s t) using 1 <;> abel
  smul_mem' r u hu s t := by
    change IsIntegral _ ((algebraMap ChartField E (constants r))*(u s:E)-(algebraMap ChartField E (constants r))*(u t:E))
    rw [←mul_sub]
    exact (isIntegral_algebraMap (A:=E) (x:=(⟨constants r,into_cleared _ (edge s t) (chart_constant s r)⟩:overlapRing s t))).mul (hu s t)
def coboundaries : Submodule L (potentials E) where
  carrier := {u | ∃ c:E, ∀ s,IsIntegral (baseChart s) ((u.1 s:E)-c)}
  zero_mem' := ⟨0,fun s=>by simpa using (isIntegral_zero (B:=E) (R:=baseChart s))⟩
  add_mem' {u v} hu hv := by
    obtain ⟨c,hc⟩:=hu; obtain ⟨d,hd⟩:=hv
    refine ⟨c+d,fun s=>?_⟩
    change IsIntegral _ (((u.1 s:E)+v.1 s)-(c+d))
    convert (hc s).add (hd s) using 1 <;> abel
  smul_mem' r u hu := by
    obtain ⟨c,hc⟩:=hu
    let scalar:=algebraMap ChartField E (constants r)
    refine ⟨scalar*c,fun s=>?_⟩
    change IsIntegral _ (scalar*(u.1 s:E)-scalar*c)
    rw [←mul_sub]
    exact (isIntegral_algebraMap (A:=E) (x:=(⟨_,chart_constant s r⟩:baseChart s))).mul (hc s)
private def atChart (s:Chart) : potentials E→ₗ[L]Tor E :=
  (LinearMap.proj s).comp (potentials E).subtype
def rawMap (x z:L) : potentials E →ₗ[L] Paired E x z :=
  let lines:=(red E false x ∘ₗ (atChart E (false,false)-atChart E (reference false true))).prod
    (red E true z ∘ₗ (atChart E (false,false)-atChart E (reference true true)))
  (RetainedNodalIndex.boundaries (difference E false x) (difference E true z) (evalX E x z) (evalZ E x z)).mkQ.comp lines
theorem congr_of_eq (j c) (a b:Tor E) (eq : red E j c a=red E j c b) :
    Congruent j c (a:E) (b:E) := by
  obtain ⟨r,hr⟩:=Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  exact ⟨r,r.property,congrArg Subtype.val hr⟩
open RetainedCompression (Curve ordinate view height)
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedSurfaceClass
end

end GroupLegacyPart230

section GroupLegacyPart231
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960RetainedAxisTransition
section Merged_R6960RetainedAxisCharts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
namespace Lower6960.RetainedSurfaceClass
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections MonicChartLaurent MonicChartProbes RetainedRestrictionTorus ChartOverlapTests
open Module Submodule LinearMap Algebra Polynomial
open scoped Polynomial Lower6960.RetainedSurfaceClass
open Lower6960.RetainedSurfaceClass (chartSpace)
variable (E : Type) [Field E] [Algebra ChartField E]
def oriented (j b : Bool) : PlaneConstants.Plane L ≃+*baseChart (reference j b) :=
  if j then Bivariate.swap.toRingEquiv.trans (planeEquiv _) else planeEquiv _
theorem oriented_var (j b : Bool) :
    ((oriented j b Polynomial.X):ChartField)=coordinate j := by
  cases j <;> change planeMap _ _=_
  · simp [reference,coordinate,chartCoordinate]
  · change planeMap _ (Bivariate.swap Polynomial.X)=_
    rw [Bivariate.swap_Y,planeMap_scalar]; rfl
theorem oriented_line (j b : Bool) :
    ((oriented j b (C Polynomial.X)):ChartField)=chartCoordinate b (coordinate (!j)) := by
  cases j <;> change planeMap _ _=_
  · rw [planeMap_scalar]; rfl
  · change planeMap _ (Bivariate.swap (C Polynomial.X))=_
    rw [Bivariate.swap_X,planeMap_abscissa]; rfl
theorem oriented_const (j b : Bool) (r:L) :
    ((oriented j b (C (C r))):ChartField)=constants r := by
  cases j <;> change planeMap _ _=_
  · exact planeMap_constants ..
  · change planeMap _ (Bivariate.swap (C (C r)))=_
    rw [Bivariate.swap_C_C,planeMap_constants]
def along (j b:Bool) : (Polynomial L)→+* Tor E :=
  let x:=chartCoordinate b (coordinate (!j))
  let t : Tor E:=⟨algebraMap ChartField E x,
    isIntegral_algebraMap (x:=(⟨x,torus_coordinate (!j) b⟩:torus))⟩
  eval₂RingHom (algebraMap L (Tor E)) t
def intoTorus (s:Chart) : integralClosure (baseChart s) E →+* Tor E :=
  Subring.inclusion (show (integralClosure (baseChart s) E).toSubring≤(Tor E).toSubring
    from fun _ h=>order_mono (base_torus s) h)
def embedBase (s:Chart) : baseChart s→+*Tor E :=
  (intoTorus E s).comp (algebraMap (baseChart s) (integralClosure (baseChart s) E))
theorem finite_along (j b:Bool) (P:(Polynomial L)) :
    embedBase E (reference j b) (oriented j b (C P))=along E j b P := by
  let h:=(embedBase E (reference j b)).comp ((oriented j b).toRingHom.comp C)
  have eq : h=along E j b := Polynomial.ringHom_ext
    (fun r=>by
      apply Subtype.ext
      change algebraMap ChartField E ((oriented j b (C (C r))):ChartField) = _
      rw [oriented_const]
      simp [along,eval₂RingHom]; rfl)
    (by
      apply Subtype.ext
      change algebraMap ChartField E ((oriented j b (C Polynomial.X)):ChartField)=_
      rw [oriented_line]
      simp [along,eval₂RingHom])
  exact DFunLike.congr_fun eq P
def polyMap (j:Bool) (c:L) (b:Bool) : (Polynomial L)→+*Axis E j c :=
  (Ideal.Quotient.mk (axisIdeal E j c)).comp (along E j b)
private theorem eval_fixed (j:Bool) (c:L) (b:Bool) (P:PlaneConstants.Plane L) :
    red E j c (embedBase E (reference j b) (oriented j b P))=polyMap E j c b (P.eval (C c)) := by
  let s:=reference j b
  let π:=Ideal.Quotient.mk (axisIdeal E j c)
  let F:=π.comp ((embedBase E s).comp (oriented j b).toRingHom)
  let G:=(polyMap E j c b).comp (evalRingHom (C c))
  have eq : F=G := by
    apply Polynomial.ringHom_ext
    · intro q
      change π (embedBase E s (oriented j b (C q)))=polyMap E j c b ((C q).eval (C c))
      rw [finite_along,eval_C]; rfl
    · change π (embedBase E s (oriented j b Polynomial.X)) = polyMap E j c b (Polynomial.X.eval (C c))
      rw [eval_X]
      change π (embedBase E s (oriented j b Polynomial.X))=π (along E j b (C c))
      apply Ideal.Quotient.eq.mpr
      have diff : embedBase E s (oriented j b Polynomial.X) - along E j b (C c)=cut E j c := by
        rw [←finite_along]
        apply Subtype.ext
        change algebraMap ChartField E ((oriented j b Polynomial.X):ChartField) -
          algebraMap ChartField E ((oriented j b (C (C c))):ChartField) = _
        rw [oriented_var,oriented_const]
        exact (map_sub (algebraMap ChartField E) _ _).symm
      rw [diff]; exact Ideal.subset_span (Set.mem_singleton _)
  exact DFunLike.congr_fun eq P
def polyImage (j:Bool) (c:L) (b:Bool) :
    letI : Module (Polynomial L) (Axis E j c) := Module.compHom _ (polyMap E j c b)
    Submodule (Polynomial L) (Axis E j c) := by
  letI : Module (Polynomial L) (Axis E j c) := Module.compHom _ (polyMap E j c b)
  refine { carrier := (chartImage E j c b : Set _)
           zero_mem' := (chartImage E j c b).zero_mem
           add_mem' := (chartImage E j c b).add_mem
           smul_mem' := ?_ }
  rintro p _ ⟨u,hu,rfl⟩
  let s:=reference j b
  have inChart:IsIntegral (baseChart s) ((along E j b p):E) := by
    rw [←finite_along]; exact isIntegral_algebraMap
  refine ⟨along E j b p*u,inChart.mul hu,?_⟩
  exact map_mul (Ideal.Quotient.mk (axisIdeal E j c)) _ _
theorem chart_finite [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
    (j:Bool) (c:L) (b:Bool) :
    letI : Module (Polynomial L) (Axis E j c) := Module.compHom _ (polyMap E j c b)
    Module.Finite (Polynomial L) (polyImage E j c b) := by
  classical
  letI : Module (Polynomial L) (Axis E j c) := Module.compHom _ (polyMap E j c b)
  let s:=reference j b
  let A:=baseChart s
  let O:=integralClosure A E
  have fin := IsIntegralClosure.finite A ChartField E O
  obtain ⟨G,gen⟩:=fin.1
  let V : Submodule (Polynomial L) (Axis E j c) := polyImage E j c b
  let : Module (Polynomial L) V := V.module
  let f (a:O):V:=⟨red E j c (intoTorus E s a),⟨_,a.property,rfl⟩⟩
  let h: Submodule (Polynomial L) V := Submodule.span (Polynomial L) ((G.image f : Finset V):Set V)
  refine ⟨⟨G.image f,top_unique (fun v _ => ?_)⟩⟩
  suffices covers : ∀ w:O, w∈Submodule.span A (G:Set O) → f w∈h by
    obtain ⟨u,hu,eq⟩:=v.property
    let w:O:=⟨u,hu⟩
    have hval:f w=v := Subtype.ext eq
    exact hval ▸ covers w (gen ▸ mem_top)
  intro w all
  induction all using Submodule.span_induction with
  | mem u hu => exact Submodule.subset_span (Finset.mem_image_of_mem f hu)
  | zero => exact h.zero_mem
  | add u v _ _ a b => exact h.add_mem a b
  | smul r u _ ih =>
    let p:=(oriented j b).symm r
    convert h.smul_mem (p.eval (C c)) ih using 1
    apply Subtype.ext
    rw [Submodule.coe_smul (p:=V),Algebra.smul_def r u]
    change Ideal.Quotient.mk _ (intoTorus E s (algebraMap A O r*u)) =
      polyMap E j c b (p.eval (C c))*Ideal.Quotient.mk _ (intoTorus E s u)
    rw [map_mul,map_mul]
    have scalar:=eval_fixed E j c b p
    rw [show oriented j b p=r from (oriented j b).apply_symm_apply r] at scalar
    exact congrArg (·*_) scalar
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedAxisCharts
section Merged_R6960RetainedAxisFree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
namespace Lower6960.RetainedSurfaceClass
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections MonicChartLaurent MonicChartProbes RetainedRestrictionTorus ChartOverlapTests
open Module Submodule LinearMap Algebra Polynomial
open scoped Polynomial Lower6960.RetainedSurfaceClass Lower6960.MonicChartProbes
open Lower6960.RetainedSurfaceClass (oriented_var oriented_const finite_along embedBase)
open Lower6960.RetainedRestrictionTorus (rel_equiv)
variable (E : Type) [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
local notation "ι" => algebraMap ChartField E
theorem no_axis_torsion (j:Bool) (c:L) (b:Bool) (p:(Polynomial L)) (pn:p≠0) (u:Tor E)
    (zero : polyMap E j c b p * red E j c u=0) : red E j c u=0 := by
  let s:=reference j b
  let A:=baseChart s
  let : UniqueFactorizationMonoid A := (planeEquiv s).toMulEquiv.uniqueFactorizationMonoid inferInstance
  let i:=algebraMap A E
  let h:=oriented j b (Polynomial.X-C (C c))
  let a:=oriented j b (C p)
  have hn : h≠0 := (map_ne_zero_iff _ (oriented j b).injective).mpr (X_sub_C_ne_zero _)
  have an : a≠0 := (map_ne_zero_iff _ (oriented j b).injective).mpr (C_ne_zero.mpr pn)
  have cop : IsRelPrime a h := by
    apply Lower6960.RetainedRestrictionTorus.rel_equiv (oriented j b)
    simpa using TwoRulings.independent_denominators p (Polynomial.X-C c) pn (X_sub_C_ne_zero _)
  have hf : (h:ChartField)=divisor j c := by
    change ((oriented j b (Polynomial.X-C (C c))):ChartField)=_
    rw [map_sub]
    change ((oriented j b Polynomial.X):ChartField)-((oriented j b (C (C c))):ChartField)=_
    rw [Lower6960.RetainedSurfaceClass.oriented_var,Lower6960.RetainedSurfaceClass.oriented_const]; rfl
  have cp : (along E j b p:E)=i a := by
    rw [←Lower6960.RetainedSurfaceClass.finite_along]; rfl
  let D:=ι (divisor j c)
  have dn : D≠0 := (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (divisor_ne j c)
  obtain ⟨v,hv⟩:=Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk (axisIdeal E j c) (along E j b p*u)=0 from (map_mul ..).trans zero))
  let y:=(u:E)/D
  have uy : i h*y=u := by
    change ι (h:ChartField)*((u:E)/D)=_
    rw [hf]; change D*((u:E)/D)=_
    field_simp
  have vy : i a*y=v := by
    have eq := congrArg (fun r:Tor E=>(r:E)) hv
    change (along E j b p:E)*(u:E)=D*(v:E) at eq
    rw [cp] at eq
    change i a*((u:E)/D)=_
    rw [←mul_div_assoc,eq,mul_div_cancel_left₀ _ dn]
  obtain ⟨m,hm⟩:=clear_torus s _ u.property
  obtain ⟨n,hn'⟩:=clear_torus s _ v.property
  let G:=edge s (opposite s)
  change IsIntegral A (i G^m*(u:E)) at hm
  change IsIntegral A (i G^n*(v:E)) at hn'
  have extra (q:A) (v:E) (iv:IsIntegral A v) : IsIntegral A (i q*v) := isIntegral_algebraMap.mul iv
  have whole : IsIntegral A (i G^(m+n)*y) := by
    apply NormalizedFiber.integral_of_coprime_clearings ChartField hn an cop.symm _
    · change IsIntegral A (i h*(i G^(m+n)*y))
      have hh:= extra (G^n) _ hm
      rw [←uy,map_pow] at hh
      convert hh using 1 <;> rw [pow_add] <;> ring
    · change IsIntegral A (i a*(i G^(m+n)*y))
      have hh:= extra (G^m) _ hn'
      rw [←vy,map_pow] at hh
      convert hh using 1 <;> rw [pow_add] <;> ring
  have gn : i G≠0 := (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (edge_ne s (opposite s))
  have inv : (boundary s (opposite s))⁻¹∈torus := by
    rw [all_charts s]
    exact ⟨1,by simp [edge_ne]⟩
  have torInv : IsIntegral torus (i G)⁻¹ := by
    have t:IsIntegral torus (ι ((boundary s (opposite s))⁻¹)) := isIntegral_algebraMap (x:=(⟨_,inv⟩:torus))
    change IsIntegral torus (ι (boundary s (opposite s)))⁻¹
    simpa only [map_inv₀] using t
  have iy := (torInv.pow (m+n)).mul (order_mono (base_torus s) whole)
  rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ gn,one_pow,one_mul] at iy
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine Ideal.mem_span_singleton.mpr ⟨⟨y,iy⟩,Subtype.ext ?_⟩
  change (u:E)=D*y
  change (u:E)=ι (divisor j c)*y
  rw [←hf]; exact uy.symm
theorem chart_free [Algebra.IsSeparable ChartField E] (j:Bool) (c:L) (b:Bool) :
    letI : Module (Polynomial L) (Axis E j c) := Module.compHom _ (polyMap E j c b)
    Module.Free (Polynomial L) (polyImage E j c b) := by
  letI : Module (Polynomial L) (Axis E j c) := Module.compHom _ (polyMap E j c b)
  have :=chart_finite E j c b
  have : Module.IsTorsionFree (Polynomial L) (polyImage E j c b) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro p u hz
    by_cases pn:p=0
    · exact Or.inl pn
    right
    obtain ⟨w,_,ew⟩:=u.property
    apply Subtype.ext
    rw [←ew]
    apply no_axis_torsion E j c b p pn
    rw [ew]
    exact congrArg Subtype.val hz
  infer_instance
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedAxisFree
section Merged_R6960RetainedAxisTransition
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
namespace Lower6960.RetainedSurfaceClass
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections RetainedRestrictionTorus ChartOverlapTests
open Module Submodule Algebra Polynomial LineEuler LaurentPolynomial
open scoped Polynomial Lower6960.RetainedSurfaceClass
variable (E : Type) [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def torVar (j b:Bool) : Tor E := ⟨ι (chartCoordinate b (coordinate j)),
  isIntegral_algebraMap (x:=(⟨_,torus_coordinate j b⟩:torus))⟩
def varUnit (j:Bool) : (Tor E)ˣ := ⟨torVar E j false,torVar E j true,by
  apply Subtype.ext; change ι (coordinate j)*ι ((coordinate j)⁻¹)=1
  rw [←map_mul,mul_inv_cancel₀ (coord_ne j),map_one],by
  apply Subtype.ext; change ι ((coordinate j)⁻¹)*ι (coordinate j)=1
  rw [←map_mul,inv_mul_cancel₀ (coord_ne j),map_one]⟩
def axisLaurent (j:Bool) (c:L) : Laurent L→+*Axis E j c :=
  (Ideal.Quotient.mk _).comp (LaurentPolynomial.eval₂ (algebraMap L (Tor E)) (varUnit E (!j)))
scoped instance axisAlgebra (j:Bool) (c:L) : Algebra (Laurent L) (Axis E j c) :=
  @RingHom.toAlgebra (Laurent L) (Axis E j c) _ (Ideal.Quotient.commSemiring (axisIdeal E j c)) (axisLaurent E j c)
scoped instance chartModule (j:Bool) (c:L) (b:Bool) : Module (Polynomial L) (chartImage E j c b) :=
  letI : Module (Polynomial L) (Axis E j c) := Module.compHom _ (polyMap E j c b)
  (polyImage E j c b).module
theorem signed_chart (j:Bool) (c:L) (b:Bool) :
    (axisLaurent E j c).comp (chartEmbedding b).toRingHom=polyMap E j c b := by
  let π:=Ideal.Quotient.mk (axisIdeal E j c)
  apply Polynomial.ringHom_ext
  · intro r
    change π (LaurentPolynomial.eval₂ _ _ (chartEmbedding b (Polynomial.C r)))=π (along E j b (Polynomial.C r))
    have co : chartEmbedding b (Polynomial.C r)=LaurentPolynomial.C r := by
      cases b <;> simp [chartEmbedding,infinityEmbedding_apply]
    have eq : along E j b (Polynomial.C r)=algebraMap L (Tor E) r := eval₂_C _ _
    rw [co,LaurentPolynomial.eval₂_C,eq]
  · have v : chartEmbedding b (Polynomial.X : (Polynomial L))=T (if b then (-1:ℤ) else 1) := by
      cases b <;> simp [chartEmbedding,infinityEmbedding_apply]
    change π (LaurentPolynomial.eval₂ _ _ (chartEmbedding b Polynomial.X))=π (along E j b Polynomial.X)
    rw [v,LaurentPolynomial.eval₂_T]
    have alongX:along E j b Polynomial.X=torVar E (!j) b := eval₂_X _ _
    rw [alongX]
    cases b <;> simp [varUnit]
theorem laurent_scalar_tower (j:Bool) (c:L) : IsScalarTower L (Laurent L) (Axis E j c) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  rw [LaurentPolynomial.algebraMap_apply,Algebra.algebraMap_self_apply]
  change algebraMap L (Axis E j c) r=axisLaurent E j c (LaurentPolynomial.C r)
  simp [axisLaurent]
def nativeMap (j:Bool) (c:L) (b:Bool) : ChartMap (k:=L) b (chartImage E j c b) (Axis E j c) :=
  letI : Module (Polynomial L) (Axis E j c) := Module.compHom _ (chartEmbedding (k:=L) b).toRingHom
  { toFun := fun u=>u.val
    map_add' := fun _ _=>rfl
    map_smul' := fun p u=>by
      change polyMap E j c b p*u.val=axisLaurent E j c (chartEmbedding b p)*u.val
      exact congrArg (·*u.val) (DFunLike.congr_fun (signed_chart E j c b) p).symm }
theorem fixed_value (j:Bool) (c:L) : red E j c (torVar E j false)=algebraMap L (Axis E j c) c := by
  apply Ideal.Quotient.eq.mpr
  have eq : torVar E j false-algebraMap L (Tor E) c=cut E j c := by
    apply Subtype.ext; exact (map_sub (algebraMap ChartField E) _ _).symm
  rw [eq]; exact Ideal.subset_span (Set.mem_singleton _)
theorem native_localization (j:Bool) (c:L) (nc:c≠0) (b:Bool) : IsChartLocalization b (nativeMap E j c b) := by
  apply isChartLocalization_of_clearing b _ (fun _ _ h=>Subtype.ext h)
  intro v
  obtain ⟨u,rfl⟩:=Ideal.Quotient.mk_surjective v
  let s:=reference j b
  obtain ⟨n,h⟩:=clear_torus s (u:E) u.property
  let V:=torVar E (!j) b
  let W:=torVar E j false
  have bw : boundary s (opposite s)=chartCoordinate b (coordinate (!j))*coordinate j := by
    cases j <;> cases b <;> simp [s,reference,boundary,opposite,coordinate,chartCoordinate,mul_comm]
  let y:Tor E:=(V*W)^n*u
  have yi : IsIntegral (baseChart s) (y:E) := by
    rw [bw,map_mul] at h
    exact h
  let w : chartImage E j c b := ⟨red E j c y,⟨y,yi,rfl⟩⟩
  refine ⟨n, (c⁻¹^n) • w,?_⟩
  let π:=Ideal.Quotient.mk (axisIdeal E j c)
  change (axisLaurent E j c ((chartEmbedding b Polynomial.X)^n))*π u=algebraMap L (Axis E j c) (c⁻¹^n)*π y
  have xe : axisLaurent E j c (chartEmbedding b Polynomial.X)=π V := by
    exact (DFunLike.congr_fun (signed_chart E j c b) Polynomial.X).trans
      (congrArg π (show along E j b Polynomial.X=V from eval₂_X (algebraMap L (Tor E)) V))
  have we : π W=algebraMap L (Axis E j c) c := fixed_value E j c
  rw [map_pow,xe,show π y= (π V*π W)^n*π u by simp [y,π],we,
    mul_pow (π V) ((algebraMap L (Axis E j c)) c) n,map_pow]
  have cancel : (algebraMap L (Axis E j c) c⁻¹)^n * (algebraMap L (Axis E j c) c)^n=1 := by
    have scalar : c⁻¹^n*c^n=1 := by rw [←mul_pow,inv_mul_cancel₀ nc,one_pow]
    simpa only [map_mul,map_pow,map_one] using congrArg (algebraMap L (Axis E j c)) scalar
  calc _ = 1*((π V)^n*π u) := (one_mul _).symm
       _ = _ := by rw [←cancel]; ring
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedAxisTransition
end ZMerged_R6960RetainedAxisTransition
end
end GroupLegacyPart231

section Merged_R6960RetainedNativeEuler
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Lower6960.RetainedSurfaceClass
open K1_14 (L)
open MonicChart (ChartField)
open RetainedRestrictionTorus Module Submodule LinearMap LineEuler Polynomial
open scoped Lower6960.RetainedSurfaceClass Polynomial
variable (E:Type) [Field E] [Algebra ChartField E]
abbrev LineGlobals (j:Bool) (c:L) := ↥(chartImage E j c false⊓chartImage E j c true)
abbrev LineObstructions (j:Bool) (c:L) := (Axis E j c) ⧸ (chartImage E j c false⊔chartImage E j c true)
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedNativeEuler
end PackCrossingCharts

section PackCrossingResidues
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
-- Source module CrossingFibre
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionMarkedMonicTrace
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial Algebra Module Matrix
open scoped Polynomial Matrix BigOperators
section Trace
variable {A R U V ι : Type*} [CommRing A] [CommRing R] [CommRing U] [CommRing V]
  [Algebra A U] [Algebra R V] [Fintype ι] [DecidableEq ι]
theorem trace_matrix_map_of_basis (j : A→+*R) (a : Basis ι A U) (b : Basis ι R V) (φ : U→+*V)
    (scalar : ∀ c,φ (algebraMap A U c)=algebraMap R V (j c))
    (basis : ∀ i,φ (a i)=b i) : (traceMatrix A a).map j=traceMatrix R b := by
  have coords (x : U) (i : ι) : b.repr (φ x) i=j (a.repr x i) := by
    have expand : φ x=∑ l,j (a.repr x l) • b l := by
      rw [←a.sum_repr x,map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Algebra.smul_def,map_mul,scalar,basis,←Algebra.smul_def]
      simp only [a.repr_sum_self]
    rw [expand,b.repr_sum_self]
  have trace_map (x : U) : j (Algebra.trace A U x)=Algebra.trace R V (φ x) := by
    rw [trace_eq_matrix_trace a,trace_eq_matrix_trace b]
    unfold Matrix.trace
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,Matrix.diag_apply,leftMulMatrix_eq_repr_mul,leftMulMatrix_eq_repr_mul,
      ←basis,←map_mul,coords]
  apply Matrix.ext
  intro i l
  simp only [Matrix.map_apply,traceMatrix_apply,traceForm_apply,←basis,←map_mul,trace_map]
end Trace
section Monic
variable {A R V : Type*} [CommRing A] [CommRing R] [CommRing V] [Algebra R V]
def monicDisc {p : (Polynomial A)} (hp : p.Monic) : A := (traceMatrix A (AdjoinRoot.powerBasis' hp).basis).det
theorem monic_basis_trace {p : (Polynomial A)} (hp : p.Monic) (j : A→+*R)
    (γ : V) (root : aeval γ (p.map j)=0)
    (b : Basis (Fin p.natDegree) R V) (pow : ∀ i,b i=γ^(i:ℕ)) :
    (traceMatrix A (AdjoinRoot.powerBasis' hp).basis).map j=traceMatrix R b := by
  let ev := (algebraMap R V).comp j
  have rr : p.eval₂ ev γ=0 := by
    rw [aeval_def,eval₂_map] at root
    exact root
  let φ := AdjoinRoot.lift ev γ rr
  have scalar (c : A) : φ (algebraMap A (AdjoinRoot p) c)=algebraMap R V (j c) := by
    change AdjoinRoot.lift ev γ rr (AdjoinRoot.of p c)=_
    exact AdjoinRoot.lift_of rr
  have powers (i : Fin p.natDegree) : φ ((AdjoinRoot.powerBasis' hp).basis i)=b i := by
    rw [(AdjoinRoot.powerBasis' hp).basis_eq_pow,pow,map_pow]
    congr 1
    exact AdjoinRoot.lift_root rr
  exact trace_matrix_map_of_basis j (AdjoinRoot.powerBasis' hp).basis b φ scalar powers
theorem monic_disc_of_basis {p : (Polynomial A)} (hp : p.Monic) (j : A→+*R)
    (γ : V) (root : aeval γ (p.map j)=0)
    (b : Basis (Fin p.natDegree) R V) (pow : ∀ i,b i=γ^(i:ℕ)) :
    j (monicDisc hp)=Algebra.discr R b := by
  unfold monicDisc
  rw [Algebra.discr_def]
  exact (RingHom.map_det j _).trans (congrArg Matrix.det (monic_basis_trace hp j γ root b pow))
end Monic
section Coordinates
variable {A F E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field E] [Algebra A E] [Algebra F E] [IsScalarTower A F E] [FiniteDimensional F E]
theorem monic_coordinates {p : (Polynomial A)} (hp : p.Monic) (γ : E) (root : aeval γ p=0)
    (b : Basis (Fin p.natDegree) F E) (pow : ∀ i,b i=γ^(i:ℕ))
    (x : integralClosure A E) :
    ∀ i,∃ c : A,algebraMap A F c=algebraMap A F (monicDisc hp)*b.repr (x:E) i := by
  classical
  let j := algebraMap A F
  have baseRoot : aeval γ (p.map j)=0 := by rw [aeval_map_algebraMap]; exact root
  let T : Matrix (Fin p.natDegree) (Fin p.natDegree) A := traceMatrix A (AdjoinRoot.powerBasis' hp).basis
  have eqT : T.map j=traceMatrix F b := monic_basis_trace hp j γ baseRoot b pow
  have integral : IsIntegral A γ := ⟨p,hp,root⟩
  have ib (i : Fin p.natDegree) : IsIntegral A (b i) := pow i ▸ integral.pow _
  choose t ht using fun i : Fin p.natDegree=>IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L:=F) (x.property.mul (ib i)))
  have exp : (T.map j)*ᵥb.equivFun (x:E)=fun i=>j (t i) := by
    rw [eqT,Algebra.traceMatrix_of_basis_mulVec]
    exact funext fun i=>(ht i).symm
  let v := T.adjugate *ᵥ t
  intro i
  refine ⟨v i,?_⟩
  have all : (fun i=>j (v i))=j T.det • b.equivFun (x:E) := by
    change (fun i=>j ((T.adjugate*ᵥt) i))=_
    have mv : (fun i=>j ((T.adjugate*ᵥt) i))=T.adjugate.map j *ᵥ (fun i=>j (t i)) :=
      funext fun i=>RingHom.map_mulVec j _ _ i
    have adj : T.adjugate.map j=(T.map j).adjugate := j.map_adjugate T
    rw [mv,adj,←exp,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,RingHom.map_det]
    rfl
  exact congrFun all i
end Coordinates
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedMonicTrace
section Merged_R6960CollisionMarkedMonicFibre
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial Algebra Module
open scoped Polynomial TensorProduct
section Specialized
variable {A K : Type*} [CommRing A] [Field K]
theorem separable_adjoinRoot_reduced (q : (Polynomial K)) (sep : q.Separable) : IsReduced (AdjoinRoot q) := by
  constructor
  intro x h
  induction x using AdjoinRoot.induction_on with
  | _ r =>
    obtain ⟨n,hn⟩ := h
    by_cases nn : n=0
    · have one0 : (1:AdjoinRoot q)=0 := by simpa only [nn,pow_zero] using hn
      calc AdjoinRoot.mk q r = 1*AdjoinRoot.mk q r := (one_mul _).symm
        _ = 0 := by rw [one0,zero_mul]
    · have qr : q∣r^n := AdjoinRoot.mk_eq_zero.mp (by rw [map_pow]; exact hn)
      exact AdjoinRoot.mk_eq_zero.mpr ((sep.squarefree.dvd_pow_iff_dvd nn).mp qr)
theorem monic_disc_nonzero_at {f : (Polynomial A)} (hf : f.Monic) (j : A→+*K)
    (p : ℕ) [CharP K p] (small : f.natDegree<p) (sep : (f.map j).Separable) :
    j (monicDisc hf)≠0 := by
  let q := f.map j
  have hq : q.Monic := hf.map j
  have deg : q.natDegree=f.natDegree := hf.natDegree_map j
  let v := AdjoinRoot.powerBasis' hq
  let b : Basis (Fin f.natDegree) K (AdjoinRoot q) := v.basis.reindex (finCongr deg)
  have pw (i : Fin f.natDegree) : b i=AdjoinRoot.root q^(i:ℕ) := by
    rw [show b i=v.basis ((finCongr deg).symm i) from Basis.reindex_apply _ _ _,v.basis_eq_pow]
    rfl
  have root : aeval (AdjoinRoot.root q) q=0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  have identity : j (monicDisc hf)=Algebra.discr K b := monic_disc_of_basis hf j _ root b pw
  rw [identity,Algebra.discr_def]
  let : FiniteDimensional K (AdjoinRoot q) := Module.Finite.of_basis b
  have dims : finrank K (AdjoinRoot q)<p := (finrank_eq_card_basis b).trans_lt (by simpa using small)
  let : IsReduced (AdjoinRoot q) := separable_adjoinRoot_reduced q sep
  have nd : (Algebra.traceForm K (AdjoinRoot q)).Nondegenerate := by
    apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
    apply bot_unique
    intro x hx
    change x=0
    exact IsReduced.eq_zero x ((Lower6960.TraceSpecialization.trace_radical p dims x).mp hx)
  have mat : Algebra.traceMatrix K b=(Algebra.traceForm K (AdjoinRoot q)).toMatrix b := by
    apply Matrix.ext
    intro i j
    rw [Algebra.traceMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
  rw [mat]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp nd
end Specialized
section Fibre
variable {A F E K : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E] [FiniteDimensional F E]
  [Field K]
theorem monic_fibre_equiv {f : (Polynomial A)} (hf : f.Monic) (γ : E) (root : aeval γ f=0)
    (b : Basis (Fin f.natDegree) F E) (pow : ∀ i,b i=γ^(i:ℕ))
    (j : A→+*K) (p : ℕ) [CharP K p] (small : f.natDegree<p) (sep : (f.map j).Separable) :
    let : Algebra A K := j.toAlgebra
    ∃ e : AdjoinRoot (f.map j) ≃ₐ[K] (K⊗[A] integralClosure A E),
      e (AdjoinRoot.root (f.map j))= (1:K) ⊗ₜ[A] (⟨γ,⟨f,hf,root⟩⟩:integralClosure A E) := by
  let : Algebra A K := j.toAlgebra
  let B := integralClosure A E
  let q := f.map j
  let x : B := ⟨γ,⟨f,hf,root⟩⟩
  have ib (i : Fin f.natDegree) : IsIntegral A (b i) := pow i ▸ x.property.pow _
  have disc : algebraMap A K (monicDisc hf)≠0 := monic_disc_nonzero_at hf j p small sep
  obtain ⟨bt,hbt⟩ := RetainedCrossingBasis.specialized_basis b ib (monicDisc hf)
    (fun x i=>monic_coordinates hf γ root b pow x i) K disc
  let image : B→ₐ[A] (K⊗[A] B) := Algebra.TensorProduct.includeRight
  have xroot : aeval x f=0 := by
    apply Subtype.ext
    exact (aeval_algHom_apply B.val x f).symm.trans root
  have imroot : aeval (image x) f=0 :=
    (aeval_algHom_apply image x f).trans (by rw [xroot,map_zero])
  have rootq : aeval (image x) q=0 := by
    change aeval (image x) (f.map (algebraMap A K))=0
    rw [aeval_map_algebraMap]
    exact imroot
  have qdeg : q.natDegree=f.natDegree := hf.natDegree_map j
  let bq : Basis (Fin f.natDegree) K (AdjoinRoot q) :=
    (AdjoinRoot.powerBasis' (hf.map j)).basis.reindex (finCongr qdeg)
  let h : AdjoinRoot q→ₐ[K](K⊗[A] B) :=
    AdjoinRoot.liftAlgHom q (Algebra.ofId _ _) (image x) rootq
  have β (i : Fin f.natDegree) : bt i=(image x)^(i:ℕ) := by
    rw [hbt,←map_pow]
    congr 1
    apply Subtype.ext
    exact pow i
  let e := bq.equiv bt (Equiv.refl _)
  have mapL : h.toLinearMap=e.toLinearMap := by
    apply bq.ext
    intro i
    change h (bq i)=e (bq i)
    have bi : bq i=AdjoinRoot.root q^(i:ℕ) := by
      rw [show bq i=(AdjoinRoot.powerBasis' (hf.map j)).basis ((finCongr qdeg).symm i) from
        Basis.reindex_apply _ _ _,(AdjoinRoot.powerBasis' (hf.map j)).basis_eq_pow]
      rfl
    rw [show e (bq i)=bt i from Basis.equiv_apply (b:=bq) (b':=bt) (e:=Equiv.refl _) (i:=i),
      bi,map_pow,AdjoinRoot.liftAlgHom_root,β]
  have bij : Function.Bijective h := by
    change Function.Bijective h.toLinearMap
    rw [mapL]
    exact e.bijective
  change ∃ e : AdjoinRoot q ≃ₐ[K] (K⊗[A] B),e (AdjoinRoot.root q)=image x
  refine ⟨AlgEquiv.ofBijective h bij,?_⟩
  change h (AdjoinRoot.root q)=image x
  exact AdjoinRoot.liftAlgHom_root q (Algebra.ofId K (K⊗[A] B)) (image x) rootq
end Fibre
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedMonicFibre
end
section GroupLegacyPart232
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionMarkedFibreBaseChange
set_option maxRecDepth 17000
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial NormalizedFiber Algebra
open scoped Polynomial TensorProduct
variable {k E : Type} [Field k] [Field E] [Algebra (Plane k) E]
local instance fibreRing (z : k) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order k E)) ((Order k E).toCommRing) (sliceIdeal E z)
scoped instance fibreAlgebra (z : k) : Algebra (Polynomial k) (Fiber E z) :=
  @RingHom.toAlgebra (Polynomial k) (Fiber E z) _ (fibreRing (E:=E) z).toCommSemiring (baseMap E z)
def fibreBase (z : k) : Plane k→+*(Polynomial k) := evalRingHom (C z)
def genericFibreBase (z : k) : Plane k→+*FractionRing (Polynomial k) :=
  (algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp (fibreBase z)
def fibreAsTensor (z : k) :
    let : Algebra (Plane k) (Polynomial k) := (fibreBase z).toAlgebra
    { e : Fiber E z ≃ₐ[(Polynomial k)] ((Polynomial k)⊗[Plane k] Order k E) //
      ∀ x : Order k E,e (quotientMap E z x)=(1:(Polynomial k)) ⊗ₜ[Plane k] x } := by
  let A := Plane k
  let R := (Polynomial k)
  let B := Order k E
  let : CommRing B := @Subalgebra.toCommRing A E _ _ (inferInstance : Algebra A E) B
  let : Algebra A R := (fibreBase z).toAlgebra
  let : IsScalarTower A A R := IsScalarTower.of_algebraMap_eq (R:=A) (S:=A) (A:=R) fun a=>by
    change algebraMap A R a=algebraMap A R (algebraMap A A a)
    rw [Algebra.algebraMap_self,RingHom.id_apply]
  let I : Ideal A := Ideal.span {Polynomial.X-C (C z)}
  let : CommRing (A ⧸ I) := Ideal.Quotient.commRing I
  let j := algebraMap A B
  have slice : sliceIdeal E z=I.map j := by
    unfold I sliceIdeal
    rw [Ideal.map_span,Set.image_singleton]
  let eq : Fiber E z ≃+* (B ⧸ I.map j) := Ideal.quotEquivOfEq slice
  let Q := Polynomial.quotientSpanXSubCAlgEquiv (C z)
  let base : (A ⧸ I) ≃ₐ[A] R := {
    Q.toRingEquiv with
    commutes' := fun a=>by
      change Q (Ideal.Quotient.mk I a)=a.eval (C z)
      exact Polynomial.quotientSpanXSubCAlgEquiv_mk (C z) a }
  let tensor := Algebra.TensorProduct.congr base (AlgEquiv.refl (R:=A) (A₁:=B))
  let ring : Fiber E z ≃+* (R⊗[A] B) := eq.trans
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toRingEquiv.trans tensor.toRingEquiv)
  have apply_q (x : B) : ring (quotientMap E z x)=(1:R) ⊗ₜ[A] x := by
    change tensor ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I)
      (eq (Ideal.Quotient.mk (sliceIdeal E z) x)))=_
    rw [show eq (Ideal.Quotient.mk (sliceIdeal E z) x)=Ideal.Quotient.mk (I.map j) x from
      Ideal.quotEquivOfEq_mk slice x,Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
    change (base 1) ⊗ₜ[A] x=_
    rw [map_one]
  let e : Fiber E z ≃ₐ[R] (R⊗[A] B) := { ring with
    commutes' := fun c=>by
      change ring (quotientMap E z (j (C c)))=c ⊗ₜ[A] (1:B)
      rw [apply_q,Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul]
      change ((C c : A) • (1:R)) ⊗ₜ[A] (1:B)=_
      have h : (C c : A) • (1:R)=c := by
        rw [Algebra.smul_def,mul_one]
        change (C c).eval (C z)=c
        exact eval_C
      rw [h] }
  exact ⟨e,apply_q⟩
def genericFibreAsTensor (z : k) :
    let : Algebra (Plane k) (FractionRing (Polynomial k)) := (genericFibreBase z).toAlgebra
    { e : ((FractionRing (Polynomial k))⊗[(Polynomial k)] Fiber E z) ≃ₐ[FractionRing (Polynomial k)]
        ((FractionRing (Polynomial k))⊗[Plane k] Order k E) //
      ∀ x : Order k E,e (1 ⊗ₜ[(Polynomial k)] quotientMap E z x)=(1:FractionRing (Polynomial k)) ⊗ₜ[Plane k] x } := by
  let A := Plane k
  let R := (Polynomial k)
  let K := FractionRing R
  let B := Order k E
  let : Algebra A R := (fibreBase z).toAlgebra
  let : Algebra A K := (genericFibreBase z).toAlgebra
  let : SMul R K := (inferInstance : Algebra R K).toSMul
  let : SMul A K := (inferInstance : Algebra A K).toSMul
  let : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq (R:=A) (S:=R) (A:=K) fun _=>rfl
  let v := fibreAsTensor (E:=E) z
  let c := Algebra.TensorProduct.congr (AlgEquiv.refl (R:=K) (A₁:=K)) v.val
  let d := Algebra.TensorProduct.cancelBaseChange A R K K B
  refine ⟨c.trans d,fun x=>?_⟩
  change d (1 ⊗ₜ[R] v.val (quotientMap E z x))=_
  rw [v.property,Algebra.TensorProduct.cancelBaseChange_tmul,one_smul]
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedFibreBaseChange
section Merged_R6960CollisionMarkedActualSheet
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial Module NormalizedFiber
open scoped Polynomial TensorProduct Lower6960.CollisionMarked
section Scale
variable {K : Type*} [Field K]
theorem integralNormalization_separable (p : ℕ) [CharP K p] (q : (Polynomial K))
    (pos : 0<q.natDegree) (small : q.natDegree<p) (sep : q.Separable) :
    q.integralNormalization.Separable := by
  let a := q.leadingCoeff
  let g := q.scaleRoots a
  have an : a≠0 := leadingCoeff_ne_zero.mpr sep.ne_zero
  have en : (q.natDegree:K)≠0 := by
    intro he
    have dv := (CharP.cast_eq_zero_iff K p q.natDegree).mp he
    exact pos.ne' (Nat.eq_zero_of_dvd_of_lt dv small)
  have d := MonicChart.derivative_degree q pos en
  have gn : g.natDegree=q.natDegree := natDegree_scaleRoots _ _
  have res : g.resultant g.derivative≠0 := by
    change (q.scaleRoots a).resultant (q.scaleRoots a).derivative≠0
    rw [MonicChart.scaleRoots_derivative _ _ d,resultant_scaleRoots]
    exact mul_ne_zero (pow_ne_zero _ an) (resultant_ne_zero q q.derivative sep)
  have gs : g.Separable := by
    have proof := separable_map_of_resultant_derivative_ne_zero (RingHom.id K) g (gn.symm ▸ pos)
      (by simpa only [RingHom.id_apply] using res)
    simpa only [Polynomial.map_id] using proof
  have product : (q.integralNormalization * Polynomial.C a).Separable := by
    rw [integralNormalization_mul_C_leadingCoeff]
    exact gs
  exact product.of_mul_left
end Scale
section Generic
variable {k E : Type} [Field k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E]
def scaledRoot (P : (Polynomial (Plane k))) (g : E) (pn : P≠0) (root : aeval g P=0) : Order k E :=
  ⟨algebraMap (Plane k) E P.leadingCoeff*g,
    by
      have j : Function.Injective (algebraMap (Plane k) E) := by
        rw [IsScalarTower.algebraMap_eq (Plane k) (FractionRing (Plane k)) E]
        exact (algebraMap (FractionRing (Plane k)) E).injective.comp
          (IsFractionRing.injective (Plane k) (FractionRing (Plane k)))
      exact ⟨P.integralNormalization,monic_integralNormalization pn,
        integralNormalization_aeval_eq_zero root (fun a az=>j (az.trans (map_zero _).symm))⟩⟩
def scaledOrdinate (P : (Polynomial (Plane k))) (g : E) (pn : P≠0) (root : aeval g P=0) (z : k) :
    ((FractionRing (Polynomial k))⊗[(Polynomial k)] Fiber E z) :=
  1 ⊗ₜ[(Polynomial k)] quotientMap E z (scaledRoot P g pn root)
theorem actual_scaled_word_sheet (p : ℕ) [CharP (FractionRing (Polynomial k)) p]
    (P : (Polynomial (Plane k))) (large : 2≤P.natDegree) (small : P.natDegree<p)
    (b : PowerBasis (FractionRing (Plane k)) E) (dim : b.dim=P.natDegree)
    (root : aeval b.gen P=0) (z : k) (S : (Polynomial k))
    (full : (P.map (genericFibreBase z)).natDegree=P.natDegree)
    (sep : (P.map (genericFibreBase z)).Separable)
    (word : (P.map (genericFibreBase z)).eval (algebraMap (Polynomial k) (FractionRing (Polynomial k)) S)=0) :
    let pn : P≠0 := fun h=>by rw [h,natDegree_zero] at large; omega
    let q := P.integralNormalization.map (genericFibreBase z)
    let y := genericFibreBase z P.leadingCoeff*algebraMap (Polynomial k) (FractionRing (Polynomial k)) S
    ∃ (e : AdjoinRoot q ≃ₐ[FractionRing (Polynomial k)]
        ((FractionRing (Polynomial k))⊗[(Polynomial k)] Fiber E z)) (H Q : (Polynomial (FractionRing (Polynomial k)))),
      q.Separable ∧ q=(Polynomial.X-C y)*Q ∧ H.eval y=1 ∧ Q∣H ∧
      e (AdjoinRoot.root q)=scaledOrdinate P b.gen pn root z ∧
      let η:=e (AdjoinRoot.mk q H)
      η^2=η ∧ η≠0 ∧ η≠1 ∧
        (scaledOrdinate P b.gen pn root z-(y ⊗ₜ[(Polynomial k)] (1:Fiber E z)))*η=0 := by
  classical
  let A := Plane k
  let F := FractionRing A
  let K := FractionRing (Polynomial k)
  let j := genericFibreBase z
  let raw := P.map j
  have Pn : P≠0 := by intro h; rw [h,natDegree_zero] at large; omega
  have lcn : P.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr Pn
  have rlc : j P.leadingCoeff≠0 := by
    by_contra zero
    have drop := natDegree_map_lt' zero (by omega : 0<P.natDegree)
    exact (full.not_lt drop).elim
  let γ := algebraMap A E P.leadingCoeff*b.gen
  let f := P.integralNormalization
  have fm : f.Monic := monic_integralNormalization Pn
  have fd : f.natDegree=P.natDegree := natDegree_integralNormalization
  have rootγ : aeval γ f=0 := by
    apply integralNormalization_aeval_eq_zero root
    have ai : Function.Injective (algebraMap A E) := by
      rw [IsScalarTower.algebraMap_eq A F E]
      exact (algebraMap F E).injective.comp (IsFractionRing.injective A F)
    exact fun a az=>ai (az.trans (map_zero _).symm)
  let a := algebraMap A F P.leadingCoeff
  have an : a≠0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr lcn
  let unit := Units.mk0 a an
  let e0 := finCongr (dim.trans fd.symm)
  let B0 : Basis (Fin f.natDegree) F E := b.basis.reindex e0
  let B := B0.unitsSMul (fun i=>unit^(i:ℕ))
  have powers (i : Fin f.natDegree) : B i=γ^(i:ℕ) := by
    rw [show B i=unit^(i:ℕ) • B0 i from Basis.unitsSMul_apply i]
    change (↑(unit^(i:ℕ)):F) • B0 i=_
    rw [Units.val_pow_eq_pow_val]
    rw [show (unit:F)=a from rfl,show B0 i=b.basis (e0.symm i) from Basis.reindex_apply _ _ _,b.basis_eq_pow]
    change (a^(i:ℕ):F) • b.gen^(i:ℕ)=_
    rw [Algebra.smul_def,map_pow,←mul_pow]
    exact congrArg (·^(i:ℕ)) (by
      change algebraMap F E (algebraMap A F P.leadingCoeff)*b.gen=γ
      rw [←IsScalarTower.algebraMap_apply])
  let q := f.map j
  have qeq : q=raw.integralNormalization := (integralNormalization_map j P rlc).symm
  have qs : q.Separable := by
    rw [qeq]
    have d : raw.natDegree=P.natDegree := full
    exact integralNormalization_separable p raw (by rw [d]; omega) (by rw [d]; exact small) sep
  have qdeg : q.natDegree=P.natDegree := (fm.natDegree_map j).trans fd
  let s := algebraMap (Polynomial k) K S
  let y := j P.leadingCoeff*s
  have yroot : q.eval y=0 := by
    have lead : raw.leadingCoeff=j P.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero _ rlc
    have root' := integralNormalization_eval₂_eq_zero (p:=raw) (z:=s) (RingHom.id K)
      (by change raw.eval s=0; exact word) (fun _ h=>h)
    rw [qeq]
    change raw.integralNormalization.eval (j P.leadingCoeff*s)=0
    change raw.integralNormalization.eval ((RingHom.id K) raw.leadingCoeff*s)=0 at root'
    rw [RingHom.id_apply,lead] at root'
    exact root'
  have simple : q.derivative.eval y≠0 := by
    have one : IsCoprime q q.derivative := qs
    obtain ⟨v,w,h⟩ := one
    intro zero
    have h0 := congrArg (fun t : (Polynomial K)=>t.eval y) h
    rw [eval_add,eval_mul,eval_mul,yroot,zero,mul_zero,mul_zero,zero_add,eval_one] at h0
    exact zero_ne_one h0
  obtain ⟨H,Q,split,one,div,he⟩ := MarkedRoot.sheet (qdeg ▸ large) y yroot simple
  let : Algebra A K := j.toAlgebra
  obtain ⟨E1,gen⟩ := monic_fibre_equiv fm γ rootγ B powers j p (fd.symm ▸ small) qs
  let E2 := (genericFibreAsTensor (E:=E) z).val.symm
  let e := E1.trans E2
  have image : e (AdjoinRoot.root q)=scaledOrdinate P b.gen Pn root z := by
    apply (genericFibreAsTensor (E:=E) z).val.injective
    have forward := (genericFibreAsTensor (E:=E) z).property (scaledRoot P b.gen Pn root)
    change (genericFibreAsTensor (E:=E) z).val (E2 (E1 (AdjoinRoot.root q)))=_
    rw [show (genericFibreAsTensor (E:=E) z).val (E2 (E1 (AdjoinRoot.root q)))=
      E1 (AdjoinRoot.root q) from (genericFibreAsTensor (E:=E) z).val.apply_symm_apply _]
    rw [gen]
    exact forward.symm
  refine ⟨e,H,Q,qs,split,one,div,image,?_⟩
  obtain ⟨idemp,nz,ne⟩ := he
  refine ⟨by rw [←map_pow,idemp],fun h=>nz (e.injective (h.trans (map_zero e).symm)),
    fun h=>ne (e.injective (h.trans (map_one e).symm)),?_⟩
  obtain ⟨J,hJ⟩ := div
  have zero : AdjoinRoot.mk q ((Polynomial.X-C y)*H)=0 := AdjoinRoot.mk_eq_zero.mpr
    ⟨J,by rw [hJ,split,mul_assoc]⟩
  have annih := congrArg e zero
  rw [map_zero,map_mul,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_mul,map_sub,image] at annih
  have ey : e (AdjoinRoot.of q y)=y ⊗ₜ[(Polynomial k)] (1:Fiber E z) := e.commutes y
  rw [ey] at annih
  exact annih
end Generic
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedActualSheet
section Merged_R6960CollisionMarkedProjected
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial NormalizedFiber Module
open K1_14 (L)
open RetainedCompression (MarkedFiber specialize incl eval_swap)
open scoped Polynomial TensorProduct Lower6960.CollisionMarked
def projectedRaw (P : CurvatureSquares.Ordinate) : (Polynomial (Plane L)) := P.map Bivariate.swap.toRingHom
theorem projectedRaw_degree (P : CurvatureSquares.Ordinate) :
    (projectedRaw P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective Bivariate.swap.injective _
theorem projectedRaw_fibre (P : CurvatureSquares.Ordinate) (z : L) :
    (projectedRaw P).map (genericFibreBase z)=(specialize P z).map incl := by
  apply Polynomial.ext
  intro i
  simp only [projectedRaw,RetainedCompression.specialize,coeff_map,Polynomial.coe_mapRingHom]
  change incl ((Bivariate.swap (P.coeff i)).eval (Polynomial.C z))=incl ((P.coeff i).map (evalRingHom z))
  rw [eval_swap]
theorem projected_word_sheet {E : Type} [Field E] [Algebra (Plane L) E]
    [Algebra (FractionRing (Plane L)) E] [IsScalarTower (Plane L) (FractionRing (Plane L)) E]
    [FiniteDimensional (FractionRing (Plane L)) E]
    (p : ℕ) [CharP (FractionRing (Polynomial L)) p]
    (P : CurvatureSquares.Ordinate) (large : 2≤P.natDegree) (small : P.natDegree<p)
    (b : PowerBasis (FractionRing (Plane L)) E) (dim : b.dim=P.natDegree)
    (root : aeval b.gen (projectedRaw P)=0) (z : L) (S : (Polynomial L)) (mark : MarkedFiber P z S) :
    let pn : projectedRaw P≠0 := fun h=>by
      have d := projectedRaw_degree P
      rw [h,natDegree_zero] at d
      omega
    let q := (projectedRaw P).integralNormalization.map (genericFibreBase z)
    let y := genericFibreBase z (projectedRaw P).leadingCoeff*incl S
    ∃ (e : AdjoinRoot q ≃ₐ[FractionRing (Polynomial L)] ((FractionRing (Polynomial L))⊗[(Polynomial L)] Fiber E z))
      (H Q : (Polynomial (FractionRing (Polynomial L)))),
      q.Separable ∧ q=(Polynomial.X-C y)*Q ∧ H.eval y=1 ∧ Q∣H ∧
      e (AdjoinRoot.root q)=scaledOrdinate (projectedRaw P) b.gen pn root z ∧
      let η:=e (AdjoinRoot.mk q H)
      η^2=η ∧ η≠0 ∧ η≠1 ∧
        (scaledOrdinate (projectedRaw P) b.gen pn root z-(y ⊗ₜ[(Polynomial L)] (1:Fiber E z)))*η=0 := by
  have full : ((projectedRaw P).map (genericFibreBase z)).natDegree=(projectedRaw P).natDegree := by
    rw [projectedRaw_fibre,natDegree_map_eq_of_injective (IsFractionRing.injective _ _),mark.full,projectedRaw_degree]
  have sep : ((projectedRaw P).map (genericFibreBase z)).Separable := projectedRaw_fibre P z ▸ mark.separable
  have rt : ((projectedRaw P).map (genericFibreBase z)).eval (incl S)=0 := by
    rw [projectedRaw_fibre,Polynomial.eval_map_apply,mark.root,map_zero]
  exact actual_scaled_word_sheet p (projectedRaw P) (projectedRaw_degree P ▸ large)
    (projectedRaw_degree P ▸ small) b (dim.trans (projectedRaw_degree P).symm) root z S full sep rt
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedProjected
section Merged_R6960MarkedTranslatedEquation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open MonicFourChartDescent RetainedSurfaceClass NormalizedFiber CollisionMarked Polynomial Algebra
open scoped Polynomial Lower6960.MonicChart
open Lower6960.RetainedSurfaceClass (oriented_var oriented_const oriented_line)
def translatedX (c:L) : (Polynomial L)→+*Scalar := (translateField Scalar c).toRingHom.comp (algebraMap (Polynomial L) Scalar)
def rowPlane (c:L) : Plane L→+*(Polynomial Scalar) := eval₂RingHom (C.comp (translatedX c)) Polynomial.X
local notation "fp" => algebraMap (Polynomial Scalar) ChartField
private theorem translatedX_const (c a:L) : translatedX c (C a)=inner a := by
  change translateField Scalar c (algebraMap (Polynomial L) Scalar (C a))=_
  rw [translate_polynomial,taylor_C];rfl
private theorem translatedX_var (c:L) : translatedX c Polynomial.X=algebraMap (Polynomial L) Scalar Polynomial.X+inner c := by
  change translateField Scalar c (algebraMap (Polynomial L) Scalar Polynomial.X)=_
  rw [translate_polynomial,taylor_X,map_add];rfl
theorem row_plane (c:L) (p:Plane L) :
    rowBase c ((oriented true false p):ChartField)=fp (rowPlane c p) := by
  let f:Plane L→+*ChartField:= (rowBase c).toRingHom.comp ((baseChart _).subtype.comp (oriented true false).toRingHom)
  let g:Plane L→+*ChartField:=(algebraMap (Polynomial Scalar) ChartField).comp (rowPlane c)
  have eq:f=g := by
    apply Polynomial.ringHom_ext
    · intro v
      have innerEq:f.comp C=g.comp C := by
        apply Polynomial.ringHom_ext
        · intro a
          change rowBase c ((oriented true false (C (C a))):ChartField)=fp ((C (C a)).eval₂ (C.comp (translatedX c)) Polynomial.X)
          rw [Lower6960.RetainedSurfaceClass.oriented_const,row_constant,eval₂_C,RingHom.comp_apply,translatedX_const,RatFunc.algebraMap_C];rfl
        · change rowBase c ((oriented true false (C Polynomial.X)):ChartField)=fp ((C Polynomial.X).eval₂ (C.comp (translatedX c)) Polynomial.X)
          rw [Lower6960.RetainedSurfaceClass.oriented_line,eval₂_C,RingHom.comp_apply,translatedX_var,RatFunc.algebraMap_C,map_add]
          exact row_abscissa c
      exact DFunLike.congr_fun innerEq v
    · change rowBase c ((oriented true false Polynomial.X):ChartField)=fp (Polynomial.X.eval₂ (C.comp (translatedX c)) Polynomial.X)
      rw [Lower6960.RetainedSurfaceClass.oriented_var,eval₂_X,RatFunc.algebraMap_X];exact row_parameter c
  exact DFunLike.congr_fun eq p
theorem row_specialization (c z:L) :
    (evalRingHom (inner z)).comp (rowPlane c)=(translateField Scalar c).toRingHom.comp (genericFibreBase z) := by
  apply Polynomial.ringHom_ext
  · intro v
    change ((C v).eval₂ (C.comp (translatedX c)) Polynomial.X).eval (inner z)=
      translateField Scalar c (algebraMap (Polynomial L) Scalar ((C v).eval (C z)))
    rw [eval₂_C,RingHom.comp_apply,eval_C,eval_C];rfl
  · change (Polynomial.X.eval₂ (C.comp (translatedX c)) Polynomial.X).eval (inner z)=
      translateField Scalar c (algebraMap (Polynomial L) Scalar (Polynomial.X.eval (C z)))
    rw [eval₂_X,eval_X,eval_X];exact (translatedX_const c z).symm
theorem normalized_fibre_separable (z:L) (P:CurvatureSquares.Ordinate) (S:(Polynomial L))
    (p:ℕ) [CharP Scalar p] (lo:0<P.natDegree) (hi:P.natDegree<p)
    (mark:RetainedCompression.MarkedFiber P z S) :
    ((projectedRaw P).integralNormalization.map (genericFibreBase z)).Separable := by
  let raw:=projectedRaw P
  let J:=genericFibreBase z
  have full:(raw.map J).natDegree=raw.natDegree := by
    rw [show raw.map J= _ from projectedRaw_fibre P z,natDegree_map_eq_of_injective (IsFractionRing.injective _ _),mark.full,projectedRaw_degree]
  have nz:J raw.leadingCoeff≠0 := fun bad=>(natDegree_map_lt' bad (projectedRaw_degree P ▸ lo)).ne full
  have base:(raw.map J).Separable := projectedRaw_fibre P z ▸ mark.separable
  rw [←integralNormalization_map J raw nz]
  apply integralNormalization_separable p _ _ _ base <;> rwa [full,projectedRaw_degree]
theorem scaled_row_degree {F E Ω:Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
    (b:PowerBasis F E) (σ:F≃+*F) (ev:E→+*Ω)
    (base:∀a,ev (algebraMap F E a)=algebraMap F Ω (σ a)) (a:F) (nz:a≠0) :
    (minpoly F (ev (algebraMap F E a*b.gen))).natDegree=b.dim := by
  let q:=minpoly F b.gen
  let Q:=q.map σ.toRingHom
  have mon:Q.Monic:=(minpoly.monic b.isIntegral_gen).map _
  have irr:Irreducible Q:=(MulEquiv.irreducible_iff (Polynomial.mapEquiv σ)).mpr (minpoly.irreducible b.isIntegral_gen)
  have h:(algebraMap F Ω).comp σ.toRingHom=ev.comp (algebraMap F E) := RingHom.ext (fun r=>(base r).symm)
  have zero:aeval (ev b.gen) Q=0 := by
    rw [aeval_def,show Q=q.map σ.toRingHom from rfl,eval₂_map,h,←Polynomial.hom_eval₂]
    exact (congrArg ev (minpoly.aeval F b.gen)).trans (map_zero _)
  have eq:=minpoly.eq_of_irreducible_of_monic irr zero mon
  rw [map_mul,base,←Algebra.smul_def,IsIntegrallyClosed.minpoly_smul ((map_ne_zero_iff _ σ.injective).mpr nz)
    (show IsIntegral F (ev b.gen) from ⟨Q,mon,zero⟩),natDegree_scaleRoots,←eq,
    show Q=q.map σ.toRingHom from rfl,natDegree_map_eq_of_injective σ.injective,b.natDegree_minpoly]
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedTranslatedEquation
end
end GroupLegacyPart232
end

-- Source module CrossingDimension
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section ZMerged_R6960RetainedCrossingComparison
section Merged_R6960RetainedFibreQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedFibreQuotient
open Algebra
open scoped TensorProduct
variable {k A S : Type*} [Field k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra A S] [Algebra k S] [IsScalarTower k A S]
def atPoint (φ : A →ₐ[k] k) :
    letI := φ.toRingHom.toAlgebra
    (S ⧸ (RingHom.ker φ.toRingHom).map (algebraMap A S)) ≃ₐ[k] (k ⊗[A] S) := by
  letI := φ.toRingHom.toAlgebra
  let I:=RingHom.ker φ.toRingHom
  have sur : Function.Surjective φ.toRingHom := fun x=>⟨algebraMap k A x,φ.commutes x⟩
  let e : (A ⧸ I) ≃ₐ[A] k :=
    { __ := φ.toRingHom.quotientKerEquivOfSurjective sur
      commutes' := fun x=>φ.toRingHom.quotientKerEquivOfSurjective_apply_mk sur x }
  let tensor := Algebra.TensorProduct.congr e (AlgEquiv.refl (R:=A) (A₁:=S))
  let result := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toRingEquiv.trans tensor.toRingEquiv
  refine { __ := result, commutes' := fun c=>?_ }
  change result ((Ideal.Quotient.mk _) (algebraMap k S c))=_
  change tensor (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I (Ideal.Quotient.mk _ (algebraMap k S c)))=_
  rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  change e 1 ⊗ₜ[A] (algebraMap k S c)=_
  rw [map_one]
  rw [IsScalarTower.algebraMap_apply k A S]
  change (1:k) ⊗ₜ[A] (algebraMap A S (algebraMap k A c))=c ⊗ₜ[A] (1:S)
  rw [Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul]
  change (φ (algebraMap k A c) * 1) ⊗ₜ[A] (1:S)=_
  rw [φ.commutes,mul_one]
  rfl
end Lower6960.RetainedFibreQuotient
end
end Merged_R6960RetainedFibreQuotient
section Merged_R6960RetainedCrossingComparison
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.RetainedSurfaceClass
open K1_14 (L)
open ChartSections (Chart)
open MonicChart (ChartField)
open MonicFourChartDescent MonicChartProbes ChartOverlapTests RetainedRestrictionTorus
open Polynomial Module Algebra
open scoped Lower6960.RetainedSurfaceClass Polynomial TensorProduct
abbrev Base := baseChart (false,false)
abbrev finiteOrder (E : Type) [Field E] [Algebra ChartField E] := integralClosure Base E
def baseConstants : L →+* Base := constants.codRestrict Base (chart_constant (false,false))
scoped instance baseAlgebra : Algebra L Base := baseConstants.toAlgebra
def finiteConstant (E : Type) [Field E] [Algebra ChartField E] : L→+*finiteOrder E :=
  (algebraMap Base (finiteOrder E)).comp baseConstants
scoped instance finiteAlgebra (E : Type) [Field E] [Algebra ChartField E] : Algebra L (finiteOrder E) :=
  (finiteConstant E).toAlgebra
scoped instance finiteTower (E : Type) [Field E] [Algebra ChartField E] :
    IsScalarTower L Base (finiteOrder E) := IsScalarTower.of_algebraMap_eq (R:=L) (S:=Base) (A:=finiteOrder E) fun _=>rfl
def point (x z:L) : Base→ₐ[L]L :=
  { toRingHom:=((evalRingHom x).comp (mapRingHom (evalRingHom z))).comp (planeEquiv (false,false)).symm.toRingHom
    commutes':=fun a=>by
      have eq:algebraMap L Base a=planeEquiv (false,false) (C (C a)) := Subtype.ext (planeMap_constants ..).symm
      rw [eq]; simp }
def finiteX (x:L) : Base := planeEquiv (false,false) (Polynomial.X-C (C x))
def finiteZ (z:L) : Base := planeEquiv (false,false) (C (Polynomial.X-C z))
theorem finiteX_val (x:L) : (finiteX x:ChartField)=divisor false x := by
  change planeMap _ _=_
  simp [divisor,coordinate,chartCoordinate]
theorem finiteZ_val (z:L) : (finiteZ z:ChartField)=divisor true z := by
  change planeMap _ _=_
  simp [divisor,coordinate,chartCoordinate]
theorem point_kernel (x z:L) : RingHom.ker (point x z).toRingHom =
    Ideal.span ({finiteX x}:Set Base)⊔Ideal.span {finiteZ z} := by
  let e:=planeEquiv (false,false)
  have pol (p:PlaneConstants.Plane L) : point x z (e p)=(p.eval (C x)).eval z := by
    change eval x ((e.symm (e p)).map (evalRingHom z))=(p.eval (C x)).eval z
    rw [e.symm_apply_apply]
    simpa using (Polynomial.eval_map_apply (evalRingHom z) (p:=p) (x:=C x))
  ext a
  obtain ⟨p,rfl⟩:=e.surjective a
  rw [RingHom.mem_ker]
  change point x z (e p)=0 ↔ _
  rw [pol,←Polynomial.mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero,
    Ideal.mem_span_pair]
  constructor
  · rintro ⟨b,c,eq⟩
    rw [←eq,map_add,map_mul,map_mul]
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr (dvd_mul_left (finiteX x) (e c)),
      _,Ideal.mem_span_singleton.mpr (dvd_mul_left (finiteZ z) (e b)),add_comm ..⟩
  · intro h
    obtain ⟨b,bx,c,cz,eq⟩:=Submodule.mem_sup.mp h
    obtain ⟨b',rfl⟩:=Ideal.mem_span_singleton.mp bx
    obtain ⟨c',rfl⟩:=Ideal.mem_span_singleton.mp cz
    refine ⟨e.symm c',e.symm b',e.injective ?_⟩
    simp only [map_add,map_mul,e.apply_symm_apply]
    rw [←eq]; change c'*finiteZ z+b'*finiteX x=finiteX x*b'+finiteZ z*c'
    ring
variable (E : Type) [Field E] [Algebra ChartField E]
def fromFinite : finiteOrder E→ₐ[L]Tor E where
  toFun y:=⟨y,order_mono (base_torus (false,false)) y.property⟩
  map_one':=rfl
  map_zero':=rfl
  map_add' _ _:=rfl
  map_mul' _ _:=rfl
  commutes' _:=rfl
def toCross (x z:L) : finiteOrder E→ₐ[L]Crossing E x z :=
  (Ideal.Quotient.mkₐ L (axisIdeal E false x⊔axisIdeal E true z)).comp (fromFinite E)
private theorem scaled (x z:L) (v:Tor E) :
    ∃ n : ℕ, ∃ y:finiteOrder E, toCross E x z y =
      (algebraMap L (Crossing E x z) (x*z))^n * Ideal.Quotient.mk _ v := by
  let J:=axisIdeal E false x⊔axisIdeal E true z
  let π:=Ideal.Quotient.mk J
  let Xp:Tor E:=⟨algebraMap ChartField E RatFunc.X,isIntegral_algebraMap (x:=(⟨_,torus_coordinate false false⟩:torus))⟩
  let Zp:Tor E:=⟨algebraMap ChartField E scalarCoordinate,isIntegral_algebraMap (x:=(⟨_,torus_coordinate true false⟩:torus))⟩
  have xx : π Xp=algebraMap L _ x := by
    apply Ideal.Quotient.eq.mpr
    have eq : Xp-algebraMap L (Tor E) x=cut E false x := by
      apply Subtype.ext; exact (map_sub (algebraMap ChartField E) _ _).symm
    rw [eq]; exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have zz : π Zp=algebraMap L _ z := by
    apply Ideal.Quotient.eq.mpr
    have eq : Zp-algebraMap L (Tor E) z=cut E true z := by
      apply Subtype.ext; exact (map_sub (algebraMap ChartField E) _ _).symm
    rw [eq]; exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨n,h⟩:=clear_torus (false,false) v.val v.property
  let y:finiteOrder E:=⟨_,h⟩
  have val : fromFinite E y=(Xp*Zp)^n*v := by
    apply Subtype.ext
    change (algebraMap ChartField E (boundary _ _))^n * v.val = (_*_)^n*v.val
    simp [boundary,opposite,chartCoordinate,map_mul,Xp,Zp]
  refine ⟨n,y,?_⟩
  change π (fromFinite E y)=_
  rw [val,map_mul,map_pow,map_mul,xx,zz,map_mul]
set_option synthInstance.maxHeartbeats 200000 in
theorem cross_surjective (x z:L) (nx:x≠0) (nz:z≠0) : Function.Surjective (toCross E x z) := by
  intro w
  obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective w
  obtain ⟨n,y,eq⟩:=scaled E x z v
  refine ⟨(x*z)⁻¹^n • y,?_⟩
  rw [map_smul,eq,←map_pow,←Algebra.smul_def,smul_smul,←mul_pow,inv_mul_cancel₀ (mul_ne_zero nx nz),one_pow,one_smul]
theorem toCross_kernel (x z:L) (nx:x≠0) (nz:z≠0) :
    RingHom.ker (toCross E x z).toRingHom=(RingHom.ker (point x z).toRingHom).map
      (algebraMap Base (finiteOrder E)) := by
  let S:=finiteOrder E
  let Xp:=algebraMap Base S (finiteX x)
  let Zp:=algebraMap Base S (finiteZ z)
  have xeq : fromFinite E Xp=cut E false x := Subtype.ext (congrArg (algebraMap ChartField E) (finiteX_val x))
  have zeq : fromFinite E Zp=cut E true z := Subtype.ext (congrArg (algebraMap ChartField E) (finiteZ_val z))
  have xf : (xcut (false,false) x:ChartField)=divisor false x := by simp [xcut_value,localFrame,axisBit]
  have zf : (zcut (false,false) z:ChartField)=divisor true z := by simp [zcut_value,localFrame,axisBit]
  rw [point_kernel,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
  change RingHom.ker _=Ideal.span ({Xp}:Set S) ⊔Ideal.span {Zp}
  apply le_antisymm
  · intro y hy
    have zero : fromFinite E y∈axisIdeal E false x ⊔ axisIdeal E true z :=
      Ideal.Quotient.eq_zero_iff_mem.mp hy
    obtain ⟨_,h₁,_,h₂,eq⟩:=Submodule.mem_sup.mp zero
    obtain ⟨a,rfl⟩:=Ideal.mem_span_singleton.mp h₁
    obtain ⟨b,rfl⟩:=Ideal.mem_span_singleton.mp h₂
    have coeffX : algebraMap Base E (xcut (false,false) x)=algebraMap ChartField E (divisor false x) :=
      congrArg (algebraMap ChartField E) xf
    have coeffZ : algebraMap Base E (zcut (false,false) z)=algebraMap ChartField E (divisor true z) :=
      congrArg (algebraMap ChartField E) zf
    obtain ⟨w,a',b',_,ia,ib,la,lb⟩:=lift_on_chart (false,false) x z nx nz (y:E) (0:E)
      y.property isIntegral_zero ⟨a,b,a.property,b.property,by
        rw [sub_zero,coeffX,coeffZ]; exact congrArg Subtype.val eq.symm⟩
    refine Submodule.mem_sup.mpr ⟨Xp*⟨a',ia⟩,Ideal.mem_span_singleton.mpr (dvd_mul_right ..),
      Zp*⟨b',ib⟩,Ideal.mem_span_singleton.mpr (dvd_mul_right ..),Subtype.ext ?_⟩
    rw [sub_zero,coeffZ] at lb; rw [coeffX] at la
    change algebraMap ChartField E (finiteX x:ChartField)*a'+algebraMap ChartField E (finiteZ z:ChartField)*b'=y
    rw [finiteX_val,finiteZ_val,←la,←lb,sub_add_cancel]
  · apply sup_le
    · apply Ideal.span_le.mpr; rintro _ ⟨⟩
      change Ideal.Quotient.mk _ (fromFinite E Xp)=0
      rw [xeq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
    · apply Ideal.span_le.mpr; rintro _ ⟨⟩
      change Ideal.Quotient.mk _ (fromFinite E Zp)=0
      rw [zeq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
def crossingEquiv (x z:L) (nx:x≠0) (nz:z≠0) :
    letI := (point x z).toRingHom.toAlgebra
    Crossing E x z ≃ₐ[L] (L ⊗[Base] finiteOrder E) := by
  letI := (point x z).toRingHom.toAlgebra
  let e:=Ideal.quotientKerAlgEquivOfSurjective (cross_surjective E x z nx nz)
  let transport:=Ideal.quotientEquivAlgOfEq L (toCross_kernel E x z nx nz)
  exact e.symm.trans (transport.trans (RetainedFibreQuotient.atPoint (S:=finiteOrder E) (point x z)))
open RetainedCompression (Curve ordinate view)
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedCrossingComparison
end ZMerged_R6960RetainedCrossingComparison
section Merged_R6960RetainedGlobalEvaluation
section Merged_R6960RetainedLineEvaluation
noncomputable section
namespace Lower6960.RetainedLineEvaluation
open Polynomial Algebra Module
open scoped Polynomial
open Lower6960.TraceSpecialization (idempotent_multiple)
variable {k S : Type*} [Field k] [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
omit [Algebra k S] in
private theorem idempotent_survives [Module.Free (Polynomial k) S] {u : S} (id : u^2=u) (ne : u≠0)
    (a : k) : ¬algebraMap (Polynomial k) S (Polynomial.X-C a) ∣ u := by
  classical
  rintro ⟨w,eq⟩
  let b:=Module.Free.chooseBasis (Polynomial k) S
  obtain ⟨i,hi⟩ : ∃ i, b.repr u i≠0 := by
    by_contra! no
    apply ne
    apply b.repr.injective
    apply Finsupp.ext
    intro j
    simpa using no j
  let N:=(b.repr u i).natDegree
  have power (n:ℕ) : u^(n+1)=u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,←pow_two,id]
  have divides : (Polynomial.X-C a)^(N+1)∣b.repr u i := by
    refine ⟨b.repr (w^(N+1)) i,?_⟩
    have rel : u=(Polynomial.X-C a)^(N+1) • w^(N+1) := by
      calc u = u^(N+1) := (power N).symm
           _ = (algebraMap (Polynomial k) S (Polynomial.X-C a)*w)^(N+1) := congrArg (·^(N+1)) eq
           _ = _ := by rw [mul_pow,←map_pow,Algebra.smul_def]
    exact congrArg (fun p=>p i) ((congrArg b.repr rel).trans (b.repr.map_smul ..))
  have bound:=natDegree_le_of_dvd divides hi
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at bound
  omega
theorem detects_global [IsReduced S] [Module.Free (Polynomial k) S]
    (a : k) (u:S) (alg : IsIntegral k u) (vanish : algebraMap (Polynomial k) S (Polynomial.X-C a)∣u) : u=0 := by
  classical
  by_contra ne
  let B:=Algebra.adjoin k ({u}:Set S)
  let : Module.Finite k B := Algebra.finite_adjoin_simple_of_isIntegral alg
  let : IsArtinianRing B := isArtinian_of_tower k inferInstance
  let x : B:= ⟨u,Algebra.self_mem_adjoin_singleton k u⟩
  have nn : ¬IsNilpotent x := by
    intro nil
    exact ne (nil.map B.val.toRingHom).eq_zero
  obtain ⟨r,id,nz⟩:=Lower6960.TraceSpecialization.idempotent_multiple x nn
  have idem : (u*(r:S))^2=u*(r:S) := congrArg Subtype.val id
  have nonzero : u*(r:S)≠0 := fun eq=>nz (Subtype.ext eq)
  exact idempotent_survives idem nonzero a (vanish.trans (dvd_mul_right ..))
omit [Algebra k S] in
theorem reduced_of_point [Module.Free (Polynomial k) S] {D : Type*} [CommRing D] [IsReduced D]
    (a : k) (atNode : S→+*D)
    (kernel : ∀ u, atNode u=0 → algebraMap (Polynomial k) S (Polynomial.X-C a)∣u) : IsReduced S := by
  classical
  constructor
  intro u nil
  let p : (Polynomial k):=Polynomial.X-C a
  have pn : p≠0 := X_sub_C_ne_zero _
  have div (n:ℕ) : ∃ w:S, IsNilpotent w ∧ u=p^n • w := by
    induction n with
    | zero => exact ⟨u,nil,by simp⟩
    | succ n ih =>
      obtain ⟨w,nw,eq⟩:=ih
      obtain ⟨v,rel⟩:=kernel w (nw.map atNode).eq_zero
      obtain ⟨m,hm⟩:=nw
      have van : p^m • v^m=0 := by
        rw [rel,mul_pow] at hm
        rw [Algebra.smul_def,map_pow]; exact hm
      refine ⟨v,⟨m,(smul_eq_zero_iff_right (pow_ne_zero _ pn)).mp van⟩,?_⟩
      rw [eq,rel,pow_succ,mul_smul,Algebra.smul_def p v]
  let b:=Module.Free.chooseBasis (Polynomial k) S
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  by_contra ne
  have nz : b.repr u i≠0 := by simpa using ne
  let n:=(b.repr u i).natDegree
  obtain ⟨v,_,eq⟩:=div (n+1)
  have large : p^(n+1)∣b.repr u i :=
    ⟨b.repr v i,congrArg (fun q=>q i) ((congrArg b.repr eq).trans (b.repr.map_smul ..))⟩
  have bad:=natDegree_le_of_dvd large nz
  rw [natDegree_pow,show p.natDegree=1 from natDegree_X_sub_C _,mul_one] at bad
  omega
end Lower6960.RetainedLineEvaluation
end
end Merged_R6960RetainedLineEvaluation
section Merged_R6960RetainedAxisPoint
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedSurfaceClass
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections RetainedRestrictionTorus MonicChartProbes
open Module Submodule Algebra Polynomial
open scoped Lower6960.RetainedSurfaceClass Polynomial
open Lower6960.RetainedSurfaceClass (toCross toCross_kernel finiteX_val finiteZ_val)
open Lower6960.RetainedSurfaceClass (chartSpace)
variable (E : Type) [Field E] [Algebra ChartField E]
def atCoord (j:Bool) (x z:L) := if j then z else x
def nodeMap (j:Bool) (x z:L) : Axis E j (atCoord j x z) →ₗ[L] Crossing E x z :=
  match j with | false=>crossingX E x z | true=>crossingZ E x z
theorem through (j:Bool) (x z:L) (v:Tor E) :
    nodeMap E j x z (red E j (atCoord j x z) v)=Ideal.Quotient.mk _ v := by cases j <;> rfl
theorem onto_at_node (j:Bool) (x z:L) (nx:x≠0) (nz:z≠0) :
    Function.Surjective ((nodeMap E j x z).comp (chartImage E j (atCoord j x z) false).subtype) := by
  intro w
  obtain ⟨u,hu⟩ := cross_surjective E x z nx nz w
  have s : reference j false=(false,false) := by cases j <;> rfl
  refine ⟨⟨red E j (atCoord j x z) (fromFinite E u),⟨fromFinite E u,?_,rfl⟩⟩,?_⟩
  · change IsIntegral (baseChart (reference j false)) u.val
    rw [s]; exact u.property
  · exact (through E j x z (fromFinite E u)).trans hu
theorem cut_running (j:Bool) (c:L) :
    along E j false (Polynomial.X-C c)=cut E (!j) c := by
  apply Subtype.ext
  rw [map_sub]
  change ((along E j false Polynomial.X):E)-((along E j false (C c)):E)=_
  rw [show along E j false Polynomial.X=
    (⟨algebraMap ChartField E (coordinate (!j)),isIntegral_algebraMap (x:=(⟨_,torus_coordinate (!j) false⟩:torus))⟩:Tor E)
    from eval₂_X _ _,show along E j false (C c)=algebraMap L (Tor E) c from eval₂_C _ _]
  exact (map_sub (algebraMap ChartField E) _ _).symm
private theorem coordinate_ideal (x z:L) (nx:x≠0) (nz:z≠0) (u:finiteOrder E)
    (zero : Lower6960.RetainedSurfaceClass.toCross E x z u=0) :
    ∃ a b:finiteOrder E, fromFinite E u=cut E false x*fromFinite E a+cut E true z*fromFinite E b := by
  have mem : u∈RingHom.ker (Lower6960.RetainedSurfaceClass.toCross E x z).toRingHom := RingHom.mem_ker.mpr zero
  rw [Lower6960.RetainedSurfaceClass.toCross_kernel E x z nx nz,point_kernel,Ideal.map_sup,
    Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton] at mem
  obtain ⟨_,hu,_,hv,eq⟩:=Submodule.mem_sup.mp mem
  obtain ⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩:=Ideal.mem_span_singleton.mp hv
  have fx : fromFinite E (algebraMap Base (finiteOrder E) (finiteX x))=cut E false x :=
    Subtype.ext (congrArg (algebraMap ChartField E) (Lower6960.RetainedSurfaceClass.finiteX_val x))
  have fz : fromFinite E (algebraMap Base (finiteOrder E) (finiteZ z))=cut E true z :=
    Subtype.ext (congrArg (algebraMap ChartField E) (Lower6960.RetainedSurfaceClass.finiteZ_val z))
  exact ⟨a,b,by rw [←eq,map_add,map_mul,map_mul,fx,fz]⟩
theorem kernel_at_node (j:Bool) (x z:L) (nx:x≠0) (nz:z≠0)
    (u:chartImage E j (atCoord j x z) false) :
    nodeMap E j x z u=0 ↔ ∃ v:chartImage E j (atCoord j x z) false,
      (u:Axis E j (atCoord j x z))=polyMap E j (atCoord j x z) false (Polynomial.X-C (atCoord (!j) x z))*v.val := by
  let R:=axisIdeal E j (atCoord j x z)
  let π:=Ideal.Quotient.mk R
  have fixed : π (cut E j (atCoord j x z))=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have variableCut : polyMap E j (atCoord j x z) false (Polynomial.X-C (atCoord (!j) x z)) =
      π (cut E (!j) (atCoord (!j) x z)) := congrArg π (cut_running E j _)
  have origin : reference j false=(false,false) := by cases j <;> rfl
  have image (y : finiteOrder E) : π (fromFinite E y)∈chartImage E j (atCoord j x z) false := by
    refine ⟨fromFinite E y,?_,rfl⟩
    change IsIntegral (baseChart (reference j false)) y.val; rw [origin]; exact y.property
  constructor
  · intro hz
    obtain ⟨w,hw,ew⟩:=u.property
    change IsIntegral (baseChart (reference j false)) (w:E) at hw
    rw [origin] at hw
    let W:finiteOrder E:=⟨w,hw⟩
    have fw : fromFinite E W=w := rfl
    rw [←ew,through] at hz
    have zero : Lower6960.RetainedSurfaceClass.toCross E x z W=0 := hz
    obtain ⟨a,b,eq⟩:=coordinate_ideal E x z nx nz W zero
    have ed:=congrArg π eq
    rw [map_add,map_mul,map_mul,fw] at ed
    change π w=u.val at ew
    rw [ew] at ed
    cases j
    · refine ⟨⟨_,image b⟩,?_⟩
      change π (cut E false x)=0 at fixed
      rw [fixed,zero_mul,zero_add] at ed
      rw [variableCut]; exact ed
    · refine ⟨⟨_,image a⟩,?_⟩
      change π (cut E true z)=0 at fixed
      rw [fixed,zero_mul,add_zero] at ed
      rw [variableCut]; exact ed
  · rintro ⟨v,hv⟩
    obtain ⟨w,_,ew⟩:=v.property
    rw [hv,variableCut,←ew]
    change nodeMap E j x z (π (cut E (!j) (atCoord (!j) x z))*π w)=0
    rw [←map_mul]
    change nodeMap E j x z (red E j (atCoord j x z) _)=0
    rw [through E j x z, map_mul]
    have member : cut E (!j) (atCoord (!j) x z)∈axisIdeal E false x⊔axisIdeal E true z := by
      cases j
      · exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
      · exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr member,zero_mul]
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedAxisPoint
section Merged_R6960RetainedNativeEuler
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Lower6960.RetainedSurfaceClass
open K1_14 (L)
open MonicChart (ChartField)
open RetainedRestrictionTorus Module Submodule LinearMap LineEuler Polynomial
open scoped Lower6960.RetainedSurfaceClass Polynomial
variable (E:Type) [Field E] [Algebra ChartField E]
theorem native_frames [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
    (j:Bool) (c:L) (nc:c≠0) :
    ∃ n : ℕ, Nonempty (Basis (Fin n) (Polynomial L) (chartImage E j c false)) ∧
      Nonempty (Basis (Fin n) (Polynomial L) (chartImage E j c true)) := by
  have fin (b:Bool) : Module.Finite (Polynomial L) (chartImage E j c b) := chart_finite E j c b
  have free (b:Bool) : Module.Free (Polynomial L) (chartImage E j c b) := chart_free E j c b
  let bf:=Module.finBasis (Polynomial L) (chartImage E j c false)
  let bi:=Module.finBasis (Polynomial L) (chartImage E j c true)
  let U:=localFreeBasis false bf (nativeMap E j c false) (native_localization E j c nc false)
  let V:=localFreeBasis true bi (nativeMap E j c true) (native_localization E j c nc true)
  have same : finrank (Polynomial L) (chartImage E j c true)=finrank (Polynomial L) (chartImage E j c false) := by
    simpa only [Fintype.card_fin] using (finrank_eq_card_basis V).symm.trans (finrank_eq_card_basis U)
  exact ⟨_,⟨bf⟩,⟨Module.finBasisOfFinrankEq (Polynomial L) _ same⟩⟩
theorem native_euler (j:Bool) (c:L) (nc:c≠0) {n : ℕ}
    (bf : Basis (Fin n) (Polynomial L) (chartImage E j c false))
    (bi : Basis (Fin n) (Polynomial L) (chartImage E j c true)) :
    let G:=freeTransition bf bi (nativeMap E j c false) (nativeMap E j c true)
      (native_localization E j c nc false) (native_localization E j c nc true)
    FiniteDimensional L (LineGlobals E j c) ∧ FiniteDimensional L (LineObstructions E j c) ∧
      ∃ d:ℤ,G.det.degree=(d:WithBot ℤ) ∧
        (finrank L (LineGlobals E j c):ℤ)-(finrank L (LineObstructions E j c):ℤ)=n+d := by
  let U:=chartImage E j c false
  let V:=chartImage E j c true
  let ff:=nativeMap E j c false
  let fi:=nativeMap E j c true
  let lf:=native_localization E j c nc false
  let li:=native_localization E j c nc true
  let G:=freeTransition bf bi ff fi lf li
  let tower:=laurent_scalar_tower E j c
  let e:Axis E j c≃ₗ[L](Fin n→Laurent L) := (localFreeBasis false bf ff lf).equivFun.restrictScalars L
  have h0 : (U⊓V).map e.toLinearMap=finiteLattice L (Fin n) ⊓ transitionLattice G := by
    ext w; obtain ⟨v,rfl⟩:=e.surjective w
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    change (v∈U ∧ v∈V) ↔ _
    apply Iff.trans _ (free_global_iff bf bi ff fi lf li v).symm
    exact and_congr ⟨fun h=>⟨⟨v,h⟩,rfl⟩,fun ⟨x,eq⟩=>eq ▸ x.property⟩
      ⟨fun h=>⟨⟨v,h⟩,rfl⟩,fun ⟨x,eq⟩=>eq ▸ x.property⟩
  have h1 : (U⊔V).map e.toLinearMap=finiteLattice L (Fin n) ⊔ transitionLattice G := by
    ext w; obtain ⟨v,rfl⟩:=e.surjective w
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,Submodule.mem_sup]
    apply Iff.trans _ (free_boundary_iff bf bi ff fi lf li v).symm
    exact ⟨fun ⟨u,hu,w,hw,s⟩=>⟨⟨u,hu⟩,⟨w,hw⟩,s⟩,fun ⟨u,w,s⟩=>⟨u,u.property,w,w.property,s⟩⟩
  let E0 : LineGlobals E j c≃ₗ[L]H0 G := (e.submoduleMap (U⊓V)).trans (LinearEquiv.ofEq _ _ h0)
  let E1 : LineObstructions E j c≃ₗ[L]H1 G := Submodule.Quotient.equiv _ _ e h1
  have good : IsUnit G := freeTransition_unit (M:=Axis E j c) bf bi ff fi lf li
  obtain ⟨f0,f1,d,ed,index⟩:=euler_index G good
  refine ⟨FiniteDimensional.of_injective E0.toLinearMap E0.injective,
    FiniteDimensional.of_injective E1.toLinearMap E1.injective,d,ed,?_⟩
  rw [E0.finrank_eq,E1.finrank_eq]
  simpa only [Fintype.card_fin] using index
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedNativeEuler
section Merged_R6960RetainedGlobalEvaluation
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
namespace Lower6960.RetainedSurfaceClass
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections RetainedRestrictionTorus
open Module Submodule LinearMap Algebra Polynomial LineEuler
open scoped Lower6960.RetainedSurfaceClass Polynomial
open Lower6960.RetainedSurfaceClass (chartSpace)
variable (E:Type) [Field E] [Algebra ChartField E]
def imageAlg (j:Bool) (c:L) (b:Bool) : Subalgebra L (Axis E j c) where
  carrier:=(chartImage E j c b : Set _)
  zero_mem':=(chartImage E j c b).zero_mem
  add_mem':=(chartImage E j c b).add_mem
  one_mem':=by
    change (1:Axis E j c)∈chartImage E j c b
    exact ⟨1,isIntegral_one,map_one (Ideal.Quotient.mk _)⟩
  mul_mem':=by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u*v,IsIntegral.mul hu hv,map_mul (Ideal.Quotient.mk _) _ _⟩
  algebraMap_mem' r:=by
    change algebraMap L (Axis E j c) r∈chartImage E j c b
    exact ⟨algebraMap L (Tor E) r,
      isIntegral_algebraMap (A:=E) (x:=(⟨_,chart_constant _ r⟩:baseChart (reference j b))),rfl⟩
def imagePoly (j:Bool) (c:L) (b:Bool) : (Polynomial L)→+*imageAlg E j c b :=
  (polyMap E j c b).codRestrict (imageAlg E j c b) (fun p=>by
    letI : Module (Polynomial L) (Axis E j c) := Module.compHom _ (polyMap E j c b)
    have h:1∈polyImage E j c b := (imageAlg E j c b).one_mem
    have v:=(polyImage E j c b).smul_mem p h
    change polyMap E j c b p * 1∈_ at v
    rw [mul_one] at v
    exact v)
scoped instance imagePolyAlgebra (j:Bool) (c:L) (b:Bool) :
    Algebra (Polynomial L) (imageAlg E j c b) :=
  RingHom.toAlgebra' (R:=(Polynomial L)) (S:=imageAlg E j c b) (imagePoly E j c b)
    (fun r x => mul_comm (imagePoly E j c b r) x)
private def ringBasis (j:Bool) (c:L) (b:Bool) {n:ℕ}
    (B : Basis (Fin n) (Polynomial L) (chartImage E j c b)) : Basis (Fin n) (Polynomial L) (imageAlg E j c b) :=
  let e : chartImage E j c b≃ₗ[(Polynomial L)]imageAlg E j c b :=
   { toFun:=fun v=>⟨v,v.property⟩
     invFun:=fun v=>⟨v,v.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
  B.map e
def nodeRing (j:Bool) (x z:L) : Axis E j (atCoord j x z) →ₐ[L] Crossing E x z :=
  match j with
  | false=>Ideal.Quotient.factorₐ L (show axisIdeal E false x ≤ _⊔axisIdeal E true z from le_sup_left)
  | true=>Ideal.Quotient.factorₐ L (show axisIdeal E true z ≤ axisIdeal E false x⊔_ from le_sup_right)
theorem eval_subtype (j:Bool) (x z:L) (u:chartImage E j (atCoord j x z) false) :
    nodeRing E j x z u.val=nodeMap E j x z u.val := by cases j <;> rfl
theorem vanishing_divides (j:Bool) (x z:L) (nx:x≠0) (nz:z≠0)
    (u:imageAlg E j (atCoord j x z) false) (h:nodeRing E j x z u.val=0) :
    algebraMap (Polynomial L) (imageAlg E j (atCoord j x z) false) (Polynomial.X-C (atCoord (!j) x z)) ∣ u := by
  let w : chartImage E j (atCoord j x z) false:=⟨u.val,u.property⟩
  obtain ⟨v,eq⟩:=(kernel_at_node E j x z nx nz w).mp ((eval_subtype E j x z w) ▸ h)
  exact ⟨⟨v.val,v.property⟩,Subtype.ext eq⟩
theorem global_eval_injective (j:Bool) (x z:L) (nx:x≠0) (nz:z≠0) [IsReduced (Crossing E x z)]
    [FiniteDimensional L (LineGlobals E j (atCoord j x z))] {n:ℕ}
    (bf:Basis (Fin n) (Polynomial L) (chartImage E j (atCoord j x z) false)) :
    Function.Injective ((nodeMap E j x z).comp (chartImage E j (atCoord j x z) false⊓
      chartImage E j (atCoord j x z) true).subtype) := by
  let c:=atCoord j x z
  let R:=imageAlg E j c false
  let U:=imageAlg E j c false⊓imageAlg E j c true
  let e : U≃ₗ[L]LineGlobals E j c :=
    { toFun:=fun v=>⟨v,v.property⟩,invFun:=fun v=>⟨v,v.property⟩
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
  have : FiniteDimensional L U := FiniteDimensional.of_injective e.toLinearMap e.injective
  let into : U→ₐ[L] R:=Subalgebra.inclusion inf_le_left
  let evaluate:= (nodeRing E j x z).toRingHom.comp R.subtype
  have free : Module.Free (Polynomial L) R := Module.Free.of_basis (ringBasis E j c false bf)
  have redRing : IsReduced R := RetainedLineEvaluation.reduced_of_point (S:=R) (D:=Crossing E x z)
    (atCoord (!j) x z) evaluate (vanishing_divides E j x z nx nz)
  intro u v eq
  let d:=e.symm (u-v)
  have alg : IsIntegral L (into d) := (Algebra.IsIntegral.isIntegral d).map into
  have van : evaluate (into d)=0 := by
    change nodeRing E j x z (u.val-v.val)=0
    rw [map_sub,sub_eq_zero]
    cases j <;> exact eq
  have zero:=RetainedLineEvaluation.detects_global (atCoord (!j) x z) (into d) alg
    (vanishing_divides E j x z nx nz _ van)
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact congrArg (fun w : R=>(w:Axis E j c)) zero
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedGlobalEvaluation
end Merged_R6960RetainedGlobalEvaluation
section Merged_R6960RetainedTwoLineBound
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedTwoLineBound
open Module Submodule LinearMap LineEuler
section
variable {k U : Type*} [Field k] [AddCommGroup U] [Module k U]
def difference (P Q : Submodule k U) : (P×Q)→ₗ[k]U := P.subtype.coprod (-Q.subtype)
theorem image (P Q : Submodule k U) : (difference P Q).range = P⊔Q := by
  ext v
  constructor
  · rintro ⟨⟨u,w⟩,rfl⟩
    exact mem_sup.mpr ⟨u,u.property,-(w:U),Q.neg_mem w.property,rfl⟩
  · intro h
    obtain ⟨u,hu,w,hw,rfl⟩:=mem_sup.mp h
    exact ⟨(⟨u,hu⟩,⟨-w,Q.neg_mem hw⟩),by simp [difference]⟩
def diagonal (P Q : Submodule k U) : ↥(P⊓Q) ≃ₗ[k] (difference P Q).ker where
  toFun w:=⟨(⟨w,w.property.1⟩,⟨w,w.property.2⟩),by simp [difference]⟩
  invFun v:=⟨(v.val.1:U),v.val.1.property,by
    have diff : (v.val.1:U)+ -(v.val.2:U)=0 := v.property
    have eq : (v.val.1:U)=(v.val.2:U) := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using diff)
    exact eq ▸ v.val.2.property⟩
  left_inv _:=rfl
  right_inv v:=by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext
      have diff : (v.val.1:U)+ -(v.val.2:U)=0 := v.property
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using diff)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
end
variable {k ι C : Type*} [Field k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup C] [Module k C] [FiniteDimensional k C]
end Lower6960.RetainedTwoLineBound
end
end Merged_R6960RetainedTwoLineBound
section Merged_R6960RetainedSurfaceDimension
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
namespace Lower6960.RetainedSurfaceClass
open K1_14 (L)
open MonicChart (ChartField)
open Module Submodule LinearMap Polynomial LineEuler
open scoped Lower6960.RetainedSurfaceClass Polynomial
open Lower6960.RetainedSurfaceClass (nodeRing eval_subtype)
open Lower6960.RetainedSurfaceClass (cut_running through)
open Lower6960.RetainedSurfaceClass (evalX evalZ)
open Lower6960.RetainedTwoLineBound (diagonal image)
variable (E:Type) [Field E] [Algebra ChartField E]
theorem point_polynomial (j:Bool) (x z:L) (p:(Polynomial L)) :
    Lower6960.RetainedSurfaceClass.nodeRing E j x z (polyMap E j (atCoord j x z) false p) =
      algebraMap L (Crossing E x z) (p.eval (atCoord (!j) x z)) := by
  let a:=atCoord (!j) x z
  let f := (Lower6960.RetainedSurfaceClass.nodeRing E j x z).toRingHom.comp (polyMap E j (atCoord j x z) false)
  let g := (algebraMap L (Crossing E x z)).comp (evalRingHom a)
  have co (r:L) : f (C r)=algebraMap L _ r := by
    have eq : along E j false (C r)=algebraMap L (Tor E) r := eval₂_C _ _
    change Lower6960.RetainedSurfaceClass.nodeRing E j x z (Ideal.Quotient.mk _ (along E j false (C r)))=_
    rw [eq]
    exact (Lower6960.RetainedSurfaceClass.nodeRing E j x z).commutes r
  have eq : f=g := by
    apply Polynomial.ringHom_ext
    · intro r; simpa [g] using co r
    · have van : f (Polynomial.X-C a)=0 := by
        have e:=Lower6960.RetainedSurfaceClass.cut_running E j a
        change Lower6960.RetainedSurfaceClass.nodeRing E j x z (Ideal.Quotient.mk _ (along E j false (Polynomial.X-C a)))=0
        rw [e]
        cases j
        · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
        · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
      rw [map_sub,co,sub_eq_zero] at van
      simpa [g] using van
  exact DFunLike.congr_fun eq p
theorem node_rank_le (j:Bool) (x z:L) (nx:x≠0) (nz:z≠0) {n:ℕ}
    (bf:Basis (Fin n) (Polynomial L) (chartImage E j (atCoord j x z) false)) :
    finrank L (Crossing E x z)≤n := by
  let c:=atCoord j x z
  let F:=(nodeMap E j x z).comp (chartImage E j c false).subtype
  let v (i:Fin n):=F (bf i)
  let generate := (Pi.basisFun L (Fin n)).constr L v
  have action (r:(Polynomial L)) (u:chartImage E j c false) :
      F (r • u) = (r.eval (atCoord (!j) x z)) • F u := by
    change nodeMap E j x z (polyMap E j c false r*u.val)=_
    have eq:=map_mul (Lower6960.RetainedSurfaceClass.nodeRing E j x z) (polyMap E j c false r) u.val
    rw [point_polynomial] at eq
    cases j <;> exact eq
  have onto : Function.Surjective generate := by
    intro y
    obtain ⟨u,eu⟩:=onto_at_node E j x z nx nz y
    refine ⟨fun i=>(bf.repr u i).eval (atCoord (!j) x z),?_⟩
    have rep:=congrArg F (bf.sum_repr u)
    rw [map_sum] at rep
    simp_rw [action] at rep
    simpa [generate,Basis.constr_apply_fintype,v] using rep.trans eu
  have bound:=LinearMap.finrank_le_finrank_of_surjective (f:=generate) onto
  simpa only [Module.finrank_pi,Fintype.card_fin] using bound
def transition (j:Bool) (c:L) (nc:c≠0) {n:ℕ} (bf:Basis (Fin n) (Polynomial L) (chartImage E j c false))
    (bi:Basis (Fin n) (Polynomial L) (chartImage E j c true)) : Matrix (Fin n) (Fin n) (Laurent L) := by
  let : Module (Laurent L) (Axis E j c) := (axisAlgebra E j c).toModule
  exact freeTransition (M:=Axis E j c) bf bi (nativeMap E j c false) (nativeMap E j c true)
    (native_localization E j c nc false) (native_localization E j c nc true)
theorem paired_bound (x z:L) (nx:x≠0) (nz:z≠0) [IsReduced (Crossing E x z)]
    [FiniteDimensional L (Crossing E x z)] {m n:ℕ}
    (xf:Basis (Fin m) (Polynomial L) (chartImage E false x false)) (xi:Basis (Fin m) (Polynomial L) (chartImage E false x true))
    (zf:Basis (Fin n) (Polynomial L) (chartImage E true z false)) (zi:Basis (Fin n) (Polynomial L) (chartImage E true z true)) :
    FiniteDimensional L (Paired E x z) ∧ ∃ s t:ℕ,
      (transition E false x nx xf xi).det.degree=((-(t:ℤ):ℤ):WithBot ℤ) ∧
      (transition E true z nz zf zi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ) ∧
      finrank L (Paired E x z)≤s+t := by
  obtain ⟨fx,f1x,tx,xt,ex⟩:=native_euler E false x nx xf xi
  obtain ⟨fz,f1z,tz,zt,ez⟩:=native_euler E true z nz zf zi
  let C:=Crossing E x z
  let dx:=difference E false x
  let dz:=difference E true z
  let exv:=Lower6960.RetainedSurfaceClass.evalX E x z
  let ezv:=Lower6960.RetainedSurfaceClass.evalZ E x z
  have rx : dx.range=chartImage E false x false⊔chartImage E false x true := Lower6960.RetainedTwoLineBound.image ..
  have rz : dz.range=chartImage E true z false⊔chartImage E true z true := Lower6960.RetainedTwoLineBound.image ..
  have : FiniteDimensional L ((Axis E false x) ⧸ dx.range) := rx ▸ f1x
  have : FiniteDimensional L ((Axis E true z) ⧸ dz.range) := rz ▸ f1z
  obtain ⟨finite,bound⟩:=RetainedNodalIndex.dimension dx dz exv ezv
  let W:=dx.ker.map exv ⊔ dz.ker.map ezv
  have : FiniteDimensional L C := (inferInstance : FiniteDimensional L (Crossing E x z))
  have : FiniteDimensional L W := FiniteDimensional.of_injective
    (W.subtype : W→ₗ[L]C) Subtype.val_injective
  let hz:LineGlobals E true z→ₗ[L] C := (nodeMap E true x z).comp (chartImage E true z false⊓chartImage E true z true).subtype
  have : FiniteDimensional L (LineGlobals E true (atCoord true x z)) := fz
  have : FiniteDimensional L (LineGlobals E false (atCoord false x z)) := fx
  have injz :=global_eval_injective E true x z nx nz zf
  have lift (v:LineGlobals E true z) : hz v∈W := Submodule.mem_sup_right
    ⟨(Lower6960.RetainedTwoLineBound.diagonal _ _ v).val,(Lower6960.RetainedTwoLineBound.diagonal _ _ v).property,rfl⟩
  let into:=hz.codRestrict W lift
  have covered:=LinearMap.finrank_le_finrank_of_injective (f:=into)
    (fun u v eq=>injz (congrArg (fun w:W=>(w:C)) eq))
  have hx:=LinearMap.finrank_le_finrank_of_injective (global_eval_injective E false x z nx nz xf)
  have hz':=LinearMap.finrank_le_finrank_of_injective injz
  have rankx:=node_rank_le E false x z nx nz xf
  have rankz:=node_rank_le E true x z nx nz zf
  rw [rx,rz] at bound
  change finrank L (Paired E x z)+finrank L W ≤finrank L (LineObstructions E false x)+finrank L (LineObstructions E true z)+finrank L C at bound
  change finrank L (LineGlobals E false x)≤finrank L C at hx
  change finrank L (LineGlobals E true z)≤finrank L C at hz'
  change finrank L (LineGlobals E true z)≤finrank L W at covered
  change finrank L C≤m at rankx
  change finrank L C≤n at rankz
  let s:=(-tz).toNat
  let t:=(-tx).toNat
  have ds:tz= -(s:ℤ) := by dsimp [s]; omega
  have dt:tx= -(t:ℤ) := by dsimp [t]; omega
  exact ⟨finite,s,t,dt ▸ xt,ds ▸ zt,by omega⟩
open RetainedCompression (Curve ordinate view height)
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedSurfaceDimension
end

-- Source module CrossingResidues
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section Merged_R6960MarkedWordResidues
section Merged_R6960RetainedCodimension
noncomputable section
namespace Lower6960.RetainedCodimension
open Module Submodule LinearMap
variable {k U V W : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
def Fits (P : Submodule k U) (n:ℕ) : Prop :=
  FiniteDimensional k (U ⧸ P) ∧ finrank k (U ⧸ P)≤n
theorem from_map [FiniteDimensional k V] (f : U→ₗ[k]V) (P:Submodule k U)
    (ker : f.ker=P) {n:ℕ} (bound:finrank k V≤n) : Fits P n := by
  subst P
  let e:=f.quotKerEquivRange
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,
    (e.finrank_eq.trans_le (Submodule.finrank_le f.range)).trans bound⟩
theorem step [FiniteDimensional k W] (P:Submodule k U) (Q:Submodule k V)
    (f:U→ₗ[k]V) (r:V→ₗ[k]W) (inc:P≤Q.comap f)
    (lift:∀ x∈r.ker,∃ y, x-f y∈Q) {n t:ℕ} (old:Fits P n) (width:finrank k W≤t) :
    Fits Q (n+t) := by
  obtain ⟨fin,dim⟩:=old
  obtain ⟨sectionMap,inverse⟩:=r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  let cover := (P.mapQ Q f inc).coprod (Q.mkQ.comp sectionMap)
  have sur : Function.Surjective cover := by
    intro x
    obtain ⟨v,rfl⟩:=Q.mkQ_surjective x
    let z:=r.rangeRestrict v
    have rz : r (sectionMap z)=r v := congrArg Subtype.val (LinearMap.congr_fun inverse z)
    have kv : v-sectionMap z∈r.ker := by rw [mem_ker,map_sub,rz,sub_self]
    obtain ⟨y,hy⟩:=lift _ kv
    refine ⟨(P.mkQ y,z),?_⟩
    change P.mapQ Q f inc (P.mkQ y)+Q.mkQ (sectionMap z)=Q.mkQ v
    change Q.mkQ (f y)+Q.mkQ (sectionMap z)=Q.mkQ v
    rw [←map_add]
    apply (Submodule.Quotient.eq Q).mpr
    convert Q.neg_mem hy using 1 <;> abel
  have :=FiniteDimensional.of_surjective cover sur
  have b:=LinearMap.finrank_le_finrank_of_surjective sur
  rw [Module.finrank_prod] at b
  exact ⟨inferInstance,b.trans (Nat.add_le_add dim ((Submodule.finrank_le r.range).trans width))⟩
theorem pullback [FiniteDimensional k U] (P:Submodule k V) (f:U→ₗ[k]V) {n:ℕ} (size:Fits P n) :
    finrank k U≤n+finrank k (P.comap f) := by
  obtain ⟨finite,dim⟩:=size
  let q:=P.mkQ.comp f
  have ker:q.ker=P.comap f := by
    ext v
    change P.mkQ (f v)=0 ↔ _
    exact Submodule.Quotient.mk_eq_zero _
  have r:=q.finrank_range_add_finrank_ker
  rw [ker] at r
  exact r ▸ Nat.add_le_add_right ((Submodule.finrank_le q.range).trans dim) _
theorem large_subspace [FiniteDimensional k U] (P:Submodule k V) (f:U→ₗ[k]V) {n:ℕ} (size:Fits P n) :
    ∃ D:Submodule k U,finrank k U≤n+finrank k D ∧ ∀u:D,f u.val∈P :=
  ⟨P.comap f,pullback P f size,fun u=>u.property⟩
end Lower6960.RetainedCodimension
end
end Merged_R6960RetainedCodimension
section Merged_R6960RetainedTwistedRestriction
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
namespace Lower6960.RetainedTwistedRestriction
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections MonicChartLaurent MonicChartProbes
open RetainedRestrictionTorus ChartOverlapTests RetainedSurfaceClass
open Module Submodule LinearMap Algebra Polynomial
open scoped Lower6960.RetainedSurfaceClass Lower6960.MonicChartProbes Polynomial
open Lower6960.RetainedRestrictionTorus (frame_integral)
variable {E:Type} [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def fr (s:Chart) : E := ι (localFrame s false)
abbrev Regular (s:Chart) (i:ℕ) (v:E) := IsIntegral (baseChart s) ((fr s)⁻¹^i*v)
abbrev Over (s t:Chart) (i:ℕ) (v:E) := IsIntegral (overlapRing s t) ((fr s)⁻¹^i*v)
private theorem fn (s:Chart) : (fr s:E)≠0 :=
  (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (localFrame_ne s false)
private theorem baseReg {s:Chart} {v:ChartField} (h:v∈baseChart s) : IsIntegral (baseChart s) (ι v:E) :=
  isIntegral_algebraMap (x:=(⟨v,h⟩:baseChart s))
private theorem invFrame (s:Chart) : (localFrame s false)⁻¹∈baseChart s := by
  by_cases i:s.1=true
  · have h:chartCoordinate s.1 RatFunc.X∈baseChart s:=Subring.subset_closure (Or.inr (Or.inl rfl))
    simpa [localFrame,coordinate,axisBit,chartCoordinate,i] using h
  · simp [localFrame,axisBit,i]
private theorem ratio (s t:Chart) : localFrame t false/localFrame s false∈baseChart s := by
  have h:chartCoordinate s.1 RatFunc.X∈baseChart s:=Subring.subset_closure (Or.inr (Or.inl rfl))
  by_cases a:s.1=true <;> by_cases b:t.1=true <;>
    simp [localFrame,coordinate,axisBit,a,b,RatFunc.X_ne_zero] at * <;>
    simpa [chartCoordinate,a] using h
theorem regular_on_overlap (s t:Chart) (i:ℕ) (v:E) (ok:Regular t i v) : Over s t i v := by
  have r:= (order_mono (into_cleared _ (edge s t)) (baseReg (E:=E) (ratio s t))).pow i
  have a:=r.mul (order_mono (chart_cover s t) ok)
  have eq : ι (localFrame t false/localFrame s false)^i * ((fr t)⁻¹^i*v)=(fr s)⁻¹^i*v := by
    rw [map_div₀]; change ((fr t)/(fr s))^i*(((fr t)⁻¹)^i*v)=_
    rw [div_eq_mul_inv,mul_pow]
    calc _ = ((fr t)^i*((fr t)⁻¹)^i)*(((fr s)⁻¹)^i*v) := by ring
         _ = _ := by rw [←mul_pow,mul_inv_cancel₀ (fn t),one_pow,one_mul]
  rwa [eq] at a
theorem cancel_equation [FiniteDimensional ChartField E] (s t:Chart) (a:baseChart s) (an:a≠0)
    (cop : IsRelPrime a (edge s (opposite s))) (y:E)
    (tw : IsIntegral (overlapRing s t) (algebraMap (baseChart s) E a*y))
    (yes : IsIntegral torus y) : IsIntegral (overlapRing s t) y := by
  let A:=baseChart s
  let : UniqueFactorizationMonoid A := (planeEquiv s).toMulEquiv.uniqueFactorizationMonoid inferInstance
  let g:=edge s (opposite s); let h:=edge s t; let f:=algebraMap A E
  obtain ⟨n,hn⟩:=clear_torus s y yes
  obtain ⟨m,hm⟩:=localize_integral A _ h (edge_ne s t) le_rfl _ tw
  change IsIntegral A (f g^n*y) at hn
  change IsIntegral A (f h^m*(f a*y)) at hm
  have gn : g≠0 := fun eq=>edge_ne s (opposite s) (congrArg Subtype.val eq)
  have clean : IsIntegral A (f h^m*y) := by
    apply NormalizedFiber.integral_of_coprime_clearings ChartField an (pow_ne_zero _ gn) cop.pow_right _
    · change IsIntegral A (f a*(f h^m*y)); convert hm using 1 <;> ring
    · change IsIntegral A (f (g^n)*(f h^m*y))
      have v:=(isIntegral_algebraMap (A:=E) (x:=h^m)).mul hn
      convert v using 1 <;> simp only [map_pow] <;> ring
  let T:=overlapRing s t
  have hi : (boundary s t)⁻¹∈T := ⟨1,by simp [edge_ne]⟩
  have inv : IsIntegral T ((f h)⁻¹) := by
    change IsIntegral T (ι (boundary s t))⁻¹
    rw [←map_inv₀]; exact isIntegral_algebraMap (x:=(⟨_,hi⟩:T))
  have hnz : f h≠0 := (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (edge_ne s t)
  simpa only [←mul_assoc,←mul_pow,inv_mul_cancel₀ hnz,one_pow,one_mul] using
    (inv.pow m).mul (order_mono (into_cleared A h) clean)
private theorem axis_cancel [FiniteDimensional ChartField E] (s t:Chart) (x:L) (nx:x≠0) (y:E)
    (tw : IsIntegral (overlapRing s t) (algebraMap (baseChart s) E (xcut s x)*y))
    (yes : IsIntegral torus y) : IsIntegral (overlapRing s t) y := by
  have : UniqueFactorizationMonoid (baseChart s) := (planeEquiv s).toMulEquiv.uniqueFactorizationMonoid inferInstance
  apply cancel_equation s t (xcut s x) _ _ y tw yes
  · intro h
    have eq:=congrArg (fun p:baseChart s=>(p:ChartField)) h
    exact (div_ne_zero (divisor_ne false x) (localFrame_ne s false)) ((xcut_value s x).symm.trans eq)
  · exact (IsRelPrime.mul_right_iff.mp (boundary_rel s x 1 nx one_ne_zero)).1.symm
theorem descend_line [FiniteDimensional ChartField E] (i:ℕ) (x:L) (nx:x≠0) (u:Chart→E)
    (reg:∀ s t, Over s t (i+1) (u s-u t)) (v:Bool→E) (data:LineData false x u v) :
    ∃ w l:Chart→E, (∀ s,IsIntegral torus (w s)) ∧ (∀ s,Regular s (i+1) (l s)) ∧
      (∀ s t,Over s t i (w s-w t)) ∧ ∀s, u s-ι (divisor false x)*w s=l s+(u (false,false)-v false) := by
  let c:=u (false,false)-v false
  let D:=ι (divisor false x)
  have dn : D≠0 := (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (divisor_ne false x)
  have locals (s:Chart) : ∃ l:E, Regular s (i+1) l ∧ Congruent false x (u s-c) l := by
    let t:=reference false s.2
    have same : axisBit s (!false)=axisBit t (!false) := rfl
    let candidate:=u s-u t+v s.2
    have re: IsIntegral (overlapRing s t) ((fr s)⁻¹^(i+1)*candidate) := by
      rw [show (fr s)⁻¹^(i+1)*candidate=(fr s)⁻¹^(i+1)*(u s-u t)+(fr s)⁻¹^(i+1)*v s.2 by dsimp [candidate];ring]
      apply (reg s t).add
      have inv:IsIntegral (baseChart s) ((fr s:E)⁻¹) := by rw [fr,←map_inv₀];exact baseReg (invFrame s)
      exact ((order_mono (into_cleared _ (edge s t)) inv).pow _).mul (order_mono (chart_cover s t) (data.1 s.2))
    obtain ⟨q,iq,r,ir,eq⟩:=line_representative false x nx s t same _ re
    let l:=fr s^(i+1)*q
    have cancel : (fr s:E)⁻¹^(i+1)*fr s^(i+1)=1 := by rw [←mul_pow,inv_mul_cancel₀ (fn s),one_pow]
    have cg : Congruent false x candidate l := by
      refine ⟨fr s^(i+1)*r,((Lower6960.RetainedRestrictionTorus.frame_integral s false).1.pow _).mul ir,?_⟩
      have zz := congrArg (fun h:E=>fr s^(i+1)*h) eq
      change fr s^(i+1)*((fr s)⁻¹^(i+1)*candidate-q)=fr s^(i+1)*(ι (divisor false x)*r) at zz
      dsimp only [l]
      rw [mul_sub,←mul_assoc,mul_comm (fr s^(i+1)) _,cancel,one_mul] at zz
      rw [zz]; ring
    have atref : Congruent false x (u (false,false)-u t) (v false-v s.2) := by
      cases h:s.2
      · have e:t=(false,false) := by simp [t,reference,h]
        rw [e,sub_self,sub_self]; exact Congruent.refl _ _ _
      · simpa only [t,h] using data.2
    obtain ⟨r',ir',er⟩:=atref.symm
    refine ⟨l,?_,Congruent.trans (v:=candidate) ⟨r',ir',?_⟩ cg⟩
    · change IsIntegral _ ((fr s)⁻¹^(i+1)*(fr s^(i+1)*q)); rw [←mul_assoc,cancel,one_mul]; exact iq
    · rw [←er]; dsimp only [candidate,c]; abel
  choose l il coef icoef val using locals
  refine ⟨coef,l,icoef,il,fun s t=>?_,fun s=>by rw [←val]; dsimp [c]; abel⟩
  have residual : (u s-u t)-(l s-l t)=D*(coef s-coef t) := by
    rw [mul_sub]; change _=ι (divisor false x)*coef s-ι (divisor false x)*coef t
    rw [←val,←val]; abel
  have here:=order_mono (into_cleared _ (edge s t)) (il s)
  have both: IsIntegral (overlapRing s t) ((fr s)⁻¹^(i+1)*((u s-u t)-(l s-l t))) := by
    rw [mul_sub,mul_sub _ (l s) (l t)]
    exact (reg s t).sub (here.sub (regular_on_overlap s t _ _ (il t)))
  apply axis_cancel s t x nx _
  · have cut : algebraMap (baseChart s) E (xcut s x)=D/fr s := by
      change ι (xcut s x:ChartField)=_;rw [xcut_value,map_div₀];rfl
    rw [residual,pow_succ] at both
    rw [cut,div_eq_mul_inv]
    convert both using 1 <;> ring
  · have inv:IsIntegral torus (fr s:E)⁻¹ := by rw [fr,←map_inv₀];exact isIntegral_algebraMap (x:=(⟨_,(torus_frame s false).2⟩:torus))
    exact (inv.pow _).mul ((icoef s).sub (icoef t))
end Lower6960.RetainedTwistedRestriction
end
end Merged_R6960RetainedTwistedRestriction
section Merged_R6960RetainedTwistedBudget
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedTwistedRestriction
open K1_14 (L)
open ChartSections (Chart)
open MonicChart (ChartField)
open MonicFourChartDescent MonicChartLaurent RetainedRestrictionTorus ChartOverlapTests RetainedSurfaceClass
open Module Submodule LinearMap Algebra Polynomial
open scoped Polynomial Lower6960.RetainedSurfaceClass
open Lower6960.RetainedSurfaceClass (chartSpace congr_of_eq)
variable (E:Type) [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def charts (i:ℕ) : Submodule L (Chart→Tor E) where
  carrier:={u | ∀ s t,Over s t i ((u s:E)-(u t:E))}
  zero_mem':=fun s t=>by simpa [Over] using (isIntegral_zero (R:=overlapRing s t) (B:=E))
  add_mem' {u v} hu hv s t:=by
    change IsIntegral _ (_*(((u s:E)+v s)-((u t:E)+v t)))
    convert (hu s t).add (hv s t) using 1 <;> ring
  smul_mem' r u hu s t:=by
    change IsIntegral _ ((fr s)⁻¹^i*(ι (constants r)*(u s:E)-ι (constants r)*(u t:E)))
    have scalar:IsIntegral (overlapRing s t) (ι (constants r):E) :=
      isIntegral_algebraMap (x:=(⟨_,into_cleared _ (edge s t) (chart_constant s r)⟩:overlapRing s t))
    convert scalar.mul (hu s t) using 1 <;> ring
def trivial (i:ℕ) : Submodule L (charts E i) where
  carrier:={u | ∃c:E,∀s,Regular s i ((u.1 s:E)-c)}
  zero_mem':=⟨0,fun s=>by simpa [Regular] using (isIntegral_zero (R:=baseChart s) (B:=E))⟩
  add_mem' {u v} hu hv:=by
    obtain ⟨a,ha⟩:=hu;obtain ⟨b,hb⟩:=hv
    refine ⟨a+b,fun s=>?_⟩
    change IsIntegral _ ((fr s)⁻¹^i*(((u.1 s:E)+v.1 s)-(a+b)))
    convert (ha s).add (hb s) using 1 <;> ring
  smul_mem' r u hu:=by
    obtain ⟨a,ha⟩:=hu; refine ⟨ι (constants r)*a,fun s=>?_⟩
    change IsIntegral _ ((fr s)⁻¹^i*(ι (constants r)*(u.1 s:E)-ι (constants r)*a))
    have scalar : IsIntegral (baseChart s) (ι (constants r):E) :=
      isIntegral_algebraMap (x:=(⟨_,chart_constant s r⟩:baseChart s))
    convert scalar.mul (ha s) using 1 <;> ring
private def shift (i:ℕ) (x:L) : charts E i →ₗ[L] charts E (i+1) where
  toFun u:=⟨fun s=>cut E false x*u.1 s, fun s t=>by
    have d : IsIntegral (baseChart s) (ι (divisor false x)*(fr s:E)⁻¹) := by
      have p : IsIntegral (baseChart s) (algebraMap (baseChart s) E (xcut s x)):=isIntegral_algebraMap
      change IsIntegral (baseChart s) (ι (xcut s x:ChartField)) at p
      rwa [xcut_value,map_div₀,div_eq_mul_inv] at p
    change IsIntegral _ ((fr s)⁻¹^(i+1)*(ι (divisor false x)*(u.1 s:E)-ι (divisor false x)*(u.1 t:E)))
    have loc : IsIntegral (overlapRing s t) (ι (divisor false x)*(fr s:E)⁻¹) :=
      order_mono (into_cleared _ (edge s t)) d
    convert loc.mul (u.property s t) using 1 <;> rw [pow_succ] <;> ring⟩
  map_add' a b:=by apply Subtype.ext; funext s; exact mul_add _ _ _
  map_smul' r a:=by
    apply Subtype.ext; funext s; apply Subtype.ext
    change ι (divisor false x)*(ι (constants r)*(a.1 s:E))=ι (constants r)*(ι (divisor false x)*(a.1 s:E))
    ring
private def lineMap (i:ℕ) (x:L) : charts E i→ₗ[L] LineObstructions E false x :=
  let ev (s:Chart) : (Chart→Tor E) →ₗ[L] Tor E := LinearMap.proj s
  let values := ev (false,false)-ev (false,true)
  (chartImage E false x false⊔chartImage E false x true).mkQ.comp
    ((red E false x).comp (values.comp (charts E i).subtype))
abbrev Budget (i n:ℕ) := RetainedCodimension.Fits (k:=L) (U:=↥(charts E i)) (trivial E i) n
theorem budget_subspace {J:Type} [Fintype J] (i n:ℕ) (H:Budget E i n)
    (f:(J→L) →ₗ[L] charts E i) :
    ∃ D:Submodule L (J→L),finrank L (J→L)≤n+finrank L D ∧
      ∀v:D,∃c:E,∀s,Regular s i (((f v.val).val s:E)-c) := by
  exact @RetainedCodimension.large_subspace L (J→L) ↥(charts E i) inferInstance inferInstance
    inferInstance (charts E i).addCommGroup (charts E i).module inferInstance
    (trivial E i) f n H
private theorem shift_trivial (i:ℕ) (x:L) : trivial E i ≤ (trivial E (i+1)).comap (shift E i x) := by
  rintro u ⟨c,hc⟩
  refine ⟨ι (divisor false x)*c,fun s=>?_⟩
  have d : IsIntegral (baseChart s) (ι (divisor false x)*(fr s:E)⁻¹) := by
    have p : IsIntegral (baseChart s) (ι (xcut s x:ChartField):E) := isIntegral_algebraMap (x:=xcut s x)
    rwa [xcut_value,map_div₀,div_eq_mul_inv] at p
  change IsIntegral _ ((fr s)⁻¹^(i+1)*(ι (divisor false x)*(u.1 s:E)-ι (divisor false x)*c))
  convert d.mul (hc s) using 1 <;> rw [pow_succ] <;> ring
theorem grow [FiniteDimensional ChartField E] (i:ℕ) (x:L) (nx:x≠0)
    [FiniteDimensional L (LineObstructions E false x)] {n t:ℕ}
    (previous:Budget E i n)
    (width:finrank L (LineObstructions E false x)≤t) :
    Budget E (i+1) (n+t) := by
  apply RetainedCodimension.step (k:=L) (U:=↥(charts E i)) (V:=↥(charts E (i+1))) (W:=LineObstructions E false x)
    _ _ (shift E i x) (lineMap E (i+1) x) (shift_trivial E i x) _ previous width
  intro u hu
  change Submodule.Quotient.mk (p:=chartImage E false x false⊔chartImage E false x true)
    (red E false x (u.1 (false,false)-u.1 (false,true)))=0 at hu
  have res := (Submodule.Quotient.mk_eq_zero _).mp hu
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,eq⟩:=Submodule.mem_sup.mp res
  let reps (j:Bool):E:=if j then -(b:E) else a
  have data:LineData false x (fun s=>(u.1 s:E)) reps := by
    refine ⟨fun j=>?_,?_⟩
    · cases j
      · exact ha
      · exact (show IsIntegral (baseChart (reference false true)) (b:E) from hb).neg
    · have e : red E false x (u.1 (false,false)-u.1 (false,true))=red E false x (a+b) :=
        eq.symm.trans (map_add ..).symm
      change Congruent false x ((u.1 (false,false):E)-u.1 (false,true)) ((a:E)- -(b:E))
      rw [sub_neg_eq_add]
      exact Lower6960.RetainedSurfaceClass.congr_of_eq E false x _ _ e
  obtain ⟨w,l,iw,lr,wr,eq⟩:=descend_line i x nx (fun s=>(u.1 s:E)) u.property reps data
  let y:charts E i:=⟨fun s=>⟨w s,iw s⟩,wr⟩
  refine ⟨y,u.1 (false,false)-reps false,fun s=>?_⟩
  change IsIntegral _ ((fr s)⁻¹^(i+1)*(((u.1 s:E)-ι (divisor false x)*w s)-((u.1 (false,false):E)-reps false)))
  rw [eq,add_sub_cancel_right]
  exact lr s
open RetainedCompression (Curve ordinate view height)
end Lower6960.RetainedTwistedRestriction
end
end Merged_R6960RetainedTwistedBudget
section Merged_R6960MarkedPrincipalParts
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections MonicChartLaurent RetainedRestrictionTorus ChartOverlapTests
open RetainedTwistedRestriction RetainedSurfaceClass Module Submodule LinearMap Polynomial
open scoped Polynomial Lower6960.RetainedSurfaceClass
open Lower6960.RetainedRestrictionTorus (frame_integral)
variable {E:Type} [Field E] [Algebra ChartField E] {J:Type} [Fintype J]
local notation "ι" => algebraMap ChartField E
scoped instance constantFieldAlgebra (E:Type) [Field E] [Algebra ChartField E] : Algebra L E :=
  ((algebraMap ChartField E).comp constants).toAlgebra
open scoped Lower6960.MarkedEvaluation
def principalValue (p:J→Chart→E) (s:Chart) : (J→L) →ₗ[L] E :=
  (Pi.basisFun L J).constr L (fun j=>p j s)
private def regularSpace (i:ℕ) (s:Chart) : Submodule L E where
  carrier:={v|Regular s i v}
  zero_mem':=by simpa [Regular] using (isIntegral_zero (R:=baseChart s) (B:=E))
  add_mem' {u v} a b:=by change IsIntegral _ (_*(u+v)); rw [mul_add];exact a.add b
  smul_mem' r v a:=by
    have ci:IsIntegral (baseChart s) (ι (constants r):E) :=
      isIntegral_algebraMap (x:=(⟨_,chart_constant s r⟩:baseChart s))
    change IsIntegral _ ((fr s)⁻¹^i*(ι (constants r)*v))
    rw [mul_left_comm]; exact ci.mul a
private theorem anchored (i:ℕ) (p:J→Chart→E)
    (compatible:∀ j s t,Over s t i (p j s-p j t)) :
    ∃ family : (J→L) →ₗ[L] charts E i, ∀ v s,
      ((family v).val s:E)=principalValue p s v-principalValue p (false,false) v := by
  classical
  let a:Chart:=(false,false)
  have regular (j:J) (s:Chart) : IsIntegral torus (p j s-p j a) := by
    have m:=order_mono (to_torus s a) (compatible j s a)
    have inv:= (Lower6960.RetainedRestrictionTorus.frame_integral (E:=E) s false).1.pow i
    have h:=inv.mul m
    change IsIntegral torus (fr s^i*((fr s)⁻¹^i*(p j s-p j a))) at h
    simpa only [←mul_assoc,←mul_pow,mul_inv_cancel₀
      ((map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (localFrame_ne s false)),one_pow,one_mul,fr] using h
  let transition (j:J) : charts E i := ⟨fun s=>⟨_,regular j s⟩,fun s t=>by
    change Over s t i ((p j s-p j a)-(p j t-p j a)); rw [sub_sub_sub_cancel_right]; exact compatible j s t⟩
  let family:=(Pi.basisFun L J).constr L transition
  let ev (s:Chart) : charts E i→ₗ[L]E :=
    {toFun:=fun v=>(v.val s:E),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  have identity (s:Chart) : (ev s).comp family=principalValue p s-principalValue p a := by
    apply (Pi.basisFun L J).ext
    intro j
    rw [LinearMap.comp_apply,LinearMap.sub_apply]
    change ev s (((Pi.basisFun L J).constr L transition) _) =
      ((Pi.basisFun L J).constr L (fun j=>p j s)) _ - ((Pi.basisFun L J).constr L (fun j=>p j a)) _
    simp only [Basis.constr_basis];rfl
  exact ⟨family,fun v s=>LinearMap.congr_fun (identity s) v⟩
private theorem linear_choices {k V U I:Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (eval:I→U→ₗ[k]V) (S:I→Submodule k V) (works:∀u,∃v,∀s,eval s u-v∈S s) :
    ∃ value:U→ₗ[k]V,∀ u s,eval s u-value u∈S s := by
  classical
  let B:=Module.finBasis k U
  choose lift localReg using fun j=>works (B j)
  let value:=B.constr k lift
  refine ⟨value,fun u s=>?_⟩
  let diff:=eval s-value
  have into (j) : diff (B j)∈S s := by
    change eval s (B j)-value (B j)∈S s
    rw [show value (B j)=lift j from B.constr_basis ..]
    exact localReg j s
  change diff u∈S s
  have m : diff (∑ j,B.repr u j • B j) ∈ S s := by
    rw [map_sum]
    exact (S s).sum_mem (fun j _=>by rw [map_smul]; exact (S s).smul_mem _ (into j))
  rwa [B.sum_repr] at m
theorem lift_principal_parts (i n:ℕ) (budget:Budget E i n) (p:J→Chart→E)
    (compatible:∀ j s t,Over s t i (p j s-p j t)) :
    ∃ D:Submodule L (J→L), ∃ value:D→ₗ[L]E,
      Fintype.card J≤n+finrank L D ∧ ∀ (v:D) s,Regular s i (principalValue p s v.val-value v) := by
  classical
  let a:Chart:=(false,false)
  obtain ⟨family,coord⟩:=anchored i p compatible
  obtain ⟨D,count,corr⟩:=budget_subspace E i n budget family
  have works (v:D) : ∃ c:E,∀s,Regular s i (principalValue p s v.val-c) := by
    have hv : ∃ c:E,∀s,Regular s i (((family v.val).val s:E)-c):=corr v
    obtain ⟨c,hc⟩:=hv
    refine ⟨principalValue p a v.val+c,fun s=>?_⟩
    have h:Regular s i (((family v.val).val s:E)-c):=hc s
    rw [coord] at h
    rwa [sub_add_eq_sub_sub]
  have finD : FiniteDimensional L D := FiniteDimensional.of_injective
    (D.subtype : D→ₗ[L](J→L)) Subtype.val_injective
  obtain ⟨value,ok⟩:=linear_choices (k:=L) (U:=↥D) (V:=E) (I:=Chart)
    (fun s=>(principalValue p s).comp D.subtype) (regularSpace i) works
  refine ⟨D,value,?_,?_⟩
  · simpa only [Module.finrank_pi] using count
  · exact fun v s=>ok v s
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedPrincipalParts
section Merged_R6960MarkedWordResidues
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections MonicChartLaurent RetainedRestrictionTorus
open RetainedSurfaceClass RetainedTwistedRestriction ChartOverlapTests
open Module Submodule LinearMap Algebra Polynomial
open scoped Polynomial Lower6960.RetainedSurfaceClass Lower6960.MarkedEvaluation
open Lower6960.RetainedTwistedRestriction (regular_on_overlap)
open Lower6960.RetainedSurfaceClass (congr_of_eq)
variable {E:Type} [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def torFrame (E:Type) [Field E] [Algebra ChartField E] (s:Chart) : Tor E :=
  ⟨fr s,isIntegral_algebraMap (x:=(⟨_,(torus_frame s false).1⟩:torus))⟩
def FibreSection (i:ℕ) (z:L) (v:Axis E true z) : Prop :=
  ∀ b:Bool, ∃u:Tor E, IsIntegral (baseChart (reference true b)) (u:E) ∧
    red E true z ((torFrame E (reference true b))^i*u)=v
private theorem equal_residues (j c) (u v:Tor E) (h:Congruent j c (u:E) (v:E)) :
    red E j c u=red E j c v := by
  obtain ⟨r,ir,eq⟩:=h
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨⟨r,ir⟩,Subtype.ext eq⟩)
theorem word_principal_parts [FiniteDimensional ChartField E]
    (i:ℕ) (z:L) (nz:z≠0) (v:Axis E true z) (sectionOnLine:FibreSection i z v) :
    ∃ w:Chart→Tor E, (∀s,Regular s i (w s:E)) ∧ (∀s, red E true z (w s)=v) ∧
      ∀s t,Over s t i ((w s:E)/ι (divisor true z)-(w t:E)/ι (divisor true z)) := by
  classical
  have atChart (s:Chart):∃w:Tor E,Regular s i (w:E) ∧ red E true z w=v := by
    let t:=reference true s.1
    obtain ⟨a,ia,eq⟩:=sectionOnLine s.1
    have parallel:axisBit s (!true)=axisBit t (!true):=rfl
    obtain ⟨q,iq,matchValue⟩:=line_representative true z nz s t parallel (a:E) (order_mono (chart_cover s t) ia)
    let Q:Tor E:=⟨q,order_mono (base_torus s) iq⟩
    have frameEq:torFrame E t=torFrame E s := rfl
    have eqQ:=equal_residues true z a Q matchValue
    let w:=torFrame E s^i*Q
    refine ⟨w,?_,?_⟩
    · change IsIntegral _ ((fr s)⁻¹^i*(fr s^i*q))
      have nzf : (fr s:E)≠0 := (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (localFrame_ne s false)
      rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ nzf,one_pow,one_mul]
      exact iq
    · change Ideal.Quotient.mk _ ((torFrame E s)^i*Q)=v
      change Ideal.Quotient.mk _ a=Ideal.Quotient.mk _ Q at eqQ
      rw [map_mul,←eqQ,←map_mul,←frameEq];exact eq
  choose w regular value using atChart
  refine ⟨w,regular,value,fun s t=>?_⟩
  let D:=ι (divisor true z)
  let V:=(fr s)⁻¹^i*((w s:E)/D-(w t:E)/D)
  have dn:D≠0:=(map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (divisor_ne _ _)
  have zn:zcut s z≠0:=by
    intro zero
    exact (div_ne_zero (divisor_ne true z) (localFrame_ne s true))
      ((zcut_value s z).symm.trans (congrArg (fun a:baseChart s=>(a:ChartField)) zero))
  have : UniqueFactorizationMonoid (baseChart s) := (MonicChartProbes.planeEquiv s).toMulEquiv.uniqueFactorizationMonoid inferInstance
  apply cancel_equation s t (zcut s z) zn (IsRelPrime.mul_right_iff.mp (boundary_rel s 1 z one_ne_zero nz)).2.symm V
  · have lhs:=order_mono (into_cleared _ (edge s t)) (regular s)
    have rhs:=Lower6960.RetainedTwistedRestriction.regular_on_overlap s t i _ (regular t)
    have base:(localFrame s true)⁻¹∈baseChart s := by
      have h:chartCoordinate s.2 scalarCoordinate∈baseChart s:=Subring.subset_closure (Or.inr (Or.inr rfl))
      by_cases ht:s.2=true <;> simp [localFrame,axisBit,coordinate,ht,chartCoordinate] at * <;> assumption
    have inv:IsIntegral (baseChart s) (ι ((localFrame s true)⁻¹):E) := isIntegral_algebraMap (x:=(⟨_,base⟩:baseChart s))
    have reg:= (order_mono (into_cleared _ (edge s t)) inv).mul (lhs.sub rhs)
    change IsIntegral _ (ι (zcut s z:ChartField)*V)
    rw [zcut_value,map_div₀]
    have eq : (D/ι (localFrame s true))*V = ι ((localFrame s true)⁻¹)*((fr s)⁻¹^i*(w s:E)-(fr s)⁻¹^i*(w t:E)) := by
      dsimp only [V];rw [map_inv₀];field_simp [dn,(map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (localFrame_ne s true)]
      <;> ring
    rw [eq];exact reg
  · obtain ⟨r,ir,rr⟩:=Lower6960.RetainedSurfaceClass.congr_of_eq E true z (w s) (w t) ((value s).trans (value t).symm)
    have inv : IsIntegral torus (fr s:E)⁻¹ := by rw [fr,←map_inv₀];exact isIntegral_algebraMap (x:=(⟨_,(torus_frame s false).2⟩:torus))
    change IsIntegral torus ((fr s)⁻¹^i*((w s:E)/D-(w t:E)/D))
    rw [←sub_div,rr,show ι (divisor true z)=D from rfl,mul_div_cancel_left₀ _ dn]
    exact (inv.pow _).mul ir
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedWordResidues
end Merged_R6960MarkedWordResidues
end
end PackCrossingResidues
