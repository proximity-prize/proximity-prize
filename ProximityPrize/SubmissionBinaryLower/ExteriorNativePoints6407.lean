import ProximityPrize.SubmissionBinaryLower.ExteriorNativeContent6407
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import ProximityPrize.SubmissionBinaryLower.ExteriorContactTransport6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp B6407Table4Common
open B6407ExteriorHasse B6407MixedRegular B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable abbrev ι : K→+*L := algebraMap K L

noncomputable def exteriorOrdinate {D : KerD45Data} (S : KerD45Syzygy D) (x : L) : L :=
  (S.R.map ι).eval x/(((S.p.comp (X^2)).map ι).eval x)

theorem syzygy_derivative {D : KerD45Data} (S : KerD45Syzygy D) (j : Fin 3) :
    (D.gj j*S.R).derivative=(S.p.comp (X^2))*((D.Pj j).comp (X^2)) := by
  have h := congrArg (fun f : K[X] => f.comp (X^2)) (S.hsyz j)
  simp only [add_comp,mul_comp,zero_comp] at h
  unfold KerD45Data.gj KerD45Syzygy.R
  rw [derivative_mul,syzygy_numerator_derivative,syzygy_numerator_derivative]
  have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  linear_combination h-two*((S.p.comp (X^2))*((D.Pj j).comp (X^2)))+
    two*(X*(D.Bj j).comp (X^2)*S.c.comp (X^2))

theorem gj_derivative (D : KerD45Data) (j : Fin 3) :
    (D.gj j).derivative=(D.Bj j).comp (X^2) :=
  syzygy_numerator_derivative _ _

private theorem map_op (a κ J : K[X]) :
    (op a κ J).map ι=op (a.map ι) (κ.map ι) (J.map ι) := by
  simp only [op,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,←derivative_map,←hasseDeriv_map]

theorem syzygy_no_joint_roots {D : KerD45Data} (S : KerD45Syzygy D) :
    ∀ z : L,¬((S.p.map ι).eval z=0 ∧ (S.b.map ι).eval z=0 ∧ (S.c.map ι).eval z=0) := by
  intro x hz
  have dv (p : K[X]) (e : (p.map ι).eval x=0) : minpoly K x∣p := by
    apply minpoly.dvd K x
    simpa only [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map] using e
  exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).not_isUnit
    (S.hcop _ (dv S.p hz.1) (dv S.c hz.2.2) (dv S.b hz.2.1))

private theorem gcd_of_joint_roots (a b : K[X]) (x : L)
    (ha : (a.map ι).eval x=0) (hb : (b.map ι).eval x=0) :
    ((EuclideanDomain.gcd a b).map ι).eval x=0 := by
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  simp [ha,hb]

theorem map_locator_at (x : L) (outside : ∀ i : I,ι (BinaryIRSProfile.domain i)≠x) :
    (Ndom.map ι).eval x≠0 := by
  unfold Ndom
  rw [Polynomial.map_prod,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (Ne.symm (outside i))

noncomputable abbrev pointFibre (Q : BiPoly L) (x : L) : L[X] :=
  Q.map (evalRingHom x)

theorem slope_at_point (D : KerD45Data) (x : L) :
    pointFibre ((mapCPoly ι D.F).coeff 1) x=
      C (((D.gj 2).map ι).eval x)*X^4+C (((D.gj 1).map ι).eval x)*X^2+
        C (((D.gj 0).map ι).eval x) := by
  simp only [pointFibre,mapCPoly,coe_mapRingHom,coeff_map]
  have e : D.f1=D.F.coeff 1 := by unfold KerD45Data.f1; rfl
  rw [←e,D.f1_eq_sum]
  rw [Fin.sum_univ_three]
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
  ring

theorem f0_at_point (D : KerD45Data) (x y : L) :
    (pointFibre ((mapCPoly ι D.F).coeff 0) x).eval y=
      ∑ j : Fin 3,((((D.Pj j).comp (X^2)).map ι).eval x+
        (((D.gj j).map ι).derivative.eval x)*y)*y^(2*j.val) := by
  simp only [pointFibre,mapCPoly,coe_mapRingHom,coeff_map]
  have e : D.f0=D.F.coeff 0 := by unfold KerD45Data.f0; rfl
  rw [←e,D.f0_eq_sum,Polynomial.map_sum,Polynomial.map_sum,←coe_evalRingHom,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
    coe_mapRingHom,coe_evalRingHom,eval_C,eval_X,eval_mul,eval_add,eval_pow,
    derivative_map,gj_derivative,pow_succ]
  ring

theorem common_exterior_points_band {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F≤5511799) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    ∃ E : Finset L,
      (denominator (D.gj 2)).natDegree-((D.W_F-5242874)-(denominator (D.gj 2)).natDegree)/2-(spatialContent D).natDegree≤E.card ∧
      (∀ x∈E, (∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((pointFibre ((mapCPoly ι D.F).coeff 0) x).eval (exteriorOrdinate S x)=0) ∧
        taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
          monomial 2 (((D.gj 1).map ι).eval x) ∧ ((D.gj 1).map ι).eval x≠0 ∧
        ((S.p.comp (X^2)).map ι).eval x≠0 ∧ ((spatialContent D).map ι).eval x≠0) := by
  let a := (D.gj 2).map ι
  let b := (D.gj 1).map ι
  let c := (D.gj 0).map ι
  let δ := (S.p.comp (X^2)).map ι
  let B := S.R.map ι
  let M := Ndom.map ι
  let C₀ := (spatialContent D).map ι
  let d := (denominator (D.gj 2)).map ι
  have ain := D.g2_ne_zero
  have na : a≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr ain
  have nc : C₀≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (content_ne D)
  obtain ⟨g,ng,gFlat,factor⟩ := denominator_factor (D.gj 2) ain
  have nf : g.map ι≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr ng
  have nd : d≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr
    (denominator_nonzero_and_relation _ ain).1
  have cp : IsCoprime d d.derivative := by
    rw [show d.derivative=(derivative (denominator (D.gj 2))).map ι by rw [derivative_map]]
    exact (reduced_coprime _ ain).map (mapRingHom ι)
  have ff : g.map ι*d=a := by
    change g.map ι*(denominator (D.gj 2)).map ι=(D.gj 2).map ι
    rw [←Polynomial.map_mul,factor]
  have gZ : (g.map ι).derivative=0 := by rw [derivative_map,gFlat,Polynomial.map_zero]
  have ad : a.natDegree≤(D.W_F-5242874) := natDegree_map_le.trans (by simpa [wY] using D.natDegree_gj_le 2)
  have cd : C₀.natDegree≤(spatialContent D).natDegree := natDegree_map_le
  obtain ⟨E,size,selected⟩ := simple_roots_of_factorization a C₀ (g.map ι) d na nc nf nd gZ ff cp
    (D.W_F-5242874) (spatialContent D).natDegree ad cd (IsAlgClosed.splits _)
  have dt : d.natDegree=(denominator (D.gj 2)).natDegree := natDegree_map_eq_of_injective ι.injective _
  rw [dt] at size
  obtain ⟨κ,_,Oz⟩ := native_op_zero S wf uniform
  have Oz' : op a (κ.map ι) (M*(b*B^2+c*δ^2))=0 := by
    have e := congrArg (Polynomial.map ι) Oz
    simpa only [map_op,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero] using e
  have syz (j : Fin 3) : (((D.gj j).map ι)*B).derivative=δ*((D.Pj j).comp (X^2)).map ι := by
    have e := congrArg (Polynomial.map ι) (syzygy_derivative S j)
    simpa only [←derivative_map,Polynomial.map_mul] using e
  refine ⟨E,size,?_⟩
  intro x xE
  obtain ⟨xa,xad,xc⟩ := selected x xE
  have apart (i : I) : ι (BinaryIRSProfile.domain i)≠x := by
    intro eq
    rw [←eq] at xa
    exact regular i (ι.injective (by simpa only [a,eval_map_apply,map_zero] using xa))
  have xm : M.eval x≠0 := map_locator_at x apart
  have off : ¬(b.eval x=0∧c.eval x=0) := by
    intro h
    have e := gcd_of_joint_roots (D.gj 1) (D.gj 0) x h.1 h.2
    exact xc (gcd_of_joint_roots (D.gj 2) _ x xa e)
  have pp : δ.eval x=0 → B.eval x=0 → B.derivative.eval x≠0 := by
    have eqδ : δ=(S.p.map ι).comp (X^2) := by simp [δ,Polynomial.map_comp]
    have eqB : B=(S.b.map ι).comp (X^2)+X*(S.c.map ι).comp (X^2) := by
      simp [B,KerD45Syzygy.R,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul]
    rw [eqδ,eqB]
    exact no_joint_syzygy_zero _ _ _ (syzygy_no_joint_roots S) x
  have δn := denominator_nonzero_at_simple_root a b c δ B _ _ _ x xa xad off pp (syz 2) (syz 1) (syz 0)
  obtain ⟨bn,root⟩ := exterior_quadratic a b c δ B M (κ.map ι) x Oz' xa xad xm δn off
  let y := exteriorOrdinate S x
  have ym : y=B.eval x/δ.eval x := rfl
  have r : b.eval x*y^2+c.eval x=0 := root
  have slopes : (∑ j : Fin 3,((D.gj j).map ι).eval x*y^(2*j.val))=0 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,one_mul]
    change c.eval x+b.eval x*y^2+a.eval x*y^4=0
    rw [xa,zero_mul,add_zero,add_comm]
    exact r
  have f0 : (pointFibre ((mapCPoly ι D.F).coeff 0) x).eval y=0 := by
    rw [f0_at_point]
    exact exterior_slope_free (fun j => (D.gj j).map ι) (fun j => ((D.Pj j).comp (X^2)).map ι)
      (fun j : Fin 3 => 2*j.val) δ B x δn syz slopes
  refine ⟨apart,f0,?_,bn,δn,xc⟩
  rw [slope_at_point]
  change taylor y (C (a.eval x)*X^4+C (b.eval x)*X^2+C (c.eval x))=_
  rw [xa,C_0,zero_mul,zero_add]
  simp only [map_add,taylor_mul,taylor_C,taylor_X_pow]
  rw [add_pow_char _ _ 2,mul_add,←map_pow,←C_mul,add_assoc,←map_add,r,map_zero,add_zero,
    C_mul_X_pow_eq_monomial]

theorem common_exterior_points_with_content {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    ∃ E : Finset L,
      (denominator (D.gj 2)).natDegree-(267126-(denominator (D.gj 2)).natDegree)/2-(spatialContent D).natDegree≤E.card ∧
      (∀ x∈E, (∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((pointFibre ((mapCPoly ι D.F).coeff 0) x).eval (exteriorOrdinate S x)=0) ∧
        taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
          monomial 2 (((D.gj 1).map ι).eval x) ∧ ((D.gj 1).map ι).eval x≠0 ∧
        ((S.p.comp (X^2)).map ι).eval x≠0 ∧ ((spatialContent D).map ι).eval x≠0) := by
  have b := common_exterior_points_band S (show D.W_F≤5511799 by omega) uniform regular
  simpa [wf] using b

theorem common_exterior_points_with_unit {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    ∃ E : Finset L,
      (denominator (D.gj 2)).natDegree-(267126-(denominator (D.gj 2)).natDegree)/2-16788≤E.card ∧
      (∀ x∈E, (∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((pointFibre ((mapCPoly ι D.F).coeff 0) x).eval (exteriorOrdinate S x)=0) ∧
        taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
          monomial 2 (((D.gj 1).map ι).eval x) ∧ ((D.gj 1).map ι).eval x≠0 ∧
        ((S.p.comp (X^2)).map ι).eval x≠0) := by
  obtain ⟨E,size,selected⟩ := common_exterior_points_with_content S wf uniform regular
  have cd := content_degree D wf uniform regular
  refine ⟨E,(Nat.sub_le_sub_left cd _).trans size,?_⟩
  intro x hx
  obtain ⟨apart,froot,quad,nz,dnz,_⟩ := selected x hx
  exact ⟨apart,froot,quad,nz,dnz⟩

theorem common_exterior_points {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    ∃ E : Finset L,
      (denominator (D.gj 2)).natDegree-(267126-(denominator (D.gj 2)).natDegree)/2-16788≤E.card ∧
      (∀ x∈E, (∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((pointFibre ((mapCPoly ι D.F).coeff 0) x).eval (exteriorOrdinate S x)=0) ∧
        taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
          monomial 2 (((D.gj 1).map ι).eval x) ∧ ((D.gj 1).map ι).eval x≠0) := by
  obtain ⟨E,size,selected⟩ := common_exterior_points_with_unit S wf uniform regular
  refine ⟨E,size,?_⟩
  intro x hx
  obtain ⟨apart,froot,quad,nz,_⟩ := selected x hx
  exact ⟨apart,froot,quad,nz⟩

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
