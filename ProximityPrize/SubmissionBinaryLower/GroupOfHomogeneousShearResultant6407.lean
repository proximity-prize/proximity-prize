import ProximityPrize.SubmissionBinaryLower.HomogeneousShearCoordinates6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.SeedResidue6407
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.B6401SmallAlg
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalNativeResultant6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedTailInterpolation6407
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarSecant6407

-- Source unit HomogeneousShearMultiple6407.lean
section UnitOfHomogeneousShearMultiple6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "PP" R => Polynomial (Polynomial R)
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def changedOrdinate (r : RatFunc K) : (ContactPoly K)→+*(PP (RatFunc K)) :=
  (Polynomial.Bivariate.swap.toRingHom).comp ((shift r).comp localize)

theorem changedOrdinate_injective (r : RatFunc K) : Function.Injective (changedOrdinate r) := by
  apply Polynomial.Bivariate.swap.injective.comp
  change Function.Injective ((shift r).comp localize)
  exact (taylorEquiv _).injective.comp
    (Polynomial.map_injective _ (Polynomial.map_injective _ (IsFractionRing.injective _ _)))

attribute [local irreducible] changedOrdinate

theorem changedOrdinate_product (r : RatFunc K) {F H : ContactPoly K}
    (f : F≠0) (h : H≠0) :
    (changedOrdinate r (F*H)).natDegree=(changedOrdinate r F).natDegree+
      (changedOrdinate r H).natDegree := by
  have ne (P : ContactPoly K) (nP : P≠0) : changedOrdinate r P≠0 := by
    intro e
    apply nP
    apply changedOrdinate_injective r
    exact e.trans (map_zero (changedOrdinate r)).symm
  rw [map_mul,natDegree_mul (ne F f) (ne H h)]

/-- Any native nonzero cofactor of a sheared source satisfies all three
reduced caps as soon as the factor has the indicated changed ordinate degree. -/
theorem bounded_native_multiple (r : RatFunc K) (w W s J : ℕ)
    {F G H : ContactPoly K} (fn : F≠0) (hn : H≠0) (prod : G=F*H)
    (fi : contactDeriv F=0) (gi : contactDeriv G=0)
    (gs : G.natDegree≤ s) (gw : wdeg w G≤ W)
    (fy : (changedOrdinate r F).natDegree=4)
    (gy : (changedOrdinate r G).natDegree≤ J) :
    contactDeriv H=0 ∧ H.natDegree≤ s-F.natDegree ∧ wdeg w H≤ W-wdeg w F ∧
      (changedOrdinate r H).natDegree≤ J-4 := by
  subst G
  rw [contactDeriv_mul,fi,zero_mul,zero_add] at gi
  rw [natDegree_mul fn hn] at gs
  rw [wdeg_mul w fn hn] at gw
  rw [changedOrdinate_product r fn hn,fy] at gy
  exact ⟨(mul_eq_zero.mp gi).resolve_left fn,by omega,by omega,by omega⟩

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
end UnitOfHomogeneousShearMultiple6407

-- Source unit HomogeneousShearResultant6407.lean
section UnitOfHomogeneousShearResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]
private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

private theorem swap_coefficient {R : Type*} [CommRing R] (P : Polynomial (Polynomial R)) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add,coeff_add,hu,hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      by_cases a=i <;> by_cases b=j <;> simp [*,eq_comm]

theorem changedOrdinate_cap (r : RatFunc K) (P : ContactPoly K) (J : ℕ) :
    (changedOrdinate r P).natDegree≤ J ↔ ∀ k,((shift r (localize P)).coeff k).natDegree≤ J := by
  change (Polynomial.Bivariate.swap (shift r (localize P))).natDegree≤ J ↔ _
  constructor
  · intro wt k
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [←swap_coefficient,coeff_eq_zero_of_natDegree_lt (wt.trans_lt hj),coeff_zero]
  · intro wt
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.ext
    intro k
    rw [swap_coefficient,coeff_eq_zero_of_natDegree_lt ((wt k).trans_lt hj),coeff_zero]

private theorem loc_injective : Function.Injective (loc (K:=K)) := IsFractionRing.injective _ _

private theorem coeff_loc (P : ContactPoly K) (j : ℕ) : (localize P).coeff j=(P.coeff j).map loc := by
  simp [localize,coeff_map]

private theorem localize_slope (P : ContactPoly K) : (localize P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective (Polynomial.map_injective _ loc_injective) _

theorem changedOrdinate_factor {F : ContactPoly K} (lin : F.natDegree=1)
    (f0 : (F.coeff 0).natDegree≤5) (f1 : (F.coeff 1).natDegree=4)
    (lead : (F.coeff 0).coeff 5=((F.coeff 1).coeff 4).derivative)
    (a : K[X]) (an : a≠0)
    (relation : a*((F.coeff 1).coeff 4).derivative=a.derivative*(F.coeff 1).coeff 4) :
    (changedOrdinate (loc a.derivative / loc a) F).natDegree=4 := by
  let c := (F.coeff 1).coeff 4
  have cn : c≠0 := by
    change (F.coeff 1).coeff 4≠0
    rw [←f1,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    rw [z,natDegree_zero] at f1
    contradiction
  have ne_loc (p : K[X]) (ne : p≠0) : loc p≠0 := fun e =>
    ne (loc_injective (e.trans (map_zero _).symm))
  have eq : loc a.derivative/loc a=loc c.derivative/loc c := by
    apply (div_eq_div_iff (ne_loc a an) (ne_loc c cn)).mpr
    have e := congrArg loc relation
    simp only [map_mul] at e
    exact e.symm.trans (mul_comm _ _)
  rw [eq]
  let r := loc c.derivative/loc c
  let Q := shift r (localize F)
  have eqQ : Q=C ((F.coeff 0).map loc+C r*X*(F.coeff 1).map loc)+
      C ((F.coeff 1).map loc)*X := by
    have shape : localize F=C ((F.coeff 0).map loc)+C ((F.coeff 1).map loc)*X := by
      have sl : (localize F).natDegree=1 := (localize_slope F).trans lin
      apply Polynomial.ext
      intro k
      rcases k with _|(_|k)
      · rw [coeff_loc]
        simp [coeff_mul_X]
      · rw [coeff_loc]
        simp [coeff_mul_X]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : (localize F).natDegree< k+2)]
        simp [coeff_mul_X]
    change taylor (C r*X) (localize F)=_
    rw [shape]
    simp [taylor_mul,mul_add,C_mul,add_comm,add_left_comm] <;> ring
  have q0 : Q.coeff 0=(F.coeff 0).map loc+C r*X*(F.coeff 1).map loc := by
    rw [eqQ]
    simp [coeff_mul_X]
  have q1 : Q.coeff 1=(F.coeff 1).map loc := by
    rw [eqQ]
    simp [coeff_mul_X]
  have sl : Q.natDegree=1 := by
    change (taylor (C r*X) (localize F)).natDegree=1
    rw [natDegree_taylor,localize_slope,lin]
  have eq1 : (Q.coeff 1).natDegree=4 := by
    rw [q1,natDegree_map_eq_of_injective loc_injective,f1]
  have h0 : (Q.coeff 0).natDegree≤4 := by
    rw [q0]
    exact B6407ShearOrdinate.slope_free_cap _ _ f0 f1 lead
  apply Nat.le_antisymm
  · apply (changedOrdinate_cap r F 4).mpr
    intro k
    change (Q.coeff k).natDegree≤4
    rcases k with _|(_|k)
    · exact h0
    · exact eq1.le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),natDegree_zero]
      decide
  · have le := (changedOrdinate_cap r F _).mp le_rfl 1
    change (Q.coeff 1).natDegree≤_ at le
    simpa only [eq1] using le

theorem native_resultant_cap (r : RatFunc K) (F G : ContactPoly K) (s J : ℕ)
    (lin : F.natDegree=1) (slG : G.natDegree≤ s)
    (capF : (changedOrdinate r F).natDegree≤4) (capG : (changedOrdinate r G).natDegree≤ J) :
    (resultant F G 1 s).natDegree≤ J+4*s := by
  let f := shift r (localize F)
  let g := shift r (localize G)
  have fD := (changedOrdinate_cap r F 4).mp capF
  have gD := (changedOrdinate_cap r G J).mp capG
  have bound : (resultant f g 1 s).natDegree≤ J+4*s := by
    rw [resultant_deg1_char2]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have z : j≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have a := natDegree_pow_le_of_le j (fD 0)
    have b := natDegree_pow_le_of_le (s-j) (fD 1)
    have c := natDegree_mul_le (p:=g.coeff j) (q:=f.coeff 0^j)
    have d := gD j
    change (f.coeff 0^j).natDegree≤_ at a
    change (f.coeff 1^(s-j)).natDegree≤_ at b
    change (g.coeff j).natDegree≤_ at d
    exact natDegree_mul_le.trans (by omega)
  have e : resultant f g 1 s=(resultant F G 1 s).map loc := by
    change resultant (taylor (C r*X) (localize F)) (taylor (C r*X) (localize G)) 1 s=_
    rw [B6407ShearOrdinate.slope_resultant_translation _ _ _ _ _
      ((localize_slope F).trans lin) ((localize_slope G).le.trans slG)]
    exact resultant_map_map _ _ _ _ _
  rwa [e,natDegree_map_eq_of_injective loc_injective] at bound

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
end UnitOfHomogeneousShearResultant6407

-- Source unit QuarticResidue6407.lean
section UnitOfQuarticResidue6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407SeedResidue P64LineOrder
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X

noncomputable def quadratic (b c : Polynomial K[X]) : BiPoly (Polynomial K) := C c+C b*X^2
noncomputable def quartic (a b c : Polynomial K[X]) : BiPoly (Polynomial K) := quadratic b c+C a*X^4

private theorem sq_add {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x+y)^2=x^2+y^2 := by
  have z : (2:R)=0 := CharTwo.two_eq_zero
  rw [add_sq,z,zero_mul,zero_mul,add_zero]

private theorem fourth_add {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x+y)^4=x^4+y^4 := by
  rw [show (x+y)^4=((x+y)^2)^2 by ring,sq_add,sq_add]
  ring

theorem slope_even (F : ContactPoly (Polynomial K)) (inv : contactDeriv F=0) (slope : F.natDegree≤1) :
    (F.coeff 1).derivative=0 := by
  have hc := congrArg (fun Q : ContactPoly (Polynomial K) => Q.coeff 2) inv
  rw [coeff_contactDeriv,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree<2)] at hc
  have hd : B6401ContactKerD.dXBi (0 : BiPoly (Polynomial K))=0 := by
    apply Polynomial.ext
    intro j
    simp [B6401ContactKerD.coeff_dXBi]
  rw [hd,zero_add] at hc
  simpa only [show (2:ℕ)≠0 by decide,↓reduceIte,show (2:ℕ)-1=1 by decide] using hc

theorem even_quartic (H : BiPoly (Polynomial K)) (hd : H.derivative=0) (degree : H.natDegree≤4) :
    H=quartic (H.coeff 4) (H.coeff 2) (H.coeff 0) := by
  have odd : ∀ j,j%2=1 → H.coeff j=0 := B6401SmallAlg.deriv_eq_zero_iff_even_coeffs H |>.mp hd
  apply Polynomial.ext
  intro j
  by_cases hj : j≤4
  · interval_cases j <;> simp [quartic,quadratic,coeff_C_mul_X_pow,odd]
  · have h0 : H.coeff j=0 := coeff_eq_zero_of_natDegree_lt (degree.trans_lt (by omega))
    have h1 : j≠0 := by omega
    have h2 : j≠2 := by omega
    have h4 : j≠4 := by omega
    simp [h0,quartic,quadratic,h2,h4,coeff_C_of_ne_zero h1]

noncomputable def translateX (x : K) (p : Polynomial K[X]) := p.comp (X+C (C x))

theorem shift_quartic (x : K) (y : K[X]) (a b c : Polynomial K[X]) :
    lineShiftHom x y (quartic a b c)=quartic (translateX x a) (translateX x b)
      (translateX x c+C (y^2)*translateX x b+C (y^4)*translateX x a) := by
  unfold quartic quadratic
  simp only [map_add,map_mul,map_pow,lineShiftHom_C,lineShiftHom_X,sq_add,fourth_add]
  simp only [translateX,map_add,map_mul,map_pow]
  ring

@[simp] theorem quartic_zero (a b c : Polynomial K[X]) : (quartic a b c).coeff 0=c := by
  simp [quartic,quadratic]
@[simp] theorem quartic_two (a b c : Polynomial K[X]) : (quartic a b c).coeff 2=b := by
  simp [quartic,quadratic]
@[simp] theorem quartic_four (a b c : Polynomial K[X]) : (quartic a b c).coeff 4=a := by
  simp [quartic,quadratic]

theorem shift_quadratic (x : K) (y : K[X]) (b c : Polynomial K[X]) :
    lineShiftHom x y (quadratic b c)=quadratic (translateX x b)
      (translateX x c+C (y^2)*translateX x b) := by
  simpa [quartic,translateX] using shift_quartic x y 0 b c

noncomputable def minorCoeff (m r s : ℕ) (a c : Polynomial K[X]) : Polynomial K[X] :=
  spatial m r a*spatial m s c-spatial m s a*spatial m r c

noncomputable def minor (m r s : ℕ) (H : BiPoly (Polynomial K)) : BiPoly (Polynomial K) :=
  quadratic (minorCoeff m r s (H.coeff 4) (H.coeff 2)) (minorCoeff m r s (H.coeff 4) (H.coeff 0))

private theorem sparse_C (m : ℕ) (x : K) : Sparse m (C x) := by
  intro j hj
  have hn : j≠0 := by intro h; exact hj (by rw [h,Nat.zero_mod])
  exact coeff_C_ne_zero hn

theorem sparse_line_square (q : ℕ) (u v : K) :
    Sparse (2*q) ((C u+X^q*C v)^2) := by
  rw [sq_add,mul_pow,←pow_mul,show q*2=2*q by omega,←map_pow,←map_pow]
  rw [mul_comm (X^(2*q)), C_mul_X_pow_eq_monomial]
  intro j hj
  have ne : 2*q≠j := by intro e; exact hj (by rw [←e,Nat.mod_self])
  rw [coeff_add,sparse_C _ _ _ hj,coeff_monomial]
  simp [Finsupp.single_apply,ne,Ne.symm ne]

private theorem translate_minorCoeff (m r s : ℕ) (x : K) (a b : Polynomial K[X]) :
    translateX x (minorCoeff m r s a b)=minorCoeff m r s (translateX x a) (translateX x b) := by
  unfold minorCoeff translateX
  rw [sub_comp,mul_comp,mul_comp]
  simp only [spatial_translate]

private theorem cross_coefficient {R : Type*} [CommRing R] (ar at' br bt cr ct d e : R) :
    (ar*ct-at'*cr)+d*(ar*bt-at'*br)=
      ar*(ct+d*bt+e*at')-at'*(cr+d*br+e*ar) := by ring

theorem shift_minor (m r s : ℕ) (x : K) (y : K[X])
    (hy : Sparse m (y^2)) (a b c : Polynomial K[X]) :
    lineShiftHom x y (minor m r s (quartic a b c)) =
      quadratic (minorCoeff m r s (translateX x a) (translateX x b))
        (minorCoeff m r s (translateX x a)
          (translateX x c+C (y^2)*translateX x b+C (y^4)*translateX x a)) := by
  have h4 : Sparse m (y^4) := by
    rw [show y^4=y^2*y^2 by ring]
    exact sparse_mul m hy hy
  rw [minor,quartic_zero,quartic_two,quartic_four,shift_quadratic,
    translate_minorCoeff,translate_minorCoeff]
  apply congrArg (quadratic _)
  unfold minorCoeff
  simp only [spatial_add,spatial_C_mul _ _ hy,spatial_C_mul _ _ h4]
  exact cross_coefficient _ _ _ _ _ _ _ _

end ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
end UnitOfQuarticResidue6407

-- Source unit QuarticMinorBounds6407.lean
section UnitOfQuarticMinorBounds6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp
open B6407SeedResidue BCHKSSubstitutionVanish
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type*} [Field K]
local notation (priority := high) "X" => Polynomial.X

private theorem space_residue (m r : ℕ) (p : Polynomial K[X]) :
    (spatial m r p).natDegree≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_spatial,coeff_eq_zero_of_natDegree_lt hj,residue_zero]

private theorem degree_minorCoeff (m r s : ℕ) (a b : Polynomial K[X]) :
    (minorCoeff m r s a b).natDegree≤ a.natDegree+b.natDegree := by
  unfold minorCoeff
  exact (natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add (space_residue m r a) (space_residue m s b)))
      (natDegree_mul_le.trans (Nat.add_le_add (space_residue m s a) (space_residue m r b))))

private theorem seed_mul (a b : Polynomial K[X]) (H : ℕ)
    (ha : ∀ j,(a.coeff j).natDegree≤ H) (hb : ∀ j,(b.coeff j).natDegree≤ H) (j : ℕ) :
    ((a*b).coeff j).natDegree≤2*H := by
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro l _
  exact natDegree_mul_le.trans (by have e := ha l.1; have f := hb l.2; omega)

private theorem seed_minorCoeff (m r s : ℕ) (a b : Polynomial K[X]) (H : ℕ)
    (ha : ∀ j,(a.coeff j).natDegree≤ H) (hb : ∀ j,(b.coeff j).natDegree≤ H) (j : ℕ) :
    ((minorCoeff m r s a b).coeff j).natDegree≤2*H := by
  have space (r : ℕ) (a : Polynomial K[X]) (h : ∀ i,(a.coeff i).natDegree≤ H) :
      ∀ i,((spatial m r a).coeff i).natDegree≤ H := by
    intro i
    rw [coeff_spatial]
    exact (residue_natDegree _ _ _).trans (h i)
  rw [minorCoeff,coeff_sub]
  exact (natDegree_sub_le _ _).trans
    (max_le (seed_mul _ _ H (space r a ha) (space s b hb) j) (seed_mul _ _ H (space s a ha) (space r b hb) j))

theorem minor_degree (m r s : ℕ) (h : BiPoly (Polynomial K)) :
    (minor m r s h).natDegree≤2 := by
  unfold minor quadratic
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) (natDegree_mul_le.trans (by simp))

theorem minor_seed (m r s : ℕ) (h : BiPoly (Polynomial K)) (H : ℕ)
    (cap : ∀ j i,((h.coeff j).coeff i).natDegree≤ H) :
    ∀ j i,(((minor m r s h).coeff j).coeff i).natDegree≤2*H := by
  intro j i
  rcases eq_or_ne j 0 with rfl | h0
  · simpa [minor,quadratic] using seed_minorCoeff m r s (h.coeff 4) (h.coeff 0) H (cap 4) (cap 0) i
  rcases eq_or_ne j 2 with rfl | h2
  · simpa [minor,quadratic] using seed_minorCoeff m r s (h.coeff 4) (h.coeff 2) H (cap 4) (cap 2) i
  simp [minor,quadratic,coeff_C_of_ne_zero h0,h2]

private theorem eval_quadratic (b c : Polynomial K[X]) (z : K) (P : K[X]) :
    triEval (quadratic b c) z P=c.map (evalRingHom z)+b.map (evalRingHom z)*P^2 := by
  simp [quadratic,triEval,specializeZ]

theorem eval_cap (m r s w : ℕ) (h : BiPoly (Polynomial K)) (z : K) (P : K[X]) (hp : P.natDegree≤ w) :
    (triEval (minor m r s h) z P).natDegree≤
      max ((h.coeff 4).natDegree+(h.coeff 0).natDegree) ((h.coeff 4).natDegree+(h.coeff 2).natDegree+2*w) := by
  rw [minor,eval_quadratic]
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  · exact natDegree_map_le.trans (degree_minorCoeff _ _ _ _ _)
  · apply natDegree_mul_le.trans
    exact Nat.add_le_add (natDegree_map_le.trans (degree_minorCoeff _ _ _ _ _))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp))

local notation "F" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem spatial_cap {u₀ u₁ : I→ F} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (lo : 5242874≤ f.WF) (r s : ℕ) (z : F) (P : F[X]) (hp : P.natDegree≤ wY) :
    (triEval (minor (2*q) r s (f.F.coeff 1)) z P).natDegree≤2*f.WF-6*wY+2 := by
  have degree (j : ℕ) : ((f.F.coeff 1).coeff j).natDegree≤ f.WF-(wY-1+j*wY) := by
    by_cases hx : (f.F.coeff 1).coeff j=0
    · simp [hx]
    have nz := leadingCoeff_ne_zero.mpr hx
    rw [←coeff_natDegree] at nz
    have h := (wdeg_le_iff wY f.WF f.F).mp f.fw.le 1 j _ nz
    omega
  apply (eval_cap (2*q) r s wY (f.F.coeff 1) z P hp).trans
  apply max_le
  · have h0 := degree 0; have h4 := degree 4
    change ((f.F.coeff 1).coeff 4).natDegree+((f.F.coeff 1).coeff 0).natDegree≤_
    have w : wY=1048575 := rfl
    omega
  · have h2 := degree 2; have h4 := degree 4
    change ((f.F.coeff 1).coeff 4).natDegree+((f.F.coeff 1).coeff 2).natDegree+2*wY≤_
    have w : wY=1048575 := rfl
    omega

end ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
end UnitOfQuarticMinorBounds6407

-- Source unit QuarticMinorOrders6407.lean
section UnitOfQuarticMinorOrders6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
open Polynomial B6401ContactKerD B6401ResLineOrd B6407SeedResidue P64LineOrder BCHKSSubstitutionVanish

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X

private theorem spatial_preserves_div (m r n : ℕ) (p : Polynomial K[X])
    (h : X^n∣p) : X^n∣spatial m r p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro j hj
  simp [h j hj]

private theorem minorCoeff_div (m r s i j : ℕ) (a b : Polynomial K[X])
    (h₁ : X^i∣a) (h₂ : X^j∣b) : X^(i+j)∣minorCoeff m r s a b := by
  rw [minorCoeff,pow_add]
  exact dvd_sub
    (mul_dvd_mul (spatial_preserves_div m r i a h₁) (spatial_preserves_div m s j b h₂))
    (mul_dvd_mul (spatial_preserves_div m s i a h₁) (spatial_preserves_div m r j b h₂))

private theorem quadratic_order (b c : Polynomial K[X]) {n : ℕ}
    (h₀ : X^n∣c) (h₂ : X^(n-2)∣b) : BiOrdGE (quadratic b c) n := by
  rw [X_pow_dvd_iff] at h₀ h₂
  intro a j h
  rcases eq_or_ne j 0 with rfl | j0
  · simpa [quadratic] using h₀ a (by omega)
  rcases eq_or_ne j 2 with rfl | j2
  · simpa [quadratic] using h₂ a (by omega)
  simp [quadratic,coeff_C_of_ne_zero j0,j2]

private theorem quadratic_space (b c : Polynomial K[X]) {n : ℕ}
    (h₀ : X^n∣c) (h₂ : X^n∣b) : C (X^n : Polynomial K[X])∣quadratic b c := by
  unfold quadratic
  let hom : Polynomial K[X]→+*BiPoly (Polynomial K) := C
  have c0 := _root_.map_dvd hom h₀
  have c2 := _root_.map_dvd hom h₂
  exact dvd_add c0 (dvd_mul_of_dvd_left c2 _)

def missOrder (k : ℕ) : ℕ := if k=2 then 1 else if k=3 then 2 else 0
def fitOrder (k : ℕ) : ℕ := (2*k-1)+(2*k-1-4)

private theorem fit_sub_two (k : ℕ) :
    fitOrder k-2=(2*k-1)-4+((2*k-1)-2) := by unfold fitOrder; omega

private theorem miss_bounds (k : ℕ) (hk : k≤3) :
    missOrder k≤(2*k-1)-4+(2*k-1) ∧ missOrder k≤(2*k-1)-4+((2*k-1)-2) := by
  interval_cases k <;> decide

theorem local_minor (m r s k : ℕ) (kcap : k≤3) (x : K) (y : K[X])
    (hy : Sparse m (y^2)) (a b c : Polynomial K[X])
    (h : BiOrdGE (lineShiftHom x y (quartic a b c)) (2*k-1)) :
    OrdGE (minor m r s (quartic a b c)) x y (fitOrder k) ∧
      C (X^(missOrder k) : Polynomial K[X])∣lineShiftHom x y (minor m r s (quartic a b c)) := by
  let A := translateX x a
  let B := translateX x b
  let C' := translateX x c+C (y^2)*translateX x b+C (y^4)*translateX x a
  let n := 2*k-1
  rw [shift_quartic] at h
  have dA : X^(n-4)∣ A := by
    rw [X_pow_dvd_iff]
    intro i hi
    simpa only [quartic_four] using h i 4 (by omega)
  have dB : X^(n-2)∣B := by
    rw [X_pow_dvd_iff]
    intro i hi
    simpa only [quartic_two] using h i 2 (by omega)
  have dC : X^n∣C' := by
    rw [X_pow_dvd_iff]
    intro i hi
    simpa only [quartic_zero] using h i 0 (by omega)
  have shift := shift_minor m r s x y hy a b c
  have cb := minorCoeff_div m r s _ _ A B dA dB
  have cc := minorCoeff_div m r s _ _ A C' dA dC
  constructor
  · change BiOrdGE (lineShiftHom x y (minor m r s (quartic a b c))) (fitOrder k)
    rw [shift]
    apply quadratic_order
    · change X^(fitOrder k)∣minorCoeff m r s A C'
      rwa [show fitOrder k=n-4+n by unfold fitOrder n; omega]
    · change X^(fitOrder k-2)∣minorCoeff m r s A B
      rw [fit_sub_two]
      exact cb
  · rw [shift]
    obtain ⟨e1,e2⟩ := miss_bounds k kcap
    have m₀ : (X : Polynomial K[X])^(missOrder k)∣minorCoeff m r s A C' :=
      (pow_dvd_pow _ e1).trans cc
    have m₂ : (X : Polynomial K[X])^(missOrder k)∣minorCoeff m r s A B :=
      (pow_dvd_pow _ e2).trans cb
    exact quadratic_space (minorCoeff m r s A B) (minorCoeff m r s A C') m₀ m₂

theorem miss_root (G : BiPoly (Polynomial K)) (x z : K) (y P : K[X]) (n : ℕ)
    (shift : C (X^n : Polynomial K[X])∣lineShiftHom x y G)
    (nonzero : triEval G z P≠0) :
    n≤(triEval G z P).rootMultiplicity x := by
  let M := Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
  have reduced := _root_.map_dvd M shift
  have dvd : C (X^n : K[X])∣specializeZ (lineShift G x y) z := by
    simpa only [M,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      specializeZ,lineShiftHom_apply] using reduced
  have comp : X^n∣(triEval G z P).comp (X+C x) := by
    have eq := specializeZ_shift G (C x) y z
    rw [eval_C] at eq
    have ident := comp_eval_eq_shift_eval_tail (specializeZ G z) P x (y.eval z)
    rw [←eq] at ident
    have identical : (triEval G z P).comp (X+C x) =
        (specializeZ (lineShift G x y) z).eval (P.comp (X+C x)-C (y.eval z)) := ident
    rw [identical]
    simpa only [coe_evalRingHom,eval_C] using
      _root_.map_dvd (evalRingHom (P.comp (X+C x)-C (y.eval z))) dvd
  rw [Polynomial.rootMultiplicity_eq_rootMultiplicity]
  have ne : (triEval G z P).comp (X+C x)≠0 :=
    Polynomial.comp_X_add_C_eq_zero_iff.not.mpr nonzero
  rw [Polynomial.le_rootMultiplicity_iff ne]
  simpa using comp

end ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
end UnitOfQuarticMinorOrders6407

-- Source unit QuarticMinorDensity6407.lean
section UnitOfQuarticMinorDensity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402PrimarySystem
open B6407Table4Common B6407SeedResidue P64LineOrder BCHKSSubstitutionVanish
open BinaryLargeGap (weighted_partition)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

def fitExtra (k : ℕ) : ℕ := if k=1 then 1 else if k=2 then 2 else if k=3 then 4 else 0

private theorem fitOrder_eq (k : ℕ) (cap : k≤3) :
    fitOrder k=missOrder k+fitExtra k := by interval_cases k <;> decide

private theorem sum_filter_apply {E : Type*} [Fintype E] [DecidableEq E] (T : Finset E) (v : E→ℤ) :
    (∑ i,if i∈T then v i else 0)=∑ i∈T,v i := by
  rw [←Finset.sum_filter,show Finset.univ.filter (·∈T)=T by ext i; simp]

private theorem density_sum (k : I→ℕ) (T : Finset I) (cap : ∀ i,k i≤3) :
    (∑ i : I,((missOrder (k i):ℤ)+(if i∈T then (fitExtra (k i):ℤ) else 0)))=B6407Density.density k T := by
  classical
  have m := weighted_partition k Finset.univ (fun j => (missOrder j:ℤ))
  have a := weighted_partition k T (fun j => (fitExtra j:ℤ))
  have trunc (i : I) : min (k i) 3=k i := min_eq_left (cap i)
  simp_rw [trunc] at m a
  rw [Finset.sum_add_distrib,sum_filter_apply,m,a]
  unfold B6407Density.density
  simp only [show (missOrder 0:ℤ)=0 by decide, show (missOrder 1:ℤ)=0 by decide,
    show (missOrder 2:ℤ)=1 by decide, show (missOrder 3:ℤ)=2 by decide,
    show (fitExtra 0:ℤ)=0 by decide, show (fitExtra 1:ℤ)=1 by decide,
    show (fitExtra 2:ℤ)=2 by decide, show (fitExtra 3:ℤ)=4 by decide,
    mul_zero,mul_one,zero_add]
  change _=(BinaryLargeGap.fittedCount k T 1:ℤ)+2*BinaryLargeGap.fittedCount k T 2+
    4*BinaryLargeGap.fittedCount k T 3+BinaryLargeGap.fittedCount k Finset.univ 2+
      2*BinaryLargeGap.fittedCount k Finset.univ 3
  ring

/-- A nonvanishing specialized minor certifies the mild density condition. -/
theorem mild_of_nonzero {u₀ u₁ : I→ K} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (lo : 5242874≤ f.WF) (r s : ℕ) (z : K) (P : K[X]) (T : Finset I)
    (deg : P.natDegree≤ wY) (fit : ∀ i∈T,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (nonzero : triEval (minor (2*q) r s (f.F.coeff 1)) z P≠0) :
    B6407Density.Mild f.k T f.WF := by
  classical
  let h := f.F.coeff 1
  let G := minor (2*q) r s h
  let y := B6407HybridP64.linePow u₀ u₁ q
  have cap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have shape : h=quartic (h.coeff 4) (h.coeff 2) (h.coeff 0) :=
    even_quartic h (slope_even f.F f.invariant f.slope.le) (f.quartic.le)
  have orders (i : I) :
      OrdGE G (BinaryIRSProfile.domain i) (y i) (fitOrder (f.k i)) ∧
      C (X^(missOrder (f.k i)) : Polynomial K[X])∣lineShiftHom (BinaryIRSProfile.domain i) (y i) G := by
    have old := (biOrdGE_sf0_sf1_of_twOrdGE (by decide : 0< wY) (BinaryIRSProfile.domain i) (y i)
      f.fc (f.ord i)).2
    rw [←f.eq] at old
    have old' : BiOrdGE (lineShiftHom (BinaryIRSProfile.domain i) (y i)
         (quartic (h.coeff 4) (h.coeff 2) (h.coeff 0))) (2*f.k i-1) := by
      rw [←shape,lineShiftHom_apply]
      exact old
    have sparse : Sparse (2*q) ((y i)^2) := sparse_line_square q (u₀ i) (u₁ i)
    have obs := local_minor (2*q) r s (f.k i) (cap i) (BinaryIRSProfile.domain i) (y i) sparse
      (h.coeff 4) (h.coeff 2) (h.coeff 0) old'
    simpa only [←shape] using obs
  let v (i : I) : ℕ := missOrder (f.k i)+if i∈T then fitExtra (f.k i) else 0
  have root (i : I) (_ : i∈(Finset.univ : Finset I)) :
      (X-C (BinaryIRSProfile.domain i))^(v i)∣triEval G z P := by
    apply (le_rootMultiplicity_iff (p:=triEval G z P) nonzero).mp
    change v i≤(triEval G z P).rootMultiplicity (BinaryIRSProfile.domain i)
    by_cases hi : i∈T
    · have hmatch : P.eval (BinaryIRSProfile.domain i)=(y i).eval z := by
        simpa only [y,B6407HybridP64.eval_linePow] using fit i hi
      have d := P64LineOrder.le_rootMultiplicity_triEval G (BinaryIRSProfile.domain i) z (y i) P _
        (orders i).1 hmatch nonzero
      rw [show v i=fitOrder (f.k i) by simp only [v,if_pos hi,fitOrder_eq _ (cap i)]]
      exact d
    · have d := miss_root G (BinaryIRSProfile.domain i) z (y i) P _ (orders i).2 nonzero
      simpa only [v,if_neg hi,add_zero] using d
  have all := sum_ord_le_natDegree_of_dvd (Finset.univ : Finset I) BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
    (triEval G z P) nonzero v root
  have dw := spatial_cap f lo r s z P deg
  have comp : (∑ i,v i)≤2*f.WF-6*wY+2 := all.trans dw
  have fin := Int.ofNat_le.mpr comp
  have nd : 6*wY≤2*f.WF := by have : wY=1048575 := rfl; omega
  push_cast [Nat.cast_sub nd] at fin
  have e : (∑ i : I,(v i:ℤ))=B6407Density.density f.k T := by
    have e := density_sum f.k T cap
    simp only [v,Nat.cast_add]
    rw [←e]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈T <;> simp [h]
  rw [e] at fin
  exact fin

end ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
end UnitOfQuarticMinorDensity6407

-- Source unit LabelAlphabet6407.lean
section UnitOfLabelAlphabet6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LabelAlphabet

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree B6402HardFactor
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407LabelFibre B6407GradedTailInterpolation
open B6402FibreSlice
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def exceptions {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=2 ∧ exceptional f i

noncomputable def forced {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=3

noncomputable def charge {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  (exceptions f).card+3*(forced f).card

end ProximityPrize.SubmissionBinaryLower.B6407LabelAlphabet
end UnitOfLabelAlphabet6407

-- Source unit GateOrdinarySmallBudget6407.lean
section UnitOfGateOrdinarySmallBudget6407
set_option Elab.async false

-- merged module NativeHighFitLabels6407
section Merged_NativeHighFitLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeHighFitLabels

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6407GradedTailSource B6407GradedTailInterpolation
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev threshold : ℕ := 1483000
private abbrev m : ℕ := 3610
private abbrev W : ℕ := 5353629999
private abbrev J : ℕ := 5105
private abbrev T (q : ℕ) : ℕ := 12258079*q

private theorem sum6_int (n : ℕ) (A B C D : ℤ) :
    6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast
    ring

private theorem sum6 (n A B C D : ℕ) (hB : ∀ j< n,B*j≤ A) (hD : ∀ j< n,D*j≤ C) :
    6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  have eq : ((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have jn := Finset.mem_range.mp hj
    rw [Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
  rw [eq,sum6_int]

private theorem budget (q : ℕ) (hq : q=1 ∨ q=2) :
    Fintype.card (OrdRows (fun _ : I => m) q (T q))<
      Fintype.card (Columns 1048575 q W (T q) J) := by
  rw [ord_row_count,column_count]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
  have calc_q (r : ℕ) (hr : r=1 ∨ r=2) :
      2097152*(∑ j∈Finset.range m,(m-j)*(T r-r*j+1))<
      ∑ j∈Finset.range (J+1),(W-1048575*j+1)*(T r-r*j+1) := by
    have qe (j : ℕ) (h : j≤ J) : r*j≤ T r := by
      unfold T
      rw [mul_comm 12258079]
      apply Nat.mul_le_mul_left
      exact h.trans (by decide)
    have early (j : ℕ) (h : j< m) : r*j≤ T r :=
      qe j (h.le.trans (by decide))
    have w (j : ℕ) (h : j< J+1) : 1048575*j≤ W := by
      unfold J W at *
      omega
    have hc := sum6 (J+1) (W+1) 1048575 (T r+1) r
      (fun j hj => (w j hj).trans (Nat.le_succ _))
      (fun j hj => (qe j (by omega)).trans (Nat.le_succ _))
    have ho := sum6 m m 1 (T r+1) r
      (by intro j hj; simpa using hj.le)
      (fun j hj => (early j hj).trans (Nat.le_succ _))
    have cols (j : ℕ) (hj : j∈Finset.range (J+1)) :
        (W+1-1048575*j)*(T r+1-r*j)=(W-1048575*j+1)*(T r-r*j+1) := by
      have h := Finset.mem_range.mp hj
      have hh := w j h
      have qq := qe j (by omega)
      rw [show W+1-1048575*j=W-1048575*j+1 by omega,
          show T r+1-r*j=T r-r*j+1 by omega]
    have orders (j : ℕ) (hj : j∈Finset.range m) :
        (m-1*j)*(T r+1-r*j)=(m-j)*(T r-r*j+1) := by
      have e := early j (Finset.mem_range.mp hj)
      rw [one_mul,show T r+1-r*j=T r-r*j+1 by omega]
    rw [Finset.sum_congr rfl cols] at hc
    rw [Finset.sum_congr rfl orders] at ho
    apply (Int.ofNat_lt).mp
    rw [Nat.cast_mul]
    generalize (↑(∑ j∈Finset.range (J+1),(W-1048575*j+1)*(T r-r*j+1)):ℤ)=v at hc ⊢
    generalize (↑(∑ j∈Finset.range m,(m-j)*(T r-r*j+1)):ℤ)=u at ho ⊢
    rcases hr with h|h <;> rw [h] at hc ho <;> norm_num [m,W,J,T] at hc ho ⊢ <;> omega
  exact calc_q q hq

private theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    max ((T q:ℕ):ℚ) (B6407HybridP64.arklibBoundPowQ q J (T q))≤
      ((q*640000000000000000:ℕ):ℚ) := by
  rcases hq with rfl|rfl <;> decide +kernel

/-- Price an entire high-agreement family without using a factor or a representative. -/
theorem card_le {u₀ u₁ : I→ K} {q : ℕ} (hq : q=1 ∨ q=2)
    (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤ wY) (pa : ∀ z∈S,threshold≤(Az z).card)
    (fits : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card≤ q*640000000000000000 := by
  classical
  have qpos : 1≤ q := by omega
  have qw : q*J≤ T q := by unfold T J; omega
  have fee : Fintype.card (OrdRows (fun _ : I => m) q (T q))+
      (∅ : Finset I).card*(∑ l : Fin 0,(0-l.val))*(2*(T q+1)+0*(J+1)) <
      Fintype.card (Columns wY q W (T q) J) := by
    rw [show wY=1048575 from rfl]
    simpa only [Finset.card_empty,zero_mul,add_zero] using budget q hq
  let y := linePow u₀ u₁ q
  obtain ⟨G,Gn,Gd,Gz,Gspace,_,Gord,Gjets⟩ :=
    interpolate (w:=wY) (q:=q) (W:=W) (T:=T q) (d:=J) (s:=0) (H:=0)
      BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le _ _ _)
      (fun _ => m) (∅ : Finset I) (fun _ => 1)
      (by simp) (by simp) (by decide) qw (by decide) (by simp) fee
  have roots (z : K) (hz : z∈S) : BCHKSSubstitutionVanish.triEval G z (P z)=0 := by
    refine B6407GradedTailRoot.capture BinaryIRSProfile.domain y G z (P z) m 0 W
      (Az z) ∅ ∅ (by simp) (fun _ => 1) ?_ ?_ (by simp) (by simp)
        (Gspace z (P z) (pd z hz)) ?_
    · intro i hi
      rw [show (y i).eval z=u₀ i+z^q*u₁ i from eval_linePow ..]
      exact fits z hz i hi
    · simpa only [ite_self, Nat.mul_zero, Nat.add_zero] using Gord
    · simp only [zero_mul,add_zero]
      exact (by decide : W< m*threshold).trans_le (Nat.mul_le_mul_left _ (pa z hz))
  have cap := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos G J (T q) Gn Gd Gz
    S P Az pd roots (fun z hz => (by decide : A≤ threshold).trans (pa z hz)) fits bad
  exact (Nat.cast_le (α:=ℚ)).mp (cap.trans (price q hq))


end ProximityPrize.SubmissionBinaryLower.B6407NativeHighFitLabels

end Merged_NativeHighFitLabels6407

-- merged module GateOrdinaryBudget6407
section Merged_GateOrdinaryBudget6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GateOrdinary

open B6407GradedTailSource B6407GradedTailInterpolation
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600

abbrev J : ℕ := 10280
abbrev seed (q : ℕ) : ℕ := 55803940*q
def spatial (wf n₃ : ℕ) : ℕ := 5780849099+1200*(wf-1069545)+600*n₃

def primary (k : ℕ) : ℕ := if k=0 then 2700 else if k=1 then 5100 else if k=2 then 7500 else 10500

def costs (k : ℕ) : ℕ :=
  if k=0 then 3646350 else if k=1 then 13007550 else if k=2 then 28128750 else 55130250

def margin (q wf n₀ n₁ n₃ : ℕ) : ℤ :=
  if q=1 then -3803714320066556096400+688337554489200*(wf:ℤ)+1366214405138400*(n₀:ℤ)+
    843822552649200*(n₁:ℤ)-1162621335666900*(n₃:ℤ)
  else -7607428571969313080400+1376675096641200*(wf:ℤ)+2732428785794400*(n₀:ℤ)+
    1687645090177200*(n₁:ℤ)-2325242650500900*(n₃:ℤ)




private theorem sum_triangle (m : ℕ) :
    2*(∑ j∈Finset.range m,(m-j))=m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_eq_add_one,Nat.add_sub_add_right,Nat.sub_zero,Nat.mul_add,ih]
    ring

theorem local_cost_upper (q k : ℕ) (hk : k≤3) :
    (∑ j∈Finset.range (primary k),(primary k-j)*(seed q-q*j+1))≤
      costs k*(seed q+1) := by
  have r := sum_triangle (primary k)
  have e : (∑ j∈Finset.range (primary k),(primary k-j))=costs k := by
    generalize (∑ j∈Finset.range (primary k),(primary k-j))=v at r ⊢
    interval_cases k <;> norm_num [primary,costs] at r ⊢ <;> omega
  calc
    _≤∑ j∈Finset.range (primary k),(primary k-j)*(seed q+1) := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sub_le ..))
    _=_ := by rw [←Finset.sum_mul,e]

theorem span (wf n₃ : ℕ) (lo : 5242874≤ wf) : 1048575*J≤ spatial wf n₃ := by
  unfold spatial J
  omega

private theorem line_sum (n : ℕ) (A B : ℤ) :
    2*(∑ i∈Finset.range n,(A-B*i))=2*n*A-B*n*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast
    ring

theorem source_lower (q T W d : ℕ) (moment : ℤ)
    (space : 1048575*d≤ W) (sh : q*d≤ T)
    (hm : 2*moment=1048575*(d:ℤ)*(d+1)) :
    (((T:ℤ)-q*d+1)*(((d:ℤ)+1)*((W:ℤ)+1)-moment))≤
      (Fintype.card (Columns 1048575 q (W) (T) d):ℤ) := by
  rw [column_count]
  have eq : ((∑ j∈Finset.range (d+1),(W-1048575*j+1):ℕ):ℤ)=
      ∑ j∈Finset.range (d+1),((W:ℤ)+1-1048575*j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h := (Nat.mul_le_mul_left 1048575 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans space
    push_cast [Nat.cast_sub h]
    ring
  have signed := line_sum (d+1) ((W:ℤ)+1) 1048575
  rw [←eq] at signed
  have vol : ((∑ j∈Finset.range (d+1),(W-1048575*j+1):ℕ):ℤ)=
      ((d:ℤ)+1)*((W:ℤ)+1)-moment := by
    generalize (↑(∑ j∈Finset.range (d+1),(W-1048575*j+1):ℕ):ℤ)=x at signed ⊢
    push_cast at signed
    have ex : 2*x=2*(((d:ℤ)+1)*((W:ℤ)+1)-moment) := by linear_combination signed+hm
    omega
  have h : (T-q*d+1)*(∑ j∈Finset.range (d+1),(W-1048575*j+1))≤
        ∑ j∈Finset.range (d+1),(W-1048575*j+1)*(T-q*j+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have t : q*j≤ q*d := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [Nat.mul_comm (T-q*d+1)]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sub_le_sub_left t _))
  have h' := Int.ofNat_le.mpr h
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub sh,Nat.cast_mul,Nat.cast_one,vol] at h'
  exact h'

theorem local_triangle_bound (q T m cost : ℕ) (tri : 2*cost=m*(m+1)) :
    (∑ j∈Finset.range m,(m-j)*(T-q*j+1))≤ cost*(T+1) := by
  have rt := sum_triangle m
  have sum : (∑ j∈Finset.range m,(m-j))=cost := by omega
  calc
    _≤∑ j∈Finset.range m,(m-j)*(T+1) := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sub_le ..))
    _=_ := by rw [←Finset.sum_mul,sum]

private theorem column_lb (q wf n₃ : ℕ) (lo : 5242874≤ wf) :
    (((seed q:ℤ)-q*J+1)*(10281*((spatial wf n₃:ℤ)+1)-55411253815500))≤
      (Fintype.card (Columns 1048575 q (spatial wf n₃) (seed q) J):ℤ) := by
  have h : q*J≤ seed q := by
    unfold seed
    rw [Nat.mul_comm 55803940]
    exact Nat.mul_le_mul_left q (by decide)
  exact source_lower q (seed q) (spatial wf n₃) J 55411253815500 (span wf n₃ lo) h (by decide)

private theorem exact_margin (q wf n₀ n₁ n₂ n₃ : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5242874≤ wf) (partition : n₀+n₁+n₂+n₃=2097152) :
    (((seed q:ℤ)-q*J+1)*(10281*((spatial wf n₃:ℤ)+1)-55411253815500))-
      ((seed q:ℤ)+1)*((n₀:ℤ)*costs 0+n₁*costs 1+n₂*costs 2+n₃*costs 3)=margin q wf n₀ n₁ n₃ := by
  have z : (n₀:ℤ)+n₁+n₂+n₃=2097152 := by exact_mod_cast partition
  have w : (1069545:ℕ)≤ wf := by omega
  unfold spatial
  push_cast [Nat.cast_sub w]
  rcases hq with rfl|rfl <;> norm_num [J,seed,costs,margin] <;> linarith only [z]

theorem budget (q wf n₀ n₁ n₂ n₃ : ℕ) (hq : q=1 ∨ q=2) (lo : 5242874≤ wf)
    (partition : n₀+n₁+n₂+n₃=2097152) (positive : 0< margin q wf n₀ n₁ n₃) :
    (n₀*costs 0+n₁*costs 1+n₂*costs 2+n₃*costs 3)*(seed q+1) <
      Fintype.card (Columns 1048575 q (spatial wf n₃) (seed q) J) := by
  have lb := column_lb q wf n₃ lo
  have exactM := exact_margin q wf n₀ n₁ n₂ n₃ hq lo partition
  have target : ((seed q:ℤ)+1)*((n₀:ℤ)*costs 0+n₁*costs 1+n₂*costs 2+n₃*costs 3) <
      (Fintype.card (Columns 1048575 q (spatial wf n₃) (seed q) J):ℤ) := by omega
  apply (Int.ofNat_lt).mp
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Int.mul_comm] using target

end ProximityPrize.SubmissionBinaryLower.B6407GateOrdinary

end Merged_GateOrdinaryBudget6407

-- merged module GateOrdinarySmallBudget6407
section Merged_GateOrdinarySmallBudget6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary

open B6407GradedTailSource
open B6407GateOrdinary (source_lower local_triangle_bound)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev J : ℕ := 4217
abbrev seed (q : ℕ) : ℕ := 120000000*q
def spatial (wf n₃ : ℕ) : ℕ := 4046594369+90*(wf-1069545)+1020*n₃
def primary (k : ℕ) : ℕ := if k=0 then 2640 else if k=1 then 2820 else if k=2 then 3000 else 4200
def exactCost (q k : ℕ) : ℕ :=
  if q=1 then
    if k=0 then 418331336862560 else if k=1 then 477309466350080 else if k=2 then 540175504502000 else 1058639660822800
  else
    if k=0 then 836662670239000 else if k=1 then 954618928722550 else if k=2 then 1080351004502500 else 2117279312823500

def margin (q wf n₀ n₁ n₃ : ℕ) : ℤ :=
  if q=1 then -252416782304359043800+45553599950850*(wf:ℤ)+121844167639440*(n₀:ℤ)+
    62866038151920*(n₁:ℤ)-2190023544500*(n₃:ℤ)
  else -504833562505240544885+91107199522080*(wf:ℤ)+243688334263500*(n₀:ℤ)+
    125732075779950*(n₁:ℤ)-4380047070760*(n₃:ℤ)

private theorem sum6_int (n : ℕ) (A B C D : ℤ) :
    6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast
    ring

private theorem sum6 (n A B C D : ℕ) (hB : ∀ j< n,B*j≤ A) (hD : ∀ j< n,D*j≤ C) :
    6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  have eq : ((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have jn := Finset.mem_range.mp hj
    rw [Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
  rw [eq,sum6_int]

theorem geometry_of_nonpositive (q wf n₀ n₁ n₃ : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5242874≤ wf) (hi : wf≤5518542+2*n₃) (n3 : n₃≤10999)
    (failed : margin q wf n₀ n₁ n₃≤0) :
    (3*wf+1+4*(n₀+n₁)<4*2097152+8*1048575+6*n₃) ∧
    (7*wf+2097152+8+8*(n₀+n₁)<8*2097152+23*1048575) ∧
    ((wf-5242874)+2*(n₀+n₁)<469000) ∧
    ((wf-5242874)+(n₀+n₁)<524288) ∧
    (5*(wf-5242874)+6*(n₀+n₁)<2*1048576) := by
  have low : (5242874:ℤ)≤ wf := by exact_mod_cast lo
  have high : (wf:ℤ)≤5518542+2*n₃ := by exact_mod_cast hi
  have th : (n₃:ℤ)≤10999 := by exact_mod_cast n3
  have z0 : (0:ℤ)≤ n₀ := by omega
  have z3 : (0:ℤ)≤ n₃ := by omega
  have det : 3*wf+1+4*(n₀+n₁)<4*2097152+8*1048575+6*n₃ := by
    by_contra! h
    have h' : (4*2097152+8*1048575:ℤ)+6*n₃≤3*wf+1+4*((n₀:ℤ)+n₁) := by exact_mod_cast h
    rcases hq with rfl|rfl <;> simp [margin] at failed <;> linarith only [low,high,th,h',z0,z3,failed]
  have fourth : 7*wf+2097152+8+8*(n₀+n₁)<8*2097152+23*1048575 := by
    by_contra! h
    have h' : (8*2097152+23*1048575:ℤ)≤7*wf+2097152+8+8*((n₀:ℤ)+n₁) := by exact_mod_cast h
    rcases hq with rfl|rfl <;> simp [margin] at failed <;> linarith only [low,high,th,h',z0,z3,failed]
  have plane : (wf-5242874)+2*(n₀+n₁)<469000 := by
    by_contra! h
    have hs : 5676648≤ wf+2*(n₀+n₁) := by omega
    have h' : (5676648:ℤ)≤ wf+2*((n₀:ℤ)+n₁) := by exact_mod_cast hs
    rcases hq with rfl|rfl <;> simp [margin] at failed <;> linarith only [low,high,th,h',z0,z3,failed]
  have height : (wf-5242874)+(n₀+n₁)<524288 := by
    by_contra! h
    have hs : 5767162≤ wf+(n₀+n₁) := by omega
    have h' : (5767162:ℤ)≤ wf+((n₀:ℤ)+n₁) := by exact_mod_cast hs
    rcases hq with rfl|rfl <;> simp [margin] at failed <;> linarith only [low,high,th,h',z0,z3,failed]
  exact ⟨det,fourth,plane,height,by omega⟩

theorem plane6408_of_nonpositive (q wf n₀ n₁ n₃ : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5242874≤ wf) (hi : wf≤5518542+2*n₃) (n3 : n₃≤10999)
    (failed : margin q wf n₀ n₁ n₃≤0) :
    (wf-5242874)+2*(n₀+n₁)<469000 := by
  have low : (5242874:ℤ)≤ wf := by exact_mod_cast lo
  have high : (wf:ℤ)≤5518542+2*n₃ := by exact_mod_cast hi
  have th : (n₃:ℤ)≤10999 := by exact_mod_cast n3
  have z0 : (0:ℤ)≤ n₀ := by omega
  have z3 : (0:ℤ)≤ n₃ := by omega
  by_contra! h
  have hs : 5676568≤ wf+2*(n₀+n₁) := by omega
  have h' : (5676568:ℤ)≤ wf+2*((n₀:ℤ)+n₁) := by exact_mod_cast hs
  rcases hq with rfl|rfl <;> simp [margin] at failed <;> linarith only [low,high,th,h',z0,z3,failed]

theorem derivative_gate_of_nonpositive (q wf n₀ n₁ n₃ : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5242874≤ wf) (hi : wf≤5518542+2*n₃) (n3 : n₃≤10999)
    (failed : margin q wf n₀ n₁ n₃≤0) :
    3*(wf-5242874)+4*(n₀+n₁)<1048576 := by
  have low : (5242874:ℤ)≤ wf := by exact_mod_cast lo
  have high : (wf:ℤ)≤5518542+2*n₃ := by exact_mod_cast hi
  have th : (n₃:ℤ)≤10999 := by exact_mod_cast n3
  have z0 : (0:ℤ)≤ n₀ := by omega
  have z3 : (0:ℤ)≤ n₃ := by omega
  by_contra! h
  have hs : 16777198≤3*wf+4*(n₀+n₁) := by omega
  have h' : (16777198:ℤ)≤3*wf+4*((n₀:ℤ)+n₁) := by exact_mod_cast hs
  rcases hq with rfl|rfl <;> simp [margin] at failed <;>
    linarith only [low,high,th,h',z0,z3,failed]

theorem span (wf n₃ : ℕ) (lo : 5242874≤ wf) : 1048575*J≤ spatial wf n₃ := by
  unfold spatial J
  omega

private theorem local_cost_exact_aux (q p ec : ℕ) (hq : q=1 ∨ q=2) (hp : p≤4200)
    (h6 : 6*(ec:ℤ) = 6*(p:ℤ)*p*(seed q+1)-3*p*(p-1)*(p*q+(seed q+1))+p*(p-1)*(2*p-1)*q) :
    (∑ j∈Finset.range p,(p-j)*(seed q-q*j+1))=ec := by
  have h1 : ∀ j< p,1*j≤ p := fun j hj => by omega
  have h2 : ∀ j< p,q*j≤ seed q+1 := by
    intro j hj
    rcases hq with rfl|rfl <;> unfold seed <;> omega
  have ho := sum6 p p 1 (seed q+1) q h1 h2
  have eqs : (∑ j∈Finset.range p,(p-1*j)*(seed q+1-q*j)) =
      ∑ j∈Finset.range p,(p-j)*(seed q-q*j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have qq : q*j≤ seed q := by rcases hq with rfl|rfl <;> unfold seed <;> omega
    rw [one_mul,show seed q+1-q*j=seed q-q*j+1 by omega]
  rw [eqs] at ho
  apply Int.ofNat.inj
  have h1' : (6:ℤ)*(((∑ j∈Finset.range p,(p-j)*(seed q-q*j+1):ℕ):ℤ)) = 6*(ec:ℤ) := by
    rw [ho, h6]
    push_cast
    ring
  exact mul_left_cancel₀ (by norm_num : (6:ℤ)≠0) h1'

theorem local_cost_exact (q k : ℕ) (hq : q=1 ∨ q=2) (hk : k≤3) :
    (∑ j∈Finset.range (primary k),(primary k-j)*(seed q-q*j+1))=exactCost q k :=
  local_cost_exact_aux q (primary k) (exactCost q k) hq
    (by interval_cases k <;> decide)
    (by rcases hq with rfl|rfl <;> interval_cases k <;> norm_num [primary,seed,exactCost])

theorem budget (q wf n₀ n₁ n₂ n₃ : ℕ) (hq : q=1 ∨ q=2) (lo : 5242874≤ wf)
    (partition : n₀+n₁+n₂+n₃=2097152) (positive : 0< margin q wf n₀ n₁ n₃) :
    n₀*exactCost q 0+n₁*exactCost q 1+n₂*exactCost q 2+n₃*exactCost q 3 <
      Fintype.card (Columns 1048575 q (spatial wf n₃) (seed q) J) := by
  rw [column_count]
  have w : ∀ j< J+1,1048575*j≤ spatial wf n₃ := by
    intro j hj
    have sp := span wf n₃ lo
    have h : j≤ J := by omega
    exact (Nat.mul_le_mul_left 1048575 h).trans sp
  have qe : ∀ j< J+1,q*j≤ seed q := by
    intro j hj
    rcases hq with rfl|rfl <;> unfold seed J at * <;> omega
  have hc := sum6 (J+1) (spatial wf n₃+1) 1048575 (seed q+1) q
    (fun j hj => (w j hj).trans (Nat.le_succ _))
    (fun j hj => (qe j hj).trans (Nat.le_succ _))
  have cols (j : ℕ) (hj : j∈Finset.range (J+1)) :
      (spatial wf n₃+1-1048575*j)*(seed q+1-q*j)=(spatial wf n₃-1048575*j+1)*(seed q-q*j+1) := by
    have h := Finset.mem_range.mp hj
    have ww := w j h
    have qq := qe j h
    rw [show spatial wf n₃+1-1048575*j=spatial wf n₃-1048575*j+1 by omega,
        show seed q+1-q*j=seed q-q*j+1 by omega]
  rw [Finset.sum_congr rfl cols] at hc
  apply Int.ofNat_lt.mp
  have z : (n₀:ℤ)+n₁+n₂+n₃=2097152 := by exact_mod_cast partition
  have wlo : (1069545:ℕ)≤ wf := by omega
  set v : ℤ := ((∑ j∈Finset.range (J+1),(spatial wf n₃-1048575*j+1)*(seed q-q*j+1):ℕ):ℤ)
  change 6 * v = _ at hc
  unfold spatial at hc
  push_cast [Nat.cast_sub wlo] at hc ⊢
  rcases hq with rfl|rfl <;> norm_num [J,seed,exactCost,margin] at hc positive ⊢ <;> linarith only [hc,z,positive]

end ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary

end Merged_GateOrdinarySmallBudget6407
end UnitOfGateOrdinarySmallBudget6407
