import ProximityPrize.SubmissionLower.LegacyPart110
import ProximityPrize.SubmissionLower.LegacyPart182
import ProximityPrize.SubmissionLower.LegacyPart214
import ArkLib.Data.Finset.WeightedSimplex
import ArkLib.ToMathlib.MvPolynomial.SupportWeight
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Nat.Basic
import ArkLib.Data.Polynomial.FractionFieldResultant
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertComap
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Int
import ArkLib.ToMathlib.MvPolynomial.OptionWeightedDegree
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Perfect
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
set_option linter.all false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

-- [esp_legacy_mega:fast_loc]
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocCommSemiring {R : Type*} [CommRing R] (M : Submonoid R) :
    CommSemiring (Localization M) := (inferInstance : CommRing (Localization M)).toCommSemiring
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocRing {R : Type*} [CommRing R] (M : Submonoid R) :
    Ring (Localization M) := (inferInstance : CommRing (Localization M)).toRing
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocSemiring {R : Type*} [CommRing R] (M : Submonoid R) :
    Semiring (Localization M) := (inferInstance : CommRing (Localization M)).toCommSemiring.toSemiring
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocAddCommGroup {R : Type*} [CommRing R] (M : Submonoid R) :
    AddCommGroup (Localization M) := (inferInstance : CommRing (Localization M)).toAddCommGroup
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocAddGroup {R : Type*} [CommRing R] (M : Submonoid R) :
    AddGroup (Localization M) := (inferInstance : CommRing (Localization M)).toAddCommGroup.toAddGroup
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocAddCommMonoid {R : Type*} [CommRing R] (M : Submonoid R) :
    AddCommMonoid (Localization M) := (inferInstance : CommRing (Localization M)).toAddCommGroup.toAddCommMonoid
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocAdd {R : Type*} [CommRing R] (M : Submonoid R) :
    Add (Localization M) := (inferInstance : CommRing (Localization M)).toAdd
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocMul {R : Type*} [CommRing R] (M : Submonoid R) :
    Mul (Localization M) := (inferInstance : CommRing (Localization M)).toMul
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocSub {R : Type*} [CommRing R] (M : Submonoid R) :
    Sub (Localization M) := (inferInstance : CommRing (Localization M)).toSub
private noncomputable local instance (priority := 2000) ag5_LegacyPart228_FastLocNeg {R : Type*} [CommRing R] (M : Submonoid R) :
    Neg (Localization M) := (inferInstance : CommRing (Localization M)).toNeg
private noncomputable local instance (priority := 2100) ag5_LegacyPart228_FastFracCommRing (R : Type*) [CommRing R] :
    CommRing (FractionRing R) := inferInstance
private noncomputable local instance (priority := 2100) ag5_LegacyPart228_FastFracCommSemiring (R : Type*) [CommRing R] :
    CommSemiring (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toCommSemiring
private noncomputable local instance (priority := 2100) ag5_LegacyPart228_FastFracRing (R : Type*) [CommRing R] :
    Ring (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toRing
private noncomputable local instance (priority := 2100) ag5_LegacyPart228_FastFracSemiring (R : Type*) [CommRing R] :
    Semiring (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toCommSemiring.toSemiring
private noncomputable local instance (priority := 2100) ag5_LegacyPart228_FastFracAddCommGroup (R : Type*) [CommRing R] :
    AddCommGroup (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toAddCommGroup
private noncomputable local instance (priority := 2100) ag5_LegacyPart228_FastFracAddGroup (R : Type*) [CommRing R] :
    AddGroup (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toAddCommGroup.toAddGroup
private noncomputable local instance (priority := 2100) ag5_LegacyPart228_FastFracAddCommMonoid (R : Type*) [CommRing R] :
    AddCommMonoid (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toAddCommGroup.toAddCommMonoid
private noncomputable local instance (priority := 2100) ag5_LegacyPart228_FastFracAdd (R : Type*) [CommRing R] :
    Add (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toAdd
private noncomputable local instance (priority := 2100) ag5_LegacyPart228_FastFracMul (R : Type*) [CommRing R] :
    Mul (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toMul
section GroupLegacyPart221
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960BranchCollisions
noncomputable section
set_option maxHeartbeats 1200000
namespace Lower6960.BranchCollisions
open Polynomial Finset
open ProximityPrize.SubmissionLower.MatrixRootMultiplicity
open CurvatureSquares (mulBox)
open scoped Polynomial BigOperators
variable {K : Type} [Field K] [DecidableEq K]
omit [DecidableEq K] in
theorem divisor_corank {f g d : (Polynomial K)} {m n : ℕ}
    (hf : f≠0) (df : d∣f) (dg : d∣g) (fm : f.natDegree≤m) (gn : g.natDegree≤n) :
    d.natDegree≤m+n-(sylvester f g m n).rank := by
  obtain ⟨a,fa⟩ := df
  obtain ⟨b,gb⟩ := dg
  have prod : d*a≠0 := fa ▸ hf
  have dn := left_ne_zero_of_mul prod
  have an := right_ne_zero_of_mul prod
  have afit : a.natDegree+d.natDegree≤m := by
    rw [Nat.add_comm,←natDegree_mul dn an,←fa]; exact fm
  let U := mulBox (L:=K) a d.natDegree m (fun _=>afit)
  have bfit (hb : (-b)≠0) : (-b).natDegree+d.natDegree≤n := by
    have bn : b≠0 := fun hz=>hb (by simp [hz])
    rw [gb,natDegree_mul dn bn] at gn
    rw [natDegree_neg]; omega
  let V := mulBox (L:=K) (-b) d.natDegree n bfit
  let S := sylvesterMap f g fm gn
  let B := U.prod V
  have ker (u : degreeLT K d.natDegree) : B u∈LinearMap.ker S := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change f*(-b*(u:(Polynomial K)))+g*(a*(u:(Polynomial K)))=0
    rw [fa,gb]; ring
  let L := B.codRestrict (LinearMap.ker S) ker
  have inj : Function.Injective L := by
    intro x y eq
    apply Subtype.ext
    exact mul_left_cancel₀ an (congrArg (fun v : LinearMap.ker S=>(v.val.1 : (Polynomial K))) eq)
  let := Module.Finite.of_basis (degreeLT.basis K m)
  let := Module.Finite.of_basis (degreeLT.basis K n)
  have h := LinearMap.finrank_le_finrank_of_injective (f:=L) inj
  have dim (t : ℕ) : Module.finrank K (degreeLT K t)=t := by
    simpa using Module.finrank_eq_card_basis (degreeLT.basis K t)
  rw [dim] at h
  have rank := S.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,dim,dim] at rank
  have eq : (sylvester f g m n).rank=Module.finrank K (LinearMap.range S) := by
    let dom := ((degreeLT.basis K m).prod (degreeLT.basis K n)).reindex finSumFinEquiv
    rw [Matrix.rank_eq_finrank_range_toLin _ (degreeLT.basis K _) dom,
      ←toMatrix_sylvesterMap' f g fm gn, Matrix.toLin_toMatrix]
  rw [eq]; omega
def collisionMass (f branch : (Polynomial K)) (points : Finset K) : ℕ :=
  ∑ x ∈ points, if 2≤branch.rootMultiplicity x then f.rootMultiplicity x else 0
theorem collision_le_twice_gcd {f branch : (Polynomial K)} (nonzero : branch≠0)
    (divisor : f∣branch) (points : Finset K) :
    collisionMass f branch points ≤ 2*(gcd f branch.derivative).natDegree := by
  have fn : f≠0 := fun z=>nonzero (zero_dvd_iff.mp (z ▸ divisor))
  have gn : gcd f branch.derivative≠0 := fun z=>fn (zero_dvd_iff.mp (z ▸ gcd_dvd_left f branch.derivative))
  apply le_trans _ (Nat.mul_le_mul_left 2
    (sum_rootMultiplicity_le_natDegree (gcd f branch.derivative) points))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · let k := min (f.rootMultiplicity x) (branch.rootMultiplicity x-1)
    have kf : ((Polynomial.X : (Polynomial K))-C x)^k∣f := (le_rootMultiplicity_iff fn).mp (min_le_left ..)
    have kb : ((Polynomial.X : (Polynomial K))-C x)^k∣branch.derivative :=
      (pow_dvd_pow _ (min_le_right ..)).trans
        (pow_sub_one_dvd_derivative_of_pow_dvd (branch.pow_rootMultiplicity_dvd x))
    have lower : k≤(gcd f branch.derivative).rootMultiplicity x :=
      (le_rootMultiplicity_iff gn).mpr (dvd_gcd kf kb)
    have hle : f.rootMultiplicity x≤branch.rootMultiplicity x :=
      (le_rootMultiplicity_iff nonzero).mpr ((f.pow_rootMultiplicity_dvd x).trans divisor)
    dsimp [k] at lower
    omega
  · omega
theorem stratum {F B : Polynomial (Polynomial K)} (divisor : F∣B)
    (T : Finset K) (places : K→Finset K)
    (good : ∀z∈T,B.map (evalRingHom z)≠0)
    (sep : F.resultant B.derivative F.natDegree (B.natDegree-1)≠0)
    {u v : ℕ} (fu : ∀ j,(F.coeff j).natDegree≤u) (bv : ∀ j,(B.coeff j).natDegree≤v) :
    (∑ z∈T, collisionMass (F.map (evalRingHom z)) (B.map (evalRingHom z)) (places z)) ≤
      2*((B.natDegree-1)*u+F.natDegree*v) := by
  have point (z : K) (hz : z∈T) := good z hz
  have single (z : K) (hz : z∈T) := collision_le_twice_gcd (point z hz)
    (map_dvd (mapRingHom (evalRingHom z)) divisor) (places z)
  have per (z : K) (hz : z∈T) : collisionMass (F.map (evalRingHom z)) (B.map (evalRingHom z)) (places z)
      ≤ 2*(F.natDegree+(B.natDegree-1) -
        (sylvester (F.map (evalRingHom z)) (B.derivative.map (evalRingHom z)) F.natDegree (B.natDegree-1)).rank) := by
    have d := single z hz
    change collisionMass (F.map _) (B.map _) _ ≤ 2*(gcd (F.map _) (B.map _).derivative).natDegree at d
    rw [derivative_map] at d
    have fn : F.map (evalRingHom z)≠0 := by
      intro eq
      apply point z hz
      obtain ⟨a,ha⟩ := divisor
      simp [ha,eq,Polynomial.map_mul]
    exact d.trans (Nat.mul_le_mul_left 2 (divisor_corank fn (gcd_dvd_left ..) (gcd_dvd_right ..)
      natDegree_map_le (natDegree_map_le.trans (natDegree_derivative_le _))))
  have total := sum_le_sum per
  rw [←mul_sum] at total
  have cor := sum_sylvester_coranks_le_resultant_natDegree F B.derivative F.natDegree (B.natDegree-1) T sep
  have fee := natDegree_resultant_le_of_coeff_natDegree_le F B.derivative F.natDegree (B.natDegree-1) u v fu
    (fun j=>by rw [coeff_derivative,mul_comm,show ((j:(Polynomial K))+1)=C ((j:K)+1) by simp]
               exact (natDegree_C_mul_le ..).trans (bv _))
  exact total.trans (Nat.mul_le_mul_left 2 (cor.trans fee))
omit [DecidableEq K] in
private theorem nonzero_resultant {F B : Polynomial (Polynomial K)} (dvd : F∣B)
    (sep : (B.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable) :
    F.resultant B.derivative F.natDegree (B.natDegree-1)≠0 := by
  let a:=algebraMap (Polynomial K) (FractionRing (Polynomial K))
  have inj : Function.Injective a := IsFractionRing.injective _ _
  have hf : F.map a≠0 := fun hz=>sep.ne_zero (zero_dvd_iff.mp (by
    have h := Polynomial.map_dvd a dvd
    rwa [hz] at h))
  have cop : IsCoprime (F.map a) (B.derivative.map a) := by
    rw [←derivative_map]
    exact (show IsCoprime (B.map a) (B.map a).derivative from sep).of_isCoprime_of_dvd_left
      (Polynomial.map_dvd a dvd)
  have actual := resultant_ne_zero (F.map a) (B.derivative.map a) cop
  have bound := natDegree_derivative_le B
  have padded : (F.map a).resultant (B.derivative.map a) F.natDegree (B.natDegree-1) ≠ 0 := by
    rw [←Nat.add_sub_of_le bound,←natDegree_map_eq_of_injective inj B.derivative,
      ←natDegree_map_eq_of_injective inj F,
      resultant_add_right_deg _ _ _ _ _ le_rfl,coeff_natDegree]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)) actual
  rw [resultant_map_map] at padded
  exact fun hz=>padded (by rw [hz,map_zero])
theorem weighted {ι : Type*} [Fintype ι] (F : ι→Polynomial (Polynomial K)) (w : ι→ℕ)
    (positive : ∀ i, 0<w i) (B : Polynomial (Polynomial K)) (prod : B=∏i,F i)
    (sep : (B.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable)
    (T : Finset K) (places : K→Finset K) (good : ∀ z∈T,B.map (evalRingHom z)≠0)
    {s t : ℕ} (xcap : (∑ i,w i*(F i).natDegree)≤2*s)
    (zcap : (∑ i,w i*CurvatureSquares.height (F i))≤2*t) :
    (∑ i,w i*(∑ z∈T,collisionMass ((F i).map (evalRingHom z)) (B.map (evalRingHom z)) (places z)))
       ≤ 16*s*t := by
  classical
  let u := ∑i,CurvatureSquares.height (F i)
  have xsum : (∑ i,(F i).natDegree)≤2*s :=
    (sum_le_sum (fun i _=>Nat.le_mul_of_pos_left _ (positive i))).trans xcap
  have bcap : B.natDegree≤2*s := by rw [prod]; exact (natDegree_prod_le ..).trans xsum
  have ucap : u≤2*t :=
    (sum_le_sum (fun i _=>Nat.le_mul_of_pos_left _ (positive i))).trans zcap
  have total : CurvatureSquares.height B≤u := by
    dsimp only [CurvatureSquares.height,u]
    rw [prod,map_prod]
    exact natDegree_prod_le ..
  let v := fun i=>CurvatureSquares.height (F i)
  have calc1 (i : ι) : (∑ z∈T,collisionMass ((F i).map (evalRingHom z)) (B.map (evalRingHom z)) (places z))
        ≤ 2*((B.natDegree-1)*v i+(F i).natDegree*u) := by
    have div : F i∣B := prod ▸ dvd_prod_of_mem F (mem_univ i)
    exact stratum div T places good (nonzero_resultant div sep)
      (CurvatureSquares.coeff_height (F i)) (fun j=>(CurvatureSquares.coeff_height B j).trans total)
  calc _ ≤ ∑ i,w i*(2*((B.natDegree-1)*v i+(F i).natDegree*u)) :=
             sum_le_sum (fun i _=>Nat.mul_le_mul_left _ (calc1 i))
       _ = ∑ i, ((2*(B.natDegree-1))*(w i*v i)+(2*u)*(w i*(F i).natDegree)) := by
             apply sum_congr rfl; intro i _; ring
       _ = 2*(B.natDegree-1)*(∑i,w i*v i)+2*u*(∑i,w i*(F i).natDegree) := by
             rw [sum_add_distrib,←mul_sum,←mul_sum]
       _ ≤ (2*(2*s))*(2*t)+(2*(2*t))*(2*s) :=
             Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) zcap)
               (Nat.mul_le_mul (Nat.mul_le_mul_left _ ucap) xcap)
       _ = 16*s*t := by ring
omit [DecidableEq K] in
theorem tame_separable (p : ℕ) [CharP (FractionRing (Polynomial K)) p]
    {B : Polynomial (Polynomial K)} (sf : Squarefree B) (small : B.natDegree<p) :
    (B.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable := by
  let a:=algebraMap (Polynomial K) (FractionRing (Polynomial K))
  have inj : Function.Injective a := IsFractionRing.injective _ _
  apply CurvatureSquares.separable_kernel B sf
  intro q _ div pos
  have bound := (natDegree_le_of_dvd div sf.ne_zero).trans_lt small
  have degree := natDegree_map_eq_of_injective inj q
  have ne := CurvatureSquares.derivative_ne_zero_of_natDegree_pos_lt_char p (q.map a)
    (by simpa only [degree] using pos) (by simpa only [degree] using bound)
  intro h
  exact ne (by rw [derivative_map,h,Polynomial.map_zero])
end Lower6960.BranchCollisions
end
end Merged_R6960BranchCollisions
section Merged_R6960MarkedRoot
noncomputable section
namespace Lower6960.MarkedRoot
open Polynomial Finset
open scoped Polynomial
variable {K : Type} [Field K] [DecidableEq K]
theorem sheet {F : (Polynomial K)} (degree : 2≤F.natDegree) (y : K) (root : F.eval y=0)
    (simple : F.derivative.eval y≠0) :
    ∃ H Q : (Polynomial K),F=(Polynomial.X-C y)*Q ∧ H.eval y=1 ∧ Q∣H ∧
      let e:=AdjoinRoot.mk F H
      e^2=e ∧ e≠0 ∧ e≠1 := by
  have fn : F≠0 := by intro eq; simp [eq] at degree
  obtain ⟨Q,eq⟩ := dvd_iff_isRoot.mpr root
  have qn : Q≠0 := fun h=>fn (by rw [eq,h,mul_zero])
  have qdeg : F.natDegree=1+Q.natDegree := by
    rw [eq,natDegree_mul (X_sub_C_ne_zero _) qn,natDegree_X_sub_C]
  have qy : Q.eval y≠0 := by
    rw [eq,derivative_mul] at simple
    simpa using simple
  let H:=C (Q.eval y)⁻¹*Q
  have value : H.eval y=1 := by simp [H,qy]
  have hd : H.natDegree=Q.natDegree := natDegree_C_mul (inv_ne_zero qy)
  have hn : H≠0 := by intro h; simp [h] at value
  have div : Polynomial.X-C y∣H-1 := dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot,value])
  obtain ⟨G,fac⟩ := div
  have rel : F∣H*(H-1) := by
    refine ⟨C (Q.eval y)⁻¹*G,?_⟩
    rw [fac,eq]; unfold H; ring
  let e:=AdjoinRoot.mk F H
  have idemp : e^2=e := by
    have zero := AdjoinRoot.mk_eq_zero.mpr rel
    rw [map_mul,map_sub,map_one] at zero
    change e*(e-1)=0 at zero
    linear_combination zero
  refine ⟨H,Q,eq,value,dvd_mul_left ..,idemp,?_,?_⟩
  · intro zero
    have h := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp zero) hn
    omega
  · intro one
    have zero : AdjoinRoot.mk F (H-1)=0 := by rw [map_sub,map_one,one,sub_self]
    have dv := AdjoinRoot.mk_eq_zero.mp zero
    by_cases h : H-1=0
    · have he := sub_eq_zero.mp h
      rw [he,natDegree_one] at hd; omega
    · have hle := natDegree_le_of_dvd dv h
      have upper := natDegree_sub_le H 1
      rw [natDegree_one,_root_.max_zero] at upper; omega
end Lower6960.MarkedRoot
end
end Merged_R6960MarkedRoot
end

section
section Merged_R6960RetainedCompressionProjection
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Finset
open K1 (K p)
open K1_14 (L FX Equation Seeds seedEmbedding graphEval atX)
open CurvatureSquares (Ordinate zView ordEval)
open scoped Polynomial nonZeroDivisors
abbrev RationalOrdinate := Polynomial (Polynomial FX)
abbrev incl := algebraMap (Polynomial L) FX
private def graph : Seeds →+* (Polynomial FX) := (K1_14.frobeniusGraph (F := FX) p).toRingHom
def project (f : Equation) : RationalOrdinate := f.map graph
def intoFraction (P : Ordinate) : RationalOrdinate :=
  P.map ((mapRingHom incl).comp Bivariate.swap.toRingHom)
private theorem incl_inj : Function.Injective incl := IsFractionRing.injective (Polynomial L) FX
private theorem coeff_into (P : Ordinate) (i j : ℕ) :
    ((intoFraction P).coeff i).coeff j = incl ((Bivariate.swap (P.coeff i)).coeff j) := by
  simp [intoFraction]
private theorem into_degree (P : Ordinate) : (intoFraction P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective ((Polynomial.map_injective incl incl_inj).comp Bivariate.swap.injective) P
private theorem degree_project (f : Equation) (small : (f.coeff f.natDegree).degreeOf 0 < p) :
    (project f).natDegree=f.natDegree := by
  by_cases nz : f=0
  · simp [nz,project]
  apply natDegree_map_of_leadingCoeff_ne_zero graph
  exact K1_14.frobeniusGraph_ne_zero p (by decide) f.leadingCoeff
    (leadingCoeff_ne_zero.mpr nz) small
private theorem projected_coeff (f : Equation) {x y : ℕ}
    (hx : ∀ i, (f.coeff i).degreeOf 0 ≤ x) (hy : ∀ i, (f.coeff i).degreeOf 1 ≤ y) (i : ℕ) :
    ((project f).coeff i).natDegree≤x+p*y := by
  rw [project, coeff_map]
  exact K1_14.frobeniusGraph_degree p _ _ (f.coeff i)
    (hx i) (hy i)
private theorem graph_eval (z : K) :
    (evalRingHom (seedEmbedding z)).comp graph=graphEval z := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [graph, K1_14.frobeniusGraph, graphEval]
  · intro i
    fin_cases i <;> simp [graph, K1_14.frobeniusGraph, graphEval]
theorem specialize_project (f : Equation) (z : K) :
    (project f).map (evalRingHom (seedEmbedding z))=f.map (graphEval z) := by
  rw [project, Polynomial.map_map, graph_eval]
theorem clear_abscissa (G : RationalOrdinate) :
    ∃ (d : (Polynomial L)) (P : Ordinate), d≠0 ∧ intoFraction P=C (C (incl d))*G := by
  classical
  let S := G.support.sigma (fun i => (G.coeff i).support)
  let coeffs (x : Σ _ : ℕ, ℕ) : FX := (G.coeff x.1).coeff x.2
  let den := IsLocalization.commonDenom (nonZeroDivisors (Polynomial L)) S coeffs
  let ints := IsLocalization.integerMultiple (nonZeroDivisors (Polynomial L)) S coeffs
  let value (i j : ℕ) : (Polynomial L) := if h : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ S then ints ⟨⟨i,j⟩,h⟩ else 0
  let raw : Ordinate :=
    ∑ i∈G.support, monomial i (∑ j∈(G.coeff i).support, monomial j (value i j))
  let P := raw.map Bivariate.swap.toRingHom
  have degree (i j : ℕ) : (raw.coeff i).coeff j = value i j := by
    by_cases hi : i∈G.support
    · by_cases hj : j∈(G.coeff i).support
      · simp [raw, Polynomial.finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
          hi, hj]
      · have hnot : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∉ S := fun m => hj (Finset.mem_sigma.mp m).2
        simp [raw, Polynomial.finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
          hi, hj, value, hnot]
    · have hnot : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∉ S := fun m => hi (Finset.mem_sigma.mp m).1
      simp [raw, Polynomial.finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        hi, value, hnot]
  refine ⟨den,P,nonZeroDivisors.coe_ne_zero den,?_⟩
  ext i j
  rw [coeff_into,show P.coeff i=Bivariate.swap (raw.coeff i) from coeff_map ..,
    Bivariate.swap_swap_apply, degree, coeff_C_mul, coeff_C_mul]
  by_cases h : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ S
  · have prop := IsLocalization.map_integerMultiple (nonZeroDivisors (Polynomial L)) S coeffs ⟨⟨i,j⟩,h⟩
    change incl (ints ⟨⟨i,j⟩,h⟩)=(den : (Polynomial L)) • (G.coeff i).coeff j at prop
    rw [Algebra.smul_def] at prop
    simpa only [value, dite_eq_left h] using prop
  · have zero : (G.coeff i).coeff j=0 := by
      by_contra ne
      have hj := mem_support_iff.mpr ne
      exact h (Finset.mem_sigma.mpr ⟨mem_support_iff.mpr (fun z => by simpa [z] using ne),hj⟩)
    simp [value, h,zero]
def specialize (P : Ordinate) (z : L) : Polynomial (Polynomial L) :=
  P.map (mapRingHom (evalRingHom z))
theorem eval_swap {F : Type*} [Field F] (Q : Polynomial (Polynomial F)) (z : F) :
    (Bivariate.swap Q).eval (C z) = Q.map (evalRingHom z) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, eval_add, hP, hQ, Polynomial.map_add]
  | monomial n a =>
    rw [Bivariate.swap_monomial, eval_mul, eval_C, eval_map_apply, map_monomial,
      coe_evalRingHom, C_mul_X_pow_eq_monomial]
theorem specialize_into (P : Ordinate) (z : L) :
    (intoFraction P).map (evalRingHom (incl (C z)))=(specialize P z).map incl := by
  ext i
  simp only [intoFraction, specialize, coeff_map, RingHom.comp_apply, coe_mapRingHom,
    coe_evalRingHom, eval_map]
  change (Bivariate.swap (P.coeff i)).eval₂ incl (incl (C z)) =
    incl ((P.coeff i).map (evalRingHom z))
  have mapped := Polynomial.hom_eval₂ (p := Bivariate.swap (P.coeff i))
    (f := RingHom.id (Polynomial L)) (g := incl) (C z)
  rw [RingHom.comp_id] at mapped
  rw [← mapped]
  exact congrArg incl (eval_swap (P.coeff i) z)
private theorem z_coeff (P : Ordinate) (i j : ℕ) :
    ((zView P).coeff j).coeff i = (Bivariate.swap (P.coeff i)).coeff j := by
  change ((Bivariate.swap (P.map Bivariate.swap.toRingHom)).coeff j).coeff i =
    (Bivariate.swap (P.coeff i)).coeff j
  rw [CurvatureSquares.coeff_swap, coeff_map]
  rfl
theorem integral_project_with_width (f : Equation) (nz : f≠0) (small : (f.coeff f.natDegree).degreeOf 0 < p)
    (width : ℕ) (coeffs : ∀ i,((project f).coeff i).natDegree≤width) :
    ∃ (d : (Polynomial L)) (P : Ordinate), d≠0 ∧ P≠0 ∧ P.natDegree=f.natDegree ∧
      (zView P).natDegree≤width ∧
      ∀ z : K, (specialize P (algebraMap K L z)).map incl = C (incl d)*f.map (graphEval z) := by
  obtain ⟨d,P,hd,eq⟩ := clear_abscissa (project f)
  have dn : incl d≠0 := (map_ne_zero_iff incl incl_inj).mpr hd
  have pn : project f≠0 := by
    intro z
    have hl := degree_project f small
    unfold project at z
    have killed := congrArg (fun V : RationalOrdinate => V.coeff f.natDegree) z
    have hp : graph f.leadingCoeff≠0 :=
      K1_14.frobeniusGraph_ne_zero p (by decide) _ (leadingCoeff_ne_zero.mpr nz)
        small
    exact hp (by simpa only [coeff_map,coeff_natDegree,coeff_zero] using killed)
  refine ⟨d,P,hd,fun h => ?_,?_,?_,?_⟩
  · rw [h,intoFraction,Polynomial.map_zero] at eq
    exact (mul_ne_zero (C_ne_zero.mpr (C_ne_zero.mpr dn)) pn) eq.symm
  · rw [← into_degree P,eq,natDegree_C_mul (C_ne_zero.mpr dn),degree_project f small]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.ext
    intro i
    rw [z_coeff,coeff_zero]
    apply incl_inj
    rw [← coeff_into,eq,coeff_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      ((coeffs i).trans_lt hj),mul_zero,map_zero]
  · intro z
    have label : incl (C (algebraMap K L z))=seedEmbedding z := rfl
    rw [← specialize_into, label, eq, Polynomial.map_mul, Polynomial.map_C, specialize_project]
    simp only [coe_evalRingHom, eval_C]
theorem integral_project (f : Equation) (nz : f≠0) {x y : ℕ} (small : x < p)
    (hx : ∀ i, (f.coeff i).degreeOf 0 ≤ x) (hy : ∀ i, (f.coeff i).degreeOf 1 ≤ y) :
    ∃ (d : (Polynomial L)) (P : Ordinate), d≠0 ∧ P≠0 ∧ P.natDegree=f.natDegree ∧
      (zView P).natDegree≤x+p*y ∧
      ∀ z : K, (specialize P (algebraMap K L z)).map incl = C (incl d)*f.map (graphEval z) :=
  integral_project_with_width f nz ((hx _).trans_lt small) _ (projected_coeff f hx hy)
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionProjection
end

section
section Merged_R6960RetainedCompressionFactors
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Finset
open K1 (K p)
open K1_14 (L FX Equation graphEval atX liftPoly)
open CurvatureSquares (Ordinate zView zView_inj ordEval)
open RetainedShortening (Word)
open scoped Polynomial
structure MarkedFiber (P : Ordinate) (z : L) (S : (Polynomial L)) : Prop where
  full : (specialize P z).natDegree=P.natDegree
  separable : ((specialize P z).map incl).Separable
  root : (specialize P z).eval S=0
theorem split_fibre {P Q : Ordinate} {z : L} {S : (Polynomial L)}
    (pn : P≠0) (qn : Q≠0) (H : MarkedFiber (P*Q) z S) :
    MarkedFiber P z S ∨ MarkedFiber Q z S := by
  have eq : specialize (P*Q) z=specialize P z*specialize Q z := by simp [specialize]
  have pair : ((specialize P z).map incl*(specialize Q z).map incl).Separable := by
    simpa only [eq,Polynomial.map_mul] using H.separable
  have left := pair.of_mul_left
  have right := pair.of_mul_right
  have pz : specialize P z≠0 := fun h => left.ne_zero (by rw [h,Polynomial.map_zero])
  have qz : specialize Q z≠0 := fun h => right.ne_zero (by rw [h,Polynomial.map_zero])
  have sum := H.full
  rw [eq,natDegree_mul pn qn,natDegree_mul pz qz] at sum
  have pl : (specialize P z).natDegree≤P.natDegree := natDegree_map_le
  have ql : (specialize Q z).natDegree≤Q.natDegree := natDegree_map_le
  have zr := H.root
  rw [eq,eval_mul,mul_eq_zero] at zr
  exact zr.imp (fun root => ⟨by omega,left,root⟩) (fun root => ⟨by omega,right,root⟩)
theorem aggregate {ι : Type*} (P : Ordinate) (T : Finset ι) (z : ι → L) (S : ι → Polynomial L)
    (rate additive : ℕ) (nz : P≠0)
    (marks : ∀ γ∈T, MarkedFiber P (z γ) (S γ))
    (price : ∀ Q : Ordinate, Irreducible Q → Q∣P → ∀ U⊆T,
      (∀ γ∈U, MarkedFiber Q (z γ) (S γ)) →
      U.card≤rate*(zView Q).natDegree+additive*Q.natDegree) :
    T.card≤rate*(zView P).natDegree+additive*P.natDegree := by
  classical
  induction P using WfDvdMonoid.induction_on_irreducible generalizing T with
  | zero => exact (nz rfl).elim
  | unit P unit =>
    have empty : T=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      have units : IsUnit (specialize P (z γ)) :=
        unit.map (mapRingHom (mapRingHom (evalRingHom (z γ))))
      exact (units.map (evalRingHom (S γ))).ne_zero (marks γ hγ).root
    simp [empty]
  | mul Q P qn irr ih =>
    let U := T.filter (fun γ => MarkedFiber Q (z γ) (S γ))
    let V := T\U
    have us : U⊆T := filter_subset _ _
    have vs : V⊆T := sdiff_subset
    have pU := ih _ qn (fun γ hγ => (mem_filter.mp hγ).2)
      (fun f hI hD R hR hM => price f hI (hD.trans (show Q ∣ P*Q from ⟨P, mul_comm P Q⟩)) R (hR.trans us) hM)
    have pV := price P irr (show P ∣ P*Q from ⟨Q,rfl⟩) V vs (by
      intro γ hγ
      exact (split_fibre irr.ne_zero qn (marks γ (vs hγ))).resolve_right
        (fun h => (mem_sdiff.mp hγ).2 (mem_filter.mpr ⟨vs hγ,h⟩)))
    change U.card≤rate*(zView Q).natDegree+additive*Q.natDegree at pU
    have sum := card_sdiff_add_card_eq_card us
    change V.card+U.card=T.card at sum
    rw [map_mul,natDegree_mul ((map_ne_zero_iff _ zView_inj).mpr irr.ne_zero)
      ((map_ne_zero_iff _ zView_inj).mpr qn),natDegree_mul irr.ne_zero qn]
    simp only [Nat.mul_add]
    omega
theorem no_zero_degree {P : Ordinate} {z : L} {S : (Polynomial L)}
    (H : MarkedFiber P z S) : 0<P.natDegree := by
  by_contra! hm
  have hz : (specialize P z).natDegree=0 := H.full.trans (Nat.eq_zero_of_le_zero hm)
  have eq := eq_C_of_natDegree_eq_zero hz
  have h := H.root
  rw [eq,eval_C] at h
  exact H.separable.ne_zero (by rw [eq,h,C_0,Polynomial.map_zero])
private theorem specialize_constant {P : Ordinate} (zero : (zView P).natDegree=0) (z : L) :
    specialize P z=specialize P 0 := by
  apply Polynomial.map_injective incl (IsFractionRing.injective (Polynomial L) FX)
  rw [← specialize_into,← specialize_into]
  ext i
  have coeffz : (Bivariate.swap (P.coeff i)).natDegree=0 :=
    Nat.eq_zero_of_le_zero ((CurvatureSquares.coeff_caps P i).2.trans (zero.le))
  have eq : (intoFraction P).coeff i=C (incl ((Bivariate.swap (P.coeff i)).coeff 0)) := by
    simp only [intoFraction,coeff_map,RingHom.comp_apply,coe_mapRingHom]
    change (Bivariate.swap (P.coeff i)).map incl = _
    conv_lhs => rw [eq_C_of_natDegree_eq_zero coeffz]
    rw [Polynomial.map_C]
  simp only [coeff_map,coe_evalRingHom,eq,eval_C]
theorem constant_price {ι : Type*} (P : Ordinate) (T : Finset ι)
    (z : ι → L) (S : ι → Polynomial L) (inj : Set.InjOn S (T:Set ι))
    (zero : (zView P).natDegree=0) (marks : ∀ γ∈T, MarkedFiber P (z γ) (S γ)) :
    T.card≤P.natDegree := by
  classical
  rcases T.eq_empty_or_nonempty with em | ⟨γ,hγ⟩
  · simp [em]
  let Q := specialize P 0
  have qn : Q≠0 := by
    intro ne
    have h := (marks γ hγ).separable.ne_zero
    rw [specialize_constant zero,show specialize P 0=0 from ne,Polynomial.map_zero] at h
    exact h rfl
  have D : Q.natDegree=P.natDegree := by
    simpa only [specialize_constant zero (z γ),Q] using (marks γ hγ).full
  rw [← D, ← card_image_of_injOn inj]
  apply Polynomial.card_le_degree_of_subset_roots (p:=Q)
  intro v hv
  obtain ⟨η,hη,rfl⟩ := mem_image.mp hv
  exact (Polynomial.mem_roots qn).mpr (by
    simpa only [Polynomial.IsRoot,specialize_constant zero (z η),Q] using (marks η hη).root)
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionFactors
section Merged_R6960MarkedEvaluationLedger
namespace Lower6960.MarkedEvaluation
open RetainedCompression
def rate (e:ℕ) := (9*e+2)*(e-1)+2*e-1
theorem price {N e s t loss obstructions ordinary meromorphic rank pole : ℕ}
    (positive : 0<s) (ep : 0<e) (rank_bound : rank+s≤e*s)
    (collision : loss≤8*s*t) (surface : obstructions≤s+s*t) (constants : s≤ordinary)
    (lift : N*s+ordinary≤loss+obstructions+meromorphic)
    (generated : meromorphic≤rank+pole) (orbit : e*pole≤N*rank) :
    N≤9*e*t+e*(e-1) := by
  have before : N*s+ordinary ≤ 8*s*t+(s+s*t)+(rank+pole) :=
    lift.trans (Nat.add_le_add (Nat.add_le_add collision surface) generated)
  have cancel : N*s ≤ 8*s*t+s*t+rank+pole := by omega
  have scaled := Nat.mul_le_mul_left e cancel
  have share := Nat.mul_le_mul_left N rank_bound
  have rankCost:=Nat.mul_le_mul_left e rank_bound
  have first : (N*s)*e ≤ (8*s*t+s*t)*e+e*rank+N*rank := by
    calc _ = e*(N*s) := Nat.mul_comm ..
         _ ≤ _ := scaled.trans (by nlinarith only [orbit])
  have paid : N*s+s*e≤9*e*t*s+(e*e)*s := by nlinarith only [first,share,rankCost]
  have equal : 9*e*t*s+(e*e)*s=(9*e*t+e*(e-1))*s+s*e := by
    obtain ⟨k,eq⟩:=Nat.exists_eq_succ_of_ne_zero ep.ne'
    rw [eq,Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
  rw [equal] at paid
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right paid) positive
end Lower6960.MarkedEvaluation
end Merged_R6960MarkedEvaluationLedger
end
end GroupLegacyPart221

section GroupLegacyPart222
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960SheetDeterminant
noncomputable section
namespace Lower6960.SheetDeterminant
open Polynomial Finset Matrix
open scoped BigOperators Matrix Polynomial
variable {R : Type*} [CommRing R] [IsLocalRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section
variable {K : Type*} [Field K] {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
theorem base_parameter_order (φ : (Polynomial K) →+* O) (z : K) (π : O) (nonzero : π≠0)
    (rz : IsLocalRing.residue O π=0)
    (uniform : φ (Polynomial.X-C z)=π) {P : (Polynomial K)} (hn : P≠0) (n : ℕ) :
    π^n∣φ P ↔ n≤P.rootMultiplicity z := by
  let ρ := (IsLocalRing.residue O).comp φ
  have ev : ρ=(ρ.comp C).comp (evalRingHom z) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [RingHom.comp_apply]
    · have x : ρ (Polynomial.X-C z)=0 := by change (IsLocalRing.residue O) (φ _)=0; rw [uniform,rz]
      simpa only [RingHom.comp_apply,coe_evalRingHom,eval_X] using sub_eq_zero.mp (map_sub ρ _ _ ▸ x)
  obtain ⟨Q,fac,rest⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn z
  have value : Q.eval z≠0 := fun root=>rest (dvd_iff_isRoot.mpr root)
  have uq : IsUnit (φ Q) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ Q≠0
    calc ρ Q = (ρ.comp C) (Q.eval z) := DFunLike.congr_fun ev Q
         _ ≠ 0 := (map_ne_zero_iff _ (ρ.comp C).injective).mpr value
  have φP := congrArg φ fac
  simp only [map_mul,map_pow,uniform] at φP
  have nu : ¬IsUnit π := fun u=>(u.map (IsLocalRing.residue O)).ne_zero rz
  rw [φP,uq.dvd_mul_right,pow_dvd_pow_iff nonzero nu]
end
end Lower6960.SheetDeterminant
end
end Merged_R6960SheetDeterminant
section Merged_R6960SheetNorm
noncomputable section
namespace Lower6960.SheetNorm
open Polynomial Finset
open scoped Polynomial BigOperators
variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
abbrev Infinity (K : Type*) [Field K] [DecidableEq (RatFunc K)] :=
  (RatFunc.inftyValuation K).valuationSubring
variable {E : Type*} [Field E] [Algebra (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
  [Algebra (Polynomial K) E] [IsScalarTower (Polynomial K) (RatFunc K) E]
  [Algebra (Infinity K) E] [IsScalarTower (Infinity K) (RatFunc K) E]
theorem polynomial_norm (m : E) (nz : m≠0) (finite : IsIntegral (Polynomial K) m) (b : ℕ)
    (infty : IsIntegral (Infinity K) (m/algebraMap (RatFunc K) E (RatFunc.X^b))) :
    ∃ P : (Polynomial K), P≠0 ∧ algebraMap (Polynomial K) (RatFunc K) P=Algebra.norm (RatFunc K) m ∧
      P.natDegree≤Module.finrank (RatFunc K) E*b := by
  let d:=Module.finrank (RatFunc K) E
  obtain ⟨P,hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm (RatFunc K) finite)
  have hn : P≠0 := by
    intro zero
    have ne := (Algebra.norm_ne_zero_iff (R:=RatFunc K)).mpr nz
    exact ne (by rw [←hP,zero,map_zero])
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm (RatFunc K) infty)
  have atInfinity : RatFunc.inftyValuation K (algebraMap (Infinity K) (RatFunc K) v)≤1 := v.property
  rw [hv,div_eq_mul_inv,map_mul,Algebra.norm_inv,Algebra.norm_algebraMap,←hP,←pow_mul,
    ←div_eq_mul_inv] at atInfinity
  let W : (Polynomial K) := Polynomial.X ^ (b*d)
  have wn : W≠0 := pow_ne_zero _ X_ne_zero
  have we : algebraMap (Polynomial K) (RatFunc K) W = RatFunc.X^(b*d) := by simp [W,RatFunc.algebraMap_X]
  change RatFunc.inftyValuation K ((algebraMap (Polynomial K) (RatFunc K) P)/(RatFunc.X^(b*d)))≤1 at atInfinity
  rw [←we,map_div₀,div_le_one₀] at atInfinity
  · change RatFunc.inftyValuationDef K (algebraMap (Polynomial K) (RatFunc K) P) ≤
        RatFunc.inftyValuationDef K (algebraMap (Polynomial K) (RatFunc K) W) at atInfinity
    rw [RatFunc.inftyValuation.polynomial _ hn,RatFunc.inftyValuation.polynomial _ wn,
      WithZero.exp_le_exp,Int.ofNat_le] at atInfinity
    exact ⟨P,hn,hP,by simpa [W,d,Nat.mul_comm b] using atInfinity⟩
  · exact (RatFunc.inftyValuation K).pos_iff.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr wn)
abbrev Aut (K E : Type*) [Field K] [Field E] [Algebra (RatFunc K) E] := E ≃ₐ[RatFunc K] E
end Lower6960.SheetNorm
end
end Merged_R6960SheetNorm
section Merged_R6960MarkedEvaluationDeterminant
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open Finset Matrix Polynomial
open scoped Matrix BigOperators Polynomial
theorem cleared_rows {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
    (π:R) (A:Matrix J J R) (rows:Finset J) (row : ∀ i∈rows,∀ j,π∣A i j) : π^rows.card∣A.det := by
  classical
  let c (i:J):=if i∈rows then π else 1
  have factors (i j:J) : c i∣A i j := by
    by_cases h:i∈rows
    · simpa [c,h] using row i h j
    · simp [c,h]
  choose B eq using factors
  have mat : A=Matrix.of (fun i j=>c i*B i j) := Matrix.ext (fun i j=>eq i j)
  have product : (∏ i,c i)=π^rows.card := by
    simp [c]
  rw [mat,Matrix.det_mul_column,product]
  exact dvd_mul_right ..
theorem row_average {G J : Type*} [Group G] [Fintype G] [Fintype J] (I:J→Type*)
    [∀ j,Fintype (I j)] [∀ j,DecidableEq (I j)] [∀ j,MulAction G (I j)]
    [∀ j,MulAction.IsPretransitive G (I j)] (e:ℕ) (degree:∀ j,Fintype.card (I j)=e)
    (pick mark:∀ j,I j) :
    e*(∑ g:G,(Finset.univ.filter (fun j=>g • pick j≠mark j)).card)=
      Fintype.card G*((e-1)*Fintype.card J) := by
  classical
  let b (g:G) (j:J):ℕ:=if g • pick j≠mark j then 1 else 0
  have each (j:J) : e*(∑g:G,b g j)=Fintype.card G*(e-1) := by
    have eq:=MarkedSheet.omission (G:=G) ({mark j}:Finset (I j)) (pick j)
    simpa only [degree,Finset.card_singleton,Finset.mem_singleton,b] using eq
  calc _ = e*(∑g:G,∑j:J,b g j) := by simp only [b,Finset.sum_boole, Nat.cast_id]
       _ = ∑j:J,e*(∑g:G,b g j) := by rw [Finset.sum_comm,Finset.mul_sum]
       _ = _ := by simp only [each,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]; ring
theorem pole_degree {K G J : Type*} [Field K] [Group G] [Fintype G] [Fintype J] [DecidableEq J]
    (e d : ℕ) (ep : 0<e) (T:Finset K) (P:(Polynomial K)) (nz:P≠0)
    (cap : P.natDegree+Fintype.card G*d≤Fintype.card G*(T.card*Fintype.card J))
    (O:K→Type*) [∀ z,CommRing (O z)] [∀ z,IsDomain (O z)] [∀ z,IsLocalRing (O z)]
    (φ:∀ z,(Polynomial K)→+*O z) (π:∀z,O z) (place:∀ z∈T,π z≠0 ∧ IsLocalRing.residue _ (π z)=0 ∧ φ z (Polynomial.X-C z)=π z)
    (A:∀ z,G→Matrix J J (O z)) (rows:K→G→Finset J)
    (norm:∀ z∈T,φ z P=∏g:G,(A z g).det)
    (hits:∀ z∈T,∀g,∀i∈rows z g,∀j,π z∣A z g i j)
    (avg:∀ z∈T,e*(∑g:G,(rows z g).card)=Fintype.card G*((e-1)*Fintype.card J)) :
    e*d≤T.card*Fintype.card J := by
  classical
  have atZ (z) (hz:z∈T) : Fintype.card G*((e-1)*Fintype.card J)≤e*P.rootMultiplicity z := by
    have dv : π z^(∑g:G,(rows z g).card)∣φ z P := by
      rw [norm z hz,←Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun g _=>cleared_rows (π z) _ _ (hits z hz g))
    have pz:=place z hz
    exact (avg z hz) ▸ Nat.mul_le_mul_left e
      ((SheetDeterminant.base_parameter_order (φ z) z (π z) pz.1 pz.2.1 pz.2.2 nz _).mp dv)
  have total := Finset.sum_le_sum atZ
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at total
  simp only [Nat.cast_id] at total
  have low:=total.trans (Nat.mul_le_mul_left e
    (ProximityPrize.SubmissionLower.MatrixRootMultiplicity.sum_rootMultiplicity_le_natDegree P T))
  have high:=Nat.mul_le_mul_left e cap
  have es : e-1+1=e := Nat.sub_add_cancel ep
  have sh : Fintype.card G * (e*d) ≤ Fintype.card G*(T.card*Fintype.card J) := by
    have expand : Fintype.card G*(T.card*Fintype.card J)*e =
        T.card*(Fintype.card G*((e-1)*Fintype.card J))+Fintype.card G*(T.card*Fintype.card J) := by
      conv_lhs => rhs; rw [←es]
      ring
    nlinarith only [low,high,expand]
  exact Nat.le_of_mul_le_mul_left sh Fintype.card_pos
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedEvaluationDeterminant
section Merged_R6960MarkedEvaluationNorm
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open Polynomial Algebra Module Finset Matrix
open scoped Polynomial BigOperators
variable {K E : Type*} [Field K] [DecidableEq (RatFunc K)] [Field E]
  [Algebra (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
  [Algebra (Polynomial K) E] [IsScalarTower (Polynomial K) (RatFunc K) E]
  [Algebra (SheetNorm.Infinity K) E] [IsScalarTower (SheetNorm.Infinity K) (RatFunc K) E]
theorem norm_degree (v:E) (nz:v≠0) (finite:IsIntegral (Polynomial K) v) (b d:ℕ)
    (inf:IsIntegral (SheetNorm.Infinity K) ((algebraMap (RatFunc K) E RatFunc.X)^d*v/
      algebraMap (RatFunc K) E (RatFunc.X^b))) :
    ∃ P:(Polynomial K),P≠0 ∧ algebraMap (Polynomial K) (RatFunc K) P=norm (RatFunc K) v ∧
      P.natDegree+finrank (RatFunc K) E*d≤finrank (RatFunc K) E*b := by
  let ι:=algebraMap (RatFunc K) E
  let j:=algebraMap (Polynomial K) (RatFunc K)
  have xi:IsIntegral (Polynomial K) (ι RatFunc.X) := by
    rw [←RatFunc.algebraMap_X,←IsScalarTower.algebraMap_apply]; exact isIntegral_algebraMap
  have xn:ι RatFunc.X≠0 := (map_ne_zero_iff _ ι.injective).mpr RatFunc.X_ne_zero
  obtain ⟨Q,qn,hq,degree⟩:=SheetNorm.polynomial_norm ((ι RatFunc.X)^d*v)
    (mul_ne_zero (pow_ne_zero _ xn) nz) ((xi.pow _).mul finite) b inf
  obtain ⟨P,hP⟩:=IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm (RatFunc K) finite)
  have pn:P≠0 := by
    intro zero; apply (Algebra.norm_ne_zero_iff (R:=RatFunc K)).mpr nz; rw [←hP,zero,map_zero]
  have eq : Q=(Polynomial.X:(Polynomial K))^(d*finrank (RatFunc K) E)*P := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    simp only [hq,ι,map_mul,map_pow,RatFunc.algebraMap_X,hP,Algebra.norm_algebraMap,←pow_mul,Nat.mul_comm d]
  rw [eq,natDegree_mul (pow_ne_zero _ X_ne_zero) pn,natDegree_pow,natDegree_X,mul_one] at degree
  exact ⟨P,pn,hP,by simpa only [Nat.mul_comm d,Nat.add_comm] using degree⟩
theorem conjugate_bound [IsGalois (RatFunc K) E] {J : Type*} [Fintype J] [DecidableEq J]
    (e d:ℕ) (ep:0<e) (T:Finset K) (B:Matrix J J E)
    (det:B.det≠0) (finite:IsIntegral (Polynomial K) B.det)
    (inf:IsIntegral (SheetNorm.Infinity K) ((algebraMap (RatFunc K) E RatFunc.X)^d*B.det/
      algebraMap (RatFunc K) E (RatFunc.X^(T.card*Fintype.card J))))
    (O:K→Type*) [∀ z,CommRing (O z)] [∀ z,IsDomain (O z)] [∀ z,IsLocalRing (O z)]
    (φ:∀z,(Polynomial K)→+*O z) (incl:∀z,O z→+*E) (inj:∀z,Function.Injective (incl z))
    (base:∀z,(incl z).comp (φ z)=(algebraMap (RatFunc K) E).comp (algebraMap (Polynomial K) (RatFunc K)))
    (π:∀z,O z) (place:∀ z∈T,π z≠0 ∧ IsLocalRing.residue _ (π z)=0 ∧ φ z (Polynomial.X-C z)=π z)
    (A:∀z,SheetNorm.Aut K E→Matrix J J (O z)) (row:K→SheetNorm.Aut K E→Finset J)
    (lift:∀ z∈T,∀g i j,incl z (A z g i j)=g (B i j))
    (outside:∀ z∈T,∀g,∀i∈row z g,∀j,π z∣A z g i j)
    (count:∀ z∈T,e*(∑g:SheetNorm.Aut K E,(row z g).card)=
      Fintype.card (SheetNorm.Aut K E)*((e-1)*Fintype.card J)) :
    e*d≤T.card*Fintype.card J := by
  obtain ⟨P,pn,eq,cap⟩:=norm_degree B.det det finite _ _ inf
  have size:Fintype.card (SheetNorm.Aut K E)=finrank (RatFunc K) E := by
    rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank]
  apply pole_degree e d ep T P pn (size ▸ cap) O φ π place A row _ outside count
  intro z hz
  apply inj z
  have mapP := DFunLike.congr_fun (base z) P
  change incl z (φ z P)=algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) P) at mapP
  rw [mapP,eq,Algebra.norm_eq_prod_automorphisms,map_prod]
  apply Finset.prod_congr rfl
  intro g _
  rw [RingHom.map_det,AlgEquiv.map_det]
  exact congrArg Matrix.det (Matrix.ext (fun i j=>(lift z hz g i j).symm))
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedEvaluationNorm
section Merged_R6960MarkedPrimitiveMinor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open Polynomial Module Matrix Finset
open scoped Polynomial Matrix BigOperators
variable {k I J : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
local notation "F" => FractionRing (Polynomial k)
local notation "ι" => algebraMap (Polynomial k) F
theorem primitive_minor (M:Matrix I J F) (full:∃ pick:I↪J,(M.submatrix id pick).det≠0)
    (independent:LinearIndependent k M.col) :
    ∃ (Q:Matrix I J (Polynomial k)) (T:Matrix J I (Polynomial k)) (B:Matrix I I F) (pick:I↪J),
      Q*T=1 ∧ M=B*Q.map ι ∧ B=M*T.map ι ∧ (Q.submatrix id pick).det≠0 ∧
      Fintype.card J≤Fintype.card I+(Q.submatrix id pick).det.natDegree := by
  classical
  obtain ⟨Q,T,B,d,idQ,represent,degrees,lead⟩:=
    P1_7_1_1_2.exists_reduced_rows M (P1_7_1_1_2.exists_split_rows M full)
  obtain ⟨pick,nz,maximal⟩:=P1_7_1_1_2.exists_minor_of_degree_sum Q d degrees lead
  have back : B=M*T.map ι := by
    rw [represent,Matrix.mul_assoc,←Matrix.map_mul,idQ,Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one]
  let V:=fun i=>degreeLT k (d i+1)
  let col (j:J) (i:I):V i:=⟨Q i j, by
    apply mem_degreeLT.mpr
    exact (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (degrees i j)))⟩
  let coeff (i:I) : V i→ₗ[k]F :=
    (IsScalarTower.toAlgHom k (Polynomial k) F).toLinearMap.comp (degreeLT k (d i+1)).subtype
  let values : (∀i,V i)→ₗ[k](I→F):=LinearMap.pi (fun i=>(coeff i).comp (LinearMap.proj i))
  let forward:=((Matrix.toLin' B).restrictScalars k).comp values
  have eq : forward ∘ col=M.col := by
    funext j i
    change (B*ᵥ(fun l=>ι (Q l j))) i=M i j
    rw [represent]; rfl
  have indep : LinearIndependent k col := LinearIndependent.of_comp forward (eq ▸ independent)
  let finite (i:I) : Module.Finite k (V i) := Module.Finite.of_basis (degreeLT.basis k (d i+1))
  have count:=indep.fintype_card_le_finrank
  have dim (i:I):finrank k (V i)=d i+1 := by simpa only [Fintype.card_fin] using finrank_eq_card_basis (degreeLT.basis k (d i+1))
  rw [Module.finrank_pi_fintype] at count
  simp only [dim,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at count
  exact ⟨Q,T,B,pick,idQ,represent,back,nz,by omega⟩
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedPrimitiveMinor
section Merged_R6960MarkedHorizontalRows
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open Polynomial Module Matrix LinearMap Finset
open scoped Polynomial Matrix BigOperators
open P1_7_1_1_2 (exists_full_minor)
variable {k K I J:Type} [Field k] [Infinite k] [Field K] [Algebra k K]
  [Fintype I] [Fintype J] [DecidableEq J]
theorem translated_minor (P:Matrix I J (Polynomial K)) (li:LinearIndependent K P.col) :
    ∃ N:ℕ, ∃ shifts:Fin N ↪ k, ∃ rows:J↪(Fin N×I),
      (Matrix.of (fun u v:J=>Polynomial.taylor (algebraMap k K (shifts (rows u).1)) (P (rows u).2 v))).det≠0 := by
  classical
  let m:=Finset.univ.sup (fun ij:I×J=>(P ij.1 ij.2).natDegree)
  let pts:Fin (m+1)↪k := Fin.valEmbedding.trans (Infinite.natEmbedding k)
  let val:Fin (m+1)↪K := pts.trans ⟨_,(algebraMap k K).injective⟩
  let V:=degreeLT K (m+1)
  let C (j:J) (i:I):V:=⟨P i j,mem_degreeLT.mpr (degree_le_natDegree.trans_lt
    (by exact_mod_cast Nat.lt_succ_of_le (show (P i j).natDegree≤m from Finset.le_sup (f:=fun ij:I×J=>(P ij.1 ij.2).natDegree) (Finset.mem_univ (i,j)))))⟩
  let proj:(I→V) →ₗ[K] (I→(Polynomial K)) := LinearMap.pi (fun i=>V.subtype.comp (LinearMap.proj i))
  have ic:LinearIndependent K C := LinearIndependent.of_comp proj li
  let eval:(I→V) →ₗ[K] ((Fin (m+1)×I)→K) := LinearMap.pi (fun i=>
    (Polynomial.leval (val i.1)).comp (V.subtype.comp (LinearMap.proj i.2)))
  have inj:Function.Injective eval := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u zero
    funext i;apply Subtype.ext
    by_contra nz
    let S:=Finset.univ.map val
    have roots : S⊆(u i).val.roots.toFinset := by
      intro x hx
      obtain ⟨a,_,rfl⟩:=Finset.mem_map.mp hx
      exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (congrFun zero (a,i)))
    have high:= (Finset.card_le_card roots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    have d:=(natDegree_lt_iff_degree_lt nz).mpr (mem_degreeLT.mp (u i).property)
    have card : S.card=m+1 := by simp [S]
    omega
  let test : Matrix (Fin (m+1)×I) J K := fun i j=>(P i.2 j).eval (val i.1)
  have independent : LinearIndependent K test.transpose.row := ic.map' eval (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨rows,good⟩:=P1_7_1_1_2.exists_full_minor test.transpose independent
  refine ⟨m+1,pts,rows,?_⟩
  intro vanish
  let M := Matrix.of (fun u v:J=>Polynomial.taylor (algebraMap k K (pts (rows u).1)) (P (rows u).2 v))
  have eq:(evalRingHom (0:K)).mapMatrix M=(test.transpose.submatrix _root_.id rows).transpose := by
    ext i j
    change (Polynomial.taylor _ _).eval 0=_
    rw [taylor_eval,zero_add];rfl
  apply good
  rw [←Matrix.det_transpose,←eq,←RingHom.map_det]
  exact (congrArg (evalRingHom (0:K)) vanish).trans (map_zero _)
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedHorizontalRows
section Merged_R6960MarkedHorizontalBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open Polynomial Module Matrix LinearMap
open scoped Polynomial Matrix BigOperators
open P1_7_1_1_2 (exists_full_minor)
variable {k K F E I J:Type} [Field k] [Infinite k] [Field K] [Algebra k K]
  [Field F] [Algebra (Polynomial K) F] [IsFractionRing (Polynomial K) F] [Algebra K F] [IsScalarTower K (Polynomial K) F]
  [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def translateField (F:Type) [Field F] [Algebra (Polynomial K) F] [IsFractionRing (Polynomial K) F] (a:K) : F≃+* F :=
  IsFractionRing.ringEquivOfRingEquiv (K:=F) (L:=F) (taylorEquiv a).toRingEquiv
theorem translate_polynomial (a:K) (p:(Polynomial K)) :
    translateField F a (algebraMap (Polynomial K) F p)=algebraMap (Polynomial K) F (taylor a p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem section_coordinates (b:Basis I F E) (v:J→E) (li:LinearIndependent K v) :
    ∃ N:ℕ,∃ shifts:Fin N↪k,∃ pick:J↪(Fin N×I),
      (Matrix.of (fun i j:J=>translateField F (algebraMap k K (shifts (pick i).1))
        (b.repr (v j) (pick i).2))).det≠0 := by
  classical
  let inc:=algebraMap (Polynomial K) F
  obtain ⟨d,h⟩:=IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Polynomial K))
    (fun z:I×J=>b.repr (v z.2) z.1)
  choose q eq using h
  let P:Matrix I J (Polynomial K):=fun i j=>q (i,j)
  have poly (i j):inc (P i j)=inc (d:(Polynomial K))*b.repr (v j) i := by
    simpa only [Algebra.smul_def] using eq (i,j)
  have dn:inc (d:(Polynomial K))≠0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  let lift:(I→(Polynomial K)) →ₗ[K] (I→F) := LinearMap.pi (fun i=>(IsScalarTower.toAlgHom K (Polynomial K) F).toLinearMap.comp (LinearMap.proj i))
  let invert:(I→F) →ₗ[F] E := (inc (d:(Polynomial K)))⁻¹ • b.equivFun.symm.toLinearMap
  let recover:= (invert.restrictScalars K).comp lift
  have coord (j) : lift (P.col j)=inc (d:(Polynomial K)) • b.equivFun (v j) := funext (fun i=>poly i j)
  have vector : recover ∘ P.col =v := by
    funext j
    change (inc (d:(Polynomial K)))⁻¹ • b.equivFun.symm (lift (P.col j))=v j
    rw [coord,map_smul,LinearEquiv.symm_apply_apply,inv_smul_smul₀ dn]
  obtain ⟨N,sh,rows,nonzero⟩:=translated_minor (k:=k) P (LinearIndependent.of_comp recover (vector ▸ li))
  refine ⟨N,sh,rows,?_⟩
  let scale (i:J):=translateField F (algebraMap k K (sh (rows i).1)) (inc (d:(Polynomial K)))
  let V:Matrix J J F:=fun i j=>translateField F (algebraMap k K (sh (rows i).1)) (b.repr (v j) (rows i).2)
  let M:Matrix J J (Polynomial K):=fun i j=>taylor (algebraMap k K (sh (rows i).1)) (P (rows i).2 j)
  have values : inc.mapMatrix M=Matrix.of (fun i j=>scale i*V i j) := by
    ext i j
    change inc (taylor _ _)=_
    rw [←translate_polynomial,poly,map_mul];rfl
  intro vanish
  have zero:=congrArg Matrix.det values
  rw [←RingHom.map_det,Matrix.det_mul_column] at zero
  change V.det=0 at vanish
  exact nonzero ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial K) F)).mp
    (zero.trans (by rw [vanish,mul_zero])))
theorem sheet_minor {H B C : Type} [Field H] [Field B] [Algebra H B] [Fintype C]
    {e:ℕ} (values:Matrix (C×Fin e) J H) (full:∃ pick:J↪(C×Fin e),(values.submatrix pick _root_.id).det≠0)
    (y:C→Fin e→B) (simple:∀c,Function.Injective (y c)) :
    let A:Matrix (C×Fin e) J B:=fun u j=>∑i:Fin e,algebraMap H B (values (u.1,i) j)*(y u.1 u.2)^i.val
    ∃ pick:J↪(C×Fin e),(A.submatrix pick _root_.id).det≠0 := by
  classical
  let A:Matrix (C×Fin e) J B:=fun u j=>∑i:Fin e,algebraMap H B (values (u.1,i) j)*(y u.1 u.2)^i.val
  obtain ⟨sel,sn⟩:=full
  have st: ((algebraMap H B).mapMatrix (values.submatrix sel _root_.id)).det≠0 := by
    rw [←RingHom.map_det];exact (map_ne_zero_iff _ (algebraMap H B).injective).mpr sn
  have inj : Function.Injective A.mulVec := by
    change Function.Injective A.mulVecLin
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have rows (c:C) (i:Fin e) : ∑ j,algebraMap H B (values (c,i) j)*w j=0 := by
      let coeff (d:Fin e):=∑ j,algebraMap H B (values (c,d) j)*w j
      have atRoot (t:Fin e) : (Matrix.vandermonde (y c)*ᵥcoeff) t=0 := by
        have z:=congrFun hw (c,t)
        change (∑ j,(∑d:Fin e,algebraMap H B (values (c,d) j)*(y c t)^d.val)*w j)=0 at z
        change (∑d:Fin e,(y c t)^d.val*(∑ j,algebraMap H B (values (c,d) j)*w j))=0
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul] at z
        simpa only [mul_left_comm,mul_assoc,mul_comm] using z
      have injV:=Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
        (Matrix.det_vandermonde_ne_zero_iff.mpr (simple c)).isUnit)
      have eq:coeff=0:=injV ((funext atRoot).trans (Matrix.mulVec_zero _).symm)
      exact congrFun eq i
    have vec:(algebraMap H B).mapMatrix (values.submatrix sel _root_.id) *ᵥ w=0 := funext (fun i=>rows _ _)
    apply ((Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr st.isUnit)))
    rwa [Matrix.mulVec_zero]
  have li : LinearIndependent B A.transpose.row := Matrix.mulVec_injective_iff.mp inj
  obtain ⟨pick,good⟩:=P1_7_1_1_2.exists_full_minor A.transpose li
  refine ⟨pick,?_⟩
  change (A.submatrix pick _root_.id).det≠0
  rw [←Matrix.det_transpose];exact good
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedHorizontalBasis
section Merged_R6960MarkedSheetFrame
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open Polynomial Module Matrix Algebra Finset
open scoped Polynomial Matrix BigOperators
variable {F E Ω : Type} [Field F] [Field E] [Algebra F E] [Field Ω]
private def atRoot (b:PowerBasis F E) (h:F→+*Ω) (y:Ω) (hy:(minpoly F b.gen).eval₂ h y=0) : E→+*Ω :=
  letI := h.toAlgebra
  (b.lift y hy).toRingHom
private theorem atRoot_base (b:PowerBasis F E) (h:F→+*Ω) (y:Ω) (hy:(minpoly F b.gen).eval₂ h y=0) (c:F) :
    atRoot b h y hy (algebraMap F E c)=h c := by
  letI:=h.toAlgebra
  exact (b.lift y hy).commutes c
private theorem atRoot_value (b:PowerBasis F E) (h:F→+*Ω) (y:Ω) (hy:(minpoly F b.gen).eval₂ h y=0) (v:E) :
    atRoot b h y hy v=∑ i:Fin b.dim,h (b.basis.repr v i)*y^i.val := by
  letI := h.toAlgebra
  conv_lhs => arg 2; rw [←b.basis.sum_repr v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,map_mul,atRoot_base,b.basis_eq_pow,map_pow]
  exact congrArg (h (b.basis.repr v i)*·) (congrArg (·^i.val) (b.lift_gen y hy))
variable {k K J:Type} [Field k] [Infinite k] [Field K] [Algebra k K]
  [Algebra (Polynomial K) F] [IsFractionRing (Polynomial K) F] [Algebra K F] [IsScalarTower K (Polynomial K) F]
  [Algebra K E] [IsScalarTower K F E] [Fintype J] [DecidableEq J]
theorem horizontal_frame_over {F' : Type} [Field F'] (exchange:F≃+*F')
    (b:PowerBasis F E) (simple:(minpoly F b.gen).Separable) (v:J→E) (li:LinearIndependent K v) :
    ∃ p:(Polynomial F'),p.Separable ∧ ∃ offsets:J→k, ∃ ev:J→(E→+*p.SplittingField),
      (∀j a,ev j (algebraMap F E a)=algebraMap F' p.SplittingField (exchange (translateField F (algebraMap k K (offsets j)) a))) ∧
      (Matrix.of (fun i j:J=>ev i (v j))).det≠0 := by
  classical
  obtain ⟨N,sh,pick,full⟩:=section_coordinates (k:=k) b.basis v li
  let τ (i:Fin N):=(translateField F (algebraMap k K (sh i))).trans exchange
  let q (i:Fin N):=(minpoly F b.gen).map (τ i).toRingHom
  let polys:=Finset.univ.image q
  let p:=∏ f∈polys,f
  have mon (i) : (q i).Monic := (minpoly.monic b.isIntegral_gen).map _
  have irr (i) : Irreducible (q i) :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv (τ i))).mpr (minpoly.irreducible b.isIntegral_gen)
  have sep : p.Separable := by
    apply Polynomial.separable_prod'
    · rintro _ ha _ hb ne
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb
      exact (irr i).coprime_iff_not_dvd.mpr
        (fun dv=>ne (eq_of_monic_of_associated (mon i) (mon j) ((irr i).associated_of_dvd (irr j) dv)))
    · rintro _ h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact simple.map
  let S:=p.SplittingField
  let incl:=algebraMap F' S
  have splits (i) : ((q i).map incl).Splits := by
    have dvd : q i∣p := Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem q (Finset.mem_univ i))
    exact Polynomial.Splits.of_dvd (SplittingField.splits p) ((Polynomial.map_ne_zero_iff incl.injective).mpr sep.ne_zero)
      (Polynomial.map_dvd incl dvd)
  have size (i) : Fintype.card ((q i).rootSet S)=b.dim := by
    rw [Polynomial.card_rootSet_eq_natDegree simple.map (splits i),show (q i).natDegree=(minpoly F b.gen).natDegree
      from natDegree_map_eq_of_injective (τ i).injective _,b.natDegree_minpoly]
  let idx (i) := Fintype.equivOfCardEq (show Fintype.card (Fin b.dim)=Fintype.card ((q i).rootSet S) by rw [size,Fintype.card_fin])
  let roots (i:Fin N) (j:Fin b.dim):S:=(idx i j).val
  have distinct (i) : Function.Injective (roots i) := Subtype.val_injective.comp (idx i).injective
  let emb (i:Fin N) := incl.comp (τ i).toRingHom
  have isRoot (i j) : (minpoly F b.gen).eval₂ (emb i) (roots i j)=0 := by
    have h := (Polynomial.mem_rootSet.mp (idx i j).property).2
    change (q i).eval₂ incl (roots i j)=0 at h
    rw [show q i=(minpoly F b.gen).map (τ i).toRingHom from rfl,eval₂_map] at h
    exact h
  let C:Matrix (Fin N×Fin b.dim) J F':=fun r j=>τ r.1 (b.basis.repr (v j) r.2)
  let before:Matrix J J F:=fun i j=>translateField F (algebraMap k K (sh (pick i).1)) (b.basis.repr (v j) (pick i).2)
  have mapped : (C.submatrix pick _root_.id).det≠0 := by
    change (exchange.toRingHom.mapMatrix before).det≠0
    rw [←RingHom.map_det];exact (map_ne_zero_iff _ exchange.injective).mpr full
  obtain ⟨r,det⟩:=sheet_minor C ⟨pick,mapped⟩ roots distinct
  let row (u:J):=atRoot b (emb (r u).1) (roots (r u).1 (r u).2) (isRoot (r u).1 (r u).2)
  refine ⟨p,sep,fun u=>sh (r u).1,row,fun j a=>atRoot_base ..,?_⟩
  let A:Matrix J J S:=fun i j=>∑ h:Fin b.dim, incl (C ((r i).1,h) j)*(roots (r i).1 (r i).2)^h.val
  have eqMat : (Matrix.of (fun i j:J=>row i (v j)))=A := by
    apply Matrix.ext
    intro i j
    exact atRoot_value b (emb (r i).1) (roots (r i).1 (r i).2) (isRoot (r i).1 (r i).2) (v j)
  rw [eqMat];exact det
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedSheetFrame
section Merged_R6960MarkedResidueRows
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open Polynomial Finset MulAction
open scoped BigOperators Polynomial
theorem distinct_residues {R k I:Type*} [CommRing R] [IsDomain R] [Field k]
    (ρ:R→+*k) (q:(Polynomial R)) (sep:(q.map ρ).Separable) (y:I→R) (inj:Function.Injective y)
    (root:∀i,q.eval (y i)=0) : Function.Injective (fun i=>ρ (y i)) := by
  intro i j eq
  by_contra ne
  obtain ⟨h,fac⟩:=dvd_iff_isRoot.mpr (root i)
  have other:h.eval (y j)=0 := by
    have hh:=root j
    rw [fac,eval_mul,eval_sub,eval_X,eval_C] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (inj.ne (Ne.symm ne)))
  obtain ⟨g,rest⟩:=dvd_iff_isRoot.mpr other
  have dvd : (Polynomial.X-C (ρ (y i)))^2 ∣ q.map ρ := by
    refine ⟨g.map ρ,?_⟩
    change ρ (y i)=ρ (y j) at eq
    simp only [fac,rest,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,eq,pow_two,mul_assoc]
  have unit:=sep.squarefree _ (by simpa only [pow_two] using dvd)
  exact (irreducible_X_sub_C _).not_isUnit unit
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E] [FiniteDimensional F E]
local notation "G" => E ≃ₐ[F] E
private theorem orbit_roots (y:E) : MulAction.orbit G y = (minpoly F y).rootSet E := by
  ext t
  rw [←Normal.minpoly_eq_iff_mem_orbit,Polynomial.mem_rootSet]
  have alg:IsIntegral F y:=Algebra.IsIntegral.isIntegral y
  constructor
  · intro eq
    exact ⟨minpoly.ne_zero alg,eq ▸ minpoly.aeval F t⟩
  · rintro ⟨_,root⟩
    exact minpoly.eq_of_root alg.isAlgebraic root
theorem actual_unmarked_rows {J U:Type*} [Fintype J] [DecidableEq J] (e:ℕ)
    (y:J→E) (degree:∀j,(minpoly F (y j)).natDegree=e)
    {O:Type*} [CommRing O] [IsDomain O] [IsLocalRing O] (incl:O→+*E) (inj:Function.Injective incl)
    (q:J→(Polynomial O)) (sep:∀j,((q j).map (IsLocalRing.residue O)).Separable)
    (lift:∀ j, MulAction.orbit G (y j)→O) (value:∀j i,incl (lift j i)=i.val)
    (root:∀j i,(q j).eval (lift j i)=0) (word:J→O)
    (π:O) (A:G→Matrix J U O)
    (annihilates:∀g i j, π∣(lift i ⟨g (y i),⟨g,rfl⟩⟩-word i)*A g i j) :
    ∃ rows:G→Finset J, (∀g,∀i∈rows g,∀j,π∣A g i j) ∧
      e*(∑g:G,(rows g).card)=Fintype.card G*((e-1)*Fintype.card J) := by
  classical
  let I (j:J):Type _:=↥(MulAction.orbit G (y j))
  let fint (j:J):Fintype (I j) := (Finite.finite_mulAction_orbit (M:=G) (y j)).fintype
  have card (j:J) : Fintype.card (I j)=e := by
    calc _ = Fintype.card ((minpoly F (y j)).rootSet E) := Fintype.card_congr
           (Equiv.cast (congrArg (fun s:Set E=>↥s) (orbit_roots (F:=F) (y j))))
         _ = _ := (Polynomial.card_rootSet_eq_natDegree (IsGalois.separable F (y j))
           ((inferInstance : Normal F E).splits (y j))).trans (degree j)
  let pick (j:J):I j:=⟨y j,MulAction.mem_orbit_self (y j)⟩
  let res:=IsLocalRing.residue O
  have separates (j:J) : Function.Injective (fun a:I j=>res (lift j a)) :=
    distinct_residues res (q j) (sep j) _ (fun a b eq=>Subtype.ext
      ((value j a).symm.trans ((congrArg incl eq).trans (value j b)))) (root j)
  let chosen (j:J) : I j := if h:∃a:I j,res (lift j a)=res (word j) then h.choose else pick j
  have off (j:J) (a:I j) (ne:a≠chosen j) : res (lift j a)≠res (word j) := by
    intro eq
    have existsHit : ∃t:I j,res (lift j t)=res (word j) := ⟨a,eq⟩
    apply ne
    apply separates j
    simpa [chosen,existsHit] using eq.trans existsHit.choose_spec.symm
  let rows (g:G):=Finset.univ.filter (fun j=>g • pick j ≠chosen j)
  refine ⟨rows,fun g i hi j=>?_,row_average I e card pick chosen⟩
  have nz := off i (g • pick i) (Finset.mem_filter.mp hi).2
  have unit : IsUnit (lift i (g • pick i)-word i) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [map_sub];exact sub_ne_zero.mpr nz)
  exact unit.dvd_mul_left.mp (annihilates g i j)
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedResidueRows
section Merged_R6960MarkedScalarPlace
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.MarkedEvaluation
open Polynomial IsLocalRing
open scoped Polynomial
variable (K Ω:Type) [Field K] [Field Ω] [Algebra (RatFunc K) Ω]
local notation "j" => algebraMap (Polynomial K) (RatFunc K)
local notation "ι" => algebraMap (RatFunc K) Ω
structure MarkPlace (z:K) where
  V : ValuationSubring Ω
  lift : (Polynomial K)→+*V
  value : ∀p,(lift p:Ω)=ι (j p)
  specialize : ∀p,residue V (lift p)=residue V (lift (C (p.eval z)))
def markPlace (z:K) : MarkPlace K Ω z := by
  apply Classical.choice
  let P:=RingHom.ker (evalRingHom z)
  letI : P.IsPrime:=RingHom.ker_isPrime _
  let A:=Localization.AtPrime P
  let b:=algebraMap (Polynomial K) A
  let f: A→+*Ω:=(algebraMap (RatFunc K) Ω).comp (CollisionTame.branchFractionHom P)
  obtain ⟨V,h,loc⟩:=IsLocalRing.exists_factor_valuationRing f
  let g:A→+*V:=f.codRestrict V.toSubring h
  let l:=g.comp b
  have hπ:residue V (l (Polynomial.X-C z))=0 := by
    apply (residue_eq_zero_iff _).mpr
    change ¬IsUnit (g (b (Polynomial.X-C z)))
    intro u
    have nu:¬IsUnit (b (Polynomial.X-C z)) := by
      intro bunit
      have outside:Polynomial.X-C z ∈ P.primeCompl :=
        (IsLocalization.AtPrime.isUnit_to_map_iff A P _).mp bunit
      apply outside
      change (Polynomial.X-C z).eval z=0
      rw [eval_sub,eval_X,eval_C,sub_self]
    exact nu (IsUnit.of_map g _ u)
  refine ⟨⟨V,l,fun p=>congrArg (algebraMap (RatFunc K) Ω) (CollisionTame.branchFractionHom_apply _ _),fun p=>?_⟩⟩
  have reducing : ((residue V).comp l)=(((residue V).comp l).comp C).comp (evalRingHom z) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,coe_evalRingHom,eval_C]
    · change residue V (l Polynomial.X)=residue V (l (C (Polynomial.X.eval z)))
      rw [eval_X];rwa [map_sub,map_sub,sub_eq_zero] at hπ
  exact DFunLike.congr_fun reducing p
namespace MarkPlace
variable {K Ω} {z:K} (P:MarkPlace K Ω z)
def pi := P.lift (Polynomial.X-C z)
theorem pi_ne : P.pi≠0 := by
  intro h
  have exactValue:=P.value (Polynomial.X-C z)
  rw [show P.lift (Polynomial.X-C z)=0 from h] at exactValue
  exact ((map_ne_zero_iff _ (algebraMap (RatFunc K) Ω).injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr (X_sub_C_ne_zero z))) exactValue.symm
theorem pi_residue : residue P.V P.pi=0 := by
  have hz:((Polynomial.X:(Polynomial K))-C z).eval z=0 := by simp
  rw [pi,P.specialize,hz,map_zero,map_zero,map_zero]
theorem lift_unit {p:(Polynomial K)} (nz:p.eval z≠0) : IsUnit (P.lift p) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [P.specialize]
  exact (map_ne_zero_iff _ (((residue P.V).comp P.lift).comp (C:K→+*(Polynomial K))).injective).mpr nz
theorem separable {q:(Polynomial (Polynomial K))} (sep:(q.map (evalRingHom z)).Separable) :
    ((q.map P.lift).map (residue P.V)).Separable := by
  have eq : (residue P.V).comp P.lift=((((residue P.V).comp P.lift).comp C).comp (evalRingHom z)) :=
    RingHom.ext P.specialize
  rw [Polynomial.map_map,eq,←Polynomial.map_map]
  exact sep.map
theorem integral_mem [Algebra (Polynomial K) Ω] [IsScalarTower (Polynomial K) (RatFunc K) Ω]
    {x:Ω} (hx:IsIntegral (Polynomial K) x) : x∈P.V := by
  letI : Algebra (Polynomial K) P.V:=P.lift.toAlgebra
  letI : IsScalarTower (Polynomial K) P.V Ω:=IsScalarTower.of_algebraMap_eq (fun a=>
    (IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) Ω a).trans (P.value a).symm)
  obtain ⟨v,hv⟩:=IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A:=P.V))
  exact hv ▸ v.property
end MarkPlace
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedScalarPlace
end
end GroupLegacyPart222

section GroupLegacyPart223
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960MonicChartInfinityRing
section Merged_R6960DifferentialPoles
noncomputable section
namespace Lower6960.DifferentialPoles
open Polynomial Algebra Module
open scoped Polynomial Differential
theorem resultant_norm {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] (b : PowerBasis F E) (g : (Polynomial F))
    (n : ℕ) (bound : g.natDegree≤n) :
    (minpoly F b.gen).resultant g (minpoly F b.gen).natDegree n=Algebra.norm F (aeval b.gen g) := by
  classical
  let Ω:=AlgebraicClosure E
  let a:=algebraMap F Ω
  have inj:=a.injective
  let roots := (minpoly F b.gen).aroots Ω
  have nodup : roots.Nodup := nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable F b.gen))
  let R : Finset Ω := ⟨roots,nodup⟩
  let e : (E→ₐ[F]Ω)≃↥R := b.liftEquiv'
  have monic := (minpoly.monic b.isIntegral_gen).map a
  apply inj
  rw [←resultant_map_map,←natDegree_map_eq_of_injective inj (minpoly F b.gen),
    resultant_eq_prod_eval _ _ _ (natDegree_map_le.trans bound) (IsAlgClosed.splits _),
    monic.leadingCoeff,one_pow,one_mul,Algebra.norm_eq_prod_embeddings]
  change (roots.map (g.map a).eval).prod=_
  calc _ = ∏ r∈R,(g.map a).eval r := rfl
       _ = ∏ r : R,(g.map a).eval (r:Ω) := (Finset.prod_coe_sort ..).symm
       _ = ∏ σ : E→ₐ[F]Ω,(g.map a).eval ((e σ):Ω) := (e.prod_comp _).symm
       _ = _ := by
         apply Finset.prod_congr rfl
         intro σ _
         change (g.map a).eval (σ b.gen)=σ (aeval b.gen g)
         rw [eval_map_algebraMap,aeval_algHom_apply]
section Local
variable {A F E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]
    [Algebra.IsSeparable F E] [FiniteDimensional F E]
    [Differential A] [Differential E] [DifferentialAlgebra A E]
omit [IsDomain A] [IsIntegrallyClosed A] [Differential A] [Differential E] [DifferentialAlgebra A E] in
private theorem eval_integral {u : E} (hu : IsIntegral A u) (q : (Polynomial A)) :
    IsIntegral A (aeval u q) := by
  apply adjoin_le_integralClosure hu
  rw [adjoin_singleton_eq_range_aeval]
  exact ⟨q,rfl⟩
omit [IsDomain A] [IsIntegrallyClosed A] in
theorem root_derivative {y : E} (integral : IsIntegral A y) (f : (Polynomial A))
    (positive : 0<f.natDegree) (root : aeval y f=0) :
    IsIntegral A (algebraMap A E (f.resultant f.derivative f.natDegree (f.natDegree-1))*y′) := by
  let Δ:=f.resultant f.derivative f.natDegree (f.natDegree-1)
  obtain ⟨g,q,_,_,bez⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl
    (natDegree_derivative_le _) (Or.inl positive.ne')
  have clearing := congrArg (aeval y) bez
  simp only [map_add,map_mul,root,zero_mul,zero_add,aeval_C] at clearing
  have derivative := Differential.deriv_aeval_eq y f
  rw [root,map_zero] at derivative
  have eq : algebraMap A E Δ*y′ = -(aeval y q)*(aeval y (Differential.mapCoeffs f)) := by
    rw [←clearing]
    linear_combination (aeval y q)*derivative.symm
  rw [eq]
  exact (eval_integral integral q).neg.mul (eval_integral integral _)
omit [IsDomain A] in
theorem integral_derivative (b : PowerBasis F E) (integral : IsIntegral A b.gen)
    (f : (Polynomial A)) (positive : 0<f.natDegree) (root : aeval b.gen f=0)
    (d : A) (hd : algebraMap A F d=Algebra.discr F b.basis) (x : E) (hx : IsIntegral A x) :
    IsIntegral A (algebraMap A E (d*(f.resultant f.derivative f.natDegree (f.natDegree-1)))*x′) := by
  let r:=f.resultant f.derivative f.natDegree (f.natDegree-1)
  have native := Algebra.discr_mul_isIntegral_mem_adjoin F (B:=b) integral hx
  rw [←hd,Algebra.smul_def,←IsScalarTower.algebraMap_apply,adjoin_singleton_eq_range_aeval] at native
  obtain ⟨q,eq⟩ := native
  have diff:=Differential.deriv_aeval_eq b.gen q
  change aeval b.gen q=algebraMap A E d*x at eq
  rw [eq,Differential.deriv.leibniz,DifferentialAlgebra.deriv_algebraMap] at diff
  have eq' : algebraMap A E (d*r)*x′=
      algebraMap A E r*aeval b.gen (Differential.mapCoeffs q)+
      aeval b.gen q.derivative*(algebraMap A E r*b.gen′)-
      algebraMap A E r*(algebraMap A E d′*x) := by
    rw [map_mul]
    simp only [smul_eq_mul] at diff
    linear_combination algebraMap A E r * diff
  rw [eq']
  exact (((isIntegral_algebraMap).mul (eval_integral integral _)).add
    ((eval_integral integral _).mul (root_derivative integral f positive root))).sub
      (isIntegral_algebraMap.mul (isIntegral_algebraMap.mul hx))
theorem square_clears (b : PowerBasis F E) (integral : IsIntegral A b.gen)
    (x : E) (hx : IsIntegral A x) :
    let f:=minpoly A b.gen
    let Δ:=f.resultant f.derivative f.natDegree (f.natDegree-1)
    IsIntegral A (algebraMap A E (Δ^2)*x′) := by
  let f:=minpoly A b.gen
  let Δ:=f.resultant f.derivative f.natDegree (f.natDegree-1)
  let n:=Module.finrank F E*(Module.finrank F E-1)/2
  let s : A := (-1)^n
  let ι:=algebraMap A F
  have inj : Function.Injective ι := IsFractionRing.injective A F
  have agree : minpoly F b.gen=f.map ι := minpoly.isIntegrallyClosed_eq_field_fractions' F integral
  have pos : 0<f.natDegree := minpoly.natDegree_pos integral
  have norm : ι Δ=Algebra.norm F (aeval b.gen (minpoly F b.gen).derivative) := by
    rw [←resultant_norm b _ ((minpoly F b.gen).natDegree-1) (natDegree_derivative_le _)]
    rw [agree,derivative_map,natDegree_map_eq_of_injective inj,resultant_map_map]
  have disc : algebraMap A F (s*Δ)=Algebra.discr F b.basis := by
    rw [Algebra.discr_powerBasis_eq_norm,map_mul]
    simpa [s,n,ι] using congrArg (fun y=>(-1:F)^n*y) norm
  have raw := integral_derivative b integral f pos (minpoly.aeval A b.gen) (s*Δ) disc x hx
  have cancel : s*s=1 := by
    dsimp [s]; rw [←mul_pow]; simp
  have eq : algebraMap A E s*(algebraMap A E ((s*Δ)*Δ)*x′)=algebraMap A E (Δ^2)*x′ := by
    rw [←mul_assoc,←map_mul,show s*((s*Δ)*Δ)=(s*s)*Δ^2 by ring,cancel,one_mul]
  change IsIntegral A (algebraMap A E (Δ^2)*x′)
  rw [←eq]
  exact isIntegral_algebraMap.mul raw
end Local
theorem negative_twist {K E : Type*} [Field K] [DecidableEq (RatFunc K)] [Field E]
    [Algebra (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
    [Algebra (Polynomial K) E] [IsScalarTower (Polynomial K) (RatFunc K) E]
    [Algebra (SheetNorm.Infinity K) E] [IsScalarTower (SheetNorm.Infinity K) (RatFunc K) E]
    (x : E) (finite : IsIntegral (Polynomial K) x)
    (infty : IsIntegral (SheetNorm.Infinity K) (algebraMap (RatFunc K) E RatFunc.X*x)) : x=0 := by
  by_contra ne
  let y:=algebraMap (RatFunc K) E RatFunc.X*x
  have xn : algebraMap (RatFunc K) E (RatFunc.X : RatFunc K)≠0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc K) E).injective).mpr RatFunc.X_ne_zero
  have ni : IsIntegral (Polynomial K) (algebraMap (RatFunc K) E RatFunc.X) := by
    rw [←RatFunc.algebraMap_X,←IsScalarTower.algebraMap_apply]; exact isIntegral_algebraMap
  obtain ⟨P,pn,norm,deg⟩ := SheetNorm.polynomial_norm y (mul_ne_zero xn ne) (ni.mul finite) 0 (by simpa [y] using infty)
  obtain ⟨Q,qeq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm (RatFunc K) finite)
  have eq : P=(Polynomial.X : (Polynomial K))^Module.finrank (RatFunc K) E*Q := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    change algebraMap (Polynomial K) (RatFunc K) P=algebraMap (Polynomial K) (RatFunc K) _
    rw [norm]
    simp only [y,map_mul,map_pow,RatFunc.algebraMap_X,qeq,Algebra.norm_algebraMap]
  have qn : Q≠0 := fun z=>pn (by rw [eq,z,mul_zero])
  have pos := Module.finrank_pos (R:=RatFunc K) (M:=E)
  rw [eq,natDegree_mul (pow_ne_zero _ X_ne_zero) qn,natDegree_pow,natDegree_X] at deg
  omega
theorem pole_budget {K E : Type*} [Field K] [DecidableEq (RatFunc K)] [Field E]
    [Algebra (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
    [Algebra (Polynomial K) E] [IsScalarTower (Polynomial K) (RatFunc K) E]
    [Algebra (SheetNorm.Infinity K) E] [IsScalarTower (SheetNorm.Infinity K) (RatFunc K) E]
    (Δ : (Polynomial K)) (nz : Δ≠0) (p : ℕ) (fit : 2*Δ.natDegree<p) (v : E)
    (finite : IsIntegral (Polynomial K) (algebraMap (Polynomial K) E (Δ^2)*v))
    (atInf : IsIntegral (SheetNorm.Infinity K) ((algebraMap (RatFunc K) E RatFunc.X)^p*v)) : v=0 := by
  let a:=algebraMap (Polynomial K) (RatFunc K)
  let ι:=algebraMap (RatFunc K) E
  let D:=a (Δ^2)
  let t:=RatFunc.X (K:=K)
  let k:=p-1
  let cval:=D/t^k
  have xn : t≠0 := RatFunc.X_ne_zero
  have den : (RatFunc.inftyValuation K) (t^k)≠0 := (_root_.map_ne_zero _).mpr (pow_ne_zero _ xn)
  have atMost : (RatFunc.inftyValuation K) cval≤1 := by
    change (RatFunc.inftyValuation K) (D/t^k)≤1
    rw [map_div₀,div_le_one₀ (zero_lt_iff.mpr den)]
    have dx : (RatFunc.inftyValuation K) D=WithZero.exp ((Δ^2).natDegree : ℤ) :=
      RatFunc.inftyValuation.polynomial _ (pow_ne_zero _ nz)
    rw [dx,←zpow_natCast,RatFunc.inftyValuation.X_zpow,WithZero.exp_le_exp,natDegree_pow]
    dsimp [k]; omega
  let c : SheetNorm.Infinity K := ⟨cval,atMost⟩
  have ci : IsIntegral (SheetNorm.Infinity K) (ι cval) := by
    change IsIntegral _ (algebraMap (RatFunc K) E (algebraMap (SheetNorm.Infinity K) (RatFunc K) c))
    rw [←IsScalarTower.algebraMap_apply]; exact isIntegral_algebraMap
  have eq : ι cval*((ι t)^p*v) = ι t*(algebraMap (Polynomial K) E (Δ^2)*v) := by
    have cancel : ι cval*(ι t)^p=ι t*(ι D) := by
      change ι (D/t^k)*(ι t)^p=_
      rw [map_div₀,map_pow,show p=k+1 by dsimp [k]; omega,pow_succ]
      have tn : ι t≠0 := (map_ne_zero_iff _ ι.injective).mpr xn
      field_simp [tn]
    rw [←mul_assoc,cancel,mul_assoc]
    rw [show ι D=algebraMap (Polynomial K) E (Δ^2) from (IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) E _).symm]
  have zero := negative_twist _ finite (eq ▸ ci.mul atInf)
  exact (mul_eq_zero.mp zero).resolve_left ((map_ne_zero_iff _
    ((IsScalarTower.algebraMap_eq (Polynomial K) (RatFunc K) E) ▸
      ι.injective.comp (IsFractionRing.injective (Polynomial K) (RatFunc K)))).mpr (pow_ne_zero _ nz))
end Lower6960.DifferentialPoles
end
end Merged_R6960DifferentialPoles
section Merged_R6960MonicChartReverse
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open scoped Polynomial
section Euler
variable {R : Type*} [CommRing R]
private theorem coeff_mul_X_derivative (f : (Polynomial R)) (i : ℕ) :
    (Polynomial.X*f.derivative).coeff i=f.coeff i*(i:R) := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
theorem reflect_derivative (f : (Polynomial R)) (e : ℕ) (he : 0<e) (bound : f.natDegree≤e) :
    Polynomial.X*(f.reflect e).derivative =
      C (e:R)*f.reflect e-f.derivative.reflect (e-1) := by
  ext i
  rw [coeff_mul_X_derivative,coeff_sub,coeff_C_mul,coeff_reflect,coeff_reflect,
    coeff_derivative]
  by_cases fit : i<e
  · have b₁ : i≤e := fit.le
    have b₂ : i≤e-1 := by omega
    rw [revAt_le b₁,revAt_le b₂]
    have eq : e-1-i+1=e-i := by omega
    rw [eq]
    have scalar : (((e-1-i : ℕ) : R) + 1) = ((e-i : ℕ):R) := by
      simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n:R)) eq
    rw [scalar,Nat.cast_sub b₁]
    ring
  · have ld : e ≤ i := Nat.le_of_not_gt fit
    rw [revAt_eq_self_of_lt (show e - 1 < i from by omega),
      coeff_eq_zero_of_natDegree_lt (bound.trans_lt (by omega : e < i+1)),zero_mul,sub_zero]
    rcases eq_or_lt_of_le ld with rfl | lt
    · ring
    · rw [revAt_eq_self_of_lt lt,coeff_eq_zero_of_natDegree_lt (bound.trans_lt lt),mul_zero,zero_mul]
end Euler
section Basic
variable {A : Type*} [CommRing A] [IsDomain A]
def equation (f : (Polynomial A)) (c : A) (u : Aˣ) : (Polynomial A) :=
  C ((↑u⁻¹ : A))*(f.taylor c).reverse
theorem equation_degree (f : (Polynomial A)) (c : A) (u : Aˣ) (hu : f.eval c=(u:A)) :
    (equation f c u).natDegree=f.natDegree := by
  have nn : (f.taylor c).coeff 0≠0 := by rw [taylor_coeff_zero,hu]; exact u.ne_zero
  rw [equation,natDegree_C_mul (Units.ne_zero _),reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr nn),Nat.sub_zero,natDegree_taylor]
theorem equation_monic (f : (Polynomial A)) (c : A) (u : Aˣ) (hu : f.eval c=(u:A)) :
    (equation f c u).Monic := by
  have nn : (f.taylor c).coeff 0≠0 := by rw [taylor_coeff_zero,hu]; exact u.ne_zero
  unfold Monic equation
  rw [leadingCoeff_mul,leadingCoeff_C,reverse_leadingCoeff,trailingCoeff_eq_coeff_zero nn,
    taylor_coeff_zero,hu,Units.inv_mul]
theorem equation_coeff_zero (f : (Polynomial A)) (c : A) (u : Aˣ) :
    (equation f c u).coeff 0=(↑u⁻¹:A)*f.leadingCoeff := by
  rw [equation,coeff_C_mul,coeff_zero_reverse,leadingCoeff_taylor]
end Basic
section Evaluation
variable {A E : Type*} [CommRing A] [IsDomain A] [Field E]
private theorem taylor_root_eval (i : A→+*E) (f : (Polynomial A)) (c : A) (α : E) :
    (f.taylor c).eval₂ i (α-i c)=f.eval₂ i α := by
  rw [taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,sub_add_cancel]
private theorem derivative_taylor (f : (Polynomial A)) (c : A) :
    (f.taylor c).derivative=f.derivative.taylor c := by
  simp [taylor_apply,derivative_comp]
theorem sub_ne_at_root (i : A→+*E) {f : (Polynomial A)} {c : A} {u : Aˣ}
    (hu : f.eval c=(u:A)) {α : E} (root : f.eval₂ i α=0) : α-i c≠0 := by
  intro h
  have e : α=i c := sub_eq_zero.mp h
  rw [e,eval₂_at_apply,hu] at root
  exact (u.isUnit.map i).ne_zero root
theorem equation_root (i : A→+*E) (f : (Polynomial A)) (c : A) (u : Aˣ)
    (hu : f.eval c=(u:A)) {α : E} (root : f.eval₂ i α=0) :
    (equation f c u).eval₂ i (α-i c)⁻¹=0 := by
  let w := α-i c
  have wn : w≠0 := sub_ne_at_root i hu root
  letI : Invertible w := invertibleOfNonzero wn
  have eq : (f.taylor c).eval₂ i w=0 := (taylor_root_eval i f c α).trans root
  have go := (eval₂_reverse_eq_zero_iff i w (f.taylor c)).mpr eq
  rw [invOf_eq_inv] at go
  rw [equation,eval₂_mul,eval₂_C,go,mul_zero]
theorem equation_derivative (i : A→+*E) (f : (Polynomial A)) (c : A) (u : Aˣ)
    (hu : f.eval c=(u:A)) (degree : 2≤f.natDegree)
    {α : E} (root : f.eval₂ i α=0) :
    f.derivative.eval₂ i α*((α-i c)⁻¹)^(f.natDegree-2)=
      -(i (u:A))*((equation f c u).derivative.eval₂ i (α-i c)⁻¹) := by
  let w := α-i c
  let β := w⁻¹
  let p := f.taylor c
  let e := f.natDegree
  have wn : w≠0 := sub_ne_at_root i hu root
  have bne : β≠0 := inv_ne_zero wn
  letI : Invertible w := invertibleOfNonzero wn
  have rdegree : p.natDegree=e := natDegree_taylor f c
  have reverse_eq : p.reflect e=p.reverse := by rw [reverse,rdegree]
  have hroot := (eval₂_reverse_eq_zero_iff i w p).mpr ((taylor_root_eval i f c α).trans root)
  rw [invOf_eq_inv] at hroot
  have hroot' : p.reverse.eval₂ i β=0 := hroot
  have exp := reflect_derivative p e (by omega) rdegree.le
  have hom := congrArg (eval₂RingHom i β) exp
  simp only [map_mul,map_sub,coe_eval₂RingHom,eval₂_X,eval₂_C,reverse_eq,hroot',mul_zero,zero_sub] at hom
  have reverse_d : (p.derivative.reflect (e-1)).eval₂ i β * w^(e-1)=f.derivative.eval₂ i α := by
    have h := eval₂_reflect_mul_pow i w (e-1) p.derivative
      ((natDegree_derivative_le p).trans_eq (by rw [rdegree]))
    rw [invOf_eq_inv,derivative_taylor,taylor_root_eval] at h
    simpa only [β,p,derivative_taylor] using h
  have evalD : (p.reverse.derivative).eval₂ i β =
      -(f.derivative.eval₂ i α*β^(e-2)) := by
    have step : (p.derivative.reflect (e-1)).eval₂ i β=f.derivative.eval₂ i α*β^(e-1) := by
      apply mul_right_cancel₀ (pow_ne_zero _ wn)
      rw [reverse_d,mul_assoc,← mul_pow,inv_mul_cancel₀ wn,one_pow,mul_one]
    apply mul_left_cancel₀ bne
    rw [hom,step,show e-1=(e-2)+1 by omega,pow_succ]
    ring
  change f.derivative.eval₂ i α*β^(e-2)=-i (u:A)*(equation f c u).derivative.eval₂ i β
  rw [equation,derivative_C_mul,eval₂_mul,eval₂_C,show (f.taylor c).reverse=p.reverse from rfl,
    evalD]
  have cancel : i (u:A)*i ((↑u⁻¹:A))=1 := by rw [← map_mul,Units.mul_inv,map_one]
  calc
    _ = (i (u:A)*i ((↑u⁻¹:A)))*(f.derivative.eval₂ i α*β^(e-2)) := by rw [cancel,one_mul]
    _ = _ := by ring
end Evaluation
end
end Lower6960.MonicChart
end Merged_R6960MonicChartReverse
section Merged_R6960MonicChartBasis
set_option maxRecDepth 15000
set_option maxHeartbeats 2200000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial Algebra
open scoped Polynomial
section Basis
variable {A F E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]
abbrev reciprocal (b : PowerBasis F E) (c : A) : E :=
  (b.gen-algebraMap A E c)⁻¹
private theorem reciprocal_generates (b : PowerBasis F E) (c : A) :
    IntermediateField.adjoin F ({reciprocal b c} : Set E)=⊤ := by
  let K := IntermediateField.adjoin F ({reciprocal b c} : Set E)
  have rb : reciprocal b c∈K := IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  have off : algebraMap A E c∈K := by
    rw [IsScalarTower.algebraMap_apply A F E]
    exact K.algebraMap_mem _
  have eq : (reciprocal b c)⁻¹+algebraMap A E c=b.gen := by
    simp [reciprocal]
  have gen : b.gen∈K := eq ▸ K.add_mem (K.inv_mem rb) off
  have le : Algebra.adjoin F ({b.gen} : Set E) ≤ K.toSubalgebra := by
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact gen
  rw [b.adjoin_gen_eq_top] at le
  apply IntermediateField.toSubalgebra_injective
  rw [IntermediateField.top_toSubalgebra]
  exact le_antisymm le_top le
theorem chart_basis (b : PowerBasis F E) (f : (Polynomial A)) (c : A) (u : Aˣ)
    (hu : f.eval c=(u:A)) (degree : f.natDegree=b.dim) (root : aeval b.gen f=0) :
    ∃ v : PowerBasis F E, v.gen=reciprocal b c ∧
      IsIntegral A v.gen ∧ minpoly A v.gen=equation f c u := by
  let s := IntermediateField.adjoin F ({reciprocal b c} : Set E)
  let β := reciprocal b c
  have root' : aeval β (equation f c u)=0 :=
    equation_root (algebraMap A E) f c u hu root
  have monic := equation_monic f c u hu
  have hA : IsIntegral A β := ⟨equation f c u,monic,root'⟩
  letI : FiniteDimensional F E := b.finite
  let e : s ≃ₐ[F] E :=
    (IntermediateField.equivOfEq (reciprocal_generates b c)).trans IntermediateField.topEquiv
  let v : PowerBasis F E :=
    (IntermediateField.adjoin.powerBasis (K:=F) (x:=β) (Algebra.IsIntegral.isIntegral β)).map e
  have vg : v.gen=β := rfl
  have integ : IsIntegral A v.gen := vg.symm ▸ hA
  have dimension : v.dim=b.dim := v.finrank.symm.trans b.finrank
  let j := algebraMap A F
  have ji : Function.Injective j := IsFractionRing.injective _ _
  let g := (equation f c u).map j
  have gm : g.Monic := monic.map j
  have rootF : aeval v.gen g=0 := by
    rw [aeval_map_algebraMap,vg]
    exact root'
  have gdeg : g.natDegree=v.dim := by
    rw [natDegree_map_eq_of_injective ji,equation_degree f c u hu,degree,dimension]
  have equal : g=minpoly F v.gen := by
    apply minpoly.unique_of_degree_le_degree_minpoly F v.gen gm rootF
    rw [degree_eq_natDegree gm.ne_zero,degree_eq_natDegree (minpoly.ne_zero v.isIntegral_gen),
      gdeg,v.natDegree_minpoly]
  refine ⟨v,vg,integ,?_⟩
  apply Polynomial.map_injective _ ji
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F integ]
  exact equal.symm
theorem original_equation (b : PowerBasis F E) (f : (Polynomial A))
    (degree : f.natDegree=b.dim) (positive : 0<f.natDegree) (root : aeval b.gen f=0) :
    f.map (algebraMap A F)=C (algebraMap A F f.leadingCoeff)*minpoly F b.gen := by
  let j := algebraMap A F
  have ji : Function.Injective j := IsFractionRing.injective _ _
  have positive' : f≠0 := by rintro rfl; simp at positive
  let P := f.map j
  let l := j f.leadingCoeff
  have ln : l≠0 := (map_ne_zero_iff _ ji).mpr (leadingCoeff_ne_zero.mpr positive')
  let g := C l⁻¹*P
  have monic : g.Monic := by
    unfold Monic g P
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_map_of_injective ji]
    exact inv_mul_cancel₀ ln
  have rooted : aeval b.gen g=0 := by
    rw [map_mul,show P=f.map j from rfl,aeval_map_algebraMap,root,mul_zero]
  have gdeg : g.natDegree=b.dim := by
    rw [natDegree_C_mul (inv_ne_zero ln),natDegree_map_eq_of_injective ji,degree]
  have minimal : g=minpoly F b.gen := by
    apply minpoly.unique_of_degree_le_degree_minpoly F b.gen monic rooted
    rw [degree_eq_natDegree monic.ne_zero,degree_eq_natDegree (minpoly.ne_zero b.isIntegral_gen),
      gdeg,b.natDegree_minpoly]
  rw [← minimal]
  change P=C l*(C l⁻¹*P)
  rw [← mul_assoc,← C_mul,mul_inv_cancel₀ ln,C_1,one_mul]
end Basis
end
end Lower6960.MonicChart
end Merged_R6960MonicChartBasis
section Merged_R6960MonicChartClearing
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial Algebra Module
open scoped Polynomial Differential
open Lower6960.DifferentialPoles (resultant_norm)
section Comparison
variable {A F E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]
    [Algebra.IsSeparable F E] [FiniteDimensional F E]
private theorem original_norm (b : PowerBasis F E) (f : (Polynomial A))
    (degree : f.natDegree=b.dim) (positive : 0<f.natDegree) (root : aeval b.gen f=0) :
    algebraMap A F (f.resultant f.derivative f.natDegree (f.natDegree-1))=
    (algebraMap A F f.leadingCoeff)^(f.natDegree-1)*Algebra.norm F (aeval b.gen f.derivative) := by
  let j := algebraMap A F
  let D := f.derivative.map j
  have bounded : D.natDegree≤f.natDegree-1 := natDegree_map_le.trans (natDegree_derivative_le _)
  have N := Lower6960.DifferentialPoles.resultant_norm b D (f.natDegree-1) bounded
  rw [b.natDegree_minpoly,← degree] at N
  show j (f.resultant f.derivative f.natDegree (f.natDegree-1))=_
  rw [← resultant_map_map,original_equation b f degree positive root,resultant_C_mul_left]
  change _*resultant (minpoly F b.gen) D f.natDegree (f.natDegree-1)=_
  rw [N,aeval_map_algebraMap]
private theorem monic_norm (v : PowerBasis F E) (g : (Polynomial A))
    (integral : IsIntegral A v.gen) (poly : minpoly A v.gen=g) :
    algebraMap A F (g.resultant g.derivative g.natDegree (g.natDegree-1))=
      Algebra.norm F (aeval v.gen g.derivative) := by
  let j := algebraMap A F
  have ji : Function.Injective j := IsFractionRing.injective A F
  have field : minpoly F v.gen=g.map j := by rw [←poly]; exact minpoly.isIntegrallyClosed_eq_field_fractions' F integral
  have N := Lower6960.DifferentialPoles.resultant_norm v (g.derivative.map j) (g.natDegree-1)
    (natDegree_map_le.trans (natDegree_derivative_le _))
  rw [field,natDegree_map_eq_of_injective ji,resultant_map_map,aeval_map_algebraMap] at N
  exact N
private theorem chart_scaling {K : Type*} [Field K] (e : ℕ) (he : 2≤e)
    (l u D G : K) (un : u≠0)
    (identity : D*((-1)^e*(u⁻¹*l))^(e-2)=(-u)^e*G) :
    l^(e-1)*D=l*u^(2*e-2)*G := by
  let k := e-2
  let s : K := (-1)^e
  have h₁ : e-1=k+1 := by dsimp [k]; omega
  have h₂ : e+k=2*e-2 := by dsimp [k]; omega
  have signsquare : s*s=1 := by
    dsimp [s]
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  have sign : s^(k+1)=1 := by
    dsimp [s]
    rw [← pow_mul,← h₁]
    exact (Nat.even_mul_pred_self e).neg_one_pow
  have single : (s*u)*(s*(u⁻¹*l))=l := by
    calc
      _ = (s*s)*(u*u⁻¹)*l := by ring
      _ = _ := by rw [signsquare,mul_inv_cancel₀ un,one_mul,one_mul]
  have scaled := congrArg (fun v : K => (l*(s*u)^k)*v) identity
  change (l*(s*u)^k)*(D*(s*(u⁻¹*l))^k)=(l*(s*u)^k)*((-u)^e*G) at scaled
  calc
    l^(e-1)*D = (l*(s*u)^k)*(D*(s*(u⁻¹*l))^k) := by
      calc
        _ = l*D*((s*u)*(s*(u⁻¹*l)))^k := by rw [single,h₁,pow_succ]; ring
        _ = _ := by rw [mul_pow]; ring
    _ = (l*(s*u)^k)*((-u)^e*G) := scaled
    _ = l*(s^(k+1))*u^(e+k)*G := by
      rw [neg_pow,mul_pow,pow_succ,pow_add]
      change l*(s^k*u^k)*(s*u^e*G)=_
      ring
    _ = _ := by rw [sign,h₂,mul_one]
theorem resultant_eq_chart (b : PowerBasis F E) (f : (Polynomial A)) (c : A) (u : Aˣ)
    (hu : f.eval c=(u:A)) (degree : f.natDegree=b.dim) (positive : 2≤f.natDegree)
    (root : aeval b.gen f=0) :
    f.resultant f.derivative f.natDegree (f.natDegree-1)=
      f.leadingCoeff*(u:A)^(2*f.natDegree-2)*
        (equation f c u).resultant (equation f c u).derivative
          (equation f c u).natDegree ((equation f c u).natDegree-1) := by
  obtain ⟨v,vg,integral,minimal⟩ := chart_basis b f c u hu degree root
  let g := equation f c u
  let j := algebraMap A F
  let i := algebraMap A E
  let e := f.natDegree
  let l := j f.leadingCoeff
  let a := j (u:A)
  have an : a≠0 := (u.isUnit.map j).ne_zero
  have dim : Module.finrank F E=e := b.finrank.trans degree.symm
  have vd : v.dim=e := v.finrank.symm.trans dim
  have gi : minpoly F v.gen=g.map j := by
    change minpoly F v.gen=(equation f c u).map j
    rw [←minimal]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' F integral
  have uj : j (↑u⁻¹:A)=a⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,Units.inv_mul,map_one]
  have norm_v : Algebra.norm F v.gen=(-1)^e*(a⁻¹*l) := by
    rw [v.norm_gen_eq_coeff_zero_minpoly,vd,gi,coeff_map,equation_coeff_zero,map_mul,uj]
  have derivative : aeval b.gen f.derivative*v.gen^(e-2)=(-i (u:A))*aeval v.gen g.derivative := by
    rw [vg]
    exact equation_derivative i f c u hu positive root
  have norm_deriv := congrArg (Algebra.norm F) derivative
  have nu : Algebra.norm F (-i (u:A))=(-a)^e := by
    rw [IsScalarTower.algebraMap_apply A F E,←map_neg,Algebra.norm_algebraMap,dim]
  simp only [map_mul,map_pow,norm_v,nu] at norm_deriv
  have scale := chart_scaling e positive l a _ _ an norm_deriv
  apply IsFractionRing.injective A F
  rw [original_norm b f degree (by omega) root,map_mul,map_mul,map_pow,
    monic_norm v g integral minimal]
  exact scale
theorem chart_resultant_dvd (b : PowerBasis F E) (f : (Polynomial A)) (c : A) (u : Aˣ)
    (hu : f.eval c=(u:A)) (degree : f.natDegree=b.dim) (positive : 2≤f.natDegree)
    (root : aeval b.gen f=0) :
    (equation f c u).resultant (equation f c u).derivative
      (equation f c u).natDegree ((equation f c u).natDegree-1) ∣
      f.resultant f.derivative f.natDegree (f.natDegree-1) := by
  refine ⟨f.leadingCoeff*(u:A)^(2*f.natDegree-2),?_⟩
  rw [resultant_eq_chart b f c u hu degree positive root,mul_comm]
section Differential
variable [Differential A] [Differential E] [DifferentialAlgebra A E]
theorem raw_square_clears (b : PowerBasis F E) (f : (Polynomial A)) (c : A) (u : Aˣ)
    (hu : f.eval c=(u:A)) (degree : f.natDegree=b.dim) (positive : 2≤f.natDegree)
    (root : aeval b.gen f=0) (x : E) (hx : IsIntegral A x) :
    IsIntegral A (algebraMap A E ((f.resultant f.derivative f.natDegree (f.natDegree-1))^2)*x′) := by
  obtain ⟨v,gen,integral,minimal⟩ := chart_basis b f c u hu degree root
  have native := DifferentialPoles.square_clears v integral x hx
  change IsIntegral A (algebraMap A E (((minpoly A v.gen).resultant (minpoly A v.gen).derivative
    (minpoly A v.gen).natDegree ((minpoly A v.gen).natDegree-1))^2)*x′) at native
  rw [minimal] at native
  obtain ⟨a,ha⟩ := chart_resultant_dvd b f c u hu degree positive root
  rw [ha,mul_pow,map_mul,mul_right_comm]
  exact native.mul (isIntegral_algebraMap (x:=a^2))
end Differential
end Comparison
end
end Lower6960.MonicChart
end Merged_R6960MonicChartClearing
section Merged_R6960MonicChartLocal
set_option maxRecDepth 15000
set_option maxHeartbeats 2200000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open scoped Polynomial Differential
theorem exists_unit_evaluation {A : Type*} [CommRing A] [IsLocalRing A]
    [Infinite (IsLocalRing.ResidueField A)] (f : (Polynomial A))
    (primitive : ∃ i, IsUnit (f.coeff i)) : ∃ c : A, IsUnit (f.eval c) := by
  let residue := IsLocalRing.residue A
  by_contra! no
  have all (x : IsLocalRing.ResidueField A) : (f.map residue).IsRoot x := by
    obtain ⟨c,rfl⟩ := IsLocalRing.residue_surjective (R:=A) x
    change (f.map residue).eval (residue c)=0
    rw [eval_map_apply]
    exact not_ne_iff.mp (fun h => no c ((IsLocalRing.residue_ne_zero_iff_isUnit (f.eval c)).mp h))
  have zero : f.map residue=0 := by
    apply eq_zero_of_infinite_isRoot
    simpa only [all, Set.setOf_true] using
      (Set.infinite_univ : (Set.univ : Set (IsLocalRing.ResidueField A)).Infinite)
  obtain ⟨i,h⟩ := primitive
  have eq := congrArg (fun p : (Polynomial (IsLocalRing.ResidueField A)) => p.coeff i) zero
  rw [coeff_map,coeff_zero] at eq
  exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h) eq
theorem raw_square_clears_local {A F E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsLocalRing A] [Infinite (IsLocalRing.ResidueField A)]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]
    [Algebra.IsSeparable F E] [FiniteDimensional F E]
    [Differential A] [Differential E] [DifferentialAlgebra A E]
    (b : PowerBasis F E) (f : (Polynomial A)) (primitive : ∃ i,IsUnit (f.coeff i))
    (degree : f.natDegree=b.dim) (positive : 2≤f.natDegree) (root : aeval b.gen f=0)
    (x : E) (hx : IsIntegral A x) :
    IsIntegral A (algebraMap A E ((f.resultant f.derivative f.natDegree (f.natDegree-1))^2)*x′) := by
  obtain ⟨c,u,h⟩ := exists_unit_evaluation f primitive
  exact raw_square_clears b f c u h.symm degree positive root x hx
end
end Lower6960.MonicChart
end Merged_R6960MonicChartLocal
section Merged_R6960MonicChartScaled
set_option maxRecDepth 16000
set_option maxHeartbeats 2900000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial Algebra
open scoped Polynomial Differential
abbrev paddedRes {A : Type*} [CommRing A] (f : (Polynomial A)) : A :=
  f.resultant f.derivative f.natDegree (f.natDegree-1)
theorem derivative_degree {R : Type*} [CommRing R] [NoZeroDivisors R] (f : (Polynomial R))
    (pos : 0<f.natDegree) (tame : (f.natDegree:R)≠0) :
    f.derivative.natDegree=f.natDegree-1 := by
  have e : f.natDegree-1+1=f.natDegree := Nat.sub_add_cancel pos
  apply le_antisymm (natDegree_derivative_le _)
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative,←Nat.cast_add_one,e,coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr (fun h=>by rw [h,natDegree_zero] at pos; omega)) tame
theorem scaleRoots_derivative {R : Type*} [CommRing R] (f : (Polynomial R)) (r : R)
    (degree : f.derivative.natDegree=f.natDegree-1) :
    (f.scaleRoots r).derivative=f.derivative.scaleRoots r := by
  ext i
  rw [coeff_derivative,coeff_scaleRoots,coeff_scaleRoots,coeff_derivative,degree,
    show f.natDegree-(i+1)=f.natDegree-1-i by omega]
  ring
section Scaled
variable {A F E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]
    [Algebra.IsSeparable F E] [FiniteDimensional F E]
def scaled (f : (Polynomial A)) (c : A) : (Polynomial A) := (f.taylor c).reverse.integralNormalization
private theorem reversed_lead (f : (Polynomial A)) (c : A) (un : f.eval c≠0) :
    (f.taylor c).reverse.leadingCoeff=f.eval c := by
  have co : (f.taylor c).coeff 0≠0 := by rwa [taylor_coeff_zero]
  rw [reverse_leadingCoeff,trailingCoeff_eq_coeff_zero co,taylor_coeff_zero]
theorem scaled_degree (f : (Polynomial A)) (c : A) (un : f.eval c≠0) :
    (scaled f c).natDegree=f.natDegree := by
  have co : (f.taylor c).coeff 0≠0 := by rwa [taylor_coeff_zero]
  rw [scaled,natDegree_integralNormalization,reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr co),Nat.sub_zero,natDegree_taylor]
private theorem scaled_basis (b : PowerBasis F E) (f : (Polynomial A)) (c : A)
    (un : f.eval c≠0) (pos : 0<f.natDegree) (degree : f.natDegree=b.dim)
    (root : aeval b.gen f=0) :
    ∃ v : PowerBasis F E, IsIntegral A v.gen ∧ minpoly A v.gen=scaled f c := by
  let i := algebraMap A E
  let j := algebraMap A F
  have ji : Function.Injective j := IsFractionRing.injective A F
  have ii : Function.Injective i := by
    rw [show (i : A→+*E)=(algebraMap F E).comp j from IsScalarTower.algebraMap_eq A F E]
    exact (algebraMap F E).injective.comp ji
  let u := f.eval c
  let w := b.gen-i c
  have wn : w≠0 := by
    intro h
    have eq : b.gen=i c := sub_eq_zero.mp h
    have root' : f.eval₂ i b.gen=0 := root
    rw [eq,eval₂_at_apply] at root'
    exact un (ii (root'.trans (map_zero i).symm))
  let β := w⁻¹
  let γ := i u*β
  let T := f.taylor c
  let r := T.reverse
  letI : Invertible w := invertibleOfNonzero wn
  have evalT : T.eval₂ i w=0 := by
    change (f.taylor c).eval₂ i (b.gen-i c)=0
    rw [taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,sub_add_cancel]
    exact root
  have evalR := (eval₂_reverse_eq_zero_iff i w T).mpr evalT
  rw [invOf_eq_inv] at evalR
  have lead : r.leadingCoeff=u := reversed_lead f c un
  have rootG : aeval γ (scaled f c)=0 := by
    change r.integralNormalization.eval₂ i (i u*β)=0
    rw [← lead]
    exact integralNormalization_eval₂_eq_zero i evalR (fun a h => ii (h.trans (map_zero i).symm))
  have monicG : (scaled f c).Monic := monic_integralNormalization
    (leadingCoeff_ne_zero.mp (lead.symm ▸ un))
  have integral : IsIntegral A γ := ⟨scaled f c,monicG,rootG⟩
  let Cg := IntermediateField.adjoin F ({γ} : Set E)
  have memγ : γ∈Cg := IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  have memu : (i u)⁻¹ ∈ Cg := by
    apply Cg.inv_mem
    rw [show i u=algebraMap F E (j u) from IsScalarTower.algebraMap_apply A F E _]
    exact Cg.algebraMap_mem _
  have un' : i u≠0 := (map_ne_zero_iff _ ii).mpr un
  have beta : (i u)⁻¹*γ=β := by dsimp [γ]; rw [←mul_assoc,inv_mul_cancel₀ un',one_mul]
  have memβ : β∈Cg := beta ▸ Cg.mul_mem memu memγ
  have memc : i c∈Cg := by
    rw [show i c=algebraMap F E (j c) from IsScalarTower.algebraMap_apply A F E _]
    exact Cg.algebraMap_mem _
  have old_gen : b.gen∈Cg := by
    have h : β⁻¹+i c=b.gen := by simp [β,w]
    exact h ▸ Cg.add_mem (Cg.inv_mem memβ) memc
  have all : Cg=⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.top_toSubalgebra]
    apply le_antisymm le_top
    rw [←b.adjoin_gen_eq_top]
    exact Algebra.adjoin_le (fun _ hx=>Set.mem_singleton_iff.mp hx ▸ old_gen)
  let equiv : Cg ≃ₐ[F] E := (IntermediateField.equivOfEq all).trans IntermediateField.topEquiv
  let v := (IntermediateField.adjoin.powerBasis (K:=F) (x:=γ) (Algebra.IsIntegral.isIntegral γ)).map equiv
  have vg : v.gen=γ := rfl
  have vi : IsIntegral A v.gen := vg.symm ▸ integral
  have dim : v.dim=b.dim := v.finrank.symm.trans b.finrank
  let g := (scaled f c).map j
  have gm : g.Monic := monicG.map j
  have rooted : aeval v.gen g=0 := by rw [aeval_map_algebraMap,vg]; exact rootG
  have gdeg : g.natDegree=v.dim := by rw [natDegree_map_eq_of_injective ji,scaled_degree f c un,degree,dim]
  have minimal : g=minpoly F v.gen := by
    apply minpoly.unique_of_degree_le_degree_minpoly F v.gen gm rooted
    rw [degree_eq_natDegree gm.ne_zero,degree_eq_natDegree (minpoly.ne_zero v.isIntegral_gen),
      gdeg,v.natDegree_minpoly]
  refine ⟨v,vi,?_⟩
  apply Polynomial.map_injective _ ji
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F vi]
  exact minimal.symm
private theorem map_reverse {B : Type*} [CommRing B] (j : A→+*B)
    (inj : Function.Injective j) (f : (Polynomial A)) : f.reverse.map j=(f.map j).reverse := by
  rw [reverse,reverse,reflect_map,natDegree_map_eq_of_injective inj]
theorem scaled_resultant_eq (b : PowerBasis F E) (f : (Polynomial A)) (c : A)
    (un : f.eval c≠0) (e2 : 2≤f.natDegree) (degree : f.natDegree=b.dim)
    (tame : (f.natDegree:F)≠0) (root : aeval b.gen f=0) :
    f.leadingCoeff*paddedRes (scaled f c)=(f.eval c)^((f.natDegree-1)*(f.natDegree-2))*paddedRes f := by
  let j := algebraMap A F
  have ji : Function.Injective j := IsFractionRing.injective A F
  let e := f.natDegree
  let a := j (f.eval c)
  have an : a≠0 := (map_ne_zero_iff _ ji).mpr un
  let U : Fˣ := Units.mk0 a an
  let P := f.map j
  let r := (f.taylor c).reverse
  let g := scaled f c
  let m := equation P (j c) U
  letI : IsFractionRing F F := IsFractionRing.idem A F
  have dP : P.natDegree=e := natDegree_map_eq_of_injective ji _
  have vP : P.eval (j c)=(U:F) := eval_map_apply j _
  have rP : aeval b.gen P=0 := by rw [aeval_map_algebraMap]; exact root
  have base := resultant_eq_chart (A:=F) b P (j c) U vP (dP.trans degree)
    (dP.symm ▸ e2) rP
  have base' : paddedRes P=j f.leadingCoeff*a^(2*e-2)*paddedRes m := by
    have lead : P.leadingCoeff=j f.leadingCoeff := leadingCoeff_map_of_injective ji _
    simpa only [Algebra.algebraMap_self,RingHom.id_apply,lead,dP,paddedRes,m,U,Units.val_mk0] using base
  have mr : m=C a⁻¹*(r.map j) := by
    unfold m equation
    change _ = C a⁻¹*(r.map j)
    rw [map_reverse j ji,map_taylor]
    rfl
  have rl : r.leadingCoeff=f.eval c := reversed_lead f c un
  have map_g : g.map j=m.scaleRoots a := by
    apply mul_right_cancel₀ (C_ne_zero.mpr an)
    calc
      _ = (r.scaleRoots r.leadingCoeff).map j := by
        change g.map j*C (j (f.eval c))=_
        rw [←rl,←Polynomial.map_C,←Polynomial.map_mul]
        exact congrArg (Polynomial.map j) (integralNormalization_mul_C_leadingCoeff r)
      _ = _ := by
        rw [map_scaleRoots _ _ _ (by rw [rl]; exact an),mr,mul_scaleRoots_of_noZeroDivisors,
          scaleRoots_C,rl]
        rw [mul_comm (C a⁻¹),mul_assoc,←C_mul,inv_mul_cancel₀ an,C_1,mul_one]
  have md : m.natDegree=e := (equation_degree P (j c) U vP).trans dP
  have der : m.derivative.natDegree=m.natDegree-1 :=
    derivative_degree m (md.symm ▸ (by omega : 0<e)) (md.symm ▸ tame)
  have res_g : j (paddedRes g)=a^(e*(e-1))*paddedRes m := by
    change j (g.resultant g.derivative g.natDegree (g.natDegree-1))=_
    rw [← resultant_map_map,← derivative_map,scaled_degree f c un,map_g,
      scaleRoots_derivative _ _ der]
    have eq := resultant_scaleRoots m m.derivative a
    rw [natDegree_scaleRoots,natDegree_scaleRoots,der,md] at eq
    simpa only [paddedRes,md,e] using eq
  have e_arith : e*(e-1)=(e-1)*(e-2)+(2*e-2) := by
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show 2≤e from e2)
    rw [h,show 2+k-1=k+1 by omega,show 2+k-2=k by omega,
      show 2*(2+k)-2=2*k+2 by omega]
    ring
  apply ji
  rw [map_mul,map_mul,map_pow,res_g]
  have up : j (paddedRes f)=paddedRes P := by
    change j (f.resultant f.derivative f.natDegree (f.natDegree-1))=_
    rw [←resultant_map_map,←derivative_map]
    change P.resultant P.derivative f.natDegree (f.natDegree-1)=paddedRes P
    simp only [paddedRes,dP,e]
  rw [up,base',e_arith,pow_add]
  ring
section Differential
variable [Differential A] [Differential E] [DifferentialAlgebra A E]
theorem scaled_raw_square_clears (b : PowerBasis F E) (f : (Polynomial A)) (c : A)
    (un : f.eval c≠0) (e2 : 2≤f.natDegree) (degree : f.natDegree=b.dim)
    (tame : (f.natDegree:F)≠0) (root : aeval b.gen f=0)
    (x : E) (hx : IsIntegral A x) :
    IsIntegral A (algebraMap A E
      ((f.eval c)^(2*((f.natDegree-1)*(f.natDegree-2)))*(paddedRes f)^2)*x′) := by
  obtain ⟨v,vi,vg⟩ := scaled_basis b f c un (by omega) degree root
  have clear := DifferentialPoles.square_clears v vi x hx
  change IsIntegral A (algebraMap A E ((paddedRes (minpoly A v.gen))^2)*x′) at clear
  rw [vg] at clear
  rw [Nat.mul_comm 2 ((f.natDegree-1)*(f.natDegree-2)),pow_mul,←mul_pow]
  have identity := scaled_resultant_eq b f c un e2 degree tame root
  change IsIntegral A (algebraMap A E (((f.eval c)^((f.natDegree-1)*(f.natDegree-2))*
    paddedRes f)^2)*x′)
  rw [←identity,mul_pow,map_mul,mul_assoc]
  exact isIntegral_algebraMap.mul clear
end Differential
end Scaled
end
end Lower6960.MonicChart
end Merged_R6960MonicChartScaled
section Merged_R6960MonicChartInfinityPolynomial
set_option maxRecDepth 17000
set_option maxHeartbeats 3100000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open scoped Polynomial BigOperators
variable {K : Type*} [Field K]
abbrev AtInfinity (K : Type*) [Field K] : (Polynomial K)→+*RatFunc K :=
  (aeval ((RatFunc.X : RatFunc K)⁻¹)).toRingHom
theorem atInfinity_injective : Function.Injective (AtInfinity K) := by
  have tx := RatFunc.transcendental_X (K:=K)
  have ti : Transcendental K ((RatFunc.X : RatFunc K)⁻¹) := by
    simpa only [Transcendental,IsAlgebraic.inv_iff] using tx
  exact transcendental_iff_injective.mp ti
theorem reverse_atInfinity (g : (Polynomial K)) (n : ℕ) (ng : g.natDegree≤n) :
    AtInfinity K (g.reflect n) =
      algebraMap (Polynomial K) (RatFunc K) g*((RatFunc.X : RatFunc K)⁻¹)^n := by
  let x : RatFunc K := RatFunc.X
  have xn : x≠0 := RatFunc.X_ne_zero
  letI : Invertible x := invertibleOfNonzero xn
  have h := eval₂_reflect_mul_pow (algebraMap K (RatFunc K)) x n g ng
  have evalX : g.eval₂ (algebraMap K (RatFunc K)) x=algebraMap (Polynomial K) (RatFunc K) g :=
    RatFunc.aeval_X_left_eq_algebraMap g
  rw [invOf_eq_inv,evalX] at h
  apply mul_right_cancel₀ (pow_ne_zero _ xn)
  change (g.reflect n).eval₂ (algebraMap K (RatFunc K)) x⁻¹*x^n=_
  rw [h,mul_assoc,←mul_pow,inv_mul_cancel₀ xn,one_pow,mul_one]
def weightedInfinity (f : (Polynomial (Polynomial K))) (H d : ℕ) : (Polynomial (Polynomial K)) :=
  ∑ i∈f.support, monomial i ((f.coeff i).reflect (H-d*i))
theorem coeff_weightedInfinity (f : (Polynomial (Polynomial K))) (H d i : ℕ) :
    (weightedInfinity f H d).coeff i=(f.coeff i).reflect (H-d*i) := by
  classical
  by_cases mem : i∈f.support
  · rw [weightedInfinity,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem i mem]
    · simp
    · intro j _ neq; simp [coeff_monomial,neq]
  · rw [weightedInfinity,Polynomial.finsetSum_coeff,notMem_support_iff.mp mem,Polynomial.reflect_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≠ i := fun h => mem (h ▸ hj)
    simp [Polynomial.coeff_monomial, hj']
theorem infinity_degree (f : (Polynomial (Polynomial K))) (H d : ℕ) : (weightedInfinity f H d).natDegree=f.natDegree := by
  by_cases fn : f=0
  · simp [fn,weightedInfinity]
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_weightedInfinity,coeff_eq_zero_of_natDegree_lt hj,reflect_zero]
  · apply le_natDegree_of_ne_zero
    rw [coeff_weightedInfinity,coeff_natDegree]
    intro zero
    let b := f.leadingCoeff
    have nz : b≠0 := leadingCoeff_ne_zero.mpr fn
    apply nz
    apply Polynomial.ext
    intro j
    have req := congrArg (fun q : (Polynomial K) => q.coeff (revAt (H-d*f.natDegree) j)) zero
    simp only [coeff_reflect,revAt_invol,coeff_zero] at req
    exact req
theorem infinity_field (f : (Polynomial (Polynomial K))) (H d : ℕ)
    (weights : ∀ i≤f.natDegree,(f.coeff i).natDegree+d*i≤H) :
    (weightedInfinity f H d).map (AtInfinity K)=
      C (((RatFunc.X : RatFunc K)⁻¹)^(H-d*f.natDegree))*
        ((f.map (algebraMap (Polynomial K) (RatFunc K))).scaleRoots (((RatFunc.X : RatFunc K)⁻¹)^d)) := by
  let j := algebraMap (Polynomial K) (RatFunc K)
  let t := ((RatFunc.X : RatFunc K)⁻¹)
  let e := f.natDegree
  have hf : (f.map j).natDegree=e := natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _
  have de : d*e ≤ H := (Nat.le_add_left ..).trans (weights _ le_rfl)
  apply Polynomial.ext
  intro i
  rw [coeff_map,coeff_weightedInfinity,coeff_C_mul,coeff_scaleRoots,coeff_map,hf]
  change AtInfinity K ((f.coeff i).reflect (H-d*i))=t^(H-d*e)*(j (f.coeff i)*(t^d)^(e-i))
  by_cases small : i≤e
  · have hi := weights i small
    have eq : H-d*i=(H-d*e)+d*(e-i) := by
      have hd : d*(e-i)+d*i=d*e := by rw [← Nat.mul_add,Nat.sub_add_cancel small]
      omega
    rw [reverse_atInfinity _ _ (by omega),eq,pow_add,pow_mul]
    ring
  · have large : f.natDegree < i := Nat.lt_of_not_ge small
    rw [coeff_eq_zero_of_natDegree_lt large,reflect_zero,map_zero,map_zero,zero_mul,mul_zero]
def resultantWidth (e H d : ℕ) : ℕ :=
  (H-d*e)*(e+(e-1))+d*(e*(e-1))
theorem resultantWidth_eq {e H d : ℕ} (pos : 0<e) (fit : d*e≤H) :
    resultantWidth e H d+d*e^2=(2*e-1)*H := by
  let a := H-d*e
  have eqH : H=a+d*e := (Nat.sub_add_cancel fit).symm
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show 1≤e from pos)
  unfold resultantWidth
  change a*(e+(e-1))+d*(e*(e-1))+d*e^2=(2*e-1)*H
  rw [eqH,eq,show 1+k-1=k by omega,show 2*(1+k)-1=2*k+1 by omega]
  ring
theorem infinity_resultant (f : (Polynomial (Polynomial K))) (H d : ℕ) (pos : 0<f.natDegree)
    (tame : (f.natDegree:K)≠0)
    (weights : ∀ i≤f.natDegree,(f.coeff i).natDegree+d*i≤H)
    (resBound : (paddedRes f).natDegree≤resultantWidth f.natDegree H d) :
    paddedRes (weightedInfinity f H d)=
      (paddedRes f).reflect (resultantWidth f.natDegree H d) := by
  let e := f.natDegree
  let t := ((RatFunc.X : RatFunc K)⁻¹)
  let j := algebraMap (Polynomial K) (RatFunc K)
  let g := weightedInfinity f H d
  let P := f.map j
  have pdeg : P.natDegree=e := natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _
  have tn : t≠0 := inv_ne_zero RatFunc.X_ne_zero
  have etame : (e : RatFunc K)≠0 := by
    simpa only [map_natCast,e] using
      (map_ne_zero_iff (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K)).injective).mpr tame
  have pder : P.derivative.natDegree=P.natDegree-1 := derivative_degree P
    (pdeg ▸ pos) (pdeg ▸ etame)
  have fromFinite : j (paddedRes f)=P.resultant P.derivative e (e-1) := by
    unfold paddedRes
    rw [←resultant_map_map,←derivative_map]
  have power := resultant_scaleRoots P P.derivative (t^d)
  have scale : (P.scaleRoots (t^d)).resultant (P.derivative.scaleRoots (t^d)) e (e-1)=
      t^(d*(e*(e-1)))*j (paddedRes f) := by
    rw [natDegree_scaleRoots,natDegree_scaleRoots,pder,pdeg,←pow_mul,←fromFinite] at power
    exact power
  apply atInfinity_injective (K:=K)
  change AtInfinity K (paddedRes g)=_
  rw [reverse_atInfinity _ _ resBound]
  change AtInfinity K (g.resultant g.derivative g.natDegree (g.natDegree-1))=_
  rw [←resultant_map_map,←derivative_map,infinity_degree,
    infinity_field f H d weights,derivative_C_mul,scaleRoots_derivative _ _ pder,
    resultant_C_mul_left,resultant_C_mul_right]
  change (t^(H-d*e))^(e-1)*((t^(H-d*e))^e*
      (P.scaleRoots (t^d)).resultant (P.derivative.scaleRoots (t^d)) e (e-1))=_
  rw [scale,←mul_assoc,←pow_add,←pow_mul,←mul_assoc,←pow_add]
  unfold resultantWidth
  ring
end
end Lower6960.MonicChart
end Merged_R6960MonicChartInfinityPolynomial
section Merged_R6960MonicChartInfinityRing
set_option maxRecDepth 16000
set_option maxHeartbeats 2700000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
abbrev Infinity (K : Type*) [Field K] [DecidableEq (RatFunc K)] := SheetNorm.Infinity K
private theorem valuation_reciprocal_pow (n : ℕ) :
    RatFunc.inftyValuation K (((RatFunc.X : RatFunc K)⁻¹)^n)=WithZero.exp (-(n:ℤ)) := by
  rw [show ((RatFunc.X : RatFunc K)⁻¹)^n=RatFunc.X^(-(n:ℤ)) by rw [zpow_neg,zpow_natCast,inv_pow],
    RatFunc.inftyValuation.X_zpow]
private theorem invert_poly (p : (Polynomial K)) :
    AtInfinity K p=algebraMap (Polynomial K) (RatFunc K) p.reverse * ((RatFunc.X : RatFunc K)⁻¹)^p.natDegree := by
  have reflect_twice : p.reverse.reflect p.natDegree=p := by
    apply Polynomial.ext
    intro i
    rw [coeff_reflect,coeff_reverse,revAt_invol]
  have eq := reverse_atInfinity p.reverse p.natDegree (reverse_natDegree_le p)
  rwa [reflect_twice] at eq
theorem val_poly_infinity (p : (Polynomial K)) (pn : p≠0) :
    RatFunc.inftyValuation K (AtInfinity K p)=WithZero.exp (-(p.natTrailingDegree:ℤ)) := by
  rw [invert_poly,map_mul,valuation_reciprocal_pow]
  change RatFunc.inftyValuationDef K (algebraMap (Polynomial K) (RatFunc K) p.reverse) * _ = _
  rw [RatFunc.inftyValuation.polynomial _ (reverse_eq_zero.not.mpr pn),←WithZero.exp_add]
  have d := congrArg (fun n : ℕ => (n:ℤ)) (natDegree_eq_reverse_natDegree_add_natTrailingDegree p)
  push_cast at d
  congr 1
  omega
def inftyRingEval (K : Type*) [Field K] [DecidableEq (RatFunc K)] : (Polynomial K)→+*Infinity K where
  toFun p := ⟨AtInfinity K p,by
    change RatFunc.inftyValuation K (AtInfinity K p)≤1
    by_cases h : p=0
    · simp [h]
    rw [val_poly_infinity p h,←WithZero.exp_zero,WithZero.exp_le_exp]
    omega⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' p q := Subtype.ext (map_add _ _ _)
  map_mul' p q := Subtype.ext (map_mul _ _ _)
theorem inftyRingEval_injective : Function.Injective (inftyRingEval K) :=
  fun a b eq => atInfinity_injective (K:=K) (congrArg Subtype.val eq)
theorem inftyRingEval_isUnit (p : (Polynomial K)) (co : p.coeff 0≠0) :
    IsUnit (inftyRingEval K p) := by
  let a := inftyRingEval K p
  have pn : p≠0 := fun h=>co (by rw [h,coeff_zero])
  have val : RatFunc.inftyValuation K (a:RatFunc K)=1 := by
    change RatFunc.inftyValuation K (AtInfinity K p)=1
    rw [val_poly_infinity p pn,natTrailingDegree_eq_zero.mpr (Or.inr co)]
    simp
  have an : (a:RatFunc K)≠0 :=
    (map_ne_zero_iff _ (atInfinity_injective (K:=K))).mpr pn
  let inv : Infinity K := ⟨(a:RatFunc K)⁻¹,by
    change RatFunc.inftyValuation K (a:RatFunc K)⁻¹≤1
    rw [map_inv₀,val,inv_one]⟩
  exact ⟨⟨a,inv,Subtype.ext (mul_inv_cancel₀ an),Subtype.ext (inv_mul_cancel₀ an)⟩,rfl⟩
theorem mapped_X_infty :
    ((inftyRingEval K (Polynomial.X : (Polynomial K))):RatFunc K)=RatFunc.X⁻¹ := by
  change (AtInfinity K) (Polynomial.X : (Polynomial K))=_
  exact aeval_X _
theorem reflected_local_factor (p : (Polynomial K)) (d : ℕ) (fit : p.natDegree≤d) :
    inftyRingEval K (p.reflect d)=
      (inftyRingEval K (Polynomial.X : (Polynomial K)))^(d-p.natDegree)*inftyRingEval K p.reverse := by
  apply Subtype.ext
  change AtInfinity K (p.reflect d) =
    ((inftyRingEval K (Polynomial.X : (Polynomial K))):RatFunc K)^(d-p.natDegree)*AtInfinity K p.reverse
  have tail : AtInfinity K p.reverse=
      algebraMap (Polynomial K) (RatFunc K) p*((RatFunc.X : RatFunc K)⁻¹)^p.natDegree :=
    reverse_atInfinity p p.natDegree le_rfl
  have eq : ((RatFunc.X : RatFunc K)⁻¹)^d =
      ((RatFunc.X : RatFunc K)⁻¹)^(d-p.natDegree)*((RatFunc.X : RatFunc K)⁻¹)^p.natDegree := by
    rw [←pow_add,Nat.sub_add_cancel fit]
  rw [mapped_X_infty,reverse_atInfinity _ _ fit,tail,eq]
  ring
end
end Lower6960.MonicChart
end Merged_R6960MonicChartInfinityRing
end Merged_R6960MonicChartInfinityRing
end
end GroupLegacyPart223

section GroupLegacyPart224
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960HeightCompression
noncomputable section
set_option maxHeartbeats 1000000
namespace Lower6960.HeightCompression
open Polynomial Matrix
open scoped BigOperators Polynomial Matrix
variable {F : Type*} [Field F] {ι α : Type*} [Fintype ι]
abbrev Coeffs (F : Type*) [Field F] {ι : Type*} (weight : ι→ℕ) (width : ℕ) :=
  ∀ j,degreeLT F (width-weight j)
def evaluation (A : Matrix α ι (Polynomial F)) (weight : ι→ℕ) (width : ℕ) :
    Coeffs F weight width →ₗ[F] (α→(Polynomial F)) where
  toFun v i := ∑ j,A i j*(v j : (Polynomial F))
  map_add' v w := by funext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by funext i; simp [Finset.smul_sum]
theorem weighted_kernel [Finite α] (A : Matrix α ι (Polynomial F)) (weight : ι→ℕ) (width : ℕ)
    (col : ∀ i j,(A i j).natDegree≤weight j) (k : ℕ)
    (ker : k≤Module.finrank (FractionRing (Polynomial F))
      (LinearMap.ker (A.map (algebraMap (Polynomial F) (FractionRing (Polynomial F)))).mulVecLin)) :
    (∑ j : ι, (width-weight j)) ≤ (Fintype.card ι-k)*width+
      Module.finrank F (LinearMap.ker (evaluation A weight width)) := by
  classical
  let E:=FractionRing (Polynomial F)
  let a:=algebraMap (Polynomial F) E
  let M:=A.map a
  let R:=Submodule.span E (Set.range M.row)
  let m:=Module.finrank E R
  have rank : m+Module.finrank E (LinearMap.ker M.mulVecLin)=Fintype.card ι := by
    have h:=M.mulVecLin.finrank_range_add_finrank_ker
    change M.rank+_= _ at h
    rw [M.rank_eq_finrank_span_row,Module.finrank_pi_fintype] at h
    simpa [m,R] using h
  have bound : m≤Fintype.card ι-k := by
    change k≤Module.finrank E (LinearMap.ker M.mulVecLin) at ker
    omega
  obtain ⟨B,mem,span,_⟩:=Submodule.exists_fun_fin_finrank_span_eq E (Set.range M.row)
  change Fin m → (ι→E) at B
  choose row hrow using mem
  have fits (v : Coeffs F weight width) (i : α) :
      (evaluation A weight width v i)∈degreeLT F width := by
    apply Submodule.sum_mem
    intro j _
    by_cases z : (v j : (Polynomial F))=0
    · simp [z]
    by_cases c : A i j=0
    · simp [c]
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero c z)).mp
    have h:= (natDegree_lt_iff_degree_lt z).mpr (mem_degreeLT.mp (v j).property)
    have u:= (natDegree_mul_le (p:=A i j) (q:=(v j:(Polynomial F)))).trans (Nat.add_le_add_right (col i j) _)
    omega
  let small : Coeffs F weight width →ₗ[F] (Fin m → degreeLT F width) :=
    LinearMap.pi fun i => (((LinearMap.proj (row i)).comp (evaluation A weight width)).codRestrict
      (degreeLT F width) (fun v => fits v (row i)))
  have eq : LinearMap.ker small=LinearMap.ker (evaluation A weight width) := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      let ev : ι→E:=fun j=>a (v j : (Polynomial F))
      have hb (i : Fin m) : B i ⬝ᵥ ev=0 := by
        rw [←hrow i]
        have h:=congrArg (fun g : Fin m → degreeLT F width => (g i : (Polynomial F))) hv
        change (∑ j,A (row i) j*(v j : (Polynomial F)))=0 at h
        simpa [ev,M,Matrix.row,dotProduct] using congrArg a h
      funext i
      apply IsFractionRing.injective (Polynomial F) E
      have hi : M.row i∈Submodule.span E (Set.range B) := by
        rw [span]; exact Submodule.subset_span ⟨i,rfl⟩
      have zero : M.row i ⬝ᵥ ev=0 := by
        refine Submodule.span_induction (p:=fun x _=>x ⬝ᵥ ev=0) ?_ ?_ ?_ ?_ hi
        · rintro _ ⟨j,rfl⟩; exact hb j
        · exact zero_dotProduct _
        · intro x y _ _ hx hy; rw [add_dotProduct,hx,hy,add_zero]
        · intro c x _ hx; rw [smul_dotProduct,hx,smul_zero]
      simpa [evaluation,ev,M,Matrix.row,dotProduct] using zero
    · intro hv
      funext i
      apply Subtype.ext
      exact congrFun hv (row i)
  have source : Module.finrank F (Coeffs F weight width)=∑ j : ι, (width-weight j) := by
    simp [Coeffs,Module.finrank_pi_fintype,(degreeLTEquiv F _).finrank_eq]
  have target : Module.finrank F (Fin m → degreeLT F width)=m*width := by
    simp [Module.finrank_pi_fintype,(degreeLTEquiv F _).finrank_eq]
  have size:=small.finrank_range_add_finrank_ker
  rw [source,eq] at size
  rw [←size]
  exact Nat.add_le_add_right ((Submodule.finrank_le ..).trans
    (target.le.trans (Nat.mul_le_mul_right _ bound))) _
end Lower6960.HeightCompression
end
end Merged_R6960HeightCompression
section Merged_R6960RetainedCompressionVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Matrix Finset
open scoped BigOperators Polynomial Matrix
abbrev Slots (a b : ℕ) := Fin (a+1) × Fin (b+1)
def columnWeight {a b : ℕ} (d : ℕ) (m : Slots a b) : ℕ := d*m.1.val
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionVolume
section Merged_R6960RetainedCompressionBox
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial MvPolynomial Finset
open scoped Polynomial BigOperators Pointwise
abbrev Index : Type := Option PUnit
abbrev Exponent := Index →₀ ℕ
abbrev Curve (A : Type*) [CommSemiring A] := MvPolynomial Index A
abbrev ordinate : Index := none
abbrev parameter : Index := some PUnit.unit
def Exponents (a b : ℕ) : Set Exponent :=
  {m | m ordinate≤a ∧ m parameter≤b}
def exponent {a b} (m : Slots a b) : Exponent :=
  Finsupp.equivFunOnFinite.symm (fun i : Index => i.elim m.1.val (fun _ => m.2.val))
@[simp] theorem exponent_y {a b} (m : Slots a b) :
    exponent m ordinate=m.1.val := by simp [exponent]
@[simp] theorem exponent_z {a b} (m : Slots a b) :
    exponent m parameter=m.2.val := by simp [exponent]
theorem exponent_injective {a b} : Function.Injective (exponent (a:=a) (b:=b)) := by
  intro x y h
  apply Prod.ext
  · apply Fin.ext
    simpa only [exponent_y] using congrArg (fun m : Exponent => m ordinate) h
  · apply Fin.ext
    simpa only [exponent_z] using congrArg (fun m : Exponent => m parameter) h
theorem exponent_exhaustive {a b} {t : Exponent} (h : t∈Exponents a b) :
    ∃ m : Slots a b, exponent m=t := by
  refine ⟨⟨⟨_,Nat.lt_succ_of_le h.1⟩,⟨_,Nat.lt_succ_of_le h.2⟩⟩,?_⟩
  ext i
  cases i with
  | none => simp
  | some i => cases i; simp
abbrev Box (A : Type*) [CommSemiring A] (a b : ℕ) :=
  MvPolynomial.restrictSupport A (Exponents a b)
theorem box_iff {A : Type*} [CommSemiring A] (Q : Curve A) (a b : ℕ) :
    Q∈Box A a b ↔ Q.degreeOf ordinate≤a ∧ Q.degreeOf parameter≤b := by
  change (∀ m∈Q.support,m∈Exponents a b) ↔ _
  simp only [MvPolynomial.degreeOf_le_iff,Exponents,Set.mem_setOf_eq]
  exact ⟨fun h => ⟨fun m mQ => (h m mQ).1,fun m mQ => (h m mQ).2⟩,
    fun h m mQ => ⟨h.1 m mQ,h.2 m mQ⟩⟩
private def underlyingWeight (d : ℕ) (i : Option Index) : ℕ :=
  i.elim 1 (fun j => j.elim d (fun _ => 0))
def height {F : Type*} [Field F] (d : ℕ) (Q : Curve (Polynomial F)) : ℕ :=
  ((MvPolynomial.optionEquivRight F Index).symm Q).weightedTotalDegree (underlyingWeight d)
theorem height_mul {F : Type*} [Field F] (d : ℕ) {P Q : Curve (Polynomial F)} (pn : P≠0) (qn : Q≠0) :
    height d (P*Q)=height d P+height d Q := by
  let f := (MvPolynomial.optionEquivRight F Index).symm
  unfold height
  rw [map_mul,MvPolynomial.weightedTotalDegree_mul]
  · exact (map_ne_zero_iff f.toRingHom f.injective).mpr pn
  · exact (map_ne_zero_iff f.toRingHom f.injective).mpr qn
private theorem weight_exp (d i : ℕ) (m : Exponent) :
    (m.optionElim i).weight (underlyingWeight d)=i+d*m ordinate := by
  unfold underlyingWeight
  rw [Finsupp.weight_optionElim, one_mul]
  congr 1
  conv_lhs => rw [← Finsupp.optionElim_some m]
  rw [Finsupp.weight_optionElim]
  simp [Finsupp.weight_apply]
private theorem coeff_split {F : Type*} [Field F] (Q : Curve (Polynomial F)) (m : Exponent) (i : ℕ) :
    ((MvPolynomial.optionEquivRight F Index).symm Q).coeff (m.optionElim i) =
      (Q.coeff m).coeff i := by
  rw [← MvPolynomial.optionEquivRight_coeff_coeff,
    AlgEquiv.apply_symm_apply]
theorem coeff_height {F : Type*} [Field F] (d : ℕ) (Q : Curve (Polynomial F)) (m : Exponent)
    (nz : Q.coeff m≠0) : (Q.coeff m).natDegree+d*m ordinate≤height d Q := by
  have pos : m.optionElim (Q.coeff m).natDegree ∈
      ((MvPolynomial.optionEquivRight F Index).symm Q).support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [coeff_split,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr nz
  have bound := MvPolynomial.le_weightedTotalDegree (underlyingWeight d) pos
  rwa [weight_exp] at bound
theorem height_lt_of_coeff {F : Type*} [Field F] {d W : ℕ} (positive : 0<W) (Q : Curve (Polynomial F))
    (caps : ∀ m, Q.coeff m≠0 → (Q.coeff m).natDegree+d*m ordinate<W) :
    height d Q<W := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt positive (by decide : 0 < (1 : ℕ)))
  unfold height MvPolynomial.weightedTotalDegree
  apply Finset.sup_le
  intro m hm
  rw [← Finsupp.optionElim_some m] at hm ⊢
  rw [weight_exp]
  have hn := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_split] at hn
  have hi := Polynomial.le_natDegree_of_ne_zero hn
  have hc := caps m.some (fun z => hn (by rw [z,Polynomial.coeff_zero]))
  have h := (Nat.add_le_add_right hi _).trans_lt hc
  omega
def packed {F : Type*} [Field F] {a b d W : ℕ}
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W) :
    Curve (Polynomial F) := ∑ m : Slots a b, MvPolynomial.monomial (exponent m) (v m : (Polynomial F))
def packLinear (F : Type*) [Field F] (a b d W : ℕ) :
    HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W →ₗ[F] Curve (Polynomial F) where
  toFun := packed
  map_add' v u := by
    simp only [packed,Pi.add_apply,Submodule.coe_add,map_add,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [packed,Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,
      Finset.smul_sum,MvPolynomial.smul_monomial]
@[simp] theorem coeff_pack {F : Type*} [Field F] {a b d W : ℕ}
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W)
    (m : Slots a b) :
    (packLinear F a b d W v).coeff (exponent m)=(v m : (Polynomial F)) := by
  classical
  change (packed v).coeff (exponent m)=_
  rw [packed,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · simp
  · intro j _ ne
    rw [MvPolynomial.coeff_monomial, if_neg (exponent_injective.ne ne)]
private theorem coeff_pack_other {F : Type*} [Field F] {a b d W : ℕ}
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W)
    {m : Exponent} (no : ∀ j : Slots a b, exponent j≠m) :
    (packLinear F a b d W v).coeff m=0 := by
  change (packed v).coeff m=0
  rw [packed,MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero (fun j _ => by rw [MvPolynomial.coeff_monomial, if_neg (no j)])
theorem pack_injective {F : Type*} [Field F] (a b d W : ℕ) :
    Function.Injective (packLinear F a b d W) := by
  intro v w eq
  funext i
  apply Subtype.ext
  rw [← coeff_pack v i,← coeff_pack w i,eq]
theorem pack_box {F : Type*} [Field F] {a b d W : ℕ}
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W) :
    packLinear F a b d W v∈Box (Polynomial F) a b := by
  classical
  change ∀ m∈(packed v).support,m∈Exponents a b
  intro m pm
  by_contra hm
  have no (j : Slots a b) : exponent j≠m := by
    intro e
    apply hm
    rw [← e]
    exact ⟨by simpa only [exponent_y] using Nat.le_of_lt_succ j.1.isLt,
      by simpa only [exponent_z] using Nat.le_of_lt_succ j.2.isLt⟩
  exact MvPolynomial.mem_support_iff.mp pm (coeff_pack_other v no)
theorem pack_height {F : Type*} [Field F] {a b d W : ℕ} (positive : 0<W)
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W) :
    height d (packLinear F a b d W v)<W := by
  apply height_lt_of_coeff positive
  intro m nz
  have fit : m∈Exponents a b := (pack_box v) (MvPolynomial.mem_support_iff.mpr nz)
  obtain ⟨j,rfl⟩ := exponent_exhaustive fit
  rw [coeff_pack] at nz ⊢
  rw [exponent_y]
  have hc := (Polynomial.natDegree_lt_iff_degree_lt nz).mpr (mem_degreeLT.mp (v j).property)
  change (v j : (Polynomial F)).natDegree < W-d*j.1.val at hc
  omega
theorem represented {F : Type*} [Field F] {a b d W : ℕ}
    (Q : Curve (Polynomial F)) (box : Q∈Box (Polynomial F) a b) (cap : height d Q<W) :
    ∃ v, packLinear F a b d W v=Q := by
  classical
  let v (j : Slots a b) : degreeLT F (W-columnWeight d j) :=
    ⟨Q.coeff (exponent j),by
      by_cases h : Q.coeff (exponent j)=0
      · rw [h]; exact Submodule.zero_mem _
      apply mem_degreeLT.mpr
      apply (Polynomial.natDegree_lt_iff_degree_lt h).mp
      have le := (coeff_height d Q (exponent j) h).trans_lt cap
      rw [exponent_y] at le
      change _ < W-d*j.1.val
      omega⟩
  refine ⟨v,?_⟩
  ext m
  by_cases hz : Q.coeff m=0
  · by_cases hi : ∃ j : Slots a b, exponent j=m
    · obtain ⟨j,rfl⟩ := hi
      rw [coeff_pack]
    · rw [coeff_pack_other v (fun j hj => hi ⟨j,hj⟩), hz]
  · obtain ⟨j,rfl⟩ := exponent_exhaustive (box (MvPolynomial.mem_support_iff.mpr hz))
    rw [coeff_pack]
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionBox
section Merged_R6960RetainedCompressionRelations
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Matrix Finset
open scoped BigOperators Polynomial Matrix
def evaluate {F : Type*} [Field F] (z : F) (S : (Polynomial F)) : Curve (Polynomial F) →+* (Polynomial F) :=
  MvPolynomial.eval (fun j : Index => j.elim S (fun _ => C z))
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionRelations
section Merged_R6960RetainedCompressionCut
set_option maxRecDepth 15000
set_option maxHeartbeats 2300000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Finset
open K1_14 (L)
open CurvatureSquares (Ordinate zView coeff_swap)
open scoped Polynomial
private def raw {A : Type*} [CommSemiring A] : Curve A ≃+* Polynomial (Polynomial A) :=
  (MvPolynomial.optionEquivLeft A PUnit).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv A PUnit).toRingEquiv)
def view : Curve (Polynomial L) ≃+* Ordinate :=
  raw.trans (Polynomial.mapEquiv Bivariate.swap.toRingEquiv)
private theorem raw_y {A : Type*} [CommSemiring A] (Q : Curve A) :
    (raw Q).natDegree=Q.degreeOf ordinate := by
  change (((MvPolynomial.optionEquivLeft A PUnit Q).map
    (MvPolynomial.uniqueAlgEquiv A PUnit).toRingHom).natDegree)=_
  trans (MvPolynomial.optionEquivLeft A PUnit Q).natDegree
  · exact natDegree_map_eq_of_injective
      (f := (MvPolynomial.uniqueAlgEquiv A PUnit).toRingHom)
      (MvPolynomial.uniqueAlgEquiv A PUnit).injective _
  · exact MvPolynomial.natDegree_optionEquivLeft A Q
theorem view_y (Q : Curve (Polynomial L)) : (view Q).natDegree=Q.degreeOf ordinate := by
  change (((raw Q).map Bivariate.swap.toRingHom).natDegree)=_
  exact (natDegree_map_eq_of_injective (f:=Bivariate.swap.toRingHom)
    Bivariate.swap.injective _).trans (raw_y Q)
private theorem coeff_raw {A : Type*} [CommSemiring A] (Q : Curve A) (i j : ℕ) :
    ((raw Q).coeff i).coeff j =
      Q.coeff ((Finsupp.single (PUnit.unit : PUnit) j).optionElim i) := by
  change (((MvPolynomial.optionEquivLeft A PUnit Q).map
    (MvPolynomial.uniqueAlgEquiv A PUnit).toRingHom).coeff i).coeff j=_
  rw [coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv A PUnit)
    ((MvPolynomial.optionEquivLeft A PUnit Q).coeff i)).coeff j = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv,MvPolynomial.optionEquivLeft_coeff_coeff]
private theorem raw_seed {A : Type*} [CommSemiring A] (Q : Curve A) (i : ℕ) :
    ((raw Q).coeff i).natDegree≤Q.degreeOf parameter := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_raw]
  by_contra nz
  have deg := MvPolynomial.le_degreeOf_of_mem_support parameter (MvPolynomial.mem_support_iff.mpr nz)
  simp [parameter] at deg
  exact (not_lt_of_ge (show j ≤ Q.degreeOf parameter from deg)) hj
theorem view_z (Q : Curve (Polynomial L)) : (zView (view Q)).natDegree=Q.degreeOf parameter := by
  have swap_twice : (view Q).map Bivariate.swap.toRingHom=raw Q := by
    apply Polynomial.ext
    intro i
    change (((raw Q).map Bivariate.swap.toRingHom).map Bivariate.swap.toRingHom).coeff i=_
    rw [coeff_map,coeff_map]
    exact Bivariate.swap_swap_apply _
  change (Bivariate.swap ((view Q).map Bivariate.swap.toRingHom)).natDegree=_
  rw [swap_twice]
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.ext
    intro i
    rw [coeff_swap,coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((raw_seed Q i).trans_lt hj)
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    let i := m ordinate
    let j := m parameter
    have same : (Finsupp.single (PUnit.unit : PUnit) j).optionElim i=m := by
      ext k
      cases k with
      | none => simp [i,ordinate]
      | some l => cases l; simp [j,parameter]
    have h := MvPolynomial.mem_support_iff.mp hm
    rw [← same, ← coeff_raw, ← coeff_swap] at h
    have term : ((Bivariate.swap (raw Q)).coeff j)≠0 := fun hzero => h (by rw [hzero,coeff_zero])
    exact Polynomial.le_natDegree_of_ne_zero term
theorem abscissa_coeff_height (Q : Curve (Polynomial L)) (d i : ℕ)
    (nz : (view Q).coeff i≠0) :
    ((view Q).coeff i).natDegree+d*i≤height d Q := by
  let n := ((view Q).coeff i).natDegree
  have nonzero : ((view Q).coeff i).coeff n≠0 := by
    change ((view Q).coeff i).leadingCoeff≠0
    exact leadingCoeff_ne_zero.mpr nz
  obtain ⟨j,hj⟩ := Polynomial.support_nonempty.mpr nonzero
  have term := Polynomial.mem_support_iff.mp hj
  change (((((raw Q).map Bivariate.swap.toRingHom).coeff i).coeff n).coeff j)≠0 at term
  rw [coeff_map] at term
  change ((Bivariate.swap ((raw Q).coeff i)).coeff n).coeff j≠0 at term
  rw [coeff_swap,coeff_raw] at term
  have cap := coeff_height d Q ((Finsupp.single (PUnit.unit : PUnit) j).optionElim i)
    (fun zero => term (by rw [zero,Polynomial.coeff_zero]))
  rw [Finsupp.optionElim_apply_none] at cap
  exact (Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero term) _).trans cap
theorem abscissa_le_height (Q : Curve (Polynomial L)) (d : ℕ) :
    (CurvatureSquares.xView (view Q)).natDegree≤height d Q := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  ext i j
  change (((Bivariate.swap (view Q)).coeff n).coeff i).coeff j=0
  rw [coeff_swap]
  change ((((raw Q).map Bivariate.swap.toRingHom).coeff i).coeff n).coeff j=0
  rw [coeff_map]
  change ((Bivariate.swap ((raw Q).coeff i)).coeff n).coeff j=0
  rw [coeff_swap,coeff_raw]
  by_cases zero : Q.coeff ((Finsupp.single (PUnit.unit : PUnit) j).optionElim i)=0
  · simp [zero]
  apply coeff_eq_zero_of_natDegree_lt
  have h := coeff_height d Q _ zero
  omega
private theorem eval_raw {F : Type*} [Field F] (z : F) (S : (Polynomial F)) (Q : Curve (Polynomial F)) :
    evaluate z S Q=((raw Q).map (evalRingHom (C z))).eval S := by
  rw [evaluate,MvPolynomial.optionEquivLeft_elim_eval]
  change ((MvPolynomial.optionEquivLeft (Polynomial F) PUnit Q).map (MvPolynomial.eval (fun _=>C z))).eval S =
    ((((MvPolynomial.optionEquivLeft (Polynomial F) PUnit Q).map
      (MvPolynomial.uniqueAlgEquiv (Polynomial F) PUnit).toRingHom).map (evalRingHom (C z)))).eval S
  rw [Polynomial.map_map]
  congr 2
  apply RingHom.ext
  intro a
  change MvPolynomial.eval (fun _ : PUnit => C z) a =
    (((MvPolynomial.uniqueAlgEquiv (Polynomial F) PUnit) a : Polynomial (Polynomial F))).eval (C z)
  exact (MvPolynomial.eval₂_const_uniqueAlgEquiv (φ:=RingHom.id (Polynomial F)) (f:=a) (a:=C z)).symm
theorem evaluate_view (z : L) (S : (Polynomial L)) (Q : Curve (Polynomial L)) :
    evaluate z S Q=(specialize (view Q) z).eval S := by
  rw [eval_raw]
  apply congrArg (fun E : Polynomial (Polynomial L) => E.eval S)
  apply Polynomial.ext
  intro i
  change ((raw Q).map (evalRingHom (C z))).coeff i =
    (((raw Q).map Bivariate.swap.toRingHom).map (mapRingHom (evalRingHom z))).coeff i
  rw [coeff_map,coeff_map,coeff_map]
  have eq := eval_swap (Bivariate.swap ((raw Q).coeff i)) z
  rw [Bivariate.swap_swap_apply] at eq
  exact eq
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionCut
section Merged_R6960RetainedCompressionPureNodes
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Finset
open K1 (K I node)
open K1_14 (L liftPoly)
open CurvatureSquares (Ordinate zView coeff_caps)
open RetainedShortening (Word)
open scoped Polynomial
open CurvatureSquares (node_eval node_height node_ne root_count)
private abbrev embed := algebraMap K L
def atNode (P : Ordinate) (i : I) : Polynomial (Polynomial L) :=
  P.map (evalRingHom (C (embed (node i))))
def PureNodes (w : I → K) (P : Ordinate) : Prop :=
  ∀ i, (atNode P i).eval (C (embed (w i))) = 0 →
    atNode P i = C (atNode P i).leadingCoeff * (Polynomial.X-C (C (embed (w i))))^P.natDegree
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionPureNodes
end

section
set_option maxRecDepth 15000
set_option maxHeartbeats 2200000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Matrix Finset
open K1_14 (L)
open scoped Polynomial BigOperators
private theorem resultant_weighted_add_le {R : Type*} [CommRing R]
    (P Q : Polynomial (Polynomial R)) (m n a b d : ℕ)
    (hp : ∀ i≤m, (P.coeff i).natDegree+d*i≤a)
    (hq : ∀ i≤n, (Q.coeff i).natDegree+d*i≤b) :
    (resultant P Q m n).natDegree+d*(m*n)≤n*a+m*b := by
  classical
  let M := sylvester P Q m n
  let w : Fin (m+n) → ℕ := Fin.addCases (fun j : Fin m => b+d*j.val)
    (fun j : Fin n => a+d*j.val)
  have entry (σ : Equiv.Perm (Fin (m+n))) (i : Fin (m+n)) (ne : M (σ i) i≠0) :
      (M (σ i) i).natDegree+d*(σ i).val≤w i := by
    cases i using Fin.addCases with
    | left j =>
      have eq : M (σ (j.castAdd n)) (j.castAdd n) =
          if (σ (j.castAdd n)).val ∈ Set.Icc j.val (j.val+n) then
            Q.coeff ((σ (j.castAdd n)).val-j.val) else 0 := by simp [M,sylvester]
      rw [eq] at ne ⊢
      split_ifs at ne ⊢ with h
      · have low : j.val≤(σ (j.castAdd n)).val := h.1
        have small : (σ (j.castAdd n)).val-j.val≤n := by have := h.2; omega
        have c := hq _ small
        have step : d*((σ (j.castAdd n)).val-j.val)+d*j.val=d*(σ (j.castAdd n)).val := by
          rw [← Nat.mul_add,Nat.sub_add_cancel low]
        simp only [w,Fin.addCases_left]
        omega
      · exact (ne rfl).elim
    | right j =>
      have eq : M (σ (j.natAdd m)) (j.natAdd m) =
          if (σ (j.natAdd m)).val ∈ Set.Icc j.val (j.val+m) then
            P.coeff ((σ (j.natAdd m)).val-j.val) else 0 := by simp [M,sylvester]
      rw [eq] at ne ⊢
      split_ifs at ne ⊢ with h
      · have low : j.val≤(σ (j.natAdd m)).val := h.1
        have small : (σ (j.natAdd m)).val-j.val≤m := by have := h.2; omega
        have c := hp _ small
        have step : d*((σ (j.natAdd m)).val-j.val)+d*j.val=d*(σ (j.natAdd m)).val := by
          rw [← Nat.mul_add,Nat.sub_add_cancel low]
        simp only [w,Fin.addCases_right]
        omega
      · exact (ne rfl).elim
  let s := (∑ j : Fin m, d*j.val) + ∑ j : Fin n, d*j.val
  have ws : ∑ i,w i = n*a+m*b+s := by
    simp only [w,s,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,Finset.sum_add_distrib,
      Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    ring
  have pos : d*(m*n)≤n*a+m*b := by
    have h : d*m≤a := (Nat.le_add_left ..).trans (hp m le_rfl)
    calc
      _ = (d*m)*n := by ring
      _ ≤ a*n := Nat.mul_le_mul_right n h
      _ ≤ _ := by rw [Nat.mul_comm a n]; exact Nat.le_add_right ..
  have idx : (∑ i : Fin (m+n), d*i.val)=d*(m*n)+s := by
    simp only [s,Fin.sum_univ_add,Fin.val_castAdd,Fin.val_natAdd,Nat.mul_add,
      Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    ring
  have terms (σ : Equiv.Perm (Fin (m+n))) :
      (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natDegree≤n*a+m*b-d*(m*n) := by
    apply (Polynomial.natDegree_smul_le _ _).trans
    by_cases exists_zero : ∃ i, M (σ i) i=0
    · obtain ⟨i,h⟩ := exists_zero
      have zero : (∏ j : Fin (m+n), M (σ j) j)=0 :=
        Finset.prod_eq_zero (f := fun j => M (σ j) j) (Finset.mem_univ i) h
      rw [zero,natDegree_zero]
      exact Nat.zero_le _
    · push Not at exists_zero
      have bound := natDegree_prod_le Finset.univ (fun i=>M (σ i) i)
      have sum : (∑ i, ((M (σ i) i).natDegree+d*(σ i).val))≤∑ i,w i :=
        Finset.sum_le_sum (fun i _ => entry σ i (exists_zero i))
      have perm : (∑ i, d*(σ i).val) = ∑ i : Fin (m+n), d*i.val :=
        Equiv.sum_comp σ (fun i=>d*i.val)
      rw [Finset.sum_add_distrib,perm,ws,idx] at sum
      omega
  have det := natDegree_sum_le_of_forall_le (Finset.univ : Finset (Equiv.Perm (Fin (m+n)))) _
    (fun σ _ => terms σ)
  rw [← Matrix.det_apply] at det
  change M.det.natDegree+d*(m*n)≤_
  omega
theorem derivative_weighted_add_le {R : Type*} [CommRing R]
    (P : Polynomial (Polynomial R)) (e H d : ℕ) (he : 0<e)
    (cap : ∀ i≤e,(P.coeff i).natDegree+d*i≤H) :
    (P.resultant P.derivative e (e-1)).natDegree+d*e^2≤(2*e-1)*H := by
  have dh : d≤H := by have h := cap 1 he; simp at h; omega
  have der (i : ℕ) (hi : i≤e-1) :
      (P.derivative.coeff i).natDegree+d*i≤H-d := by
    have h := cap (i+1) (by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    have q := Polynomial.coeff_derivative_natDegree_le P i
    omega
  have bound := resultant_weighted_add_le P P.derivative e (e-1) H (H-d) d cap der
  have sum : (e-1)*H+e*(H-d)+e*d=(2*e-1)*H := by
    rw [add_assoc,← Nat.mul_add e (H-d) d,Nat.sub_add_cancel dh,← add_mul]
    have same : e-1+e=2*e-1 := by omega
    rw [same]
  have quad : d*(e*(e-1))+e*d=d*e^2 := by
    have delta : e-1+1=e := Nat.sub_add_cancel he
    calc
      _ = d*e*(e-1+1) := by ring
      _ = _ := by rw [delta]; ring
  have h := Nat.add_le_add_right bound (e*d)
  rw [sum,add_assoc,quad] at h
  exact h
end
end Lower6960.RetainedCompression
end
end GroupLegacyPart224

section GroupLegacyPart225
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960MonicChartActual
section Merged_R6960RetainedLinearBase
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial
open scoped Polynomial nonZeroDivisors
variable {F E : Type} [Field F] [Field E] [Algebra F E]
abbrev Fn (F : Type) [Field F] := FractionRing (Polynomial F)
def constants : (Polynomial F) →+* (Polynomial E) := mapRingHom (algebraMap F E)
theorem constants_injective : Function.Injective (constants (F:=F) (E:=E)) :=
  Polynomial.map_injective _ (algebraMap F E).injective
def rationalConstants : Fn F →+* Fn E :=
  IsFractionRing.map (constants_injective (F:=F) (E:=E))
abbrev incl (F : Type) [Field F] := algebraMap (Polynomial F) (Fn F)
theorem incl_injective (F : Type) [Field F] : Function.Injective (incl F) :=
  IsFractionRing.injective (Polynomial F) (Fn F)
@[simp] theorem rationalConstants_incl (a : (Polynomial F)) :
    rationalConstants (E:=E) (incl F a)=incl E (constants a) := by
  unfold rationalConstants IsFractionRing.map
  exact IsLocalization.map_eq _ _
@[simp] theorem eval_constants (a : (Polynomial F)) (x : F) :
    (constants (E:=E) a).eval (algebraMap F E x)=algebraMap F E (a.eval x) :=
  Polynomial.eval_map_apply (algebraMap F E) (p:=a) x
private theorem base_multiple_linear [Algebra.IsAlgebraic F E] (x : F) (r : E)
    (away : r≠algebraMap F E x) :
    ∃ b : (Polynomial F), b.eval x≠0 ∧ (Polynomial.X-C r)∣constants b := by
  have integ : IsIntegral F r := Algebra.IsIntegral.isIntegral r
  let b := minpoly F r
  have root : (constants (E:=E) b).eval r=0 := by
    change (b.map (algebraMap F E)).eval r=0
    rw [eval_map]
    exact minpoly.aeval F r
  refine ⟨b,?_ ,dvd_iff_isRoot.mpr root⟩
  intro zero
  have dvd : Polynomial.X-C x∣b := dvd_iff_isRoot.mpr zero
  have assoc := (irreducible_X_sub_C x).associated_of_dvd (minpoly.irreducible integ) dvd
  obtain ⟨a,eq⟩ := assoc.symm.dvd
  have mapped := congrArg (fun g : (Polynomial F) => (constants (E:=E) g).eval r) eq
  change (constants (E:=E) (Polynomial.X-C x)).eval r=(constants (E:=E) (b*a)).eval r at mapped
  rw [map_mul,eval_mul,root,zero_mul] at mapped
  have eq' : (constants (E:=E) (Polynomial.X-C x)).eval r=r-algebraMap F E x := by
    simp only [constants,coe_mapRingHom,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_C,eval_sub,eval_X,eval_C]
  rw [eq'] at mapped
  exact away (sub_eq_zero.mp mapped)
theorem base_multiple [IsAlgClosed E] [Algebra.IsAlgebraic F E]
    (x : F) (q : (Polynomial E)) (regular : q.eval (algebraMap F E x)≠0) :
    ∃ b : (Polynomial F), b.eval x≠0 ∧ q∣constants b := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at regular
  | unit q hu => exact ⟨1,by simp,hu.dvd⟩
  | mul a q an ir ih =>
    rw [eval_mul] at regular
    have qa : a.eval (algebraMap F E x)≠0 := fun z=>regular (by rw [z,mul_zero])
    have qq : q.eval (algebraMap F E x)≠0 := fun z=>regular (by rw [z,zero_mul])
    obtain ⟨u,hu,dU⟩ := ih qa
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_root q (degree_pos_of_irreducible ir).ne'
    have away : r≠algebraMap F E x := fun h=>qq (h ▸ hr)
    have n : Polynomial.X-C r∣q := dvd_iff_isRoot.mpr hr
    have tied := (irreducible_X_sub_C r).associated_of_dvd ir n
    obtain ⟨v,hv,dV⟩ := base_multiple_linear x r away
    exact ⟨v*u,by rw [eval_mul]; exact mul_ne_zero hv hu,
      by rw [map_mul]; exact mul_dvd_mul (tied.symm.dvd.trans dV) dU⟩
def base : (Polynomial F) →+* Fn E := (incl E).comp constants
theorem polynomial_integral [Algebra.IsAlgebraic F E] (p : (Polynomial E)) :
    (base (F:=F) (E:=E)).IsIntegralElem (incl E p) := by
  let j := base (F:=F) (E:=E)
  letI : Algebra (Polynomial F) (Fn E) := j.toAlgebra
  have const (a : E) : IsIntegral (Polynomial F) (incl E (C a)) := by
    let η : E →+* Fn E := (incl E).comp C
    have h : (algebraMap F E).IsIntegralElem a := Algebra.IsIntegral.isIntegral a
    have mapped := h.map η
    have eq : η.comp (algebraMap F E)=j.comp C := by
      apply RingHom.ext
      intro t
      simp [η,j,base,constants]
    rw [eq] at mapped
    exact mapped.of_comp
  have abscissa : IsIntegral (Polynomial F) (incl E (Polynomial.X : (Polynomial E))) := by
    have eq : (algebraMap (Polynomial F) (Fn E)) Polynomial.X=incl E (Polynomial.X : (Polynomial E)) := by
      change j Polynomial.X=_
      simp [j,base,constants]
    exact eq ▸ isIntegral_algebraMap
  change IsIntegral (Polynomial F) (incl E p)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact (const a).mul (abscissa.pow n)
theorem integral_is_polynomial {r : Fn E} (h : (base (F:=F) (E:=E)).IsIntegralElem r) :
    ∃ p : (Polynomial E), incl E p=r := by
  have integral : IsIntegral (Polynomial E) r := h.of_comp
  exact (isIntegrallyClosed_iff (K:=Fn E)).mp (inferInstance : IsIntegrallyClosed (Polynomial E)) integral
end
end Lower6960.RetainedLinear
end Merged_R6960RetainedLinearBase
section Merged_R6960RetainedLinearFactor
set_option maxRecDepth 15000
set_option maxHeartbeats 2300000
namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial
open scoped Polynomial nonZeroDivisors
variable {F E : Type} [Field F] [Field E] [Algebra F E]
abbrev Plane (F : Type) [Field F] := Polynomial (Polynomial F)
def arithmetic (P : Plane F) : Polynomial (Fn F) := P.map (incl F)
def geometric (P : Plane F) : Polynomial (Fn E) := P.map (base (E:=E))
theorem geometric_map (P : Plane F) : geometric (E:=E) P=(arithmetic P).map rationalConstants := by
  unfold geometric arithmetic
  rw [Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro a
  simp [base]
theorem geometric_deg (P : Plane F) : (geometric (E:=E) P).natDegree=P.natDegree := by
  have injective : Function.Injective (base (F:=F) (E:=E)) :=
    (incl_injective E).comp (constants_injective (F:=F) (E:=E))
  exact natDegree_map_eq_of_injective injective P
theorem arithmetic_irred {P : Plane F} (ir : Irreducible P) (pos : 0<P.natDegree) :
    Irreducible (arithmetic P) :=
  (ir.isPrimitive (Nat.ne_of_gt pos)).irreducible_iff_irreducible_map_fraction_map.mp ir
theorem node_not_zero {P : Plane F} (ir : Irreducible P) (pos : 0<P.natDegree) (x : F) :
    P.map (evalRingHom x)≠0 := by
  intro zero
  have prime := ir.isPrimitive (Nat.ne_of_gt pos)
  apply (irreducible_X_sub_C x).not_isUnit
  apply isPrimitive_iff_isUnit_of_C_dvd.mp prime
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro i
  apply dvd_iff_isRoot.mpr
  have gone := congrArg (fun Q : (Polynomial F) => Q.coeff i) zero
  simpa only [Polynomial.IsRoot,coeff_map,coe_evalRingHom,coeff_zero] using gone
abbrev numerator (r : Fn E) : (Polynomial E) := IsFractionRing.num (Polynomial E) r
abbrev denominator (r : Fn E) : (Polynomial E) := (IsFractionRing.den (Polynomial E) r).val
theorem denominator_ne (r : Fn E) : denominator r≠0 :=
  nonZeroDivisors.coe_ne_zero (IsFractionRing.den (Polynomial E) r)
theorem numerator_eq (r : Fn E) : r*incl E (denominator r)=incl E (numerator r) :=
  (IsFractionRing.num_mul_den_eq_num_iff_eq' (A:=(Polynomial E))).mpr rfl
private def line (r : Fn E) : Plane E := C (denominator r)*Polynomial.X+C (-numerator r)
private theorem line_primitive (r : Fn E) : (line r).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro b hb
  have coef := (C_dvd_iff_dvd_coeff ..).mp hb
  have first : b∣denominator r := by simpa [line] using coef 1
  have second : b∣numerator r := dvd_neg.mp (by simpa [line] using coef 0)
  exact IsFractionRing.num_den_reduced (Polynomial E) r second first
private theorem mapped_line (r : Fn E) :
    (line r).map (incl E)=C (incl E (denominator r))*(Polynomial.X-C r) := by
  simp only [line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_neg,map_neg]
  rw [← numerator_eq r]
  rw [mul_sub, mul_comm r, C_mul]
  ring
private theorem line_prod_primitive (s : Multiset (Fn E)) : ((s.map line).prod).IsPrimitive := by
  letI : NormalizedGCDMonoid (Polynomial E) := Classical.choice inferInstance
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact (line_primitive r).mul ih
private theorem mapped_lines (s : Multiset (Fn E)) :
    ((s.map line).prod).map (incl E)=C ((s.map (fun r=>incl E (denominator r))).prod) *
      (s.map (fun r=>Polynomial.X-C r)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,mapped_line,ih,C_mul]
    ring
theorem exists_regular_root {P : Plane F} (ir : Irreducible P) (pos : 0<P.natDegree)
    (splits : (geometric (E:=E) P).Splits) (x t : F) (hit : (P.map (evalRingHom x)).eval t=0) :
    ∃ r ∈ (geometric (E:=E) P).roots,
      (denominator r).eval (algebraMap F E x)≠0 ∧
      (numerator r).eval (algebraMap F E x)=(denominator r).eval (algebraMap F E x)*algebraMap F E t := by
  classical
  let Qe := P.map (constants (F:=F) (E:=E))
  let L := geometric (E:=E) P
  let rs := L.roots
  let G := (rs.map line).prod
  let b := (rs.map (fun r=>incl E (denominator r))).prod
  have Pn := ir.ne_zero
  have geo : Qe.map (incl E)=L := by
    simp [Qe, L, geometric, base, Polynomial.map_map]
  have dn : b≠0 := by
    apply Multiset.prod_ne_zero
    intro mem
    obtain ⟨r,_,eq⟩ := Multiset.mem_map.mp mem
    exact ((map_ne_zero_iff _ (incl_injective E)).mpr (denominator_ne r)) eq
  have Gmap : G.map (incl E)=C b*(rs.map (fun r=>Polynomial.X-C r)).prod := mapped_lines rs
  have fac := splits.eq_prod_roots
  have mapped_dvd : G.map (incl E)∣Qe.map (incl E) := by
    refine ⟨C (L.leadingCoeff/b),?_⟩
    rw [geo,Gmap]
    change L=C b*(rs.map (fun r=>Polynomial.X-C r)).prod*C (L.leadingCoeff/b)
    calc
      _ = C L.leadingCoeff*(rs.map (fun r=>Polynomial.X-C r)).prod := fac
      _ = _ := by
        rw [mul_right_comm,← C_mul,← mul_div_assoc,mul_div_cancel_left₀ _ dn]
  obtain ⟨q,hq⟩ := (line_prod_primitive rs).dvd_of_fraction_map_dvd_fraction_map mapped_dvd
  have Gn : G≠0 := (line_prod_primitive rs).ne_zero
  have Yn : Qe≠0 := by
    have inj : Function.Injective (Polynomial.mapRingHom (constants (F:=F) (E:=E))) :=
      Polynomial.map_injective _ (constants_injective (F:=F) (E:=E))
    exact (map_ne_zero_iff _ inj).mpr Pn
  have qn : q≠0 := fun z=>Yn (by rw [hq,z,mul_zero])
  have degg : G.natDegree=P.natDegree := by
    rw [← natDegree_map_eq_of_injective (incl_injective E) G,Gmap,natDegree_C_mul dn,
      natDegree_multiset_prod_X_sub_C_eq_card,← splits.natDegree_eq_card_roots]
    exact geometric_deg P
  have degY : Qe.natDegree=P.natDegree := natDegree_map_eq_of_injective constants_injective _
  have size : q.natDegree=0 := by
    rw [hq,natDegree_mul Gn qn,degg] at degY
    omega
  let c := q.coeff 0
  have facY : Qe=G*C c := hq.trans (by rw [eq_C_of_natDegree_eq_zero size])
  let x' := algebraMap F E x
  let t' := algebraMap F E t
  let node := evalRingHom x'
  have compare : Qe.map node=(P.map (evalRingHom x)).map (algebraMap F E) := by
    apply Polynomial.ext
    intro i
    simp only [Qe,coeff_map,node,coe_evalRingHom,eval_constants,x']
  have Yn' : Qe.map node≠0 := by
    rw [compare]
    intro zero
    apply node_not_zero ir pos x
    apply Polynomial.map_injective _ (algebraMap F E).injective
    simpa only [Polynomial.map_zero] using zero
  have cn' : c.eval x'≠0 := by
    intro ch
    apply Yn'
    rw [facY,Polynomial.map_mul,Polynomial.map_C,coe_evalRingHom,ch,C_0,mul_zero]
  have hit' : (Qe.map node).eval t'=0 := by
    rw [compare,eval_map_apply,hit,map_zero]
  let select : Plane E →+* E := (evalRingHom t').comp (mapRingHom node)
  change select Qe=0 at hit'
  rw [facY,map_mul] at hit'
  have pc : select (C c)=c.eval x' := by
    simp only [select, RingHom.comp_apply,coe_mapRingHom,Polynomial.map_C,
      coe_evalRingHom,eval_C,node]
  rw [pc] at hit'
  have gone := (mul_eq_zero.mp hit').resolve_right cn'
  change select (rs.map line).prod=0 at gone
  rw [← Multiset.prod_hom, Multiset.map_map] at gone
  obtain ⟨r,hr,val⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp gone)
  have v : (denominator r).eval x'*t'+(-(numerator r)).eval x'=0 := by
    simpa [select,node,line] using val
  rw [eval_neg] at v
  have relation : (numerator r).eval x'=(denominator r).eval x'*t' := by
    linear_combination -v
  have den : (denominator r).eval x'≠0 := by
    intro collapse
    have num : (numerator r).eval x'=0 := by rw [relation,collapse,zero_mul]
    have d₀ : Polynomial.X-C x'∣numerator r := dvd_iff_isRoot.mpr num
    have d₁ : Polynomial.X-C x'∣denominator r := dvd_iff_isRoot.mpr collapse
    exact (irreducible_X_sub_C x').not_isUnit (IsFractionRing.num_den_reduced (Polynomial E) r d₀ d₁)
  exact ⟨r,hr,den,relation⟩
end
end Lower6960.RetainedLinear
end Merged_R6960RetainedLinearFactor
section Merged_R6960RetainedLinearConjugacy
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial
open scoped Polynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E]
private theorem base_injective : Function.Injective (base (F:=F) (E:=E)) :=
  (incl_injective E).comp (constants_injective (F:=F) (E:=E))
private theorem adjoint_conjugates {P : Plane F} (ir : Irreducible P) (pos : 0<P.natDegree)
    (b : (Polynomial F)) (x t : F) {r s : Fn E} (hr : r∈(geometric (E:=E) P).roots)
    (hs : s∈(geometric (E:=E) P).roots) :
    (base (F:=F) (E:=E)).IsIntegralElem ((base b)*(r-base (C t))/(base (Polynomial.X-C x))) →
    (base (F:=F) (E:=E)).IsIntegralElem ((base b)*(s-base (C t))/(base (Polynomial.X-C x))) := by
  let Q := arithmetic P
  letI : Fact (Irreducible Q) := ⟨arithmetic_irred ir pos⟩
  let j := (AdjoinRoot.of Q).comp (incl F)
  let u : AdjoinRoot Q := j b*(AdjoinRoot.root Q-j (C t))/j (Polynomial.X-C x)
  have raw (a : Fn E) (ha : a∈(geometric (E:=E) P).roots) :
      Q.eval₂ (rationalConstants (F:=F) (E:=E)) a=0 := by
    have injective : Function.Injective (Polynomial.mapRingHom (base (F:=F) (E:=E))) :=
      Polynomial.map_injective _ base_injective
    have nonzero : geometric (E:=E) P≠0 := (map_ne_zero_iff _ injective).mpr ir.ne_zero
    have ez := (mem_roots nonzero).mp ha
    change (geometric (E:=E) P).eval a=0 at ez
    rw [geometric_map,eval_map] at ez
    exact ez
  let lift (a : Fn E) (ha : a∈(geometric (E:=E) P).roots) :=
    AdjoinRoot.lift (rationalConstants (F:=F) (E:=E)) a (raw a ha)
  have extends_base (a : Fn E) (ha : a∈(geometric (E:=E) P).roots) :
      (lift a ha).comp j=base (F:=F) (E:=E) := by
    apply RingHom.ext
    intro a'
    dsimp [lift,j]
    rw [AdjoinRoot.lift_of,rationalConstants_incl]
    rfl
  have eq (a : Fn E) (ha : a∈(geometric (E:=E) P).roots) :
      lift a ha u=base b*(a-base (C t))/base (Polynomial.X-C x) := by
    simp only [u,map_div₀,map_mul,map_sub]
    have root : lift a ha (AdjoinRoot.root Q)=a := AdjoinRoot.lift_root (raw a ha)
    have one (v : (Polynomial F)) : lift a ha (j v)=base v := DFunLike.congr_fun (extends_base a ha) v
    simp only [root,one]
  intro original
  have at_r : ((lift r hr).comp j).IsIntegralElem (lift r hr u) := by
    rwa [extends_base r hr,eq r hr]
  have integral : j.IsIntegralElem u :=
    at_r.of_map (lift r hr).injective
  have at_s := integral.map (lift s hs)
  rwa [extends_base s hs,eq s hs] at at_s
theorem common_numerators [IsAlgClosed E] [Algebra.IsAlgebraic F E] {P : Plane F}
    (ir : Irreducible P) (pos : 0<P.natDegree)
    (splits : (geometric (E:=E) P).Splits) (x t : F) (hit : (P.map (evalRingHom x)).eval t=0) :
    ∃ b : (Polynomial F), b.eval x≠0 ∧
      ∀ r∈(geometric (E:=E) P).roots, ∃ a : (Polynomial E),
        incl E a=base b*r ∧
        a.eval (algebraMap F E x)=algebraMap F E (b.eval x)*algebraMap F E t := by
  obtain ⟨r,hr,rden,rt⟩ := exists_regular_root (E:=E) ir pos splits x t hit
  obtain ⟨b,hb,m,hm⟩ := base_multiple x (denominator r) rden
  let x' := algebraMap F E x
  let t' := algebraMap F E t
  let pX : (Polynomial E) := Polynomial.X-C x'
  have pX_image : base (Polynomial.X-C x) = incl E pX := by
    simp [base,constants,pX,x']
  have x_nonzero : base (E:=E) (Polynomial.X-C x)≠0 :=
    (map_ne_zero_iff _ base_injective).mpr (X_sub_C_ne_zero _)
  have t_image : base (C t)=incl E (C t') := by simp [base,constants,t']
  have exact_root : pX ∣ numerator r-C t'*denominator r := by
    apply dvd_iff_isRoot.mpr
    change (numerator r-C t'*denominator r).eval x'=0
    rw [eval_sub,eval_mul,eval_C,rt]
    ring
  obtain ⟨c,hc⟩ := exact_root
  have b_image : base b=incl E (denominator r*m) := by
    change incl E (constants b)=_
    rw [hm]
  have b_slope : base b*(r-base (C t))/base (Polynomial.X-C x)=incl E (c*m) := by
    apply (div_eq_iff x_nonzero).mpr
    calc
      _ = incl E ((numerator r-C t'*denominator r)*m) := by
        rw [b_image,t_image]
        simp only [map_mul,map_sub]
        rw [← numerator_eq r]
        ring
      _ = _ := by rw [hc,pX_image]; simp only [map_mul]; ring
  have regular : (base (F:=F) (E:=E)).IsIntegralElem
      (base b*(r-base (C t))/base (Polynomial.X-C x)) := by
    rw [b_slope]
    exact polynomial_integral (c*m)
  refine ⟨b,hb,?_⟩
  intro s hs
  have h := adjoint_conjugates ir pos b x t hr hs regular
  obtain ⟨n,hn⟩ := integral_is_polynomial h
  let a := constants (E:=E) b*C t'+pX*n
  have eq : base b*(s-base (C t))=incl E n*base (Polynomial.X-C x) :=
    (div_eq_iff x_nonzero).mp hn.symm
  refine ⟨a,?_ ,?_⟩
  · unfold a
    simp only [map_add,map_mul]
    have b_incl : incl E (constants (E:=E) b)=base b := rfl
    rw [b_incl,← t_image,← pX_image]
    linear_combination -eq
  · simp [a,pX,x',t',eval_constants]
end
end Lower6960.RetainedLinear
end Merged_R6960RetainedLinearConjugacy
section Merged_R6960RetainedLinearSpecialization
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial
open scoped Polynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E]
private def linearAt (B A : (Polynomial E)) : Plane E := C B*Polynomial.X-C A
private theorem map_linearAt (B A : (Polynomial E)) (r : Fn E) (ha : incl E A=incl E B*r) :
    (linearAt B A).map (incl E)=C (incl E B)*(Polynomial.X-C r) := by
  simp only [linearAt,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    ha,C_mul,mul_sub]
private theorem mapped_all (B : (Polynomial E)) (A : Fn E→(Polynomial E)) (s : Multiset (Fn E))
    (h : ∀ r∈s,incl E (A r)=incl E B*r) :
    ((s.map (fun r=>linearAt B (A r))).prod).map (incl E)=C ((incl E B)^s.card) *
      (s.map (fun r=>Polynomial.X-C r)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr := h r (Multiset.mem_cons_self r s)
    have rest := ih (fun a ha=>(h a (Multiset.mem_cons_of_mem ha)))
    simp only [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,map_linearAt B _ r hr,
      rest,Multiset.card_cons,pow_succ,C_mul]
    ring
private theorem specialized_all (B : (Polynomial E)) (A : Fn E→(Polynomial E)) (s : Multiset (Fn E)) (x t : E)
    (h : ∀ r∈s,(A r).eval x=B.eval x*t) :
    ((s.map (fun r=>linearAt B (A r))).prod).map (evalRingHom x)=
      C ((B.eval x)^s.card)*(Polynomial.X-C t)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr := h r (Multiset.mem_cons_self r s)
    have first : (linearAt B (A r)).map (evalRingHom x)=C (B.eval x)*(Polynomial.X-C t) := by
      simp only [linearAt,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
        Polynomial.map_X,coe_evalRingHom,hr,C_mul,mul_sub]
    have rest := ih (fun a ha=>h a (Multiset.mem_cons_of_mem ha))
    simp only [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,first,rest,
      Multiset.card_cons,pow_succ,C_mul]
    ring
theorem pure_specialization [IsAlgClosed E] [Algebra.IsAlgebraic F E] {P : Plane F}
    (ir : Irreducible P) (pos : 0<P.natDegree) (splits : (geometric (E:=E) P).Splits)
    (x t : F) (hit : (P.map (evalRingHom x)).eval t=0) :
    P.map (evalRingHom x)=C (P.map (evalRingHom x)).leadingCoeff*(Polynomial.X-C t)^P.natDegree := by
  classical
  let G := geometric (E:=E) P
  let roots := G.roots
  let Q := P.map (constants (F:=F) (E:=E))
  let x' := algebraMap F E x
  let t' := algebraMap F E t
  let atX := evalRingHom x'
  let degree := P.natDegree
  have lifts : Q.map (incl E)=G := by
    simp [Q,G,geometric,base,Polynomial.map_map]
  have d : roots.card=degree := splits.natDegree_eq_card_roots.symm.trans (geometric_deg P)
  obtain ⟨b,hb,numerators⟩ := common_numerators (E:=E) ir pos splits x t hit
  let B := constants (E:=E) b
  let A (r : Fn E) : (Polynomial E) := if h : r∈roots then (numerators r h).choose else 0
  have den : B.eval x'≠0 := by rw [eval_constants]; exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr hb
  have both (r : Fn E) (h : r∈roots) :
      incl E (A r)=incl E B*r ∧ (A r).eval x'=B.eval x'*t' := by
    simpa only [A,dite_eq_left h,eval_constants,x',t',B,base,RingHom.comp_apply] using
      (numerators r h).choose_spec
  let H := (roots.map (fun r=>linearAt B (A r))).prod
  have shape : H.map (incl E)=C ((incl E B)^degree)*(roots.map (fun r=>Polynomial.X-C r)).prod := by
    rw [mapped_all B A roots (fun r hr=>(both r hr).1),d]
  have fibre : H.map atX=C ((B.eval x')^degree)*(Polynomial.X-C t')^degree := by
    rw [specialized_all B A roots x' t' (fun r hr=>(both r hr).2),d]
  have lead : incl E Q.leadingCoeff=G.leadingCoeff := by
    rw [← lifts, leadingCoeff_map_of_injective (incl_injective E)]
  have packed : C (B^degree)*Q=C Q.leadingCoeff*H := by
    apply Polynomial.map_injective _ (incl_injective E)
    rw [Polynomial.map_mul,Polynomial.map_C,map_pow,lifts,Polynomial.map_mul,Polynomial.map_C,lead,shape]
    calc
      C ((incl E B)^degree)*G =
          C ((incl E B)^degree)*(C G.leadingCoeff*(roots.map (fun r=>Polynomial.X-C r)).prod) :=
        congrArg _ splits.eq_prod_roots
      _ = _ := by ring
  have mapped := congrArg (Polynomial.map atX) packed
  simp only [Polynomial.map_mul,Polynomial.map_C,atX,coe_evalRingHom,eval_pow] at mapped
  change C ((B.eval x')^degree)*(Q.map atX)=C (Q.leadingCoeff.eval x')*(H.map atX) at mapped
  rw [fibre] at mapped
  have qeq : Q.map atX=C (Q.leadingCoeff.eval x')*(Polynomial.X-C t')^degree := by
    apply mul_left_cancel₀ (a:=C ((B.eval x')^degree)) (C_ne_zero.mpr (pow_ne_zero _ den))
    calc
      _ = C (Q.leadingCoeff.eval x')*(C ((B.eval x')^degree)*(Polynomial.X-C t')^degree) := mapped
      _ = _ := by ring
  have lead_eq : (Q.map atX).leadingCoeff=Q.leadingCoeff.eval x' := by
    have monic : ((Polynomial.X-C t')^degree).Monic := (monic_X_sub_C t').pow _
    rw [qeq,leadingCoeff_mul,leadingCoeff_C,monic.leadingCoeff,mul_one]
  rw [← lead_eq] at qeq
  have recover : Q.map atX=(P.map (evalRingHom x)).map (algebraMap F E) := by
    apply Polynomial.ext
    intro i
    simp only [Q,atX,coeff_map,coe_evalRingHom,eval_constants,x']
  apply Polynomial.map_injective _ (algebraMap F E).injective
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,← leadingCoeff_map_of_injective (algebraMap F E).injective,← recover]
  exact qeq
end
end Lower6960.RetainedLinear
end Merged_R6960RetainedLinearSpecialization
section Merged_R6960RetainedLinearAssembly
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial Finset
open K1 (K I node)
open K1_14 (L liftPoly)
open CurvatureSquares (Ordinate)
open RetainedShortening (Word)
open RetainedCompression (Curve ordinate parameter height MarkedFiber PureNodes atNode view view_y)
open scoped Polynomial
abbrev Seed := Fn L
def toSeed : Ordinate →+* Plane Seed :=
  mapRingHom (mapRingHom (incl L))
theorem toSeed_injective : Function.Injective toSeed :=
  Polynomial.map_injective _ (Polynomial.map_injective _ (incl_injective L))
theorem toSeed_degree (P : Ordinate) : (toSeed P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective (Polynomial.map_injective _ (incl_injective L)) P
private def seedScalar (b : (Polynomial L)) : Plane Seed := C (C (incl L b))
private theorem seedScalar_isUnit (b : (Polynomial L)) (hb : b≠0) : IsUnit (seedScalar b) :=
  isUnit_C.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (incl_injective L)).mpr hb)))
private theorem clear_seed (Q : Plane Seed) :
    ∃ (b : (Polynomial L)) (R : Ordinate), b≠0 ∧ toSeed R=seedScalar b*Q := by
  obtain ⟨b,R,nonzero,hr⟩ := RetainedCompression.clear_abscissa Q
  refine ⟨b,R.map Bivariate.swap.toRingHom,nonzero,?_⟩
  show (R.map Bivariate.swap.toRingHom).map (mapRingHom (incl L))=_
  rw [Polynomial.map_map]
  exact hr
private theorem lifted_scalar_product (P : Ordinate) (a b : (Polynomial L)) :
    toSeed (C (C (a*b))*P)=seedScalar a*seedScalar b*toSeed P := by
  rw [map_mul]
  simp only [toSeed,coe_mapRingHom,Polynomial.map_C,map_mul,seedScalar]
theorem toSeed_irreducible {P : Ordinate} (ir : Irreducible P) (pos : 0<P.natDegree) :
    Irreducible (toSeed P) := by
  have pn : toSeed P≠0 := (map_ne_zero_iff _ toSeed_injective).mpr ir.ne_zero
  have prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp ir
  refine ⟨fun u => ?_, fun A B split => ?_⟩
  · have d := natDegree_eq_zero_of_isUnit u
    rw [toSeed_degree] at d
    omega
  obtain ⟨a,U,an,ua⟩ := clear_seed A
  obtain ⟨b,V,bn,vb⟩ := clear_seed B
  have product : U*V=P*C (C (a*b)) := by
    apply toSeed_injective
    rw [mul_comm P, lifted_scalar_product,map_mul,ua,vb,split]
    ring
  have dvd : P∣U*V := ⟨_,product⟩
  have with_unit {c : (Polynomial L)} {H : Ordinate} {J : Plane Seed}
      (cn : c≠0) (h : toSeed H=seedScalar c*J) (dv : P∣H) : toSeed P∣J := by
    have image := map_dvd toSeed dv
    rw [h] at image
    exact (seedScalar_isUnit c cn).dvd_mul_left.mp image
  have other {J K : Plane Seed} (dv : toSeed P∣J) (eq : toSeed P=J*K) : IsUnit K := by
    obtain ⟨c,fac⟩ := dv
    have unit : (1 : Plane Seed)=c*K := by
      apply mul_left_cancel₀ pn
      rw [mul_one,← mul_assoc,← fac,← eq]
    exact isUnit_of_dvd_one ⟨c,unit.trans (mul_comm c K)⟩
  rcases prime.dvd_mul.mp dvd with h | h
  · exact Or.inr (other (with_unit an ua h) split)
  · exact Or.inl (other (with_unit bn vb h) (split.trans (mul_comm A B)))
def GeometricallyLinear (P : Ordinate) : Prop :=
  (geometric (E:=AlgebraicClosure Seed) (toSeed P)).Splits
private theorem node_map (P : Ordinate) (i : I) :
    (toSeed P).map (evalRingHom (incl L (C (algebraMap K L (node i)))))=
    (atNode P i).map (incl L) := by
  apply Polynomial.ext
  intro j
  simp only [toSeed,atNode,coe_mapRingHom,coeff_map,coe_evalRingHom]
  exact Polynomial.eval_map_apply (incl L) _
theorem pure_of_geometrically_linear (w : I→K) (P : Ordinate)
    (ir : Irreducible P) (pos : 0<P.natDegree) (linear : GeometricallyLinear P) :
    PureNodes w P := by
  intro i hit
  let x := incl L (C (algebraMap K L (node i)))
  let t := incl L (C (algebraMap K L (w i)))
  have equal : (toSeed P).map (evalRingHom x)=(atNode P i).map (incl L) := node_map P i
  have root : ((toSeed P).map (evalRingHom x)).eval t=0 := by
    rw [equal,eval_map_apply,hit,map_zero]
  have degree : 0<(toSeed P).natDegree := by rw [toSeed_degree]; exact pos
  have formula := pure_specialization (E:=AlgebraicClosure Seed)
    (toSeed_irreducible ir pos) degree linear x t root
  rw [equal,toSeed_degree] at formula
  apply Polynomial.map_injective _ (incl_injective L)
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,← leadingCoeff_map_of_injective (incl_injective L)]
  exact formula
end
end Lower6960.RetainedLinear
end Merged_R6960RetainedLinearAssembly
section Merged_R6960MonicChartFinite
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open scoped Polynomial Differential
theorem constant_evaluation_avoids {K : Type*} [Field K] [Infinite K]
    (f : (Polynomial (Polynomial K))) (primitive : f.IsPrimitive) (q : (Polynomial K)) (ir : Irreducible q) :
    ∃ c : K, ¬q∣f.eval (C c) := by
  let J : Ideal (Polynomial K) := Ideal.span {q}
  letI : J.IsPrime := (Ideal.span_singleton_prime ir.ne_zero).mpr ir.prime
  let ρ := Ideal.Quotient.mk J
  let embed : K→+*((Polynomial K)⧸J) := ρ.comp C
  by_contra! no
  have roots : (Set.range embed : Set ((Polynomial K)⧸J)) ⊆ {z | (f.map ρ).IsRoot z} := by
    rintro _ ⟨c,rfl⟩
    change (f.map ρ).eval (ρ (C c))=0
    rw [Polynomial.eval_map_apply]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr (no c)
  have zero : f.map ρ=0 := eq_zero_of_infinite_isRoot (f.map ρ)
    ((Set.infinite_range_of_injective embed.injective).mono roots)
  apply ir.not_isUnit
  apply (isPrimitive_iff_isUnit_of_C_dvd.mp primitive) q
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro j
  have vanish := congrArg (fun P : (Polynomial ((Polynomial K)⧸J)) => P.coeff j) zero
  rw [coeff_map,coeff_zero] at vanish
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp vanish)
section Finite
variable {K F E : Type*} [Field K] [Infinite K] [Field F] [Field E]
    [Algebra (Polynomial K) F] [IsFractionRing (Polynomial K) F] [Algebra F E] [Algebra (Polynomial K) E]
    [IsScalarTower (Polynomial K) F E] [Algebra.IsSeparable F E] [FiniteDimensional F E]
    [Differential (Polynomial K)] [Differential E] [DifferentialAlgebra (Polynomial K) E]
theorem clears_finite (b : PowerBasis F E) (f : (Polynomial (Polynomial K))) (primitive : f.IsPrimitive)
    (e2 : 2≤f.natDegree) (degree : f.natDegree=b.dim) (tame : (f.natDegree:F)≠0)
    (root : aeval b.gen f=0) (x : E) (integral : IsIntegral (Polynomial K) x) :
    IsIntegral (Polynomial K) (algebraMap (Polynomial K) E ((paddedRes f)^2)*x′) := by
  apply ChartIntegrality.integral_from_places F
  intro q ir
  obtain ⟨c,n⟩ := constant_evaluation_avoids f primitive q ir
  let u := f.eval (C c)
  have un : u≠0 := by
    intro h
    apply n
    change q∣u
    rw [h]
    exact dvd_zero q
  let k := 2*((f.natDegree-1)*(f.natDegree-2))
  refine ⟨u^k,fun h=>n (ir.prime.dvd_of_dvd_pow h),?_⟩
  rw [←mul_assoc,←map_mul]
  exact scaled_raw_square_clears b f (C c) un e2 degree tame root x integral
end Finite
section Actual
open K1_14 (L)
open RetainedCompression (Curve ordinate view view_y)
abbrev Scalar := RetainedLinear.Seed
end Actual
end
end Lower6960.MonicChart
end Merged_R6960MonicChartFinite
section Merged_R6960MonicChartInfinityClearing
set_option maxRecDepth 17000
set_option maxHeartbeats 3600000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial Algebra
open scoped Polynomial Differential
private def scaleBasis {F E : Type*} [Field F] [Field E] [Algebra F E]
    (b : PowerBasis F E) (u : Fˣ) : PowerBasis F E where
  gen := algebraMap F E (u:F)*b.gen
  dim := b.dim
  basis := b.basis.unitsSMul (fun j=>u^j.val)
  basis_eq_pow j := by
    rw [Module.Basis.unitsSMul_apply,Units.smul_def,Units.val_pow_eq_pow_val,b.basis_eq_pow,
      Algebra.smul_def,map_pow,mul_pow]
section Infinity
variable {K E : Type*} [Field K] [Infinite K] [DecidableEq (RatFunc K)]
    [Field E] [Algebra (RatFunc K) E] [Algebra (Polynomial K) E]
    [IsScalarTower (Polynomial K) (RatFunc K) E]
    [Algebra (Infinity K) E] [IsScalarTower (Infinity K) (RatFunc K) E]
    [Algebra.IsSeparable (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
    [Differential (Infinity K)] [Differential E] [DifferentialAlgebra (Infinity K) E]
local notation "S" => Infinity K
local notation "F" => RatFunc K
private theorem primitive_unit_infty (p : (Polynomial (Polynomial K))) (prim : p.IsPrimitive) :
    ∃ i, IsUnit ((p.map (inftyRingEval K)).coeff i) := by
  by_contra! no
  have dvd : C (Polynomial.X : (Polynomial K))∣p := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro j
    apply X_dvd_iff.mpr
    by_contra nz
    exact no j (by rw [coeff_map]; exact inftyRingEval_isUnit _ nz)
  exact not_isUnit_X ((isPrimitive_iff_isUnit_of_C_dvd.mp prim) _ dvd)
theorem clears_homogeneous_infinity (b : PowerBasis F E) (f : (Polynomial (Polynomial K))) (H d : ℕ)
    (e2 : 2≤f.natDegree) (dim : f.natDegree=b.dim)
    (weights : ∀ i≤f.natDegree,(f.coeff i).natDegree+d*i≤H)
    (root : aeval b.gen f=0) (x : E) (hx : IsIntegral S x) :
    IsIntegral S (algebraMap S E ((inftyRingEval K (paddedRes (weightedInfinity f H d)))^2)*x′) := by
  classical
  letI : NormalizedGCDMonoid (Polynomial K) := Classical.choice inferInstance
  let e := f.natDegree
  let t := ((RatFunc.X : F)⁻¹)
  let a := t^d
  have an : a≠0 := pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
  let v := scaleBasis b (Units.mk0 a an)
  have vg : v.gen=algebraMap F E a*b.gen := rfl
  have vd : v.dim=b.dim := rfl
  let fI := weightedInfinity f H d
  let j := inftyRingEval K
  let r := fI.map j
  let p := fI.primPart.map j
  let c := j fI.content
  let ι := algebraMap S F
  have rdegree : r.natDegree=e := (natDegree_map_eq_of_injective inftyRingEval_injective _).trans
    (infinity_degree f H d)
  have pdegree : p.natDegree=e := by
    rw [natDegree_map_eq_of_injective inftyRingEval_injective,natDegree_primPart,infinity_degree]
  have rawSplit : r=C c*p := by
    have eq := congrArg (Polynomial.map j) fI.eq_C_content_mul_primPart
    simpa only [Polynomial.map_mul,Polynomial.map_C] using eq
  have cn : c≠0 := by
    intro zero
    rw [rawSplit,zero,C_0,zero_mul,natDegree_zero] at rdegree
    omega
  have mapped_r : r.map ι=fI.map (AtInfinity K) := by
    rw [Polynomial.map_map]
    rfl
  have rroot : aeval v.gen r=0 := by
    rw [← aeval_map_algebraMap F,mapped_r,infinity_field f H d weights,map_mul]
    have baseRoot : aeval b.gen (f.map (algebraMap (Polynomial K) F))=0 := by
      rw [aeval_map_algebraMap]
      exact root
    have newRoot : aeval v.gen ((f.map (algebraMap (Polynomial K) F)).scaleRoots a)=0 := by
      rw [vg]
      exact scaleRoots_eval₂_eq_zero (algebraMap F E) baseRoot
    rw [newRoot,mul_zero]
  have proot : aeval v.gen p=0 := by
    rw [rawSplit,map_mul,aeval_C] at rroot
    have injective : Function.Injective (algebraMap S E) := by
      rw [IsScalarTower.algebraMap_eq S F E]
      exact (algebraMap F E).injective.comp (IsFractionRing.injective _ _)
    exact (mul_eq_zero.mp rroot).resolve_left ((map_ne_zero_iff _ injective).mpr cn)
  let emb : K→+*IsLocalRing.ResidueField S := (IsLocalRing.residue S).comp (j.comp C)
  letI : Infinite (IsLocalRing.ResidueField S) := Infinite.of_injective emb emb.injective
  have unit : ∃ i, IsUnit (p.coeff i) := primitive_unit_infty _ fI.isPrimitive_primPart
  have bounded := raw_square_clears_local v p unit (pdegree.trans (dim.trans vd.symm))
    (pdegree.symm ▸ e2) proot x hx
  have mapped_result : j (paddedRes fI)=paddedRes r := by
    unfold paddedRes
    rw [←resultant_map_map,←derivative_map]
    have d := natDegree_map_eq_of_injective inftyRingEval_injective fI
    rw [←d]
  have content_result : paddedRes r=c^(e+(e-1))*paddedRes p := by
    unfold paddedRes
    rw [rdegree,rawSplit,derivative_C_mul,resultant_C_mul_left,resultant_C_mul_right,←mul_assoc,←pow_add]
    rw [show e-1+e=e+(e-1) by omega,←pdegree]
  rw [mapped_result,content_result,mul_pow,map_mul,mul_assoc]
  exact isIntegral_algebraMap.mul bounded
end Infinity
end
end Lower6960.MonicChart
end Merged_R6960MonicChartInfinityClearing
section Merged_R6960MonicChartCoboundary
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial Algebra
open scoped Polynomial Differential
open Lower6960.RetainedCompression (derivative_weighted_add_le)
private theorem derivative_power_zero {E : Type*} [Field E] [Differential E]
    (p : ℕ) [CharP E p] (x : E) : (x^p)′=0 := by
  rw [Differential.deriv.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
section Inverse
variable {K E : Type*} [Field K] [Infinite K] [DecidableEq (RatFunc K)]
    [Field E] [Algebra (RatFunc K) E] [Algebra (Polynomial K) E]
    [IsScalarTower (Polynomial K) (RatFunc K) E]
    [Algebra (Infinity K) E] [IsScalarTower (Infinity K) (RatFunc K) E]
    [Algebra.IsSeparable (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
    [Differential (Infinity K)] [Differential E] [DifferentialAlgebra (Infinity K) E]
local notation "S" => Infinity K
local notation "F" => RatFunc K
theorem clears_inverse_power (b : PowerBasis F E) (f : (Polynomial (Polynomial K))) (H d : ℕ)
    (e2 : 2≤f.natDegree) (dim : f.natDegree=b.dim) (tame : (f.natDegree:K)≠0)
    (weights : ∀ i≤f.natDegree,(f.coeff i).natDegree+d*i≤H)
    (resBound : (paddedRes f).natDegree≤resultantWidth f.natDegree H d)
    (nonzero : paddedRes f≠0) (root : aeval b.gen f=0) (x : E) (hx : IsIntegral S x) :
    IsIntegral S (algebraMap F E (((RatFunc.X : F)⁻¹)^
      (2*(resultantWidth f.natDegree H d-(paddedRes f).natDegree)))*x′) := by
  let r := resultantWidth f.natDegree H d-(paddedRes f).natDegree
  let t := inftyRingEval K (Polynomial.X : (Polynomial K))
  let u := inftyRingEval K (paddedRes f).reverse
  have co : ((paddedRes f).reverse).coeff 0≠0 := by
    rw [coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr nonzero
  have unit : IsUnit u := inftyRingEval_isUnit _ co
  obtain ⟨w,hw⟩ := unit
  have hom := clears_homogeneous_infinity b f H d e2 dim weights root x hx
  rw [infinity_resultant f H d (by omega) tame weights resBound,
    reflected_local_factor _ _ resBound] at hom
  change IsIntegral S (algebraMap S E ((t^r*u)^2)*x′) at hom
  have cancel : (↑w⁻¹:S)^2*(t^r*u)^2=t^(2*r) := by
    have single : (↑w⁻¹:S)*(t^r*u)=t^r := by
      rw [←hw,mul_comm (↑w⁻¹:S),mul_assoc,Units.mul_inv,mul_one]
    rw [←mul_pow,single,←pow_mul,Nat.mul_comm]
  have mul := (isIntegral_algebraMap (x:=(↑w⁻¹:S)^2)).mul hom
  rw [←mul_assoc,←map_mul,cancel] at mul
  have loc : algebraMap S F t=(RatFunc.X : F)⁻¹ := mapped_X_infty
  rw [IsScalarTower.algebraMap_apply S F E,map_pow,loc] at mul
  exact mul
section Both
variable [Differential (Polynomial K)] [DifferentialAlgebra (Polynomial K) E]
theorem common_coboundary_zero_generic (b : PowerBasis F E) (f : (Polynomial (Polynomial K))) (H d p : ℕ)
    [CharP E p] (primitive : f.IsPrimitive) (e2 : 2≤f.natDegree) (dim : f.natDegree=b.dim)
    (tame : (f.natDegree:K)≠0)
    (weights : ∀ i≤f.natDegree,(f.coeff i).natDegree+d*i≤H)
    (resBound : (paddedRes f).natDegree≤resultantWidth f.natDegree H d)
    (widthRoom : 2*resultantWidth f.natDegree H d<p)
    (nonzero : paddedRes f≠0) (root : aeval b.gen f=0)
    (x y z : E) (fx : IsIntegral (Polynomial K) x) (iy : IsIntegral S y)
    (overlap : y=(algebraMap F E RatFunc.X)^p*x+z^p) :
    x′=0 := by
  let r := resultantWidth f.natDegree H d-(paddedRes f).natDegree
  let Xval := algebraMap F E (RatFunc.X : F)
  have xn : Xval≠0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr RatFunc.X_ne_zero
  have inv := clears_inverse_power b f H d e2 dim tame weights resBound nonzero root y iy
  have dv : y′=Xval^p*x′ := by
    rw [overlap,map_add,Differential.deriv.leibniz,derivative_power_zero p,
      derivative_power_zero p,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,add_zero]
  rw [dv] at inv
  have le : 2*r≤p := by dsimp only [r]; omega
  have cancel : (Xval⁻¹)^(2*r)*Xval^p=Xval^(p-2*r) := by
    have e : p=2*r+(p-2*r) := (Nat.add_sub_of_le le).symm
    calc
      _ = (Xval⁻¹)^(2*r)*(Xval^(2*r)*Xval^(p-2*r)) := by
        rw [←pow_add,←e]
      _ = _ := by rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ xn,one_pow,one_mul]
  have hi : IsIntegral S (Xval^(p-2*r)*x′) := by
    rw [←cancel,mul_assoc]
    change IsIntegral S (((algebraMap F E (RatFunc.X : F))⁻¹)^(2*r)*(Xval^p*x′))
    rw [←map_inv₀,←map_pow]
    exact inv
  have fit : 2*(paddedRes f).natDegree<p-2*r := by dsimp only [r]; omega
  have tame' : (f.natDegree:F)≠0 := by
    simpa only [map_natCast] using
      (map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr tame
  exact DifferentialPoles.pole_budget (paddedRes f) nonzero (p-2*r) fit (x′)
    (clears_finite b f primitive e2 dim tame' root x fx) hi
end Both
end Inverse
end
end Lower6960.MonicChart
end Merged_R6960MonicChartCoboundary
end ZMerged_R6960MonicChartActual
end
end GroupLegacyPart225

section GroupLegacyPart226
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960MonicChartFrobenius
section Merged_R6960FrobeniusConstants
noncomputable section
namespace Lower6960.FrobeniusConstants
open Polynomial Algebra
open scoped Differential Polynomial
theorem coefficients_constant {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Differential F] [Differential E] [DifferentialAlgebra F E]
    {u : E} (integral : IsIntegral F u) (constant : u′=0) (j : ℕ) :
    ((minpoly F u).coeff j)′=0 := by
  let f:=minpoly F u
  let g:=Differential.mapCoeffs f
  have mon : f.Monic := minpoly.monic integral
  have root : aeval u f=0 := minpoly.aeval F u
  have eq:=Differential.deriv_aeval_eq u f
  rw [root,map_zero,constant,mul_zero,add_zero] at eq
  have div : f∣g := minpoly.dvd F u eq.symm
  have zero : g=0 := by
    by_contra ng
    have upper : g.natDegree≤f.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i high
      change (f.coeff i)′=0
      rw [coeff_eq_zero_of_natDegree_lt high,map_zero]
    have degree := Nat.le_antisymm upper (natDegree_le_of_dvd div ng)
    have leading : g.coeff g.natDegree≠0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ng
    apply leading
    rw [degree]
    change f.leadingCoeff′=0
    rw [mon.leadingCoeff]; exact Differential.deriv.map_one_eq_zero
  exact congrArg (fun q : (Polynomial F)=>q.coeff j) zero
theorem root_of_coefficients {E : Type*} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (f : (Polynomial E)) (nonzero : f≠0) (degree : f.natDegree<p) (x : E) (root : f.eval x=0)
    (coefficients : ∀ i,∃ r:E,r^p=f.coeff i) : ∃ y:E,y^p=x := by
  classical
  have lifts : f∈Polynomial.lifts (frobenius E p) := (lifts_iff_coeff_lifts _).mpr coefficients
  obtain ⟨h,eq⟩ := lifts
  change h.map (frobenius E p)=f at eq
  have hn : h≠0 := fun z=>nonzero (by rw [←eq,z,Polynomial.map_zero])
  have deg : h.natDegree=f.natDegree := eq ▸ (natDegree_map_eq_of_injective (frobenius E p).injective h).symm
  by_contra! no
  have ir := X_pow_sub_C_irreducible_of_prime (Fact.out : p.Prime) no
  have div : Polynomial.X-C x∣f := dvd_iff_isRoot.mpr root
  have dv := map_dvd (expand E p).toRingHom div
  change expand E p (Polynomial.X-C x) ∣ expand E p f at dv
  rw [map_sub,expand_X,expand_C,←eq,←map_expand,map_frobenius_expand] at dv
  have hle := natDegree_le_of_dvd (ir.prime.dvd_of_dvd_pow dv) hn
  rw [natDegree_X_pow_sub_C,deg] at hle
  omega
end Lower6960.FrobeniusConstants
end
end Merged_R6960FrobeniusConstants
section Merged_R6960PlaneConstants
noncomputable section
namespace Lower6960.PlaneConstants
open Polynomial
open scoped Polynomial
private theorem polynomial_power {R : Type*} [CommRing R] [IsDomain R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (f : (Polynomial R)) (zero : f.derivative=0)
    (coeffs : ∀ i,∃ r:R,r^p=f.coeff i) : ∃ g:(Polynomial R),g^p=f := by
  classical
  have hp := (Fact.out : p.Prime).ne_zero
  have hr : contract p f∈Polynomial.lifts (frobenius R p) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_contract hp]
    exact coeffs _
  obtain ⟨g,eq⟩:=hr
  change g.map (frobenius R p)=contract p f at eq
  refine ⟨g,?_⟩
  rw [←map_frobenius_expand p,map_expand,eq,expand_contract p zero hp]
variable {k : Type} [Field k]
abbrev Plane (k : Type) [Field k] := Polynomial (Polynomial k)
theorem plane_power (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (f : Plane k) (horizontal : f.derivative=0) (vertical : (Bivariate.swap f).derivative=0) :
    ∃ g : Plane k,g^p=f := by
  apply polynomial_power p f horizontal
  intro j
  apply polynomial_power p (f.coeff j) _ (fun i=>surjective_frobenius k p _)
  ext i
  have eq := congrArg (fun g : Plane k=>(g.coeff i).coeff j) vertical
  rw [coeff_derivative,show ((i:(Polynomial k))+1)=C ((i:k)+1) by simp,
    coeff_mul_C,CurvatureSquares.coeff_swap,coeff_zero,coeff_zero] at eq
  simpa only [coeff_derivative,coeff_zero] using eq
private theorem coprime_derivatives {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid (Polynomial R)] {f g : (Polynomial R)} (cop : IsRelPrime f g)
    (zero : f.derivative*g=f*g.derivative) : f.derivative=0 ∧ g.derivative=0 := by
  have vanish (h : (Polynomial R)) (div : h∣h.derivative) : h.derivative=0 := by
    by_contra ne
    have pos : h.natDegree≠0 := by intro z; apply ne; rw [eq_C_of_natDegree_eq_zero z,derivative_C]
    exact (not_le_of_gt (natDegree_derivative_lt pos)) (natDegree_le_of_dvd div ne)
  exact ⟨vanish f (cop.dvd_of_dvd_mul_right (zero ▸ dvd_mul_right ..)),
    vanish g (cop.symm.dvd_of_dvd_mul_left (zero.symm ▸ dvd_mul_left ..))⟩
variable {F : Type*} [Field F] [Algebra (Plane k) F] [IsFractionRing (Plane k) F]
theorem fraction_power (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (x : F)
    (horizontal : let a:=IsFractionRing.num (Plane k) x; let b:Plane k:=IsFractionRing.den (Plane k) x
      a.derivative*b=a*b.derivative)
    (vertical : let a:=Bivariate.swap (IsFractionRing.num (Plane k) x)
                let b:=Bivariate.swap (IsFractionRing.den (Plane k) x : Plane k)
                a.derivative*b=a*b.derivative) :
    ∃ y : F,y^p=x := by
  classical
  let a:=IsFractionRing.num (Plane k) x
  let b:Plane k:=IsFractionRing.den (Plane k) x
  have cop : IsRelPrime a b := IsFractionRing.num_den_reduced _ _
  have swap : IsRelPrime (Bivariate.swap a) (Bivariate.swap b) := by
    intro d da db
    have dvd_a := map_dvd Bivariate.swap.toRingHom da
    have dvd_b := map_dvd Bivariate.swap.toRingHom db
    change Bivariate.swap d∣Bivariate.swap (Bivariate.swap a) at dvd_a
    change Bivariate.swap d∣Bivariate.swap (Bivariate.swap b) at dvd_b
    rw [Bivariate.swap_swap_apply] at dvd_a dvd_b
    have unit := (cop dvd_a dvd_b).map Bivariate.swap.toRingHom
    change IsUnit (Bivariate.swap (Bivariate.swap d)) at unit
    rwa [Bivariate.swap_swap_apply] at unit
  obtain ⟨ah,bh⟩ := coprime_derivatives cop horizontal
  obtain ⟨av,bv⟩ := coprime_derivatives swap vertical
  obtain ⟨u,hu⟩ := plane_power p a ah av
  obtain ⟨v,hv⟩ := plane_power p b bh bv
  let ι:=algebraMap (Plane k) F
  refine ⟨ι u/ι v,?_⟩
  rw [div_pow,←map_pow,←map_pow,hu,hv]
  exact IsFractionRing.mk'_num_den' _ _
private theorem cross {x : F} (D : Derivation ℤ F F)
    (op : Plane k→Plane k)
    (agrees : ∀ q,D (algebraMap (Plane k) F q)=algebraMap (Plane k) F (op q))
    (constant : D x=0) :
    let a:=IsFractionRing.num (Plane k) x; let b:Plane k:=IsFractionRing.den (Plane k) x
    op a*b=a*op b := by
  let a:=IsFractionRing.num (Plane k) x
  let b:Plane k:=IsFractionRing.den (Plane k) x
  let ι:=algebraMap (Plane k) F
  have inj:=IsFractionRing.injective (Plane k) F
  have bn : b≠0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den _ x).property
  have eq : ι a=x*ι b := (div_eq_iff ((map_ne_zero_iff _ inj).mpr bn)).mp (IsFractionRing.mk'_num_den' _ x)
  have deq:=congrArg D eq
  rw [D.leibniz,constant,smul_zero,add_zero,smul_eq_mul,agrees,agrees] at deq
  change op a*b=a*op b
  apply inj
  rw [map_mul,map_mul,deq,eq]; ring
theorem base_constant (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (dx dz : Derivation ℤ F F)
    (xaction : ∀ q, dx (algebraMap (Plane k) F q)=algebraMap (Plane k) F q.derivative)
    (zaction : ∀ q, dz (algebraMap (Plane k) F q)=algebraMap (Plane k) F
      (Bivariate.swap (Bivariate.swap q).derivative)) (x : F) (hx : dx x=0) (hz : dz x=0) :
    ∃ y:F,y^p=x := by
  apply fraction_power p x (cross dx _ xaction hx)
  have second:=congrArg Bivariate.swap (cross dz _ zaction hz)
  simpa only [map_mul,Bivariate.swap_swap_apply] using second
private theorem coefficient_zero {L E : Type*} [Field L] [Field E] [Algebra L E]
    (d : Derivation ℤ L L) (D : Derivation ℤ E E)
    (agree : ∀ x,D (algebraMap L E x)=algebraMap L E (d x))
    (u : E) (integral : IsIntegral L u) (du : D u=0) (i : ℕ) :
    d ((minpoly L u).coeff i)=0 := by
  let : Differential L := ⟨d⟩
  let : Differential E := ⟨D⟩
  let : DifferentialAlgebra L E := ⟨agree⟩
  exact FrobeniusConstants.coefficients_constant integral du i
theorem root_field_constant (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E] [CharP E p]
    (dx dz : Derivation ℤ F F) (Dx Dz : Derivation ℤ E E)
    (xaction : ∀ q,dx (algebraMap (Plane k) F q)=algebraMap (Plane k) F q.derivative)
    (zaction : ∀ q,dz (algebraMap (Plane k) F q)=algebraMap (Plane k) F
      (Bivariate.swap (Bivariate.swap q).derivative))
    (ex : ∀ a,Dx (algebraMap F E a)=algebraMap F E (dx a))
    (ez : ∀ a,Dz (algebraMap F E a)=algebraMap F E (dz a))
    (small : Module.finrank F E<p) (u : E) (hx : Dx u=0) (hz : Dz u=0) :
    ∃ y:E,y^p=u := by
  have integral : IsIntegral F u := Algebra.IsIntegral.isIntegral u
  let f:=minpoly F u
  let ι:=algebraMap F E
  apply FrobeniusConstants.root_of_coefficients p (f.map ι)
    ((Polynomial.map_ne_zero_iff ι.injective).mpr (minpoly.ne_zero integral))
    (Polynomial.natDegree_map_le.trans_lt ((minpoly.natDegree_le u).trans_lt small)) u
  · rw [eval_map_algebraMap]; exact minpoly.aeval _ _
  · intro i
    obtain ⟨y,eq⟩ := base_constant p dx dz xaction zaction (f.coeff i)
      (coefficient_zero dx Dx ex u integral hx i) (coefficient_zero dz Dz ez u integral hz i)
    exact ⟨ι y,by rw [←map_pow,eq,coeff_map]⟩
end Lower6960.PlaneConstants
end
end Merged_R6960PlaneConstants
section Merged_R6960ChartDerivations
noncomputable section
namespace Lower6960.ChartDerivations
open Polynomial Algebra TrivSqZeroExt
open scoped Polynomial
section Smooth
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
private abbrev Dual (B : Type*) := TrivSqZeroExt B B
private def twist (d : Derivation ℤ A A) : A→+* Dual B where
  toFun x:=⟨algebraMap A B x,algebraMap A B (d x)⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · exact map_add (algebraMap A B) _ _
    · change algebraMap A B (d (x+y))=algebraMap A B (d x)+algebraMap A B (d y)
      rw [map_add,map_add]
  map_mul' x y := by
    ext
    · exact map_mul (algebraMap A B) _ _
    · change algebraMap A B (d (x*y))=algebraMap A B x*algebraMap A B (d y)+algebraMap A B (d x)*algebraMap A B y
      simp [d.leibniz,smul_eq_mul,mul_comm]
theorem extend [Algebra.FormallySmooth A B] (d : Derivation ℤ A A) :
    ∃ D : Derivation ℤ B B,∀ x,D (algebraMap A B x)=algebraMap A B (d x) := by
  classical
  let S:=Dual B
  let π : S→+*B := (fstHom ℤ B B).toRingHom
  have onto : Function.Surjective π := fun b=>⟨⟨b,0⟩,rfl⟩
  let I:=RingHom.ker π
  have nil : I^2=⊥ := by
    rw [pow_two,eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    have az : a.fst=0 := RingHom.mem_ker.mp ha
    have bz : b.fst=0 := RingHom.mem_ker.mp hb
    change a*b=0
    apply TrivSqZeroExt.ext
    · change a.fst*b.fst=0
      rw [az,zero_mul]
    · change a.fst*b.snd+a.snd*b.fst=0
      simp [az,bz]
  let : Algebra A S := (twist (B:=B) d).toAlgebra
  let eq := RingHom.quotientKerEquivOfSurjective onto
  let inv : B →ₐ[A] S ⧸ I := { eq.symm.toRingHom with
    commutes' := by
      intro r
      change eq.symm (π (twist d r))=Ideal.Quotient.mk I (twist d r)
      exact RingHom.quotientKerEquivOfSurjective_symm_apply onto _ }
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_lift I ⟨2,nil⟩ inv
  have fstId (b : B) : (g b).fst=b := by
    have same:=congrArg eq (DFunLike.congr_fun hg b)
    change eq (Ideal.Quotient.mk I (g b))=eq (eq.symm b) at same
    exact (RingHom.quotientKerEquivOfSurjective_apply_mk onto (g b)).symm.trans
      (same.trans (eq.apply_symm_apply b))
  let sndAdd : B→+B := {
    toFun:=fun x=>(g x).snd
    map_zero':=by simp
    map_add':=fun x y=>by rw [map_add]; rfl }
  let D : Derivation ℤ B B := {
    sndAdd.toIntLinearMap with
    map_one_eq_zero':=by change (g 1).snd=0; simp
    leibniz':=by
      intro x y
      change (g (x*y)).snd=x*(g y).snd+y*(g x).snd
      rw [map_mul,snd_mul,fstId,fstId]
      simp [smul_eq_mul,mul_comm] }
  refine ⟨D,?_⟩
  intro x
  exact congrArg TrivSqZeroExt.snd (g.commutes x)
end Smooth
section Coordinates
open PlaneConstants (Plane)
variable {k : Type} [Field k]
def dx : Derivation ℤ (Plane k) (Plane k) :=
  (Polynomial.derivative' : Derivation (Polynomial k) (Plane k) (Plane k)).restrictScalars ℤ
def dz : Derivation ℤ (Plane k) (Plane k) :=
  letI : Differential (Polynomial k) := ⟨(Polynomial.derivative' : Derivation k (Polynomial k) (Polynomial k)).restrictScalars ℤ⟩
  Differential.mapCoeffs
theorem dz_apply (q : Plane k) : dz q=Bivariate.swap (Bivariate.swap q).derivative := by
  ext i j
  change (q.coeff i).derivative.coeff j=_
  rw [CurvatureSquares.coeff_swap,coeff_derivative,coeff_derivative,
    show ((j:(Polynomial k))+1)=C ((j:k)+1) by simp,coeff_mul_C,CurvatureSquares.coeff_swap]
end Coordinates
end Lower6960.ChartDerivations
end
end Merged_R6960ChartDerivations
section Merged_R6960MonicChartPlane
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open K1_14 (L)
open PlaneConstants (Plane)
open scoped Polynomial
open Lower6960.ChartDerivations (dx dz dz_apply)
abbrev ChartField := RatFunc Scalar
private abbrev scalarIncl : (Polynomial L) →+* Scalar := algebraMap (Polynomial L) Scalar
private def planeIncl : Plane L →+* ChartField :=
  (algebraMap (Polynomial Scalar) ChartField).comp (Polynomial.mapRingHom scalarIncl)
scoped instance (priority := 2000) chartIntAlgebra : Algebra ℤ ChartField := Ring.toIntAlgebra _
scoped instance planeAlgebra : Algebra (Plane L) ChartField := planeIncl.toAlgebra
theorem plane_fractionRing : IsFractionRing (Plane L) ChartField := by
  have pinj : Function.Injective (planeIncl) :=
    (IsFractionRing.injective (Polynomial Scalar) ChartField).comp
      (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial L) Scalar))
  let : FaithfulSMul (Plane L) ChartField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr pinj
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p,q,_,eq⟩ := IsFractionRing.div_surjective (Polynomial Scalar) z
  let M := nonZeroDivisors (Polynomial L)
  obtain ⟨a,ha,ea⟩ := IsLocalization.integerNormalization_spec M p
  obtain ⟨b,hb,eb⟩ := IsLocalization.integerNormalization_spec M q
  let ι := algebraMap (Polynomial Scalar) ChartField
  refine ⟨IsLocalization.integerNormalization M p * C b,
    IsLocalization.integerNormalization M q * C a,?_⟩
  change z = planeIncl _ / planeIncl _
  simp only [planeIncl,RingHom.comp_apply,coe_mapRingHom,map_C,ea,eb,Algebra.smul_def,map_mul]
  rw [←eq]
  change ι p / ι q = ι (C (scalarIncl a)) * ι p * ι (C (scalarIncl b)) /
    (ι (C (scalarIncl b)) * ι q * ι (C (scalarIncl a)))
  have nz (u : (Polynomial L)) (hu : u∈M) : ι (C (scalarIncl u)) ≠ 0 := by
    simpa only [Function.comp_apply,map_zero] using
      ((IsFractionRing.injective (Polynomial Scalar) ChartField).comp
        (C_injective.comp (IsFractionRing.injective (Polynomial L) Scalar))).ne
          (mem_nonZeroDivisors_iff_ne_zero.mp hu)
  rw [show ι (C (scalarIncl a)) * ι p * ι (C (scalarIncl b)) =
        (ι (C (scalarIncl a))*ι (C (scalarIncl b)))*ι p by ring,
      show ι (C (scalarIncl b)) * ι q * ι (C (scalarIncl a)) =
        (ι (C (scalarIncl a))*ι (C (scalarIncl b)))*ι q by ring,
    mul_div_mul_left _ _ (mul_ne_zero (nz a ha) (nz b hb))]
private theorem incl_C (a : (Polynomial L)) :
    algebraMap (Plane L) ChartField (C a) = RatFunc.C (scalarIncl a) := by
  change planeIncl (C a) = _
  simp [planeIncl,RatFunc.algebraMap_C]
private theorem incl_X : algebraMap (Plane L) ChartField (Polynomial.X (R:=(Polynomial L))) = RatFunc.X := by
  change planeIncl (Polynomial.X (R:=(Polynomial L))) = _
  simp [planeIncl,RatFunc.algebraMap_X]
private theorem dz_C (a : (Polynomial L)) : Lower6960.ChartDerivations.dz (C a) = C a.derivative := by
  apply Polynomial.ext
  intro j
  change ((C a).coeff j).derivative = (C a.derivative).coeff j
  by_cases eq : j = 0 <;> simp [eq,coeff_C]
private theorem dz_X : Lower6960.ChartDerivations.dz (Polynomial.X (R:=(Polynomial L))) = 0 := by
  apply Polynomial.ext
  intro j
  change ((Polynomial.X (R:=(Polynomial L))).coeff j : (Polynomial L)).derivative = (0 : Polynomial (Polynomial L)).coeff j
  by_cases eq : j = 1 <;> simp [eq,Ne.symm,coeff_X]
private theorem on_scalar (D : Derivation ℤ ChartField ChartField)
    (numerator : ∀ a : (Polynomial L),∃ b : Scalar,D (RatFunc.C (scalarIncl a))=RatFunc.C b)
    (s : Scalar) : ∃ t : Scalar,D (RatFunc.C s)=RatFunc.C t := by
  obtain ⟨a,b,_,eq⟩ := IsFractionRing.div_surjective (Polynomial L) s
  obtain ⟨a',ha⟩ := numerator a
  obtain ⟨b',hb⟩ := numerator b
  refine ⟨(scalarIncl b)⁻¹ ^ 2 * (scalarIncl b*a'-scalarIncl a*b'),?_⟩
  rw [←eq,map_div₀,D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,ha,hb]
  simp only [map_mul,map_pow,map_inv₀,map_sub]
theorem base_coordinates : ∃ dx dz : Derivation ℤ ChartField ChartField,
    (∀ q,dx (algebraMap (Plane L) ChartField q)=algebraMap (Plane L) ChartField q.derivative) ∧
    (∀ q,dz (algebraMap (Plane L) ChartField q)=algebraMap (Plane L) ChartField
      (Bivariate.swap (Bivariate.swap q).derivative)) ∧
    dx RatFunc.X=1 ∧ dz RatFunc.X=0 ∧
    (∀ a : Scalar,∃ b : Scalar,dx (RatFunc.C a)=RatFunc.C b) ∧
    (∀ a : Scalar,∃ b : Scalar,dz (RatFunc.C a)=RatFunc.C b) := by
  let : IsFractionRing (Plane L) ChartField := plane_fractionRing
  have : Algebra.FormallyEtale (Plane L) ChartField :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Plane L))
  obtain ⟨dx,hx⟩ := ChartDerivations.extend (B:=ChartField) (Lower6960.ChartDerivations.dx (k:=L))
  obtain ⟨dz,hz⟩ := ChartDerivations.extend (B:=ChartField) (Lower6960.ChartDerivations.dz (k:=L))
  have hx' (q : Plane L) : dx (algebraMap (Plane L) ChartField q) =
      algebraMap (Plane L) ChartField q.derivative := hx q
  refine ⟨dx,dz,hx',fun q=>(hz q).trans (congrArg _ (Lower6960.ChartDerivations.dz_apply q)),
    ?_,?_,on_scalar dx ?_,on_scalar dz ?_⟩
  · simpa only [incl_X,derivative_X,map_one] using hx' (Polynomial.X (R:=(Polynomial L)))
  · rw [←incl_X]
    exact (hz _).trans ((congrArg (algebraMap (Plane L) ChartField) dz_X).trans (map_zero _))
  · intro a
    refine ⟨0,?_⟩
    simpa only [incl_C,derivative_C,map_zero] using hx' (C a)
  · intro a
    refine ⟨scalarIncl a.derivative,?_⟩
    rw [←incl_C]
    exact (hz _).trans ((congrArg (algebraMap (Plane L) ChartField) (dz_C a)).trans (incl_C _))
end
end Lower6960.MonicChart
end Merged_R6960MonicChartPlane
section Merged_R6960MonicChartDerivationRings
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open scoped Polynomial Lower6960.MonicChart
scoped instance (priority := 2000) chartPolyIntAlgebra : Algebra ℤ (Polynomial Scalar) :=
  Ring.toIntAlgebra _
private theorem derivation_restrict {R F : Type*} [CommRing R] [CommRing F]
    (j : R →+* F) (inj : Function.Injective j) (D : Derivation ℤ F F)
    (closed : ∀ r,∃ s,D (j r)=j s) :
    ∃ d : Derivation ℤ R R,∀ r,D (j r)=j (d r) := by
  classical
  choose d hd using closed
  let add : R →+ R := {
    toFun := d
    map_zero' := inj (by rw [←hd,map_zero,map_zero])
    map_add' r s := inj (by rw [←hd,map_add,map_add,map_add,hd,hd]) }
  let out : Derivation ℤ R R := {
    add.toIntLinearMap with
    map_one_eq_zero' := inj (by change j (d 1)=j 0; rw [←hd,map_one,D.map_one_eq_zero,map_zero])
    leibniz' r s := inj (by
      change j (d (r*s)) = j (r*d s+s*d r)
      rw [←hd,map_mul,D.leibniz,smul_eq_mul,smul_eq_mul,hd,hd,map_add,map_mul,map_mul]) }
  exact ⟨out,hd⟩
private theorem derivation_polynomial_image {K R F : Type*} [CommRing K] [CommRing R]
    [CommRing F] (g : (Polynomial K) →+* R) (j : R →+* F) (D : Derivation ℤ F F)
    (coeffs : ∀ a,∃ b,D (j (g (C a)))=j b) (gen : ∃ t,D (j (g (Polynomial.X (R:=K))))=j t)
    (p : (Polynomial K)) : ∃ q,D (j (g p))=j q := by
  obtain ⟨t,ht⟩ := gen
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p',ep⟩ := hp
    obtain ⟨q',eq⟩ := hq
    exact ⟨p'+q',by rw [map_add,map_add,map_add,ep,eq,map_add]⟩
  | monomial n a =>
    obtain ⟨a',ha⟩ := coeffs a
    refine ⟨g (C a) * ((n:R)*(g (Polynomial.X (R:=K)))^(n-1)*t) + (g (Polynomial.X (R:=K)))^n*a',?_⟩
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,D.leibniz,map_pow,map_pow,
      D.leibniz_pow,ha,ht]
    simp only [smul_eq_mul,nsmul_eq_mul,map_mul,map_pow,map_add,map_natCast,mul_assoc]
theorem finite_derivation (D : Derivation ℤ ChartField ChartField)
    (on_scalars : ∀ a : Scalar,∃ b : Scalar,D (RatFunc.C a)=RatFunc.C b)
    (on_X : D RatFunc.X=1 ∨ D RatFunc.X=0) :
    ∃ d : Derivation ℤ (Polynomial Scalar) (Polynomial Scalar),∀ r,
      D (algebraMap (Polynomial Scalar) ChartField r)=algebraMap (Polynomial Scalar) ChartField (d r) := by
  let j := algebraMap (Polynomial Scalar) ChartField
  apply derivation_restrict j (IsFractionRing.injective _ _) D
  apply derivation_polynomial_image (RingHom.id _) j D
  · intro a
    obtain ⟨b,hb⟩ := on_scalars a
    exact ⟨C b,by simpa only [j,RingHom.id_apply,RatFunc.algebraMap_C] using hb⟩
  · rcases on_X with eq|eq
    · exact ⟨1,by simpa only [j,RingHom.id_apply,RatFunc.algebraMap_X,map_one] using eq⟩
    · exact ⟨0,by simpa only [j,RingHom.id_apply,RatFunc.algebraMap_X,map_zero] using eq⟩
theorem infinity_ratio {K : Type*} [Field K] [DecidableEq (RatFunc K)] (v : Infinity K) :
    ∃ p q : (Polynomial K), q.coeff 0≠0 ∧
      algebraMap (Infinity K) (RatFunc K) v = AtInfinity K p / AtInfinity K q := by
  let j := algebraMap (Polynomial K) (RatFunc K)
  obtain ⟨a,b,bmem,eq⟩ := IsFractionRing.div_surjective (Polynomial K) (v:RatFunc K)
  have bn : b≠0 := mem_nonZeroDivisors_iff_ne_zero.mp bmem
  by_cases an : a=0
  · refine ⟨0,1,by simp,?_⟩
    change (v:RatFunc K)=_
    rw [←eq,an]
    simp
  have fit : a.natDegree≤b.natDegree := by
    have val : RatFunc.inftyValuation K (j a/j b)≤1 := eq ▸ v.property
    rw [map_div₀,div_le_one₀] at val
    · change RatFunc.inftyValuationDef K (j a)≤RatFunc.inftyValuationDef K (j b) at val
      rwa [RatFunc.inftyValuation.polynomial _ an,RatFunc.inftyValuation.polynomial _ bn,
        WithZero.exp_le_exp,Int.ofNat_le] at val
    · exact (RatFunc.inftyValuation K).pos_iff.mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr bn)
  refine ⟨a.reflect b.natDegree,b.reverse,by rw [coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr bn,?_⟩
  change (v:RatFunc K)=_
  rw [reverse_atInfinity _ _ fit,Polynomial.reverse,reverse_atInfinity _ _ le_rfl,
    mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))]
  exact eq.symm
theorem infinity_derivation [DecidableEq ChartField] (D : Derivation ℤ ChartField ChartField)
    (on_scalars : ∀ a : Scalar,∃ b : Scalar,D (RatFunc.C a)=RatFunc.C b)
    (on_X : D RatFunc.X=1 ∨ D RatFunc.X=0) :
    ∃ d : Derivation ℤ (Infinity Scalar) (Infinity Scalar),∀ r,
      D (algebraMap (Infinity Scalar) ChartField r)=algebraMap (Infinity Scalar) ChartField (d r) := by
  let j := algebraMap (Infinity Scalar) ChartField
  let g := inftyRingEval Scalar
  have Cmap (a : Scalar) : j (g (C a))=RatFunc.C a := aeval_C _ _
  have Xmap : j (g (Polynomial.X : (Polynomial Scalar)))=RatFunc.X⁻¹ := mapped_X_infty
  have hpoly : ∀ p : (Polynomial Scalar),∃ q,D (j (g p))=j q := by
    apply derivation_polynomial_image g j D
    · intro a
      obtain ⟨b,hb⟩ := on_scalars a
      exact ⟨g (C b),by rw [Cmap,Cmap,hb]⟩
    · rw [Xmap,D.leibniz_inv,smul_eq_mul]
      rcases on_X with eq|eq
      · exact ⟨-(g (Polynomial.X : (Polynomial Scalar)))^2,by rw [map_neg,map_pow,Xmap,eq,mul_one]⟩
      · exact ⟨0,by rw [eq,mul_zero,map_zero]⟩
  apply derivation_restrict j (ValuationSubring.algebraMap_injective _ ChartField) D
  intro v
  obtain ⟨p,q,qnz,eq⟩ := infinity_ratio v
  change j v=j (g p)/j (g q) at eq
  obtain ⟨a,ha⟩ := hpoly p
  obtain ⟨b,hb⟩ := hpoly q
  obtain ⟨u,hu⟩ := inftyRingEval_isUnit q qnz
  change (u : Infinity Scalar)=g q at hu
  refine ⟨(↑u⁻¹:Infinity Scalar)^2*(g q*a-g p*b),?_⟩
  rw [eq,D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,ha,hb]
  simp only [map_mul,map_pow,map_sub,map_units_inv,hu]
end
end Lower6960.MonicChart
end Merged_R6960MonicChartDerivationRings
section Merged_R6960MonicChartFrobenius
set_option maxRecDepth 18000
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open K1_14 (L)
open PlaneConstants (Plane)
open RetainedCompression (Curve ordinate view view_y height)
open scoped Polynomial Lower6960.MonicChart
variable {E : Type*} [Field E]
    [Algebra ChartField E] [Algebra (Polynomial Scalar) E] [IsScalarTower (Polynomial Scalar) ChartField E]
theorem root_finrank (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (b : PowerBasis ChartField E) (root : aeval b.gen (RetainedLinear.toSeed (view f))=0) :
    Module.finrank ChartField E=f.degreeOf ordinate := by
  let P := RetainedLinear.toSeed (view f)
  let j := algebraMap (Polynomial Scalar) ChartField
  have deg : P.natDegree=f.degreeOf ordinate := (RetainedLinear.toSeed_degree _).trans (view_y _)
  have pir : Irreducible P := RetainedLinear.toSeed_irreducible
    ((MulEquiv.irreducible_iff view).mpr ir) (by rw [view_y]; omega)
  have prim := pir.isPrimitive (by omega : P.natDegree≠0)
  have iq : Irreducible (P.map j) := prim.irreducible_iff_irreducible_map_fraction_map.mp pir
  have rq : aeval b.gen (P.map j)=0 := by rw [aeval_map_algebraMap]; exact root
  have dvd := minpoly.dvd ChartField b.gen rq
  have assoc := (minpoly.irreducible b.isIntegral_gen).associated_of_dvd iq dvd
  have size : (P.map j).natDegree=(minpoly ChartField b.gen).natDegree :=
    le_antisymm (natDegree_le_of_dvd assoc.symm.dvd (minpoly.ne_zero b.isIntegral_gen))
      (natDegree_le_of_dvd dvd iq.ne_zero)
  rw [b.finrank,←b.natDegree_minpoly,←size,
    natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial Scalar) ChartField),deg]
variable [DecidableEq ChartField] [Algebra (Infinity Scalar) E] [IsScalarTower (Infinity Scalar) ChartField E]
end
end Lower6960.MonicChart
end Merged_R6960MonicChartFrobenius
end ZMerged_R6960MonicChartFrobenius
section ZMerged_R6966ProofFarChart
section Merged_R6960MonicFourChartDescent
section Merged_R6960ChartSections
namespace Lower6960.ChartSections
abbrev Exponent := ℤ×ℤ
abbrev Chart := Bool×Bool
def fits (d : ℕ) (s : Bool) (i : ℤ) : Prop :=
  if s then i ≤ -(d:ℤ) else 0 ≤ i
def allowed (a b : ℕ) (s : Chart) (m : Exponent) : Prop :=
  fits a s.1 m.1 ∧ fits b s.2 m.2
def overlap (a b : ℕ) (s t : Chart) (m : Exponent) : Prop :=
  (s.1=t.1 → fits a s.1 m.1) ∧ (s.2=t.2 → fits b s.2 m.2)
private def opposite (i : ℤ) : Bool := decide (0 ≤ i)
private theorem excluded (d : ℕ) (hd : 0<d) (i : ℤ) : ¬fits d (opposite i) i := by
  by_cases hi : 0 ≤ i
  · simp [opposite,hi,fits]; omega
  · simp [opposite,hi,fits]
theorem negative_correction {k : Type*} [AddCommGroup k] (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (p : Chart→Exponent→₀k)
    (compatible : ∀ s t m,¬overlap a b s t m → (p s) m=(p t) m) :
    ∃ c : Exponent→₀k, ∀ s m,¬allowed a b s m → (p s-c) m=0 := by
  classical
  let coeff (m : Exponent) := p (opposite m.1,opposite m.2) m
  let support := Finset.univ.biUnion fun s : Chart=>(p s).support
  let c : Exponent→₀k := Finsupp.onFinset support coeff (fun m hm=>
    Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,Finsupp.mem_support_iff.mpr hm⟩)
  refine ⟨c,?_⟩
  rintro ⟨s,t⟩ ⟨i,j⟩ bad
  change ¬(fits a s i ∧ fits b t j) at bad
  change p (s,t) (i,j)-p (opposite i,opposite j) (i,j)=0
  apply sub_eq_zero.mpr
  by_cases bx : fits a s i
  · have bz : ¬fits b t j := fun z=>bad ⟨bx,z⟩
    calc p (s,t) (i,j) = p (opposite i,t) (i,j) := compatible (s,t) (opposite i,t) (i,j) (fun h=>bz (h.2 rfl))
         _ = _ := compatible (opposite i,t) (opposite i,opposite j) (i,j) (fun h=>excluded a ha i (h.1 rfl))
  · calc p (s,t) (i,j) = p (s,opposite j) (i,j) := compatible (s,t) (s,opposite j) (i,j) (fun h=>bx (h.1 rfl))
         _ = _ := compatible (s,opposite j) (opposite i,opposite j) (i,j) (fun h=>excluded b hb j (h.2 rfl))
end Lower6960.ChartSections
end Merged_R6960ChartSections
section Merged_R6960MonicFourChartDescent
set_option maxRecDepth 18000
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MonicFourChartDescent
noncomputable section
open Polynomial
open K1_14 (L)
open MonicChart (ChartField Scalar Infinity)
open ChartSections (Chart)
open RetainedCompression (Curve ordinate view height)
open scoped Polynomial
def constants : L →+* ChartField := RatFunc.C.comp ((algebraMap (Polynomial L) Scalar).comp C)
def scalarCoordinate : ChartField := RatFunc.C (algebraMap (Polynomial L) Scalar (Polynomial.X (R:=L)))
def chartCoordinate (infinity : Bool) (x : ChartField) : ChartField :=
  if infinity then x⁻¹ else x
def baseChart (s : Chart) : Subring ChartField :=
  Subring.closure (Set.range constants ∪
    {chartCoordinate s.1 RatFunc.X, chartCoordinate s.2 scalarCoordinate})
def frame (a b : ℕ) (s : Chart) : ChartField :=
  (if s.1 then RatFunc.X else 1)^a * (if s.2 then scalarCoordinate else 1)^b
theorem frame_scale (a b n : ℕ) (s : Chart) :
    frame (a*n) (b*n) s=(frame a b s)^n := by
  simp only [frame,pow_mul,mul_pow]
variable {E : Type*} [Field E] [Algebra ChartField E]
def Correction (a b : ℕ) (u : Chart → E) (c : E) : Prop :=
  ∀ s, IsIntegral (baseChart s) (algebraMap ChartField E (frame a b s)*(u s-c))
theorem finite_inclusion :
    baseChart (false,false) ≤ (algebraMap (Polynomial Scalar) ChartField).range := by
  apply Subring.closure_le.mpr
  intro x hx
  simp only [Set.mem_union,Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with ⟨c,rfl⟩ | rfl | rfl
  · exact ⟨C (algebraMap (Polynomial L) Scalar (C c)),RatFunc.algebraMap_C _⟩
  · exact ⟨Polynomial.X,RatFunc.algebraMap_X⟩
  · exact ⟨C (algebraMap (Polynomial L) Scalar (Polynomial.X (R:=L))),RatFunc.algebraMap_C _⟩
theorem infinity_inclusion [DecidableEq ChartField] :
    baseChart (true,false) ≤ (algebraMap (Infinity Scalar) ChartField).range := by
  apply Subring.closure_le.mpr
  intro x hx
  simp only [Set.mem_union,Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with ⟨c,rfl⟩ | rfl | rfl
  · exact ⟨MonicChart.inftyRingEval Scalar (C (algebraMap (Polynomial L) Scalar (C c))),aeval_C _ _⟩
  · exact ⟨MonicChart.inftyRingEval Scalar Polynomial.X,MonicChart.mapped_X_infty⟩
  · exact ⟨MonicChart.inftyRingEval Scalar (C (algebraMap (Polynomial L) Scalar (Polynomial.X (R:=L)))),
      aeval_C _ _⟩
theorem integral_of_inclusion (s : Chart) {R : Type*} [CommRing R] [Algebra R ChartField]
    [Algebra R E] [IsScalarTower R ChartField E] (inj : Function.Injective (algebraMap R ChartField))
    (fit : baseChart s ≤ (algebraMap R ChartField).range) {q : E}
    (integral : IsIntegral (baseChart s) q) : IsIntegral R q := by
  let j := algebraMap R ChartField
  let equiv : R ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b eq=>inj (congrArg Subtype.val eq),j.rangeRestrict_surjective⟩
  let lift : baseChart s →+* R := equiv.symm.toRingHom.comp (Subring.inclusion fit)
  have commute (x : baseChart s) : j (lift x)=(x:ChartField) :=
    congrArg Subtype.val (equiv.apply_symm_apply (Subring.inclusion fit x))
  let : Algebra (baseChart s) R := lift.toAlgebra
  let : IsScalarTower (baseChart s) R E := IsScalarTower.of_algebraMap_eq fun x=>by
    change algebraMap ChartField E (x:ChartField) = algebraMap R E (lift x)
    rw [IsScalarTower.algebraMap_apply R ChartField E,commute]
  exact integral.tower_top
end
end Lower6960.MonicFourChartDescent
end Merged_R6960MonicFourChartDescent
end Merged_R6960MonicFourChartDescent
end ZMerged_R6966ProofFarChart
end
end GroupLegacyPart226

section GroupLegacyPart227
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960MarkedMatrixNorm
section Merged_R6960ChartTraceTests
noncomputable section
namespace Lower6960.ChartTraceTests
open Algebra Submodule
variable (A F E : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field F] [Algebra A F] [IsFractionRing A F] [Field E] [Algebra A E] [Algebra F E]
  [IsScalarTower A F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
theorem integral_iff_finite_traces :
    ∃ probes : Finset E, ∀ x : E, IsIntegral A x ↔
      ∀ d ∈ probes, trace F E (x*d) ∈ (1 : Submodule A F) := by
  classical
  let S := (integralClosure A E).toSubmodule
  let D := (traceForm F E).dualSubmodule S
  obtain ⟨indices,b,bint⟩ := FiniteDimensional.exists_is_basis_integral A F E
  have bound : D ≤ span A (Set.range b.traceDual) := by
    rw [Module.Basis.traceDual_def, ← LinearMap.BilinForm.dualSubmodule_span_of_basis]
    have leS : span A (Set.range b) ≤ S := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact bint i
    intro d hd x hx
    exact hd x (leS hx)
  let := isNoetherian_span_of_finite A (Set.finite_range b.traceDual)
  have : IsNoetherian A D := isNoetherian_of_le bound
  have fg : D.FG := (Submodule.fg_top D).mp (IsNoetherian.noetherian _)
  obtain ⟨probes,gen⟩ := fg
  have oneD : (1:E) ∈ D := by
    intro x hx
    rw [traceForm_apply,one_mul]
    exact mem_one.mpr (IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_trace (show IsIntegral A x from hx)))
  refine ⟨probes,fun x => ⟨?_,?_⟩⟩
  · intro hx d hd
    have member : d ∈ D := gen ▸ subset_span hd
    simpa only [traceForm_apply,mul_comm d x] using member x hx
  · intro tested
    have all (d : E) (hd : d ∈ D) : trace F E (x*d) ∈ (1 : Submodule A F) := by
      rw [← gen] at hd
      have le : span A (probes : Set E) ≤ (1 : Submodule A F).comap
          (((traceForm F E) x).restrictScalars A) := span_le.mpr (fun z hz => tested z hz)
      exact le hd
    apply isIntegral_of_smul_mem_submodule D (fun h => one_ne_zero (show (1:E) ∈ (⊥ : Submodule A E) from h ▸ oneD))
      ⟨probes,gen⟩ x
    intro d hd s hs
    have ds : d*s ∈ D := by
      intro t ht
      simpa only [traceForm_apply,mul_assoc] using hd (s*t) (IsIntegral.mul hs ht)
    simpa only [smul_eq_mul,traceForm_apply,mul_assoc] using all (d*s) ds
end Lower6960.ChartTraceTests
end
end Merged_R6960ChartTraceTests
section Merged_R6960MonicChartProbes
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MonicChartProbes
noncomputable section
open Polynomial
open K1_14 (L)
open MonicChart (ChartField Scalar)
open PlaneConstants (Plane)
open ChartSections (Chart)
open MonicFourChartDescent (baseChart chartCoordinate constants scalarCoordinate)
open RetainedCompression (Curve ordinate view)
open scoped Polynomial Lower6960.MonicChart
open Lower6960.MonicChart (root_finrank)
private def generators (s : Chart) : Set ChartField :=
  Set.range constants ∪ {chartCoordinate s.1 RatFunc.X, chartCoordinate s.2 scalarCoordinate}
private abbrev scalarX : Scalar := algebraMap (Polynomial L) Scalar (Polynomial.X (R:=L))
private abbrev scalarConstants : L →+* Scalar := (algebraMap (Polynomial L) Scalar).comp Polynomial.C
private def scalarEval (inverse : Bool) : (Polynomial L) →+* Scalar :=
  Polynomial.eval₂RingHom scalarConstants (if inverse then scalarX⁻¹ else scalarX)
private def abscissaEval (inverse : Bool) : (Polynomial Scalar) →+* ChartField :=
  Polynomial.eval₂RingHom RatFunc.C (chartCoordinate inverse RatFunc.X)
def planeMap (s : Chart) : Plane L →+* ChartField :=
  (abscissaEval s.1).comp (Polynomial.mapRingHom (scalarEval s.2))
private theorem scalarEval_finite : scalarEval false = algebraMap (Polynomial L) Scalar := by
  apply Polynomial.ringHom_ext
  · intro c
    exact eval₂_C _ _
  · exact eval₂_X _ _
private theorem abscissaEval_finite : abscissaEval false = algebraMap (Polynomial Scalar) ChartField := by
  apply Polynomial.ringHom_ext
  · intro c
    exact (eval₂_C _ _).trans (RatFunc.algebraMap_C c).symm
  · exact (eval₂_X _ _).trans RatFunc.algebraMap_X.symm
private theorem scalarEval_injective (s : Bool) : Function.Injective (scalarEval s) := by
  let : Algebra L Scalar := scalarConstants.toAlgebra
  have trans : Transcendental L scalarX := transcendental_iff_injective.mpr (by
    change Function.Injective (scalarEval false)
    rw [scalarEval_finite]
    exact IsFractionRing.injective (Polynomial L) Scalar)
  cases s with
  | false => exact transcendental_iff_injective.mp trans
  | true =>
    have inv : Transcendental L (scalarX⁻¹) := by
      simpa only [Transcendental,IsAlgebraic.inv_iff] using trans
    exact transcendental_iff_injective.mp inv
private theorem abscissaEval_injective (s : Bool) : Function.Injective (abscissaEval s) := by
  cases s with
  | false => rw [abscissaEval_finite]; exact IsFractionRing.injective _ _
  | true => exact MonicChart.atInfinity_injective (K:=Scalar)
theorem planeMap_injective (s : Chart) : Function.Injective (planeMap s) :=
  (abscissaEval_injective s.1).comp (Polynomial.map_injective _ (scalarEval_injective s.2))
theorem planeMap_finite : planeMap (false,false) = algebraMap (Plane L) ChartField := by
  rw [planeMap,abscissaEval_finite,scalarEval_finite]
  rfl
@[simp] theorem planeMap_constants (s : Chart) (c : L) : planeMap s (C (C c)) = constants c := by
  change abscissaEval s.1 (Polynomial.map (scalarEval s.2) (C (C c))) = _
  rw [Polynomial.map_C]
  exact (eval₂_C _ _).trans (congrArg RatFunc.C (eval₂_C _ _))
@[simp] theorem planeMap_abscissa (s : Chart) :
    planeMap s (Polynomial.X (R:=(Polynomial L))) = chartCoordinate s.1 RatFunc.X := by
  change abscissaEval s.1 (Polynomial.map (scalarEval s.2) (Polynomial.X (R:=(Polynomial L)))) = _
  rw [Polynomial.map_X]
  exact eval₂_X _ _
@[simp] theorem planeMap_scalar (s : Chart) :
    planeMap s (C (Polynomial.X (R:=L))) = chartCoordinate s.2 scalarCoordinate := by
  change abscissaEval s.1 (Polynomial.map (scalarEval s.2) (C (Polynomial.X (R:=L)))) = _
  rw [Polynomial.map_C]
  refine (eval₂_C _ _).trans ((congrArg RatFunc.C (eval₂_X _ _)).trans ?_)
  cases s.2 <;> simp [chartCoordinate,scalarCoordinate,map_inv₀]
private theorem image_polynomial {R F : Type*} [CommRing R] [CommRing F]
    (j : (Polynomial R) →+* F) (S : Subring F) (coeffs : ∀ c,j (C c)∈S)
    (var : j (Polynomial.X (R:=R))∈S) (q : (Polynomial R)) : j q∈S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => exact map_add j p q ▸ S.add_mem hp hq
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact S.mul_mem (coeffs c) (S.pow_mem var n)
theorem planeMap_range (s : Chart) : (planeMap s).range = baseChart s := by
  apply le_antisymm
  · rintro _ ⟨q,rfl⟩
    have xmem : chartCoordinate s.1 RatFunc.X ∈ baseChart s :=
      Subring.subset_closure (Or.inr (by simp))
    have zmem : chartCoordinate s.2 scalarCoordinate ∈ baseChart s :=
      Subring.subset_closure (Or.inr (by simp))
    apply image_polynomial (planeMap s) (baseChart s) _ (planeMap_abscissa s ▸ xmem) q
    intro a
    apply image_polynomial ((planeMap s).comp C) (baseChart s) _ _ a
    · intro c
      change planeMap s (C (C c)) ∈ baseChart s
      rw [planeMap_constants]
      exact Subring.subset_closure (Or.inl ⟨c,rfl⟩)
    · change planeMap s (C (Polynomial.X (R:=L))) ∈ baseChart s
      rwa [planeMap_scalar]
  · apply Subring.closure_le.mpr
    intro x hx
    simp only [Set.mem_union,Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with ⟨c,rfl⟩ | rfl | rfl
    · exact ⟨C (C c),planeMap_constants s c⟩
    · exact ⟨Polynomial.X,planeMap_abscissa s⟩
    · exact ⟨C Polynomial.X,planeMap_scalar s⟩
def planeEquiv (s : Chart) : Plane L ≃+* baseChart s :=
  (RingEquiv.ofBijective (planeMap s).rangeRestrict
    ⟨fun _ _ eq=>planeMap_injective s (congrArg Subtype.val eq),
      (planeMap s).rangeRestrict_surjective⟩).trans (RingEquiv.subringCongr (planeMap_range s))
scoped instance chartNoetherian (s : Chart) : IsNoetherianRing (baseChart s) :=
  isNoetherianRing_of_ringEquiv (Plane L) (planeEquiv s)
scoped instance chartIntegrallyClosed (s : Chart) : IsIntegrallyClosed (baseChart s) :=
  IsIntegrallyClosed.of_equiv (planeEquiv s)
private theorem unreciprocate (s : Bool) (x : ChartField) (T : Subfield ChartField)
    (h : chartCoordinate s x ∈ T) : x ∈ T := by
  cases s with
  | false => exact h
  | true => simpa only [chartCoordinate,ite_true,inv_inv] using T.inv_mem h
scoped instance chartFractionRing (s : Chart) : IsFractionRing (baseChart s) ChartField := by
  have : FaithfulSMul (baseChart s) ChartField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  let : IsFractionRing (Plane L) ChartField := MonicChart.plane_fractionRing
  let T := Subfield.closure (generators s)
  have hx : RatFunc.X ∈ T := unreciprocate s.1 _ T (Subfield.subset_closure (Or.inr (by simp)))
  have hz : scalarCoordinate ∈ T := unreciprocate s.2 _ T (Subfield.subset_closure (Or.inr (by simp)))
  have hc (c : L) : constants c ∈ T := Subfield.subset_closure (Or.inl ⟨c,rfl⟩)
  have finite : baseChart (false,false) ≤ T.toSubring := by
    apply Subring.closure_le.mpr
    intro q hq
    simp only [Set.mem_union,Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with ⟨c,rfl⟩ | rfl | rfl
    · exact hc c
    · exact hx
    · exact hz
  have image (q : Plane L) : algebraMap (Plane L) ChartField q ∈ T := by
    apply finite
    rw [←planeMap_range,planeMap_finite]
    exact ⟨q,rfl⟩
  apply IsFractionRing.of_field
  intro q
  obtain ⟨a,b,_,eq⟩ := IsFractionRing.div_surjective (Plane L) q
  have full : q∈T := eq ▸ T.div_mem (image a) (image b)
  obtain ⟨x,hx',y,hy',ratio⟩ := Subfield.mem_closure_iff.mp full
  exact ⟨⟨x,hx'⟩,⟨y,hy'⟩,ratio.symm⟩
variable {E : Type*} [Field E] [Algebra ChartField E]
end
end Lower6960.MonicChartProbes
end Merged_R6960MonicChartProbes
section Merged_R6960MarkedScalarAxis
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar Infinity)
open MonicFourChartDescent (scalarCoordinate constants baseChart chartCoordinate)
open MonicChartProbes (planeMap)
open Polynomial
open scoped Polynomial Lower6960.MonicChart
open Lower6960.MonicChartProbes (planeMap_finite)
def swapBase : ChartField≃+*ChartField :=
  letI := MonicChart.plane_fractionRing
  IsFractionRing.ringEquivOfRingEquiv (K:=ChartField) (L:=ChartField) (Bivariate.swap (R:=L)).toRingEquiv
theorem swap_plane (p:PlaneConstants.Plane L) :
    swapBase (planeMap (false,false) p)=planeMap (false,false) (Bivariate.swap p) := by
  letI:=MonicChart.plane_fractionRing
  rw [Lower6960.MonicChartProbes.planeMap_finite]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem swap_x : swapBase RatFunc.X=scalarCoordinate := by
  simpa only [Bivariate.swap_Y,MonicChartProbes.planeMap_abscissa,MonicChartProbes.planeMap_scalar,chartCoordinate,ite_false,
    Bool.false_eq_true] using swap_plane Polynomial.X
theorem swap_z : swapBase scalarCoordinate=RatFunc.X := by
  simpa only [Bivariate.swap_X,MonicChartProbes.planeMap_abscissa,MonicChartProbes.planeMap_scalar,chartCoordinate,ite_false,
    Bool.false_eq_true] using swap_plane (C Polynomial.X)
theorem swap_constant (c:L) : swapBase (constants c)=constants c := by
  simpa only [Bivariate.swap_C_C,MonicChartProbes.planeMap_constants] using swap_plane (C (C c))
def inner : L→+*Scalar := (algebraMap (Polynomial L) Scalar).comp C
def rowBase (c:L) : ChartField≃+*ChartField := (translateField ChartField (inner c)).trans swapBase
private theorem translate_const (c:L) (r:Scalar) : translateField ChartField (inner c) (RatFunc.C r)=RatFunc.C r := by
  rw [←RatFunc.algebraMap_C,translate_polynomial,taylor_C]
theorem row_abscissa (c:L) : rowBase c RatFunc.X=scalarCoordinate+constants c := by
  change swapBase (translateField ChartField (inner c) RatFunc.X)=_
  rw [←RatFunc.algebraMap_X,translate_polynomial,taylor_X,map_add,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_add,swap_x]
  exact congrArg (scalarCoordinate+·) (swap_constant c)
theorem row_parameter (c:L) : rowBase c scalarCoordinate=RatFunc.X := by
  change swapBase (translateField ChartField (inner c)
    (RatFunc.C (algebraMap (Polynomial L) Scalar (Polynomial.X (R:=L)))))=_
  rw [translate_const]; exact swap_z
theorem row_constant (c a:L) : rowBase c (constants a)=constants a := by
  change swapBase (translateField ChartField (inner c)
    (RatFunc.C ((algebraMap (Polynomial L) Scalar).comp C a)))=_
  rw [translate_const]; exact swap_constant a
theorem finite_base (c:L) {a:ChartField} (h:a∈baseChart (false,false)) :
    rowBase c a ∈ (algebraMap (Polynomial Scalar) ChartField).range := by
  have le : baseChart (false,false)≤(algebraMap (Polynomial Scalar) ChartField).range.comap (rowBase c).toRingHom := by
    apply Subring.closure_le.mpr
    rintro _ (⟨r,rfl⟩ | eq | eq)
    · exact ⟨C (inner r),(RatFunc.algebraMap_C _).trans (row_constant c r).symm⟩
    · change _=chartCoordinate false RatFunc.X at eq;subst_vars
      refine ⟨C ((algebraMap (Polynomial L) Scalar) Polynomial.X+inner c),?_⟩
      rw [RatFunc.algebraMap_C,map_add]
      exact (row_abscissa c).symm
    · change _=chartCoordinate false scalarCoordinate at eq;subst_vars
      exact ⟨Polynomial.X,RatFunc.algebraMap_X.trans (row_parameter c).symm⟩
  exact le h
theorem infinity_base (c:L) [DecidableEq ChartField] {a:ChartField} (h:a∈baseChart (false,true)) :
    rowBase c a ∈ (algebraMap (Infinity Scalar) ChartField).range := by
  have le : baseChart (false,true)≤(algebraMap (Infinity Scalar) ChartField).range.comap (rowBase c).toRingHom := by
    apply Subring.closure_le.mpr
    rintro _ (⟨r,rfl⟩ | eq | eq)
    · exact ⟨MonicChart.inftyRingEval Scalar (C (inner r)),(aeval_C _ _).trans (row_constant c r).symm⟩
    · change _=chartCoordinate false RatFunc.X at eq;subst_vars
      refine ⟨MonicChart.inftyRingEval Scalar (C ((algebraMap (Polynomial L) Scalar) Polynomial.X+inner c)),?_⟩
      change MonicChart.AtInfinity Scalar (C _) = rowBase c RatFunc.X
      rw [show MonicChart.AtInfinity Scalar (C ((algebraMap (Polynomial L) Scalar) Polynomial.X+inner c))=
        RatFunc.C ((algebraMap (Polynomial L) Scalar) Polynomial.X+inner c) from aeval_C _ _,map_add,row_abscissa];rfl
    · change _=chartCoordinate true scalarCoordinate at eq;subst_vars
      refine ⟨MonicChart.inftyRingEval Scalar Polynomial.X,?_⟩
      change _=rowBase c scalarCoordinate⁻¹
      rw [map_inv₀,row_parameter];exact MonicChart.mapped_X_infty
  exact le h
theorem row_seed_polynomial (c:L) (p:(Polynomial L)) :
    rowBase c (RatFunc.C (algebraMap (Polynomial L) Scalar p))=
      algebraMap (Polynomial Scalar) ChartField (p.map inner) := by
  let f: (Polynomial L)→+*ChartField := (rowBase c).toRingHom.comp (RatFunc.C.comp (algebraMap (Polynomial L) Scalar))
  let g: (Polynomial L)→+*ChartField := (algebraMap (Polynomial Scalar) ChartField).comp (Polynomial.mapRingHom inner)
  have eq : f=g := by
    apply Polynomial.ringHom_ext
    · intro a
      change rowBase c (constants a)=algebraMap (Polynomial Scalar) ChartField ((C a).map inner)
      rw [row_constant,Polynomial.map_C,RatFunc.algebraMap_C];rfl
    · change rowBase c scalarCoordinate=algebraMap (Polynomial Scalar) ChartField ((Polynomial.X:(Polynomial L)).map inner)
      rw [row_parameter,Polynomial.map_X,RatFunc.algebraMap_X]
  exact DFunLike.congr_fun eq p
theorem integral_section {E Ω A : Type*} [Field E] [Field Ω] [CommRing A]
    [Algebra ChartField E] [Algebra ChartField Ω] [Algebra A ChartField]
    [Algebra A Ω] [IsScalarTower A ChartField Ω] (c:L) (s:ChartSections.Chart)
    (emb:E→+*Ω) (on_base:∀v,emb (algebraMap ChartField E v)=algebraMap ChartField Ω (rowBase c v))
    (inj:Function.Injective (algebraMap A ChartField))
    (base:∀a∈baseChart s,rowBase c a∈(algebraMap A ChartField).range)
    {v:E} (iv:IsIntegral (baseChart s) v) : IsIntegral A (emb v) := by
  let m := ((rowBase c).toRingHom.comp (baseChart s).subtype)
  let j:=algebraMap A ChartField
  let e : A≃+*j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b eq=>inj (congrArg Subtype.val eq),j.rangeRestrict_surjective⟩
  let lift:baseChart s→+*A := e.symm.toRingHom.comp (m.codRestrict j.range (fun x=>base x x.property))
  have comm (a:baseChart s) : algebraMap A Ω (lift a)=emb (algebraMap (baseChart s) E a) := by
    rw [IsScalarTower.algebraMap_apply A ChartField Ω]
    change algebraMap ChartField Ω (j (lift a))=emb (algebraMap ChartField E (a:ChartField))
    rw [on_base]
    exact congrArg (algebraMap ChartField Ω) (congrArg Subtype.val (e.apply_symm_apply ⟨m a,base a a.property⟩))
  obtain ⟨p,mon,root⟩:=iv
  refine ⟨p.map lift,mon.map _,?_⟩
  have eq: (algebraMap A Ω).comp lift=emb.comp (algebraMap (baseChart s) E) := RingHom.ext comm
  rw [eval₂_map,eq,←Polynomial.hom_eval₂,root,map_zero]
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedScalarAxis
section Merged_R6960MarkedMatrixNorm
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open Module Matrix Algebra Polynomial Finset
open scoped Polynomial Matrix BigOperators
variable {k K E I J:Type} [Field k] [Field K] [DecidableEq (RatFunc K)] [Field E]
  [Algebra (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
  [Algebra (Polynomial K) E] [IsScalarTower (Polynomial K) (RatFunc K) E]
  [Algebra (SheetNorm.Infinity K) E] [IsScalarTower (SheetNorm.Infinity K) (RatFunc K) E]
  [Fintype I] [DecidableEq I] [Fintype J]
local notation "ι" => algebraMap (RatFunc K) E
local notation "basePoly" => algebraMap (Polynomial K) (RatFunc K)
def polePolynomial (T:Finset K) : (Polynomial K) := ∏ z∈T,(Polynomial.X-C z)
theorem polePolynomial_monic (T:Finset K) : (polePolynomial T).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun z _=>monic_X_sub_C z)
theorem polePolynomial_degree (T:Finset K) : (polePolynomial T).natDegree=T.card := by
  rw [polePolynomial,Polynomial.natDegree_prod _ _ (fun z _=>X_sub_C_ne_zero z)]
  simp
theorem leading_unit (P:(Polynomial K)) (nz:P≠0) :
    let u:=basePoly P/(RatFunc.X^P.natDegree)
    u∈SheetNorm.Infinity K ∧ u⁻¹∈SheetNorm.Infinity K := by
  let u:=basePoly P/(RatFunc.X^P.natDegree)
  have val : RatFunc.inftyValuation K u=1 := by
    change RatFunc.inftyValuation K (basePoly P/(RatFunc.X^P.natDegree))=1
    rw [map_div₀,←zpow_natCast,RatFunc.inftyValuation.X_zpow]
    change RatFunc.inftyValuationDef K (basePoly P)/_=_
    rw [RatFunc.inftyValuation.polynomial _ nz,div_self (by simp)]
  exact ⟨show RatFunc.inftyValuation K u≤1 from val.le,
    show RatFunc.inftyValuation K u⁻¹≤1 from by rw [map_inv₀,val,inv_one]⟩
theorem integral_infty {u:RatFunc K} (h:u∈SheetNorm.Infinity K) :
    IsIntegral (SheetNorm.Infinity K) (ι u:E) := by
  have e := isIntegral_algebraMap (A:=E) (x:=(⟨u,h⟩:SheetNorm.Infinity K))
  rw [IsScalarTower.algebraMap_apply (SheetNorm.Infinity K) (RatFunc K) E] at e
  exact e
theorem count_from_original_columns [IsGalois (RatFunc K) E] (inK:k→+*K) (labels:Finset K)
    (Q:Matrix I J (Polynomial k)) (T:Matrix J I (Polynomial k)) (pick:I↪J) (pnonzero:(Q.submatrix _root_.id pick).det≠0)
    (A:Matrix I J E) (B:Matrix I I E) (det:B.det≠0)
    (repr : A=B*Q.map ((algebraMap (Polynomial K) E).comp (Polynomial.mapRingHom inK)))
    (generated : B=A*T.map ((algebraMap (Polynomial K) E).comp (Polynomial.mapRingHom inK)))
    (finite:∀i j,IsIntegral (Polynomial K) (algebraMap (Polynomial K) E (polePolynomial labels)*A i j))
    (infty:∀i j,IsIntegral (SheetNorm.Infinity K) (A i j))
    (e:ℕ) (ep:0<e)
    (O:K→Type) [∀z,CommRing (O z)] [∀z,IsDomain (O z)] [∀z,IsLocalRing (O z)]
    (φ:∀z,(Polynomial K)→+*O z) (incl:∀z,O z→+*E) (inj:∀z,Function.Injective (incl z))
    (base:∀z,(incl z).comp (φ z)=(algebraMap (RatFunc K) E).comp basePoly)
    (π:∀z,O z) (place:∀z∈labels,π z≠0 ∧ IsLocalRing.residue _ (π z)=0 ∧ φ z (Polynomial.X-C z)=π z)
    (localA:∀z,SheetNorm.Aut K E→Matrix I J (O z)) (rows:K→SheetNorm.Aut K E→Finset I)
    (realize:∀z∈labels,∀g i j,incl z (localA z g i j)=g (algebraMap (Polynomial K) E (polePolynomial labels)*A i j))
    (off:∀z∈labels,∀g,∀i∈rows z g,∀j,π z∣localA z g i j)
    (freq:∀z∈labels,e*(∑g:SheetNorm.Aut K E,(rows z g).card)=
      Fintype.card (SheetNorm.Aut K E)*((e-1)*Fintype.card I)) :
    e*(Q.submatrix _root_.id pick).det.natDegree≤labels.card*Fintype.card I := by
  classical
  let D:=polePolynomial labels
  let q:=(Q.submatrix _root_.id pick).det
  let P:=q.map inK
  let d:=q.natDegree
  let r:=Fintype.card I
  let j:=algebraMap (Polynomial K) E
  let inc:=j.comp (Polynomial.mapRingHom inK)
  let H:Matrix I I E:=j D • B
  have dn:D≠0 := (polePolynomial_monic labels).ne_zero
  have ji : Function.Injective j := by
    rw [show j=(algebraMap (RatFunc K) E).comp basePoly from IsScalarTower.algebraMap_eq (Polynomial K) (RatFunc K) E]
    exact (algebraMap (RatFunc K) E).injective.comp (IsFractionRing.injective _ _)
  have hn:H.det≠0 := by
    rw [show H.det=(j D)^r*B.det from Matrix.det_smul ..]
    exact mul_ne_zero (pow_ne_zero _ (ji.ne_iff.mpr dn |> fun p=>by simpa using p)) det
  have fe:IsIntegral (Polynomial K) H.det := by
    apply IsIntegral.det
    intro u v
    change IsIntegral _ (j D*B u v)
    rw [generated,Matrix.mul_apply,Finset.mul_sum]
    apply IsIntegral.sum;intro l _
    rw [←mul_assoc]
    exact (finite u l).mul (isIntegral_algebraMap (A:=E) (x:=(T l v).map inK))
  have sub:(A.submatrix _root_.id pick).det=B.det*j P := by
    rw [repr,Matrix.submatrix_mul _ _ _root_.id _root_.id pick Function.bijective_id,Matrix.submatrix_id_id,Matrix.det_mul]
    exact congrArg (B.det*·) (RingHom.map_det inc (Q.submatrix _root_.id pick)).symm
  have pn:P≠0 := (Polynomial.map_ne_zero_iff inK.injective).mpr pnonzero
  have pd:P.natDegree=d := natDegree_map_eq_of_injective inK.injective q
  have normalized:=integral_infty (E:=E) (leading_unit (K:=K) P pn).2
  have weight:=integral_infty (E:=E) (leading_unit (K:=K) D dn).1
  have detInf:IsIntegral (SheetNorm.Infinity K) (A.submatrix _root_.id pick).det :=
    IsIntegral.det (fun u v=>infty u (pick v))
  have wz : IsIntegral (SheetNorm.Infinity K) ((ι RatFunc.X)^d*H.det/ι (RatFunc.X^(labels.card*r))) := by
    have ok:=((weight.pow r).mul normalized).mul detInf
    rw [sub] at ok
    rw [show H.det=(j D)^r*B.det from Matrix.det_smul ..]
    have J (p:(Polynomial K)) : ι (basePoly p)=j p := (IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) E _).symm
    rw [map_inv₀,map_div₀,map_div₀,J P,J D,map_pow,map_pow,pd,polePolynomial_degree] at ok
    have xeq:ι (RatFunc.X^(labels.card*r))=(ι RatFunc.X ^labels.card)^r := by rw [map_pow,pow_mul]
    rw [xeq]
    have hP:j P≠0 := (map_ne_zero_iff _ ji).mpr pn
    have hX:(ι RatFunc.X:E)≠0 := (map_ne_zero_iff _ (algebraMap (RatFunc K) E).injective).mpr RatFunc.X_ne_zero
    have alg {x y z b:E} (yx:x≠0) (nz:z≠0) (n r d:ℕ) :
        x^d*(y^r*b)/(x^n)^r=(y/x^n)^r*(z/x^d)⁻¹*(b*z) := by
      rw [div_pow,inv_div]; field_simp [yx,nz] <;> ring
    exact (alg hX hP labels.card r d).symm ▸ ok
  let localH (z:K) (g:SheetNorm.Aut K E):=localA z g * T.map ((φ z).comp (Polynomial.mapRingHom inK))
  apply conjugate_bound e d ep labels H hn fe wz O φ incl inj base π place localH rows _ _ freq
  · intro z hz g u v
    change incl z (∑l,localA z g u l*φ z ((T l v).map inK))=g (j D*B u v)
    rw [generated,Matrix.mul_apply,Finset.mul_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl; intro l _
    have coeff:=DFunLike.congr_fun (base z) ((T l v).map inK)
    change incl z (φ z ((T l v).map inK))=ι (basePoly ((T l v).map inK)) at coeff
    rw [map_mul,realize z hz g u l,coeff]
    change g (j D*A u l)*ι (basePoly ((T l v).map inK))=g (j D*(A u l*j ((T l v).map inK)))
    rw [←mul_assoc,map_mul g (j D*A u l)]
    exact congrArg (g (j D*A u l)*·) (by
      rw [show j ((T l v).map inK)=ι (basePoly ((T l v).map inK)) from IsScalarTower.algebraMap_apply _ _ _ _,g.commutes])
  · intro z hz g u hu v
    change π z∣∑l,localA z g u l*φ z ((T l v).map inK)
    exact Finset.dvd_sum (fun l _=>(off z hz g u hu l).trans (dvd_mul_right ..))
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedMatrixNorm
end Merged_R6960MarkedMatrixNorm
section Merged_R6960ChartGlobalTests
section Merged_R6960ChartOverlapTests
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.ChartOverlapTests
open MonicFourChartDescent MonicChart ChartSections Polynomial Algebra Submodule
open K1_14 (L)
def boundary (s t : Chart) : ChartField :=
  (if s.1=t.1 then 1 else chartCoordinate s.1 RatFunc.X) *
  (if s.2=t.2 then 1 else chartCoordinate s.2 scalarCoordinate)
theorem scalar_ne : scalarCoordinate≠0 := by
  exact (map_ne_zero_iff _ RatFunc.C_injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) Scalar)).mpr X_ne_zero)
private theorem xmem (s : Chart) : chartCoordinate s.1 RatFunc.X∈baseChart s :=
  Subring.subset_closure (Or.inr (Or.inl rfl))
private theorem zmem (s : Chart) : chartCoordinate s.2 scalarCoordinate∈baseChart s :=
  Subring.subset_closure (Or.inr (Or.inr rfl))
theorem boundary_mem (s t : Chart) : boundary s t∈baseChart s := by
  apply (baseChart s).mul_mem
  · split <;> first | exact (baseChart s).one_mem | exact xmem s
  · split <;> first | exact (baseChart s).one_mem | exact zmem s
private theorem changed_product (s t : Bool) (x : ChartField) (hn : x≠0) (ne : s≠t) :
    chartCoordinate s x * chartCoordinate t x=1 := by
  cases s <;> cases t <;> simp_all [chartCoordinate]
theorem boundaries_cancel (s t : Chart) : boundary s t * boundary t s=1 := by
  unfold boundary
  rw [mul_mul_mul_comm]
  by_cases x : s.1=t.1 <;> by_cases z : s.2=t.2 <;>
    simp [x,z,eq_comm (a:=t.1) (b:=s.1),eq_comm (a:=t.2) (b:=s.2),
      changed_product s.1 t.1 _ RatFunc.X_ne_zero,changed_product s.2 t.2 _ scalar_ne]
section
variable {F : Type*} [Field F]
def cleared (A : Subring F) (g : A) : Subring F where
  carrier := {x | ∃ n : ℕ, (g:F)^n*x ∈ A}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  neg_mem' := by rintro _ ⟨n,h⟩; exact ⟨n,by simpa using A.neg_mem h⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨m+n,?_⟩
    rw [mul_add,pow_add,mul_assoc, mul_comm ((g:F)^m) ((g:F)^n),mul_assoc]
    exact A.add_mem (A.mul_mem (A.pow_mem g.property _) hn) (A.mul_mem (A.pow_mem g.property _) hm)
  mul_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m,by simpa only [pow_add,mul_mul_mul_comm ((g:F)^n) x] using A.mul_mem hn hm⟩
theorem into_cleared (A : Subring F) (g : A) : A ≤ cleared A g :=
  fun x hx => ⟨0, by simpa using hx⟩
theorem localize_integral {E : Type*} [Field E] [Algebra F E]
    (A B : Subring F) (g : A) (ne : (g:F)≠0) (cover : B≤cleared A g)
    (x : E) (h : IsIntegral B x) :
    ∃ n : ℕ, IsIntegral A ((algebraMap F E (g:F))^n * x) := by
  let C:=cleared A g
  let : Algebra A C := (Subring.inclusion (into_cleared A g)).toAlgebra
  let : Algebra B C := (Subring.inclusion cover).toAlgebra
  let : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq fun _=>rfl
  let : IsScalarTower B C E := IsScalarTower.of_algebraMap_eq fun _=>rfl
  let : IsLocalization.Away g C := IsLocalization.Away.mk g (by
    let inv : C:=⟨(g:F)⁻¹,1,by simp [ne]⟩
    exact ⟨⟨algebraMap A C g,inv,Subtype.ext (mul_inv_cancel₀ ne),Subtype.ext (inv_mul_cancel₀ ne)⟩,rfl⟩)
    (by intro z; obtain ⟨n,hn⟩:=z.property; exact ⟨n,⟨_,hn⟩,Subtype.ext (mul_comm ..)⟩)
    (by intro v w eq; exact ⟨0,by simpa using (show v=w from Subtype.ext (congrArg (fun z:C=>(z:F)) eq))⟩)
  obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers g) x
    (show IsIntegral C x from h.tower_top)
  obtain ⟨n,eq⟩ := m.property
  rw [Submonoid.smul_def,Algebra.smul_def,←eq,map_pow] at hm
  exact ⟨n,hm⟩
end
theorem chart_cover (s t : Chart) :
    baseChart t ≤ cleared (baseChart s) ⟨boundary s t,boundary_mem s t⟩ := by
  apply Subring.closure_le.mpr
  intro v hv
  rcases hv with ⟨c,rfl⟩ | (eq|eq)
  · exact into_cleared _ _ (Subring.subset_closure (Or.inl ⟨c,rfl⟩))
  · change v=chartCoordinate t.1 RatFunc.X at eq
    subst v
    by_cases h:s.1=t.1
    · rw [←h]; exact into_cleared _ _ (xmem s)
    · refine ⟨1,?_⟩
      change boundary s t^1*chartCoordinate t.1 RatFunc.X ∈ baseChart s
      simp only [pow_one,boundary,h,reduceIte]
      rw [mul_right_comm,changed_product _ _ _ RatFunc.X_ne_zero h,one_mul]
      split <;> first | exact (baseChart s).one_mem | exact zmem s
  · change v=chartCoordinate t.2 scalarCoordinate at eq
    subst v
    by_cases h:s.2=t.2
    · rw [←h]; exact into_cleared _ _ (zmem s)
    · refine ⟨1,?_⟩
      change boundary s t^1*chartCoordinate t.2 scalarCoordinate ∈ baseChart s
      simp only [pow_one,boundary,h,reduceIte]
      rw [mul_assoc,changed_product _ _ _ scalar_ne h,mul_one]
      split <;> first | exact (baseChart s).one_mem | exact xmem s
variable {E : Type*} [Field E] [Algebra ChartField E]
theorem uniform_transfer (s t : Chart)
    [Module.Finite (baseChart t) (integralClosure (baseChart t) E)]
    (test : E →ₗ[ChartField] ChartField)
    (regular : ∀ x : E, IsIntegral (baseChart s) x → test x ∈ baseChart s) :
    ∃ N : ℕ, ∀ x : E, IsIntegral (baseChart t) x → boundary t s^N*test x ∈ baseChart t := by
  classical
  let A:=baseChart t
  let B:=integralClosure A E
  let g:=boundary t s
  let h:=boundary s t
  have gh : g*h=1 := boundaries_cancel t s
  have hn : h≠0 := by intro z; simp [z] at gh
  have single (x : B) : ∃ n : ℕ, g^n*test x ∈ A := by
    obtain ⟨n,good⟩ := localize_integral (baseChart s) A ⟨h,boundary_mem s t⟩ hn
      (chart_cover s t) x.val x.property
    have eq : test ((algebraMap ChartField E h)^n*x.val)=h^n*test x := by
      rw [←map_pow,←Algebra.smul_def,map_smul,smul_eq_mul]
    obtain ⟨m,hm⟩ := chart_cover t s (eq ▸ regular _ good)
    change g^m*(h^n*test x) ∈ A at hm
    have ident : g^n*(g^m*(h^n*test x))=g^m*test x := by
      calc _ = (g*h)^n*(g^m*test x) := by rw [mul_pow]; ring
           _ = _ := by rw [gh,one_pow,one_mul]
    exact ⟨m,ident ▸ A.mul_mem (A.pow_mem (boundary_mem t s) n) hm⟩
  obtain ⟨G,spans⟩ := (inferInstance : Module.Finite A B).1
  choose order fits using single
  let N:=G.sup order
  refine ⟨N,fun x hx => ?_⟩
  let testMap : B →ₗ[A] ChartField :=
    (test.restrictScalars A).comp B.val.toLinearMap
  have covers (y : B) : g^N*test y ∈ A := by
    have hy : y∈span A (G:Set B) := spans ▸ mem_top
    induction hy using Submodule.span_induction with
    | mem u hu =>
      have le : order u≤N := Finset.le_sup (f:=order) hu
      rw [←Nat.sub_add_cancel le,pow_add,mul_assoc]
      exact A.mul_mem (A.pow_mem (boundary_mem t s) _) (fits u)
    | zero => simp
    | add u v _ _ su sv =>
      change g^N*test (u.val+v.val) ∈ A
      rw [map_add,mul_add]; exact A.add_mem su sv
    | smul c u _ su =>
      change g^N*testMap (c • u) ∈ A
      rw [map_smul]
      change g^N*((c:ChartField)*test u) ∈ A
      rw [mul_left_comm]; exact A.mul_mem c.property su
  exact covers ⟨x,hx⟩
end Lower6960.ChartOverlapTests
end
end Merged_R6960ChartOverlapTests
section Merged_R6960ChartGlobalTests
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.ChartGlobalTests
open MonicChart MonicFourChartDescent ChartSections ChartOverlapTests Algebra
open scoped Lower6960.MonicChartProbes
open Polynomial
open K1_14 (L)
open RetainedCompression (Curve ordinate view)
theorem frame_ne (a b : ℕ) (s : Chart) : frame a b s≠0 := by
  rcases s with ⟨i,j⟩
  cases i <;> cases j <;> simp [frame,RatFunc.X_ne_zero,scalar_ne]
theorem frame_ratio (D : ℕ) (t s : Chart) :
    frame D D s / frame D D t=boundary t s^D := by
  rcases s with ⟨i,j⟩
  rcases t with ⟨v,w⟩
  cases i <;> cases j <;> cases v <;> cases w <;>
    simp [frame,boundary,chartCoordinate,mul_pow,div_eq_mul_inv,mul_inv_rev,
      RatFunc.X_ne_zero,scalar_ne] <;> field_simp [RatFunc.X_ne_zero,scalar_ne]
variable {E : Type*} [Field E] [Algebra ChartField E]
theorem overlap_test (s t : Chart) (test : E →ₗ[ChartField] ChartField)
    (regular : ∀ x : E, IsIntegral (baseChart s) x → test x ∈ baseChart s) (x : E)
    (hx : IsIntegral (cleared (baseChart s) ⟨_,boundary_mem s t⟩) x) :
    test x∈cleared (baseChart s) ⟨_,boundary_mem s t⟩ := by
  have ne : boundary s t≠0 := by intro z; have h:=boundaries_cancel s t; simp [z] at h
  obtain ⟨n,good⟩ := localize_integral (baseChart s) _ ⟨_,boundary_mem s t⟩ ne le_rfl x hx
  refine ⟨n,?_⟩
  have val:=regular _ good
  rwa [←map_pow,←Algebra.smul_def,map_smul,smul_eq_mul] at val
end Lower6960.ChartGlobalTests
end
end Merged_R6960ChartGlobalTests
end Merged_R6960ChartGlobalTests
end
end GroupLegacyPart227

section GroupLegacyPart228
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960ChartImage
noncomputable section
namespace Lower6960.ChartImage
open Polynomial MonicChart
open scoped Polynomial BigOperators
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq (RatFunc K)]
theorem eventually_in_subspace (V : Submodule (RatFunc K) (J → RatFunc K)) :
    ∃ H : ℕ, ∀ a : ℕ, H<a → ∀ c v w : J → RatFunc K, v∈V → w∈V →
      (∀ j, c j-v j ∈ (algebraMap (Polynomial K) (RatFunc K)).range) →
      (∀ j, RatFunc.X^a*(c j-w j) ∈ (Infinity K)) → c∈V := by
  classical
  obtain ⟨Q,compl⟩ := V.exists_isCompl
  let P := Q.projection V compl.symm
  let M := LinearMap.toMatrix' P
  let ι := algebraMap (Polynomial K) (RatFunc K)
  obtain ⟨d,clear⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial K)) (fun x : J×J => M x.1 x.2)
  choose pol value using clear
  have entry (i j : J) : ι (pol (i,j))=ι (d:(Polynomial K))*M i j := by
    simpa only [Algebra.smul_def] using value (i,j)
  let H:=Finset.univ.sup (fun p : J×J => (pol p).natDegree)
  refine ⟨H,fun a ha c v w hv hw finite infinity => ?_⟩
  have equation (i : J) (u : J → RatFunc K) :
      ι (d:(Polynomial K))*P u i=∑ j,ι (pol (i,j))*u j := by
    rw [←LinearMap.toMatrix'_mulVec P u]
    change _*(∑ j,M i j*u j) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [entry,mul_assoc])
  have residual (i : J) (l : J→RatFunc K) (hl : l∈V) :
      ι (d:(Polynomial K))*P c i=∑ j,ι (pol (i,j))*(c j-l j) := by
    have pl : P l=0 := Q.projection_apply_of_mem_right compl.symm hl
    simpa only [map_sub,pl,sub_zero,Pi.sub_apply,Pi.zero_apply] using equation i (c-l)
  have projected : P c=0 := by
    funext i
    let q:=ι (d:(Polynomial K))*P c i
    have fin : q∈ι.range := by
      dsimp only [q]
      rw [residual i v hv]
      exact ι.range.sum_mem (fun j _ => ι.range.mul_mem ⟨_,rfl⟩ (finite j))
    have inf : RatFunc.X*q ∈ (Infinity K) := by
      change RatFunc.X*(ι (d:(Polynomial K))*P c i) ∈ (Infinity K)
      rw [residual i w hw,Finset.mul_sum]
      apply (Infinity K).sum_mem
      intro j _
      have bound : (pol (i,j)).natDegree ≤ a-1 :=
        (Finset.le_sup (f:=fun p:J×J=>(pol p).natDegree) (Finset.mem_univ (i,j))).trans
          (show H≤a-1 by omega)
      let r:=inftyRingEval K ((pol (i,j)).reflect (a-1))
      have form : (r:RatFunc K)=ι (pol (i,j))*RatFunc.X⁻¹^(a-1) :=
        reverse_atInfinity _ _ bound
      have eq : (r:RatFunc K)*(RatFunc.X^a*(c j-w j)) =
          RatFunc.X*(ι (pol (i,j))*(c j-w j)) := by
        have split : a-1+1=a := Nat.sub_add_cancel (by omega)
        have cancel : (RatFunc.X⁻¹ : RatFunc K)^(a-1)*RatFunc.X^a=RatFunc.X := by
          conv_lhs => rhs; rw [←split,pow_succ]
          rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ RatFunc.X_ne_zero,one_pow,one_mul]
        rw [form]
        linear_combination ι (pol (i,j))*(c j-w j)*cancel
      exact eq ▸ (Infinity K).toSubring.mul_mem r.property (infinity j)
    obtain ⟨p,pe⟩:=fin
    have integral : IsIntegral (Polynomial K) q := pe ▸ isIntegral_algebraMap
    have intInf : IsIntegral (Infinity K) (RatFunc.X*q) :=
      isIntegral_algebraMap (x:=(⟨_,inf⟩ : Infinity K))
    have zero : q=0 := DifferentialPoles.negative_twist q integral (by simpa using intInf)
    exact (mul_eq_zero.mp zero).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property))
  exact (Q.projection_apply_eq_zero_iff compl.symm).mp projected
end Lower6960.ChartImage
end
end ZMerged_R6960ChartImage
section ZMerged_R6960RetainedCrossingLift
section Merged_R6960RetainedLineRestriction
section Merged_R6960MonicChartLaurent
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MonicChartLaurent
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open PlaneConstants (Plane)
open MonicFourChartDescent (baseChart chartCoordinate constants scalarCoordinate)
open MonicChartProbes (planeMap planeMap_range planeMap_injective)
open ChartSections (Chart Exponent allowed fits overlap)
open scoped Polynomial BigOperators
scoped instance chartConstantsAlgebra : Algebra L ChartField := constants.toAlgebra
abbrev Coefficients := Exponent →₀ L
def monomial (m : Exponent) : ChartField := RatFunc.X^m.1 * scalarCoordinate^m.2
theorem monomial_add (m n : Exponent) : monomial (m+n)=monomial m*monomial n := by
  change RatFunc.X^(m.1+n.1) * scalarCoordinate^(m.2+n.2)=_
  rw [zpow_add₀ RatFunc.X_ne_zero,zpow_add₀ ChartOverlapTests.scalar_ne]
  unfold monomial
  ring
@[simp] theorem monomial_zero : monomial 0=1 := by simp [monomial]
theorem monomial_ne_zero (m : Exponent) : monomial m≠0 :=
  mul_ne_zero (zpow_ne_zero _ RatFunc.X_ne_zero) (zpow_ne_zero _ ChartOverlapTests.scalar_ne)
def eval : Coefficients →ₗ[L] ChartField := Finsupp.linearCombination L monomial
theorem eval_apply (q : Coefficients) : eval q=q.sum fun m c=>constants c*monomial m := by
  simp only [eval,Finsupp.linearCombination_apply,Algebra.smul_def]
  rfl
private def shift (m : Exponent) : Exponent ≃ Exponent where
  toFun n := n+m
  invFun n := n-m
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _
def translate (m : Exponent) : Coefficients ≃+ Coefficients := Finsupp.domCongr (shift m)
@[simp] theorem translate_apply (m n : Exponent) (q : Coefficients) : translate m q n=q (n-m) := rfl
theorem mem_support_translate (m n : Exponent) (q : Coefficients) :
    n∈(translate m q).support ↔ n-m∈q.support := by
  simp only [Finsupp.mem_support_iff,translate_apply]
theorem forall_support_translate_iff (m : Exponent) (q : Coefficients) (P : Exponent → Prop) :
    (∀ n∈(translate m q).support,P n) ↔ ∀ n∈q.support,P (n+m) := by
  constructor
  · intro h n hn
    apply h
    exact (mem_support_translate m (n+m) q).mpr (by simpa only [add_sub_cancel_right] using hn)
  · intro h n hn
    exact (sub_add_cancel n m) ▸ h (n-m) ((mem_support_translate m n q).mp hn)
theorem eval_translate (m : Exponent) (q : Coefficients) : eval (translate m q)=monomial m*eval q := by
  rw [eval_apply,eval_apply,translate,Finsupp.domCongr_apply,Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (fun _=>by rw [map_zero,zero_mul])
      (fun _ _ _=>by rw [map_add,add_mul])]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  change constants (q n)*monomial (n+m)=monomial m*(constants (q n)*monomial n)
  rw [monomial_add]
  ring
private def signedIndex (inverse : Bool) (n : ℕ) : ℤ := if inverse then -(n:ℤ) else n
private theorem signedIndex_injective (s : Bool) : Function.Injective (signedIndex s) := by
  intro a b eq
  cases s <;> simp [signedIndex] at eq <;> omega
private def chartExponent (s : Chart) : ℕ×ℕ ↪ Exponent where
  toFun n := (signedIndex s.1 n.1,signedIndex s.2 n.2)
  inj' := fun _ _ eq => Prod.ext (signedIndex_injective _ (congrArg Prod.fst eq))
    (signedIndex_injective _ (congrArg Prod.snd eq))
private theorem fits_iff_signed (s : Bool) (m : ℤ) : fits 0 s m ↔ ∃ n : ℕ,signedIndex s n=m := by
  cases s <;> simp only [fits,signedIndex,Nat.cast_zero,neg_zero,Bool.false_eq_true,ite_false,ite_true]
  · exact ⟨fun h=>⟨m.toNat,Int.toNat_of_nonneg h⟩,by rintro ⟨n,rfl⟩; omega⟩
  · exact ⟨fun h=>⟨(-m).toNat,by omega⟩,by rintro ⟨n,rfl⟩; omega⟩
private theorem allowed_iff_range (s : Chart) (m : Exponent) :
    allowed 0 0 s m ↔ m∈Set.range (chartExponent s) := by
  constructor
  · rintro ⟨hx,hz⟩
    obtain ⟨i,hi⟩ := (fits_iff_signed _ _).mp hx
    obtain ⟨j,hj⟩ := (fits_iff_signed _ _).mp hz
    exact ⟨(i,j),Prod.ext hi hj⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨(fits_iff_signed _ _).mpr ⟨i,rfl⟩,(fits_iff_signed _ _).mpr ⟨j,rfl⟩⟩
private theorem pow_signed (s : Bool) (x : ChartField) (n : ℕ) :
    x^signedIndex s n=(chartCoordinate s x)^n := by
  cases s <;> simp [signedIndex,chartCoordinate,zpow_neg,zpow_natCast,inv_pow]
private def toPlane (q : ℕ×ℕ →₀ L) : Plane L :=
  q.sum fun n c=>Polynomial.monomial n.1 (Polynomial.monomial n.2 c)
private theorem coeff_toPlane (q : ℕ×ℕ →₀ L) (i j : ℕ) : ((toPlane q).coeff i).coeff j=q (i,j) := by
  classical
  unfold toPlane Finsupp.sum
  rw [Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
  have summand (m : ℕ×ℕ) :
      (((Polynomial.monomial m.1 (Polynomial.monomial m.2 (q m)) : Plane L).coeff i).coeff j)=
        if m=(i,j) then q m else 0 := by
    rcases m with ⟨a,b⟩
    by_cases x : a=i <;> by_cases z : b=j <;> simp [Polynomial.coeff_monomial,x,z,Ne.symm]
  simp only [summand,Finset.sum_ite_eq']
  by_cases mem : (i,j)∈q.support
  · simp only [mem,ite_true]
  · simp only [mem,ite_false,Finsupp.notMem_support_iff.mp mem]
private theorem toPlane_injective : Function.Injective toPlane := by
  intro a b eq
  ext ⟨i,j⟩
  simpa only [coeff_toPlane] using congrArg (fun f : Plane L=>(f.coeff i).coeff j) eq
private theorem toPlane_surjective : Function.Surjective toPlane := by
  intro p
  let table : ℕ →₀ ℕ →₀ L := p.coeff.mapRange (fun q : (Polynomial L) => q.coeff) (by ext i; simp)
  refine ⟨table.uncurry,?_⟩
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro j
  rw [coeff_toPlane,Finsupp.uncurry_apply_pair]
  simp only [table,Finsupp.mapRange_apply]
private theorem eval_chartExponent (s : Chart) (a : ℕ×ℕ →₀ L) :
    eval (a.embDomain (chartExponent s))=planeMap s (toPlane a) := by
  rw [eval_apply,Finsupp.embDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (fun _=>by rw [map_zero,zero_mul])
      (fun _ _ _=>by rw [map_add,add_mul])]
  unfold toPlane Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,MonicChartProbes.planeMap_constants,
    MonicChartProbes.planeMap_abscissa,MonicChartProbes.planeMap_scalar]
  change constants (a (i,j))*(RatFunc.X^signedIndex s.1 i*scalarCoordinate^signedIndex s.2 j)=_
  rw [pow_signed,pow_signed]
  ring
private theorem in_quadrant {q : Coefficients} (s : Chart) (h : ∀ m∈q.support,allowed 0 0 s m) :
    ∃ a : ℕ×ℕ →₀ L, a.embDomain (chartExponent s)=q := by
  have range : (↑q.support : Set Exponent) ⊆ Set.range (chartExponent s) :=
    fun m hm=>(allowed_iff_range s m).mp (h m hm)
  exact ⟨_,Finsupp.embDomain_comapDomain range⟩
private def magnitude (q : Coefficients) : ℕ := q.support.sup fun m=>max m.1.natAbs m.2.natAbs
private theorem support_bounded (q : Coefficients) {m : Exponent} (hm : m∈q.support) :
    -(magnitude q:ℤ)≤m.1 ∧ m.1≤magnitude q ∧ -(magnitude q:ℤ)≤m.2 ∧ m.2≤magnitude q := by
  have sup : max m.1.natAbs m.2.natAbs≤magnitude q :=
    Finset.le_sup (f:=fun n : Exponent=>max n.1.natAbs n.2.natAbs) hm
  have a := (le_max_left m.1.natAbs m.2.natAbs).trans sup
  have b := (le_max_right m.1.natAbs m.2.natAbs).trans sup
  omega
theorem eval_injective : Function.Injective eval := by
  apply (injective_iff_map_eq_zero eval).mpr
  intro q zero
  let N := (magnitude q : ℤ)
  let m : Exponent := (N,N)
  have standard (n : Exponent) (hn : n∈(translate m q).support) : allowed 0 0 (false,false) n := by
    obtain ⟨loX,_,loZ,_⟩ := support_bounded q ((mem_support_translate m n q).mp hn)
    change 0≤n.1 ∧ 0≤n.2
    change -N≤n.1-N at loX
    change -N≤n.2-N at loZ
    omega
  obtain ⟨a,ha⟩ := in_quadrant (false,false) standard
  have eval_zero : eval (translate m q)=0 := by rw [eval_translate,zero,mul_zero]
  have plane_zero : toPlane a=0 :=
    (map_eq_zero_iff _ (planeMap_injective (false,false))).mp ((eval_chartExponent _ _).symm.trans (ha ▸ eval_zero))
  have az : a=0 := toPlane_injective (plane_zero.trans (by simp [toPlane]))
  apply (translate m).injective
  rw [←ha,az,Finsupp.embDomain_zero,map_zero]
theorem mem_baseChart_iff (s : Chart) (r : ChartField) : r∈baseChart s ↔
    ∃ q : Coefficients, eval q=r ∧ ∀ m∈q.support, allowed 0 0 s m := by
  constructor
  · intro h
    rw [←planeMap_range s] at h
    obtain ⟨P,hP⟩ := h
    obtain ⟨a,ha⟩ := toPlane_surjective P
    refine ⟨a.embDomain (chartExponent s),by rw [eval_chartExponent,ha,hP],?_⟩
    intro m hm
    rw [Finsupp.support_embDomain,Finset.mem_map] at hm
    obtain ⟨n,_,eq⟩ := hm
    exact (allowed_iff_range s m).mpr ⟨n,eq⟩
  · rintro ⟨q,rfl,hq⟩
    obtain ⟨a,rfl⟩ := in_quadrant s hq
    rw [eval_chartExponent,←planeMap_range s]
    exact ⟨_,rfl⟩
theorem eval_mem_baseChart_iff (s : Chart) (q : Coefficients) : eval q∈baseChart s ↔
    ∀ m∈q.support, allowed 0 0 s m := by
  rw [mem_baseChart_iff]
  exact ⟨fun ⟨p,h,hp⟩=>eval_injective h ▸ hp,fun h=>⟨q,rfl,h⟩⟩
abbrev overlapRing (s t : Chart) : Subring ChartField :=
  ChartOverlapTests.cleared (baseChart s) ⟨ChartOverlapTests.boundary s t,ChartOverlapTests.boundary_mem s t⟩
def clearingExponent (s t : Chart) (n : ℕ) : Exponent :=
  (if s.1=t.1 then 0 else signedIndex s.1 n,if s.2=t.2 then 0 else signedIndex s.2 n)
theorem monomial_clearingExponent (s t : Chart) (n : ℕ) :
    monomial (clearingExponent s t n)=(ChartOverlapTests.boundary s t)^n := by
  unfold monomial clearingExponent ChartOverlapTests.boundary
  rw [mul_pow]
  by_cases hx : s.1=t.1 <;> by_cases hz : s.2=t.2 <;>
    simp only [hx,hz,ite_true,ite_false,zpow_zero,one_pow,pow_signed]
theorem eval_clear (s t : Chart) (n : ℕ) (q : Coefficients) :
    eval (translate (clearingExponent s t n) q)=(ChartOverlapTests.boundary s t)^n*eval q := by
  rw [eval_translate,monomial_clearingExponent]
private theorem fits_after_clear (s t : Bool) {n : ℕ} {m : ℤ}
    (lo : -(n:ℤ)≤m) (hi : m≤n) (same : s=t → fits 0 s m) :
    fits 0 s (m+(if s=t then 0 else signedIndex s n)) := by
  by_cases h : s=t
  · simpa only [h,ite_true,add_zero] using same h
  · cases s <;> simp only [h,ite_false,fits,signedIndex,Nat.cast_zero,
      neg_zero,Bool.false_eq_true,ite_true] <;> omega
theorem support_overlap_iff_clear (s t : Chart) (q : Coefficients) :
    (∀ m∈q.support,overlap 0 0 s t m) ↔
      ∃ n : ℕ,∀ m∈(translate (clearingExponent s t n) q).support,allowed 0 0 s m := by
  constructor
  · intro h
    refine ⟨magnitude q,(forall_support_translate_iff _ _ _).mpr ?_⟩
    intro m hm
    obtain ⟨loX,hiX,loZ,hiZ⟩ := support_bounded q hm
    exact ⟨fits_after_clear s.1 t.1 loX hiX (h m hm).1,fits_after_clear s.2 t.2 loZ hiZ (h m hm).2⟩
  · rintro ⟨n,h⟩ m hm
    have yes := (forall_support_translate_iff (clearingExponent s t n) q (allowed 0 0 s)).mp h m hm
    refine ⟨fun hX=>?_,fun hZ=>?_⟩
    · have fst := yes.1
      change fits 0 s.1 (m.1+(if s.1=t.1 then 0 else signedIndex s.1 n)) at fst
      simpa only [hX,ite_true,add_zero] using fst
    · have snd := yes.2
      change fits 0 s.2 (m.2+(if s.2=t.2 then 0 else signedIndex s.2 n)) at snd
      simpa only [hZ,ite_true,add_zero] using snd
theorem eval_mem_overlap_iff (s t : Chart) (q : Coefficients) : eval q∈overlapRing s t ↔
    ∀ m∈q.support,overlap 0 0 s t m := by
  rw [support_overlap_iff_clear]
  change (∃ n : ℕ,(ChartOverlapTests.boundary s t)^n*eval q∈baseChart s) ↔ _
  simp only [←eval_clear,eval_mem_baseChart_iff]
theorem mem_overlap_iff (s t : Chart) (r : ChartField) : r∈overlapRing s t ↔
    ∃ q : Coefficients,eval q=r ∧ ∀ m∈q.support,overlap 0 0 s t m := by
  constructor
  · rintro ⟨n,h⟩
    change ChartOverlapTests.boundary s t ^ n*r∈baseChart s at h
    obtain ⟨q,hq,_⟩ := (mem_baseChart_iff s _).mp h
    let m := clearingExponent s t n
    have eq : eval (translate (-m) q)=r := by
      apply mul_left_cancel₀ (monomial_ne_zero m)
      rw [eval_translate,←mul_assoc,←monomial_add,add_neg_cancel,monomial_zero,one_mul,hq]
      rw [monomial_clearingExponent]
    exact ⟨_,eq,(eval_mem_overlap_iff s t _).mp (eq.symm ▸ (show r∈overlapRing s t from ⟨n,h⟩))⟩
  · rintro ⟨q,rfl,h⟩
    exact (eval_mem_overlap_iff s t q).mpr h
def frameExponent (a b : ℕ) (s : Chart) : Exponent :=
  (if s.1 then (a:ℤ) else 0,if s.2 then (b:ℤ) else 0)
theorem frame_eq_monomial (a b : ℕ) (s : Chart) :
    MonicFourChartDescent.frame a b s=monomial (frameExponent a b s) := by
  rcases s with ⟨s,t⟩
  cases s <;> cases t <;> simp [MonicFourChartDescent.frame,frameExponent,monomial]
private theorem fits_frame (d : ℕ) (s : Bool) (m : ℤ) :
    fits 0 s (m+(if s then (d:ℤ) else 0)) ↔ fits d s m := by
  cases s with
  | false => simp [fits]
  | true => simp [fits]; omega
theorem frame_eval_mem_baseChart_iff (a b : ℕ) (s : Chart) (q : Coefficients) :
    MonicFourChartDescent.frame a b s*eval q∈baseChart s ↔ ∀ m∈q.support,allowed a b s m := by
  rw [frame_eq_monomial,←eval_translate,eval_mem_baseChart_iff,forall_support_translate_iff]
  change (∀ m∈q.support, fits 0 s.1 (m.1+(if s.1 then (a:ℤ) else 0)) ∧
    fits 0 s.2 (m.2+(if s.2 then (b:ℤ) else 0))) ↔ _
  simp only [fits_frame,allowed]
theorem frame_eval_mem_overlap_iff (a b : ℕ) (s t : Chart) (q : Coefficients) :
    MonicFourChartDescent.frame a b s*eval q∈overlapRing s t ↔ ∀ m∈q.support,overlap a b s t m := by
  rw [frame_eq_monomial,←eval_translate,eval_mem_overlap_iff,forall_support_translate_iff]
  change (∀ m∈q.support, (s.1=t.1 → fits 0 s.1 (m.1+(if s.1 then (a:ℤ) else 0))) ∧
    (s.2=t.2 → fits 0 s.2 (m.2+(if s.2 then (b:ℤ) else 0)))) ↔ _
  simp only [fits_frame,overlap]
end
end Lower6960.MonicChartLaurent
end Merged_R6960MonicChartLaurent
section Merged_R6960MonicScalarCorrection
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MonicScalarCorrection
noncomputable section
open MonicChart (ChartField)
open MonicFourChartDescent (baseChart frame frame_scale constants)
open MonicChartLaurent
open ChartSections (Chart Exponent overlap allowed)
def Compatible {E : Type*} [Field E] [Algebra ChartField E]
    (a b : ℕ) (u : Chart → E) : Prop :=
  ∀ s t, IsIntegral (overlapRing s t) (algebraMap ChartField E (frame a b s)*(u s-u t))
def ScalarCompatible (a b : ℕ) (u : Chart → ChartField) : Prop :=
  ∀ s t, frame a b s*(u s-u t) ∈ overlapRing s t
theorem scalar_coefficients (a b : ℕ) (u : Chart → ChartField) (h : ScalarCompatible a b u)
    (anchor : Chart) : ∃ q : Chart → Coefficients,
      (∀ s,eval (q s)=u s-u anchor) ∧
      ∀ s t m,¬overlap a b s t m → q s m=q t m := by
  classical
  have exists_laurent (s : Chart) : ∃ q : Coefficients,eval q=u s-u anchor := by
    obtain ⟨v,hv,_⟩ := (mem_overlap_iff s anchor _).mp (h s anchor)
    let m := frameExponent a b s
    have cancel : monomial (-m)*monomial m=1 := by
      rw [←monomial_add,neg_add_cancel,monomial_zero]
    refine ⟨translate (-m) v,?_⟩
    rw [eval_translate,hv,frame_eq_monomial,←mul_assoc,cancel,one_mul]
  choose q eq using exists_laurent
  refine ⟨q,eq,?_⟩
  intro s t m forbidden
  have diff : eval (q s-q t)=u s-u t := by
    rw [map_sub,eq,eq]
    ring
  have support : ∀ n∈(q s-q t).support,overlap a b s t n :=
    (frame_eval_mem_overlap_iff a b s t (q s-q t)).mp (by simpa only [diff] using h s t)
  exact sub_eq_zero.mp (Finsupp.notMem_support_iff.mp (fun hm=>forbidden (support m hm)))
theorem scalar_correction (a b : ℕ) (ha : 0<a) (hb : 0<b) (u : Chart → ChartField)
    (h : ScalarCompatible a b u) :
    ∃ c : ChartField,∀ s,frame a b s*(u s-c)∈baseChart s := by
  let anchor : Chart := (false,false)
  obtain ⟨q,eq,condition⟩ := scalar_coefficients a b u h anchor
  obtain ⟨v,hv⟩ := ChartSections.negative_correction a b ha hb q condition
  refine ⟨eval v+u anchor,fun s=>?_⟩
  have diff : eval (q s-v)=u s-(eval v+u anchor) := by
    rw [map_sub,eq]
    ring
  rw [←diff,frame_eval_mem_baseChart_iff]
  intro m hm
  by_contra bad
  exact Finsupp.mem_support_iff.mp hm (hv s m bad)
theorem compatible_iterate {E : Type*} [Field E] [Algebra ChartField E]
    (a b : ℕ) (u : Chart → E) (h : Compatible a b u) (n : ℕ) :
    Compatible (a*K1.p^n) (b*K1.p^n) (fun s=>u s^(K1.p^n)) := by
  let : Fact K1.p.Prime := ⟨KoalaBear.is_prime⟩
  let : CharP E K1.p := charP_of_injective_ringHom ((algebraMap ChartField E).comp constants).injective K1.p
  intro s t
  have subpow : (u s-u t)^(K1.p^n)=u s^(K1.p^n)-u t^(K1.p^n) :=
    map_sub (iterateFrobenius E K1.p n) (u s) (u t)
  have powered := (h s t).pow (K1.p^n)
  rw [mul_pow,subpow,←map_pow,←frame_scale] at powered
  exact powered
end
end Lower6960.MonicScalarCorrection
end Merged_R6960MonicScalarCorrection
section Merged_R6960RetainedLineRestriction
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedLineRestriction
open MonicFourChartDescent ChartSections MonicChart
open ChartGlobalTests (frame_ne)
open MonicChartLaurent (overlapRing)
open MonicChartProbes (planeMap planeMap_injective)
open RetainedCompression (Curve ordinate view height)
open Polynomial
open K1_14 (L)
def lines (x z : L) : ChartField :=
  (RatFunc.X-constants x)*(scalarCoordinate-constants z)
private theorem linear_factor (A : Subring ChartField) (b : Bool) (v c : ChartField) (nz : v≠0)
    (var : chartCoordinate b v∈A) (constant : c∈A) :
    (v-c)/(if b then v else 1)∈A := by
  cases b with
  | false => simpa [chartCoordinate] using A.sub_mem var constant
  | true =>
    change (v-c)/v∈A
    rw [sub_div,div_self nz,div_eq_mul_inv]
    exact A.sub_mem A.one_mem (A.mul_mem constant var)
theorem local_equation (x z : L) (s : Chart) : lines x z / frame 1 1 s∈baseChart s := by
  have constants_mem (c : L) : constants c∈baseChart s := Subring.subset_closure (Or.inl ⟨c,rfl⟩)
  have Xmem : chartCoordinate s.1 RatFunc.X∈baseChart s := Subring.subset_closure (Or.inr (Or.inl rfl))
  have Zmem : chartCoordinate s.2 scalarCoordinate∈baseChart s := Subring.subset_closure (Or.inr (Or.inr rfl))
  rw [lines,frame,pow_one,pow_one,←div_mul_div_comm]
  exact (baseChart s).mul_mem (linear_factor _ _ _ _ RatFunc.X_ne_zero Xmem (constants_mem x))
    (linear_factor _ _ _ _ ChartOverlapTests.scalar_ne Zmem (constants_mem z))
variable {E : Type*} [Field E] [Algebra ChartField E]
end Lower6960.RetainedLineRestriction
end
end Merged_R6960RetainedLineRestriction
end Merged_R6960RetainedLineRestriction
section Merged_R6960RetainedCrossingLift
section Merged_R6960TwoRulings
noncomputable section
namespace Lower6960.TwoRulings
open Polynomial
open scoped Polynomial
variable {k : Type*} [Field k]
abbrev Plane (k : Type*) [Field k] := Polynomial (Polynomial k)
theorem independent_denominators (a b : (Polynomial k)) (an : a≠0) (bn : b≠0) :
    IsRelPrime (C a : Plane k) (b.map (C : k→+*(Polynomial k))) := by
  intro d da db
  have cd := natDegree_le_of_dvd da (C_ne_zero.mpr an)
  rw [natDegree_C] at cd
  have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero cd)
  rw [eq] at db ⊢
  apply isUnit_C.mpr
  have dvd := (C_dvd_iff_dvd_coeff _ _).mp db b.natDegree
  rw [coeff_map,coeff_natDegree] at dvd
  exact isUnit_of_dvd_unit dvd (isUnit_C.mpr (leadingCoeff_ne_zero.mpr bn).isUnit)
variable {E : Type*} [Field E] [Algebra (Plane k) E]
end Lower6960.TwoRulings
end
end Merged_R6960TwoRulings
section Merged_R6960RetainedRestrictionTorus
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedRestrictionTorus
open K1_14 (L)
open ChartSections (Chart overlap)
open MonicChart (ChartField)
open MonicFourChartDescent MonicChartLaurent MonicChartProbes ChartOverlapTests
open Polynomial
open scoped Polynomial Lower6960.MonicChartProbes
abbrev torus := overlapRing (false,false) (true,true)
def opposite (s : Chart) : Chart := (!s.1,!s.2)
theorem all_charts (s : Chart) : torus=overlapRing s (opposite s) := by
  ext r
  rw [show (r∈torus) ↔ _ from mem_overlap_iff (false,false) (true,true) r,mem_overlap_iff]
  rcases s with ⟨x,z⟩
  cases x <;> cases z <;> simp [overlap,opposite]
theorem to_torus (s t : Chart) : overlapRing s t≤torus := by
  intro r hr
  obtain ⟨q,hq,_⟩ := (mem_overlap_iff s t r).mp hr
  exact (mem_overlap_iff _ _ r).mpr ⟨q,hq,by simp [overlap]⟩
theorem order_mono {E : Type*} [Field E] [Algebra ChartField E] {R S : Subring ChartField}
    (le : R≤S) {y:E} (h:IsIntegral R y) : IsIntegral S y := by
  let : Algebra R S := (Subring.inclusion le).toAlgebra
  let : IsScalarTower R S E := IsScalarTower.of_algebraMap_eq (R:=R) (S:=S) (A:=E) fun _=>rfl
  exact h.tower_top
def edge (s t : Chart) : baseChart s := ⟨boundary s t,boundary_mem s t⟩
theorem edge_ne (s t : Chart) : boundary s t≠0 := by
  intro eq; have h:=boundaries_cancel s t; simp [eq] at h
theorem clear_torus {E : Type*} [Field E] [Algebra ChartField E] (s : Chart)
    (u : E) (h : IsIntegral torus u) :
    ∃ n : ℕ,IsIntegral (baseChart s) ((algebraMap ChartField E (boundary s (opposite s)))^n*u) := by
  rw [all_charts s] at h
  exact localize_integral _ _ (edge s (opposite s)) (edge_ne s (opposite s)) le_rfl u h
def linear (b : Bool) (c : L) : (Polynomial L) := if b then 1-C c*Polynomial.X else Polynomial.X-C c
private theorem at_zero (b : Bool) (c:L) (nz:c≠0) : (linear b c).eval 0≠0 := by
  cases b <;> simp [linear,nz]
private theorem lne (b : Bool) (c:L) (nz:c≠0) : linear b c≠0 := by
  intro eq; exact at_zero b c nz (by rw [eq,eval_zero])
def xcut (s : Chart) (x : L) : baseChart s := planeEquiv s ((linear s.1 x).map C)
def zcut (s : Chart) (z : L) : baseChart s := planeEquiv s (C (linear s.2 z))
theorem rel_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R≃+*S) {a b : R}
    (h : IsRelPrime a b) : IsRelPrime (e a) (e b) := by
  intro d da db
  have ha : e.symm d ∣ a := by simpa using map_dvd e.symm da
  have hb : e.symm d ∣ b := by simpa using map_dvd e.symm db
  simpa using (h ha hb).map e
theorem cuts_rel (s : Chart) (x z : L) (nx:x≠0) (nz:z≠0) :
    IsRelPrime (xcut s x) (zcut s z) := rel_equiv _ (TwoRulings.independent_denominators
      (linear s.2 z) (linear s.1 x) (lne _ _ nz) (lne _ _ nx)).symm
private theorem prime_axis (a : (Polynomial L)) (hn : a.eval 0≠0) :
    IsCoprime Polynomial.X a := by
  apply (irreducible_X (R:=L)).coprime_iff_not_dvd.mpr
  intro dv
  apply hn
  exact (dvd_iff_isRoot.mp (show Polynomial.X-C (0:L) ∣ a by simpa using dv))
theorem boundary_rel (s : Chart) (x z : L) (nx : x≠0) (nz : z≠0) :
    IsRelPrime (edge s (opposite s)) (xcut s x*zcut s z) := by
  let a:=linear s.1 x
  let b:=linear s.2 z
  have an:=lne s.1 x nx
  have bn:=lne s.2 z nz
  let i:= (Polynomial.mapRingHom (C : L→+*(Polynomial L)))
  let j:= (C : (Polynomial L)→+*(Polynomial (Polynomial L)))
  have e : edge s (opposite s)=planeEquiv s (i Polynomial.X * j Polynomial.X) := by
    apply Subtype.ext
    change boundary s (opposite s)=planeMap s (i Polynomial.X*j Polynomial.X)
    rw [map_mul,show i Polynomial.X=Polynomial.X from map_X _,planeMap_abscissa]
    change _=chartCoordinate s.1 RatFunc.X * planeMap s (C Polynomial.X)
    rw [planeMap_scalar]
    rcases s with ⟨y,v⟩; cases y <;> cases v <;> simp [boundary,opposite]
  rw [e,xcut,zcut,←map_mul]
  apply rel_equiv
  have h₁ := ((prime_axis a (at_zero _ _ nx)).map i).isRelPrime
  have h₂ := ((prime_axis b (at_zero _ _ nz)).map j).isRelPrime
  exact (h₁.mul_right (TwoRulings.independent_denominators b Polynomial.X bn X_ne_zero).symm).mul_left
    ((TwoRulings.independent_denominators Polynomial.X a X_ne_zero an).mul_right h₂)
variable {E : Type*} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
theorem cancel_both (s t : Chart) (x z : L) (nx:x≠0) (nz:z≠0) (u : E)
    (localProduct : IsIntegral (overlapRing s t)
      (algebraMap (baseChart s) E (xcut s x*zcut s z)*u))
    (onX : IsIntegral torus (algebraMap (baseChart s) E (xcut s x)*u))
    (onZ : IsIntegral torus (algebraMap (baseChart s) E (zcut s z)*u)) :
    IsIntegral (overlapRing s t) u := by
  let A:=baseChart s
  let : UniqueFactorizationMonoid A := (planeEquiv s).toMulEquiv.uniqueFactorizationMonoid inferInstance
  let a:=xcut s x
  let b:=zcut s z
  let g:=edge s (opposite s)
  let h:=edge s t
  have na : a≠0 := (map_ne_zero_iff _ (planeEquiv s).injective).mpr
    ((Polynomial.map_ne_zero_iff C_injective).mpr (lne s.1 x nx))
  have nb : b≠0 := (map_ne_zero_iff _ (planeEquiv s).injective).mpr (C_ne_zero.mpr (lne _ _ nz))
  obtain ⟨i,hi⟩:=clear_torus s _ onX
  obtain ⟨j,hj⟩:=clear_torus s _ onZ
  obtain ⟨m,hm⟩:=localize_integral A _ h (edge_ne s t) le_rfl _ localProduct
  let ι:=algebraMap A E
  have eqG : ι g=algebraMap ChartField E (boundary s (opposite s)) := rfl
  have eqH : ι h=algebraMap ChartField E (boundary s t) := rfl
  have extra (c:A) (v:E) (hv:IsIntegral A v) : IsIntegral A (ι c*v) := isIntegral_algebraMap.mul hv
  change IsIntegral A (ι g^i*(ι a*u)) at hi
  change IsIntegral A (ι g^j*(ι b*u)) at hj
  change IsIntegral A (ι h^m*(ι (a*b)*u)) at hm
  have bothCleared : IsIntegral A (ι (g^(i+j))*u) := by
    apply NormalizedFiber.integral_of_coprime_clearings ChartField na nb (cuts_rel s x z nx nz) _
    · change IsIntegral A (ι a*(ι (g^(i+j))*u))
      convert extra (g^j) _ hi using 1 <;> simp only [map_pow,pow_add,map_mul] <;> ring
    · change IsIntegral A (ι b*(ι (g^(i+j))*u))
      convert extra (g^i) _ hj using 1 <;> simp only [map_pow,pow_add,map_mul] <;> ring
  have ng : g≠0 := fun eq=>edge_ne s (opposite s) (congrArg Subtype.val eq)
  have clean : IsIntegral A (ι (h^m)*u) := by
    apply NormalizedFiber.integral_of_coprime_clearings ChartField (mul_ne_zero na nb) (pow_ne_zero _ ng)
      ((boundary_rel s x z nx nz).symm.pow_right) _
    · change IsIntegral A (ι (a*b)*(ι (h^m)*u))
      convert hm using 1 <;> simp only [map_pow,map_mul] <;> ring
    · convert extra (h^m) _ bothCleared using 1 <;> ring
  let T:=overlapRing s t
  have inv : (boundary s t)⁻¹∈T := ⟨1,by simp [edge_ne]⟩
  have ai : IsIntegral T (algebraMap ChartField E ((boundary s t)⁻¹)) :=
    isIntegral_algebraMap (x:=(⟨_,inv⟩:T))
  have result := (ai.pow m).mul (order_mono (into_cleared A h) clean)
  change IsIntegral T _ at result
  simpa only [map_inv₀,map_pow,eqH,←mul_assoc,←mul_pow,
    inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (edge_ne s t)),one_pow,one_mul] using result
end Lower6960.RetainedRestrictionTorus
end
end Merged_R6960RetainedRestrictionTorus
section Merged_R6960RetainedCrossingLift
noncomputable section
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedRestrictionTorus
open K1_14 (L)
open MonicChart (ChartField)
open ChartSections (Chart)
open MonicFourChartDescent MonicChartProbes ChartOverlapTests Polynomial
open scoped Polynomial
open Lower6960.RetainedRestrictionTorus (linear)
private def cx (s : Chart) : baseChart s := planeEquiv s Polynomial.X
private def cz (s : Chart) : baseChart s := planeEquiv s (C Polynomial.X)
private def kc (s : Chart) : L→+*baseChart s := (planeEquiv s).toRingHom.comp (C.comp C)
private theorem shapeX (s : Chart) (x:L) : xcut s x =
    if s.1 then 1-kc s x*cx s else cx s-kc s x := by
  unfold xcut Lower6960.RetainedRestrictionTorus.linear
  split <;> simp [kc,cx,map_sub,map_one,map_mul]
private theorem shapeZ (s : Chart) (z:L) : zcut s z =
    if s.2 then 1-kc s z*cz s else cz s-kc s z := by
  unfold zcut Lower6960.RetainedRestrictionTorus.linear
  split <;> simp [kc,cz,map_sub,map_one,map_mul]
private theorem edge_eq (s : Chart) : edge s (opposite s)=cx s*cz s := by
  apply Subtype.ext
  change boundary s (opposite s)=planeMap s Polynomial.X*planeMap s (C Polynomial.X)
  rw [planeMap_abscissa,planeMap_scalar]
  rcases s with ⟨i,j⟩; cases i <;> cases j <;> simp [boundary,opposite]
private theorem unit_at_node {R : Type*} [CommRing R] (π : L→+*R) (b : Bool) (c : L) (nc:c≠0)
    (v:R) (zero : (if b then 1-π c*v else v-π c)=0) : IsUnit v := by
  cases b with
  | false =>
    change v-π c=0 at zero
    exact (sub_eq_zero.mp zero) ▸ nc.isUnit.map π
  | true =>
    change 1-π c*v=0 at zero
    exact ⟨⟨v,π c,(mul_comm ..).trans (sub_eq_zero.mp zero).symm,(sub_eq_zero.mp zero).symm⟩,rfl⟩
variable {E : Type*} [Field E] [Algebra ChartField E]
theorem lift_on_chart (s : Chart) (x z : L) (nx:x≠0) (nz:z≠0) (u v : E)
    (hu:IsIntegral (baseChart s) u) (hv:IsIntegral (baseChart s) v)
    (matchPoint : ∃ a b:E,IsIntegral torus a ∧ IsIntegral torus b ∧
      u-v=algebraMap (baseChart s) E (xcut s x)*a+algebraMap (baseChart s) E (zcut s z)*b) :
    ∃ y a b:E,IsIntegral (baseChart s) y ∧ IsIntegral (baseChart s) a ∧
      IsIntegral (baseChart s) b ∧ u-y=algebraMap (baseChart s) E (xcut s x)*a ∧
      y-v=algebraMap (baseChart s) E (zcut s z)*b := by
  let A:=baseChart s
  let S:=integralClosure A E
  let ι:=algebraMap A S
  let p:=ι (xcut s x)
  let q:=ι (zcut s z)
  let I:=Ideal.span ({p}:Set S)⊔Ideal.span {q}
  let π:=Ideal.Quotient.mk I
  let g:=edge s (opposite s)
  have pzero : π p=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton p)))
  have qzero : π q=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton q)))
  have ux : IsUnit (π (ι (cx s))) := by
    apply unit_at_node (R:=↥S ⧸ I) ((π.comp ι).comp (kc s)) s.1 x nx (π (ι (cx s)))
    change π (ι (xcut s x))=0 at pzero
    rw [shapeX] at pzero
    by_cases hs:s.1=true <;> simpa [hs] using pzero
  have uz : IsUnit (π (ι (cz s))) := by
    apply unit_at_node (R:=↥S ⧸ I) ((π.comp ι).comp (kc s)) s.2 z nz (π (ι (cz s)))
    change π (ι (zcut s z))=0 at qzero
    rw [shapeZ] at qzero
    by_cases hs:s.2=true <;> simpa [hs] using qzero
  have unit : IsUnit (π (ι g)) := by
    change IsUnit (π (ι (edge s (opposite s))))
    rw [edge_eq,map_mul,map_mul]; exact ux.mul uz
  obtain ⟨a,b,ia,ib,eq⟩:=matchPoint
  obtain ⟨m,cm⟩:=clear_torus s _ ia
  obtain ⟨n,cn⟩:=clear_torus s _ ib
  let U:S:=⟨u,hu⟩
  let V:S:=⟨v,hv⟩
  let G:=algebraMap A E g
  let ca:S:=⟨G^m*a,cm⟩
  let cb:S:=⟨G^n*b,cn⟩
  have cleared : (ι g)^(m+n)*(U-V)=p*((ι g)^n*ca)+q*((ι g)^m*cb) := by
    apply Subtype.ext
    change G^(m+n)*(u-v)=algebraMap A E (xcut s x)*(G^n*(G^m*a))+
      algebraMap A E (zcut s z)*(G^m*(G^n*b))
    rw [eq,pow_add]; ring
  have zero : π (U-V)=0 := by
    apply (unit.pow (m+n)).mul_right_inj.mp
    rw [mul_zero,←map_pow,←map_mul,cleared,map_add,map_mul,pzero,zero_mul,map_mul,qzero,zero_mul,add_zero]
  obtain ⟨_,hp,_,hq,sum⟩:=Submodule.mem_sup.mp (show U-V ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp zero)
  obtain ⟨a',rfl⟩:=Ideal.mem_span_singleton.mp hp
  obtain ⟨b',rfl⟩:=Ideal.mem_span_singleton.mp hq
  let y:=U-p*a'
  refine ⟨y,a',b',y.property,a'.property,b'.property,?_,?_⟩
  · exact congrArg Subtype.val (show U-y=p*a' from sub_sub_cancel ..)
  · have lift : y-V=q*b' := by
      change U-p*a'-V=q*b'
      calc _ = U-V-p*a' := by abel
           _ = _ := by rw [←sum,add_sub_cancel_left]
    exact congrArg (fun w:S=>(w:E)) lift
end Lower6960.RetainedRestrictionTorus
end
end Merged_R6960RetainedCrossingLift
end Merged_R6960RetainedCrossingLift
end ZMerged_R6960RetainedCrossingLift
end
end GroupLegacyPart228
