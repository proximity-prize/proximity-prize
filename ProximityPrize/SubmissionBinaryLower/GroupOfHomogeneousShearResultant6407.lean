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


attribute [local irreducible] changedOrdinate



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


private theorem localize_slope (P : ContactPoly K) : (localize P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective (Polynomial.map_injective _ loc_injective) _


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





@[simp] theorem quartic_zero (a b c : Polynomial K[X]) : (quartic a b c).coeff 0=c := by
  simp [quartic,quadratic]
@[simp] theorem quartic_two (a b c : Polynomial K[X]) : (quartic a b c).coeff 2=b := by
  simp [quartic,quadratic]
@[simp] theorem quartic_four (a b c : Polynomial K[X]) : (quartic a b c).coeff 4=a := by
  simp [quartic,quadratic]


noncomputable def minorCoeff (m r s : ℕ) (a c : Polynomial K[X]) : Polynomial K[X] :=
  spatial m r a*spatial m s c-spatial m s a*spatial m r c

noncomputable def minor (m r s : ℕ) (H : BiPoly (Polynomial K)) : BiPoly (Polynomial K) :=
  quadratic (minorCoeff m r s (H.coeff 4) (H.coeff 2)) (minorCoeff m r s (H.coeff 4) (H.coeff 0))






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









local notation "F" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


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





def fitOrder (k : ℕ) : ℕ := (2*k-1)+(2*k-1-4)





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




theorem span (wf n₃ : ℕ) (lo : 5242874≤ wf) : 1048575*J≤ spatial wf n₃ := by
  unfold spatial J
  omega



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
