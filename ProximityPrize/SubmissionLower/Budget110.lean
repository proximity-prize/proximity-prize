import ProximityPrize.SubmissionLower.Shape110
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Oct86.Physical110
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Seeds Shape)
open K1_14_1
open Research6966
open Research6966.PhysicalPrimitiveCoeffs (phys)
open scoped Polynomial
local notation (priority := high) "X" => Polynomial.X
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Research6966.PadeNativeQuotient (axis axis_le axis_mul)
open K1_14_1_4 (centerBase doubleMap)
open KoalaRect (rectComplete rectEvaluated seedSupport)

open Research6966.SourceW110 (weight bounded_iff weight_product)

def budget (h : ℕ) (s : Shape) (W : ℕ) := W + (s.B+s.J)*(2*h)

theorem weight_mem {h : ℕ} {s : Shape} {W : ℕ} {P : Source}
    (mem : P ∈ ambient h s W) :
    weight (k:=SeedPoly) (131071+h) (131070+h) P ≤ budget h s W := by
  apply (bounded_iff _ _ _ _).mp
  intro j i a hn
  by_contra hb
  apply hn
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_zero]
  apply mem j i a e
  rintro ⟨_,_,_,hc⟩
  unfold budget at hb
  rw [Nat.add_mul] at hc
  rw [Nat.mul_comm i,Nat.mul_comm j] at hc
  rw [show (131071+h)*j = (131070+h)*j+j by ring] at hc
  omega

theorem mem_weight {h : ℕ} {s : Shape} {W : ℕ} {U : Fin 2 → ℕ} {P : Source}
    (sh : Compact s U (centerEval P))
    (wt : weight (k:=SeedPoly) (131071+h) (131070+h) P ≤ budget h s W) :
    P ∈ ambient h s W ∧ P ∈ seedSupport U := by
  obtain ⟨jt,jn,se,ax⟩ := sh
  constructor
  · intro j i a e hb
    by_contra hn
    have ne := center_at_nonzero P j i a e hn
    have c0 : ((centerEval P).coeff j).coeff i ≠ 0 := by
      intro hz
      apply ne
      simp [hz]
    have jc := (jetDegree_le _ _).mp jt j i c0
    have ji : j ≤ s.J := by
      by_contra h
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt jn (by omega)),Polynomial.coeff_zero] at c0
      exact c0 rfl
    have sc := (seedDegree_le _ _).mp se j i
    have su : seedWeight e ≤ s.U := by
      rw [MvPolynomial.totalDegree,Finset.sup_le_iff] at sc
      exact sc e (MvPolynomial.mem_support_iff.mpr ne)
    have c1 : ((P.coeff j).coeff i).coeff a ≠ 0 := by
      intro hz
      apply hn
      simp [coeffAt,hz]
    have w := (bounded_iff _ _ _ _).mpr wt j i a c1
    unfold budget at w
    apply hb
    refine ⟨jc,ji,su,?_⟩
    rw [Nat.add_mul,Nat.mul_comm i,Nat.mul_comm j]
    rw [show (131071+h)*j = (131070+h)*j+j by ring]
    omega
  · intro j i a e hn z
    have ne := center_at_nonzero P j i a e hn
    exact MvPolynomial.degreeOf_le_iff.mp ((axis_le _ _ _).mp (ax z) j i) e
      (MvPolynomial.mem_support_iff.mpr ne)

theorem weight_scalar (x y : ℕ) (A : S) :
    weight (k:=SeedPoly) x y (jetConstant A) ≤ A.natDegree := by
  apply (bounded_iff _ _ _ _).mp
  intro j i a hn
  change (((C (C A) : Source).coeff j).coeff i).coeff a ≠ 0 at hn
  by_cases h : j=0
  · subst j
    rw [coeff_C_zero] at hn
    by_cases g : i=0
    · subst i
      rw [coeff_C_zero] at hn
      simpa using (le_natDegree_of_ne_zero hn)
    simp [coeff_C,g] at hn
  simp [coeff_C,h] at hn

theorem weight_top {P : Source} (ne : P ≠ 0)
    (bd : ∀ j i : ℕ, P.natDegree < i+j → (P.coeff j).coeff i = 0)
    (x y : ℕ) :
    ((P.coeff P.natDegree).coeff 0).natDegree + y * P.natDegree ≤
    weight (k:=SeedPoly) x y P := by
  have hn : (P.coeff P.natDegree).coeff 0 ≠ 0 := by
    intro hz
    have c0 := top_const bd
    rw [hz,map_zero] at c0
    exact (leadingCoeff_ne_zero.mpr ne) c0
  have hf := (bounded_iff x y _ P).mpr (le_refl _) P.natDegree 0 _
    (show ((P.coeff P.natDegree).coeff 0).coeff ((P.coeff P.natDegree).coeff 0).natDegree ≠ 0
       from leadingCoeff_ne_zero.mpr hn)
  simpa using hf

end
end Oct86.Physical110

