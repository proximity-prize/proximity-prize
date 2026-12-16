import ProximityPrize.SubmissionLower.AxisCube89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

structure Fits (F:Equation) (b x y:ℕ) : Prop where
  deg : F.natDegree ≤ b
  fst : axisDegree F 0 ≤ x
  snd : axisDegree F 1 ≤ y
variable {b x y:ℕ}

theorem mem_cube : F∈cube (b+1) (x+1) (y+1) ↔ Fits F b x y := by
  rw [cube_mem]
  constructor
  · intro h
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      by_contra hn
      obtain ⟨r,rr⟩:= MvPolynomial.support_nonempty.mpr hn
      have q:=(h i r (MvPolynomial.mem_support_iff.mp rr)).1
      omega
    · apply (axisDegree_le_iff ..).mpr
      intro i
      exact MvPolynomial.degreeOf_le_iff.mpr fun r hr=>
        Nat.le_of_lt_succ (h i r (MvPolynomial.mem_support_iff.mp hr)).2.1
    · apply (axisDegree_le_iff ..).mpr
      intro i
      exact MvPolynomial.degreeOf_le_iff.mpr fun r hr=>
        Nat.le_of_lt_succ (h i r (MvPolynomial.mem_support_iff.mp hr)).2.2
  · intro h i r hr
    have ne:F.coeff i≠0:=by intro he;rw [he] at hr;simp at hr
    have mem:=MvPolynomial.mem_support_iff.mpr hr
    exact ⟨Nat.lt_succ_of_le ((le_natDegree_of_ne_zero ne).trans h.deg),
      Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support 0 mem).trans
        ((axisDegree_le_iff ..).mp h.fst i)),
      Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support 1 mem).trans
        ((axisDegree_le_iff ..).mp h.snd i))⟩

theorem Fits.mul {b' x' y':ℕ} (a:Fits F b x y) (c:Fits H b' x' y') :
    Fits (F*H) (b+b') (x+x') (y+y') := by
  by_cases n:F=0
  · rw [n,zero_mul];constructor <;>simp [axisDegree]
  by_cases m:H=0
  · rw [m,mul_zero];constructor <;>simp [axisDegree]
  refine ⟨?_,?_,?_⟩
  · rw [natDegree_mul n m];exact Nat.add_le_add a.deg c.deg
  · rw [axisDegree_mul n m];exact Nat.add_le_add a.fst c.fst
  · rw [axisDegree_mul n m];exact Nat.add_le_add a.snd c.snd

theorem Fits.mono {b' x' y':ℕ} (a:Fits F b x y) (hb:b≤b') (hx:x≤x') (hy:y≤y'):
    Fits F b' x' y' := ⟨a.deg.trans hb,a.fst.trans hx,a.snd.trans hy⟩

end Research6966.AxisWitness89
end

