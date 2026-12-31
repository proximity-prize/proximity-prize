import ProximityPrize.SubmissionLower.QuadDualPencil
import ProximityPrize.SubmissionLower.QuadFinePack
import ProximityPrize.SubmissionLower.QuadVerticalFront
import ProximityPrize.SubmissionLower.QuadFineSample

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 620000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


def Across (i : Fin 4) (F : (Form k)[X]) (d : ℕ) : Prop :=
  ∀ j, degreeOf i (F.coeff j) ≤ d

theorem Across.mul {i : Fin 4} {F G : (Form k)[X]} {a b : ℕ}
    (h : Across i F a) (h' : Across i G b) : Across i (F*G) (a+b) := by
  intro n
  rw [coeff_mul]
  exact (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun j _ =>
    (MvPolynomial.degreeOf_mul_le ..).trans (Nat.add_le_add (h j.1) (h' j.2)))

theorem Across.sub {i : Fin 4} {F G : (Form k)[X]} {a : ℕ}
    (h : Across i F a) (h' : Across i G a) : Across i (F-G) a := by
  intro n
  rw [coeff_sub]
  exact (MvPolynomial.degreeOf_sub_le ..).trans (max_le (h n) (h' n))

theorem Across.add {i : Fin 4} {F G : (Form k)[X]} {a : ℕ}
    (h : Across i F a) (h' : Across i G a) : Across i (F+G) a := by
  intro n
  rw [coeff_add]
  exact (MvPolynomial.degreeOf_add_le ..).trans (max_le (h n) (h' n))

theorem pack_coeff {i : Fin 4} (m : Fin 4 →₀ ℕ) (a : k) (n : ℕ) :
    (pack i (MvPolynomial.monomial m a)).coeff n =
      if n=m 2 then MvPolynomial.C a * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) *
        MvPolynomial.X i ^ (m 3) else 0 := by
  unfold pack
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp only [RingHom.comp_apply,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  change (C (MvPolynomial.C a) * (C (MvPolynomial.X 0) ^ m 0 *
    (C (MvPolynomial.X 1) ^ m 1 * ((X : (Form k)[X]) ^ m 2 * C (MvPolynomial.X i) ^ m 3)))).coeff n = _
  rw [←coeff_C_mul_X_pow]
  congr 1
  simp only [map_mul,map_pow]
  ac_rfl

theorem Across.packaged (i j : Fin 4) (hj : j≠0) {F : Form k} {a b : ℕ}
    (ha : degreeOf 1 F≤a) (hb : degreeOf 3 F≤b) :
    Across j (pack i F) ((if j=1 then a else 0)+(if j=i then b else 0)) := by
  intro n
  conv_lhs => rw [F.as_sum,map_sum,finsetSum_coeff]
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro m hm
  rw [pack_coeff]
  split
  · have ha' := (MvPolynomial.le_degreeOf_of_mem_support 1 hm).trans ha
    have hb' := (MvPolynomial.le_degreeOf_of_mem_support 3 hm).trans hb
    apply (MvPolynomial.degreeOf_mul_le ..).trans
    apply Nat.add_le_add
    · apply (MvPolynomial.degreeOf_mul_le ..).trans
      refine (Nat.add_le_add ((MvPolynomial.degreeOf_mul_le ..).trans
        (Nat.add_le_add (MvPolynomial.degreeOf_C _ _).le (MvPolynomial.degreeOf_pow_le ..)))
        (MvPolynomial.degreeOf_pow_le ..)).trans ?_
      by_cases h : j=1 <;> simp [MvPolynomial.degreeOf_X,hj,h,ha',Ne.symm hj]
    · apply (MvPolynomial.degreeOf_pow_le ..).trans
      by_cases h : j=i <;> simp [MvPolynomial.degreeOf_X,h,hb']
  simp
end Fine
end Aster71.Plane.QuadTaylor.Singular
end
