import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Star80

namespace Koala6980.Filtration
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
open Finset Module
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet triangle)
open K1_14_1 (PoleData CRTLift SeedPoly)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Koala6971.Order2
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
open Polynomial
abbrev Idx := Fin 3 →₀ ℕ
def pos (i j l : ℕ) : Idx := Finsupp.equivFunOnFinite.symm ![i,j,l]
@[simp] theorem p0 (i j l : ℕ) : pos i j l 0 = i := by simp [pos]
@[simp] theorem p1 (i j l : ℕ) : pos i j l 1 = j := by simp [pos]
@[simp] theorem p2 (i j l : ℕ) : pos i j l 2 = l := by simp [pos]
theorem pos_eq (e : Idx) : pos (e 0) (e 1) (e 2) = e := by ext i;fin_cases i <;> simp
def cut : Jet2 →+* Jet :=
  MvPolynomial.eval₂Hom ((C : Equation →+* Jet).comp (C : Seeds →+* Equation))
    ![C Polynomial.X,Polynomial.X,0]

theorem cut_mono (e : Idx) (a : Seeds) :
    cut (MvPolynomial.monomial e a) =
    if e 2 = 0 then monomial (e 1) (monomial (e 0) a) else 0 := by
  rw [MvPolynomial.monomial_eq,map_mul]
  rw [Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_three]
  simp only [map_mul,map_pow]
  simp only [cut, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_X]
  split
  · rename_i h
    simp [h,← C_mul_X_pow_eq_monomial,mul_assoc]
  · rename_i h
    simp [zero_pow h]

theorem cut_coeff (P : Jet2) (j i : ℕ) :
    ((cut P).coeff j).coeff i = P.coeff (pos i j 0) := by
  conv_lhs => rw [P.as_sum, map_sum, finsetSum_coeff, finsetSum_coeff]
  rw [Finset.sum_eq_single (pos i j 0)]
  · simp [cut_mono]
  · intro e _ h
    rw [cut_mono]
    split
    · rename_i z
      by_cases t : e 1 = j
      · have ne : e 0 ≠ i := by
          intro eq;apply h;rw [←eq,←t,←z,pos_eq]
        simp [coeff_monomial,t,Ne.symm ne]
      · simp [coeff_monomial,Ne.symm t]
    · simp
  · intro h
    have he := not_not.mp (mt MvPolynomial.mem_support_iff.mpr h)
    simp [he]

def project : Jet2 →ₗ[FX] Jet where
  toFun := cut
  map_add' := map_add cut
  map_smul' c P := by
    apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
    simp [cut_coeff]

theorem cut_deriv (P : Jet2) :
    cut (MvPolynomial.pderiv 1 P) = derivative (cut P) := by
  apply Polynomial.ext; intro j;apply Polynomial.ext;intro i
  have m : pos i j 0 + Finsupp.single (1:Fin 3) 1 = pos i (j+1) 0 := by
    ext a;fin_cases a <;> simp
  rw [cut_coeff,MvPolynomial.coeff_pderiv,m,coeff_derivative]
  simp [cut_coeff,mul_add]

theorem cut_eval {G : Jet} {P : Jet2} (small : ∀ e ∈ P.support, e 2 = 0) :
    starMap G (cut P) = substEval2 G P := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl;intro e h
  rw [cut_mono, if_pos (small e h), ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
    MvPolynomial.monomial_eq,map_mul]
  rw [Finsupp.prod_fintype _ _ (by intro i;simp)]
  simp [starMap,coe_eval₂RingHom,substEval2,
    Fin.prod_univ_three,small e h,mul_assoc]

theorem cut_div {G : Jet} (pr : Prime G) (gd : G.natDegree = 1)
    (jac : jacDet G ≠ 0) {n : ℕ} (hp : n ≤ p)
    {P : Jet2} (small : ∀ e ∈ P.support, e 2 = 0) (v : Van G n P) :
    G^n ∣ cut P := by
  induction n generalizing P with
  | zero => simp
  | succ k ih =>
    have lo : Van G k P := fun i j h => v i j (by omega)
    apply peel_dvd pr gd (by omega) (ih (by omega) small lo)
    · rw [← cut_deriv]
      apply ih (by omega) _ (step jac v).1
      intro e h
      have hh := MvPolynomial.mem_support_iff.mp h
      rw [MvPolynomial.coeff_pderiv] at hh
      simpa using small _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hh))
    · rw [cut_eval small]
      exact v 0 0 (by omega)

theorem no_two {P : Jet2} (h : MvPolynomial.pderiv 2 P = 0)
    (hp : ∀ e ∈ P.support, e 2 < p) : ∀ e ∈ P.support, e 2 = 0 := by
  haveI : CharP FX p := charP_FX
  intro e he
  by_contra ne
  let e' := e - Finsupp.single (2:Fin 3) 1
  have hs : e' + Finsupp.single (2:Fin 3) 1 = e := by ext i;fin_cases i <;> simp [e'] <;> omega
  have q := MvPolynomial.coeff_pderiv (i:=2) P e'
  rw [h, MvPolynomial.coeff_zero,hs,← Nat.cast_one,← Nat.cast_add,
    show e' 2 + 1 = e 2 by simp [e']; omega] at q
  have hz := (CharP.cast_eq_zero_iff Seeds p (e 2)).mp
    ((mul_eq_zero.mp q.symm).resolve_left (MvPolynomial.mem_support_iff.mp he))
  have := Nat.le_of_dvd (by omega : 0 < e 2) hz
  exact (hp e he).not_ge this

theorem cut_inj {P : Jet2} (sm : ∀ e ∈ P.support, e 2 = 0) (c : cut P = 0) : P = 0 := by
  apply MvPolynomial.ext
  intro e;rw [MvPolynomial.coeff_zero]
  by_contra ne
  have z := sm e (MvPolynomial.mem_support_iff.mpr ne)
  apply ne
  have h := cut_coeff P (e 1) (e 0)
  rw [← z,pos_eq] at h
  simpa [c] using h.symm
end
end Koala6980.Filtration
