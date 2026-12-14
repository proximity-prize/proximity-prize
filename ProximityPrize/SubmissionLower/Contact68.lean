import ProximityPrize.SubmissionLower.WeightedOrder68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial
variable {F σ : Type*} [Field F]
def contactExponent (v : σ → ℕ) : (σ →₀ ℕ) →+ (Option σ →₀ ℕ) where
  toFun e := e.optionElim (e.weight v)
  map_zero' := by ext i; cases i <;> simp
  map_add' e f := by ext i; cases i <;> simp
theorem contactExponent_injective (v : σ → ℕ) : Function.Injective (contactExponent v) := by
  intro e f h
  have := congrArg Finsupp.some h
  simpa [contactExponent] using this
def contactLift (v : σ → ℕ) : MvPolynomial σ F →+* Polynomial (MvPolynomial σ F) :=
  (optionEquivLeft F σ).toRingHom.comp (AddMonoidAlgebra.mapDomainRingHom F (contactExponent v))
theorem contactLift_injective (v : σ → ℕ) : Function.Injective (contactLift (F:=F) v) :=
  (optionEquivLeft F σ).injective.comp
    (AddMonoidAlgebra.mapDomain_injective (contactExponent_injective v))
theorem contactLift_monomial (v : σ → ℕ) (e : σ →₀ ℕ) (a : F) :
    contactLift v (monomial e a)=Polynomial.monomial (e.weight v) (monomial e a) := by
  change (optionEquivLeft F σ) (AddMonoidAlgebra.mapDomain (contactExponent v) (monomial e a))=_
  change (optionEquivLeft F σ) (AddMonoidAlgebra.mapDomain (contactExponent v) (AddMonoidAlgebra.single e a))=_
  rw [AddMonoidAlgebra.mapDomain_single]
  change (optionEquivLeft F σ) (monomial ((contactExponent v) e) a)=_
  rw [optionEquivLeft_monomial]
  simp [contactExponent]
theorem contactLift_coeff (v : σ → ℕ) (P : MvPolynomial σ F) (n : ℕ) (e : σ →₀ ℕ) :
    ((contactLift v P).coeff n).coeff e=if e.weight v=n then P.coeff e else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial f a =>
    rw [contactLift_monomial]
    by_cases hfe : f=e
    · subst f
      split_ifs <;> simp_all [Polynomial.coeff_monomial]
    · by_cases hw : f.weight v=n <;> by_cases he : e.weight v=n <;> simp [Polynomial.coeff_monomial,MvPolynomial.coeff_monomial,hfe,Ne.symm hfe,hw,he]
  | add P Q hP hQ =>
    simp only [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,hP,hQ]
    split_ifs <;> simp
theorem contactLift_X_pow_dvd_iff (v : σ → ℕ) (m : ℕ) (P : MvPolynomial σ F) :
    Polynomial.X^m ∣ contactLift v P ↔ P∈restrictWeightedOrder v m := by
  rw [Polynomial.X_pow_dvd_iff,mem_restrictWeightedOrder]
  constructor
  · intro h e he
    by_contra hh
    have hc := congrArg (fun Q : MvPolynomial σ F => Q.coeff e) (h (e.weight v) (by omega))
    rw [contactLift_coeff,if_pos rfl] at hc
    exact (mem_support_iff.mp he) hc
  · intro h n hn
    ext e
    rw [contactLift_coeff]
    by_cases he : e.weight v=n
    · rw [if_pos he]
      by_contra hc
      have := h e (mem_support_iff.mpr hc)
      omega
    · simp [he]
theorem contact_order_one_of_coefficient (v : σ → ℕ) (L : MvPolynomial σ F)
    (horder : L∈restrictWeightedOrder v 1) (e : σ →₀ ℕ)
    (he : e.weight v=1) (hc : L.coeff e≠0) :
    (contactLift v L).natTrailingDegree=1 := by
  have hLn : L≠0 := by intro hz; exact hc (by rw [hz]; rfl)
  have hLn' : contactLift v L≠0 := fun hz => hLn (contactLift_injective v (hz.trans (map_zero _).symm))
  have hlow := Polynomial.le_natTrailingDegree hLn'
    (Polynomial.X_pow_dvd_iff.mp ((contactLift_X_pow_dvd_iff v 1 L).mpr horder))
  have hc' : (contactLift v L).coeff 1≠0 := by
    intro hz
    have hh := congrArg (fun P : MvPolynomial σ F => P.coeff e) hz
    rw [contactLift_coeff,if_pos he] at hh
    exact hc hh
  have hup := Polynomial.natTrailingDegree_le_of_ne_zero hc'
  omega
theorem contact_product_not_high_order (v : σ → ℕ) (m : ℕ)
    (L H : MvPolynomial σ F)
    (hL : (contactLift v L).natTrailingDegree=1) (hLn : L≠0)
    (hH : H≠0) (hHlow : ∀ e∈H.support,e.weight v<m-1) :
    L*H ∉ restrictWeightedOrder v m := by
  intro hh
  have hLn' : contactLift v L≠0 := fun hz => hLn (contactLift_injective v (hz.trans (map_zero _).symm))
  have hHn' : contactLift v H≠0 := fun hz => hH (contactLift_injective v (hz.trans (map_zero _).symm))
  have hmul : contactLift v (L*H)≠0 := by rw [map_mul]; exact mul_ne_zero hLn' hHn'
  have hhigh := Polynomial.le_natTrailingDegree hmul
    (Polynomial.X_pow_dvd_iff.mp ((contactLift_X_pow_dvd_iff v m (L*H)).mpr hh))
  rw [map_mul,Polynomial.natTrailingDegree_mul hLn' hHn',hL] at hhigh
  obtain ⟨e,he⟩ := support_nonempty.mpr hH
  have hc : (contactLift v H).coeff (e.weight v)≠0 := by
    intro hz
    have hz' := congrArg (fun Q : MvPolynomial σ F => Q.coeff e) hz
    rw [contactLift_coeff,if_pos rfl] at hz'
    exact (mem_support_iff.mp he) hz'
  have hmin := Polynomial.natTrailingDegree_le_of_ne_zero hc
  have := hHlow e he
  omega
end
end K1_11
end
