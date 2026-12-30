-- Ported from Harry0597 (65f503b22)
import ProximityPrize.SubmissionLower.ContactTransfer
import ProximityPrize.SubmissionLower.ContactEmbed
import Mathlib.Algebra.MvPolynomial.PDeriv
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical
variable {K : Type} [Field K]

def base (K : Type) [Field K] : MvPolynomial (Fin 3) K →+* (Polynomial (Param K)) :=
  (Polynomial.mapRingHom (ι K)).comp (MvPolynomial.finSuccEquiv K 2).toRingEquiv.toRingHom

theorem base_apply (A : MvPolynomial (Fin 3) K) :
    base K A = (MvPolynomial.finSuccEquiv K 2 A).map (ι K) := rfl

theorem base_injective (K : Type) [Field K] : Function.Injective (base K) := by
  intro A B h
  exact (MvPolynomial.finSuccEquiv K 2).injective
    (Polynomial.map_injective (ι K) (IsFractionRing.injective ..) h)

theorem base_degree (A : MvPolynomial (Fin 3) K) :
    (base K A).natDegree = MvPolynomial.degreeOf 0 A := by
  rw [base_apply,natDegree_map_eq_of_injective (IsFractionRing.injective ..),
    MvPolynomial.natDegree_finSuccEquiv]

@[simp] theorem base_C (x : K) :
    base K (MvPolynomial.C x) = C (ι K (MvPolynomial.C x)) := by
  rw [base_apply,MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.map_C]

@[simp] theorem base_X_zero : base K (MvPolynomial.X 0) = Polynomial.X := by
  rw [base_apply,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X]

@[simp] theorem base_X_succ (j : Fin 2) :
    base K (MvPolynomial.X j.succ) = C (ι K (MvPolynomial.X j)) := by
  rw [base_apply,MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C]

theorem base_derivative (A : MvPolynomial (Fin 3) K) :
    derivative (base K A) = base K (MvPolynomial.pderiv 0 A) := by
  induction A using MvPolynomial.induction_on with
  | C c => rw [base_C,derivative_C,MvPolynomial.pderiv_C,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X a i ha =>
    rw [map_mul,derivative_mul,ha,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    cases i using Fin.cases with
    | zero => rw [base_X_zero,derivative_X,MvPolynomial.pderiv_X_self,map_one]
    | succ j =>
      rw [base_X_succ,derivative_C,MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j),map_zero]

end Koala29.Contact.Rational
end
end

section
set_option maxHeartbeats 1500000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open MvPolynomial
variable {K : Type} [Field K]
local notation "VV" => MvPolynomial (Fin 3) K

/-- Clearing the reduced representation retains the derivative factor. -/
theorem cleared_derivative (L T U W g den num : VV)
    (hden : g*den = 2*L)
    (hnum : g*num =
      T*L*U + T*L*pderiv 0 T - W*L^2 - T^2*pderiv 0 L) :
    L ∣ den*(-T)^2*pderiv 0 L := by
  refine ⟨den*(T*U+T*pderiv 0 T-W*L)-2*num,?_⟩
  linear_combination den * hnum - num * hden

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical
variable {K E : Type} [Field K] [Field E] {P Q : (Polynomial (Polynomial K))} {ρ : (Polynomial K) →+* E} {δ : (Polynomial E)}

def SmallFactors (Q : (Polynomial (Polynomial K))) : Prop :=
  (∀ R, Prime R → R ∣ Q → R.natDegree ≤ 1) ∨
  ∃ (u : (Polynomial K)) (R : (Polynomial (Polynomial K))) (e : ℕ), Q = C u * R^e ∧ Prime R ∧
    R.natDegree = 2 ∧ (e=1 ∨ e=2)

private theorem small_derivative {A : (Polynomial E)}
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 4 → (n : E) ≠ 0)
    (ha : 0 < A.natDegree) (hb : A.natDegree ≤ 4) : derivative A ≠ 0 := by
  intro h
  have h₀ := congrArg (fun p : (Polynomial E) => p.coeff (A.natDegree-1)) h
  change (derivative A).coeff _ = (0 : (Polynomial E)).coeff _ at h₀
  rw [coeff_derivative,coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha] at h₀
  have hh : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ha)
  exact (mul_ne_zero hh (hchar _ ha hb)) h₀

private theorem partial_derivative {A B : (Polynomial E)} (hc : IsCoprime A B)
    (hd : A*B ∣ δ * derivative (A*B)) : A ∣ δ * derivative A := by
  have hd' := (dvd_mul_right A B).trans hd
  rw [derivative_mul,mul_add,←mul_assoc] at hd'
  have hu : A ∣ δ * (A * derivative B) := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  exact hc.dvd_of_dvd_mul_right ((dvd_add_left hu).mp hd')

/-- A nonlinear prime either occurs twice and uses the whole width, or is
coprime to the quotient and accounts for the whole reduced denominator. -/
theorem small_factors (hρ : Function.Injective ρ)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 4 → (n : E) ≠ 0)
    (hq : Q ≠ 0) (hq₄ : Q.natDegree ≤ 4)
    (hd : δ ≠ 0) (hd₂ : δ.natDegree ≤ 2)
    (hdiv : Q.map ρ ∣ δ * derivative (Q.map ρ)) :
    SmallFactors Q := by
  unfold SmallFactors
  by_cases h : ∀ R, Prime R → R ∣ Q → R.natDegree ≤ 1
  · exact .inl h
  right
  push Not at h
  obtain ⟨R,hr,hRQ,h₂⟩ := h
  obtain ⟨A,rfl⟩ := hRQ
  have ha := right_ne_zero_of_mul hq
  rw [natDegree_mul hr.ne_zero ha] at hq₄
  by_cases hrA : R ∣ A
  · obtain ⟨B,rfl⟩ := hrA
    rw [natDegree_mul hr.ne_zero (right_ne_zero_of_mul ha)] at hq₄
    refine ⟨B.coeff 0,R,2,?_,hr,by omega,Or.inr rfl⟩
    rw [←eq_C_of_natDegree_eq_zero (show B.natDegree = 0 by omega)]
    ring
  have hr₀ : 0 < R.natDegree := by omega
  have hs := coprime_map hρ hr₀ (hr.irreducible.isRelPrime_iff_not_dvd.mpr hrA)
  have hnr : (R.map ρ).natDegree = R.natDegree := natDegree_map_eq_of_injective hρ R
  have hna : (A.map ρ).natDegree = A.natDegree := natDegree_map_eq_of_injective hρ A
  have hrr : IsCoprime (R.map ρ) (derivative (R.map ρ)) := by
    rw [derivative_map]
    refine coprime_map hρ hr₀ (hr.irreducible.isRelPrime_iff_not_dvd.mpr ?_)
    intro hrd
    have hne : derivative R ≠ 0 := by
      intro he
      have hh := small_derivative (A:=R.map ρ) hchar (by omega) (by omega)
      exact hh (by rw [derivative_map,he,Polynomial.map_zero])
    exact (natDegree_derivative_lt hr₀.ne').not_ge (natDegree_le_of_dvd hrd hne)
  rw [Polynomial.map_mul] at hdiv
  have hdr := hrr.dvd_of_dvd_mul_right (partial_derivative hs hdiv)
  have hle := natDegree_le_of_dvd hdr hd
  have hdeg : R.natDegree = 2 := by omega
  refine ⟨A.coeff 0,R,1,?_,hr,hdeg,Or.inl rfl⟩
  have ha₀ : A.natDegree = 0 := by
    by_contra hpos
    have hne := small_derivative (A:=A.map ρ) hchar (by omega) (by omega)
    rw [mul_comm (R.map ρ) (A.map ρ)] at hdiv
    have haa := partial_derivative hs.symm hdiv
    obtain ⟨B,hB⟩ := hdr
    rw [hB,mul_assoc] at haa
    rw [hB] at hd hd₂
    have hn := right_ne_zero_of_mul hd
    rw [natDegree_mul (left_ne_zero_of_mul hd) hn] at hd₂
    have ht := natDegree_le_of_dvd (hs.symm.dvd_of_dvd_mul_left haa) (mul_ne_zero hn hne)
    rw [natDegree_mul hn hne] at ht
    have := natDegree_derivative_lt (p:=A.map ρ) (by omega)
    omega
  rw [pow_one,←eq_C_of_natDegree_eq_zero ha₀,mul_comm]

end Koala29.Contact.Rational
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical
variable {K E : Type} [Field K] [Field E]
local notation "V₃" => MvPolynomial (Fin 3) E

theorem bi_base (v : V₃) :
    bi E (MvPolynomial.rename (![0,3,4] : Fin 3 → Fin 5) v) = C (base E v) := by
  let b : Fin 3 → Fin 5 := ![0,3,4]
  have h : (bi E).comp (MvPolynomial.rename b).toRingHom = C.comp (base E) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change bi E (MvPolynomial.rename b (MvPolynomial.C c)) = C (base E (MvPolynomial.C c))
      rw [MvPolynomial.rename_C,bi_C,base_C]
    intro i
    change bi E (MvPolynomial.rename b (MvPolynomial.X i)) = C (base E (MvPolynomial.X i))
    rw [MvPolynomial.rename_X,bi_X]
    cases i using Fin.cases with
    | zero => rw [base_X_zero]; rfl
    | succ j => rw [base_X_succ]; fin_cases j <;> rfl
  exact DFunLike.congr_fun h v

theorem bi_base_linear {Q P : (Polynomial (Param E))} {w : E} {L J : V₃}
    (h : bi E (MvPolynomial.C w *
        (MvPolynomial.rename (![0,3,4] : Fin 3 → Fin 5) L * MvPolynomial.X 1 +
          MvPolynomial.rename (![0,3,4] : Fin 3 → Fin 5) J)) = C Q * Polynomial.X + C P) :
    Q = C (ι E (MvPolynomial.C w)) * base E L ∧
    P = C (ι E (MvPolynomial.C w)) * base E J := by
  rw [_root_.map_mul,bi_C,_root_.map_add,_root_.map_mul,bi_base,bi_base,bi_X] at h
  change C (C (ι E (MvPolynomial.C w))) * (C (base E L) * Polynomial.X + C (base E J)) =
    C Q * Polynomial.X + C P at h
  constructor
  · have hc := congrArg (fun f : (Polynomial (Polynomial (Param E))) => f.coeff 1) h.symm
    simpa [coeff_C_mul,coeff_add,coeff_C_mul_X,coeff_C] using hc
  have hc := congrArg (fun f : (Polynomial (Polynomial (Param E))) => f.coeff 0) h.symm
  simpa [coeff_C_mul,coeff_add,coeff_C_mul_X,coeff_C] using hc

theorem descend {P Q : (Polynomial (Polynomial K))} {ρ : (Polynomial K) →+* Param E} {w : Param E} {L J den : V₃}
    (hρ : Function.Injective ρ) (hw : w ≠ 0)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 4 → (n : E) ≠ 0)
    (hQ : Q.map ρ = C w * base E L) (hP : P.map ρ = C w * base E J)
    (hne : Q ≠ 0) (hc : IsRelPrime P Q)
    (hL : L ≠ 0) (hd : den ≠ 0)
    (hdiv : L ∣ den*J^2*MvPolynomial.pderiv 0 L)
    (h₄ : MvPolynomial.degreeOf 0 L ≤ 4) (h₂ : MvPolynomial.degreeOf 0 den ≤ 2) :
    SmallFactors Q := by
  have h₀ : base E L ≠ 0 := (map_ne_zero_iff _ (base_injective E)).mpr hL
  have hδ : base E den ≠ 0 := (map_ne_zero_iff _ (base_injective E)).mpr hd
  have hq₄ : Q.natDegree ≤ 4 := by
    rw [←natDegree_map_eq_of_injective hρ,hQ,natDegree_mul (C_ne_zero.mpr hw) h₀,
      natDegree_C,zero_add,base_degree]
    exact h₄
  have hc' (n : ℕ) (hn : 0 < n) (hn' : n ≤ 4) : (n : Param E) ≠ 0 := by
    have hi := (ι E).comp (MvPolynomial.C (σ:=Fin 2))
    simpa only [map_natCast] using (map_ne_zero_iff hi hi.injective).mpr (hchar n hn hn')
  by_cases pos : 0 < Q.natDegree
  case neg =>
    exact Or.inl fun R _ h => (natDegree_le_of_dvd h hne).trans (by omega)
  refine small_factors hρ hc' hne hq₄ hδ (by rw [base_degree]; exact h₂) ?_
  apply cancel_numerator hρ pos hc.symm
  have h := map_dvd (base E) hdiv
  rw [_root_.map_mul,_root_.map_mul,_root_.map_pow,←base_derivative] at h
  rw [hQ,hP,derivative_mul,derivative_C,zero_mul,zero_add]
  obtain ⟨a,ha⟩ := h
  refine ⟨(C w)^2*a,?_⟩
  linear_combination (C w)^3 * ha

end Koala29.Contact.Rational
end
end

section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open MvPolynomial
open scoped Polynomial Classical
variable {k E : Type} [Field k] [Field E]
local notation "V₃" => MvPolynomial (Fin 3) E

theorem classify_linear {P Q : (Polynomial (Polynomial (Param k)))} {ρ : (Polynomial (Param k)) →+* Param E}
    {A H F : Global E} {u w : E} {L J den : V₃}
    (hρ : Function.Injective ρ)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 4 → (n : E) ≠ 0)
    (hw : w ≠ 0) (hu : u ≠ 0)
    (htr : A = MvPolynomial.C w * F) (he : H = MvPolynomial.C u * F)
    (hlin : H = rename (![0,3,4] : Fin 3 → Fin 5) L * MvPolynomial.X 1 +
      rename (![0,3,4] : Fin 3 → Fin 5) (-J))
    (hb : bi E A = Polynomial.C (Q.map ρ) * Polynomial.X + Polynomial.C (P.map ρ))
    (hrel : Q ≠ 0 ∧ IsRelPrime P Q)
    (hL : L ≠ 0) (hd : den ≠ 0)
    (hdv : L ∣ den*J^2*pderiv 0 L)
    (hd₄ : degreeOf 0 L ≤ 4)
    (hsmall : degreeOf 0 den ≤ 2) :
    SmallFactors Q := by
  have htr' : A = MvPolynomial.C (w/u) * H := by
    rw [htr,he,←mul_assoc,←map_mul,div_mul_cancel₀ w hu]
  rw [htr',hlin] at hb
  obtain ⟨hQ,hP⟩ := bi_base_linear (L:=L) (J:=-J) hb
  have hn : ι E (MvPolynomial.C (w/u)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.C_injective ..)).mpr (div_ne_zero hw hu))
  exact descend hρ hn hchar hQ hP hrel.1 hrel.2 hL hd (by rw [neg_sq]; exact hdv) hd₄ hsmall

end Koala29.Contact.Rational
end
end
