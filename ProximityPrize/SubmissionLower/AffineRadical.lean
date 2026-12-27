import ProximityPrize.SubmissionLower.AffineFactors
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

theorem radical_velocity (hp : P ≠ 0) (hq : Q ≠ 0)
    (hu : IsRelPrime P W₁) (hw : W₁*Q = D (P*Q)) :
    Squarefree P := by
  apply (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hp).mpr
  intro F hF hd
  obtain ⟨G,hG⟩ := hd
  obtain ⟨V,hV,hv⟩ := (FiniteMultiplicity.of_prime_left hF.prime hq).exists_eq_pow_mul_and_not_dvd
  let n := multiplicity F Q
  have he : P*Q = F^(n+2)*(G*V) := by rw [hG,hV,pow_add]; unfold n; ring
  have hi : F^(n+1) ∣ D (P*Q) := by
    rw [he,D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,
      show n + 2 - 1 = n+1 by omega,smul_eq_mul,nsmul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow F (by omega)) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left dvd_rfl _) _) _)
  rw [←hw,hV,pow_succ,mul_left_comm W₁] at hi
  have hh : F ∣ W₁ * V := (mul_dvd_mul_iff_left (pow_ne_zero n hF.ne_zero)).mp hi
  exact hF.not_isUnit (hu ⟨F*G,by rw [hG,mul_assoc]⟩ ((hF.prime.dvd_or_dvd hh).resolve_right hv))

theorem iterated_pole (hp : Squarefree P) (h : P ∣ Q * D P) (j : ℕ) :
    P ∣ Q * (D^[j] P) := by
  have hi : P ∣ Q^j * (D^[j] P) := by
    induction j with
    | zero => simp
    | succ n ih =>
      obtain ⟨V,hV⟩ := ih
      have he := congrArg D hV
      rw [D.leibniz,D.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
      have hy : P ∣ Q * D (Q^n) * (D^[n] P) := by
        have h₀ : Q * D (Q^n) = n * Q^n * D Q := by
          cases n with
          | zero => simp
          | succ t =>
            rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,pow_succ]
            ring
        rw [h₀,show (n: MvPolynomial Coord E)*Q^n*D Q*(D^[n] P) =
          n * D Q * (Q^n*D^[n] P) by ring,hV]
        exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
      rw [Function.iterate_succ_apply',pow_succ]
      have h₀ : P ∣ Q*(Q^n*D (D^[n] P) + (D^[n] P)*D (Q^n)) := by
        rw [he,mul_add,mul_left_comm Q P,mul_left_comm Q V]
        exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right h _)
      rw [mul_add,mul_left_comm Q (D^[n] P),mul_comm (D^[n] P)] at h₀
      rw [mul_comm (Q^n),mul_assoc]
      exact (dvd_add_left hy).mp h₀
  apply (hp.dvd_pow_iff_dvd (by omega : j+1 ≠ 0)).mp
  rw [mul_pow]
  exact dvd_trans hi (mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_pow dvd_rfl (by omega)))

theorem partial_drop [CharP E 2130706433] (hc : P.degreeOf ι < 2130706433)
    (hi : P.degreeOf ι ≠ 0) : pderiv ι P ≠ 0 := by
  obtain ⟨m,hm,hi⟩ := (mem_vars_iff_mem_support ι).mp (mem_vars_iff_degreeOf_ne_zero.mpr hi)
  have he : Finsupp.single ι 1 ≤ m := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨ν,rfl⟩ := exists_add_of_le he
  rw [add_comm] at hm
  have hn := degreeOf_le_iff.mp (le_refl (P.degreeOf ι)) _ hm
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hn
  have hn' : (ν ι : E) + 1 ≠ 0 := by
    rw [← Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  intro h
  have hh := congrArg (fun F : MvPolynomial Coord E => F.coeff ν) h
  change (pderiv ι P).coeff ν = _ at hh
  rw [coeff_pderiv] at hh
  exact mul_ne_zero (mem_support_iff.mp hm) hn' (by simpa using hh)

theorem final_term [CharP E 2130706433] {P : MvPolynomial Coord E} (hp : P ≠ 0) (hn : P.degreeOf ι < 2130706433) :
    ∃ j : ℕ, (pderiv ι)^[j] P ≠ 0 ∧ ((pderiv ι)^[j] P).degreeOf ι = 0 := by
  by_cases h : P.degreeOf ι = 0
  · exact ⟨0,hp,h⟩
  have ht := degreeOf_pderiv_le_sub_one ι P
  obtain ⟨j,hj,he⟩ := final_term (partial_drop hn h) (by omega)
  exact ⟨j+1,by rw [Function.iterate_succ_apply];exact hj,by rw [Function.iterate_succ_apply];exact he⟩
termination_by P.degreeOf ι
decreasing_by omega

theorem short_factor [CharP E 2130706433] (hP : Squarefree P)
    (hn : P*Q ≠ 0) (hu : (P*Q).degreeOf 1 ≤ 4)
    (hd : P*Q ∣ (pderiv 1 (P*Q))^10) : P.degreeOf 1 ≤ 2 := by
  have hp := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  have hh : P ∣ pderiv 1 (P*Q) :=
    (hP.dvd_pow_iff_dvd (by decide : 10 ≠ 0)).mp ((dvd_mul_right ..).trans hd)
  rw [pderiv_mul] at hh
  have h : P ∣ Q * pderiv 1 P := by
    simpa [mul_comm] using ((dvd_add_left (dvd_mul_right P (pderiv 1 Q))).mp
      (show P ∣ Q * pderiv 1 P + P * pderiv 1 Q by simpa [add_comm,mul_comm] using hh))
  rw [degreeOf_mul_eq hp hq] at hu
  obtain ⟨j,hj,hj'⟩ := final_term hp (ι:=1) (by omega)
  let d := (pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ
  have he : P ∣ Q * (pderiv 1)^[j] P := iterated_pole (D:=d) hP h j
  obtain ⟨U,hU⟩ := he
  have hv : P*U ≠ 0 := hU ▸ mul_ne_zero hq hj
  have hm := congrArg (degreeOf (1:Coord)) hU
  rw [degreeOf_mul_eq hq hj,hj',degreeOf_mul_eq hp (right_ne_zero_of_mul hv)] at hm
  omega

end Aster71.Plane
end
end

