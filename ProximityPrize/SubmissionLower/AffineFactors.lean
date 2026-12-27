import ProximityPrize.SubmissionLower.AffineHalf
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

theorem peel (P Q : MvPolynomial Coord E) :
    ∃ R S T, P = R*S ∧ Q = R*T ∧ IsRelPrime S T := by
  letI : GCDMonoid (MvPolynomial Coord E) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨S,T,hp,hq,hg⟩ := extract_gcd P Q
  exact ⟨_,S,T,hp,hq,fun d hd he => isUnit_iff_dvd_one.mpr ((dvd_gcd hd he).trans hg.dvd)⟩

theorem divisible_velocity (ha : A₁ ≠ 0) (ha' : A₁ = A₀ * A₂) (hb : B₁ = A₀ * B₂)
    (hrel : IsRelPrime A₂ B₂) (hΔ : P * (A₀ * Q) = B₁^2 - A₁ * C₁)
    (hw : W₁ * (A₀ * Q) = A₁ * L₁ - B₁ * F₁) :
    Q ∣ L₁ * B₁ - F₁ * C₁ := by
  rw [ha'] at ha
  have hn := left_ne_zero_of_mul ha
  have hn' := right_ne_zero_of_mul ha
  have h : B₂*(W₁*B₁+F₁*P) = A₂*(L₁*P+W₁*C₁) := by
    apply mul_left_cancel₀ hn
    rw [←mul_assoc,←mul_assoc,←hb,←ha']
    linear_combination W₁ * hΔ.symm + P * hw
  have hs : A₂ ∣ W₁*B₁+F₁*P := hrel.dvd_of_dvd_mul_left ⟨_,h⟩
  obtain ⟨U,hU⟩ := hs
  refine ⟨U,?_⟩
  rw [←ha'] at ha
  apply mul_left_cancel₀ ha
  calc
    _ = (A₀*Q)*(W₁*B₁+F₁*P) := by linear_combination B₁ * hw.symm - F₁ * hΔ
    _ = _ := by rw [hU,ha']; ring

theorem common_sheet (ha : A₁ ≠ 0) (hΔ : B₁^2 - A₁ * C₁ ≠ 0)
    (hc : B₁^2 - A₁ * C₁ ∣ (A₁ * L₁ - B₁ * F₁)^2 * W) :
    ∃ R P Q U V : MvPolynomial Coord E, R ∣ A₁ ∧ IsRelPrime P U ∧
      P * (R*Q) = B₁^2 - A₁ * C₁ ∧ P ∣ R*Q*W ∧
      U * (R*Q) = A₁ * L₁ - B₁ * F₁ ∧ Q * V = L₁ * B₁ - F₁ * C₁ := by
  obtain ⟨R,J,K,hJ,hK,hrel⟩ := peel A₁ B₁
  obtain ⟨X₀,hX⟩ : R ∣ B₁^2 - A₁*C₁ :=
    dvd_sub (dvd_pow ⟨_,hK⟩ (by decide)) (dvd_mul_of_dvd_left ⟨_,hJ⟩ _)
  obtain ⟨Y₀,hY⟩ : R ∣ A₁ * L₁ - B₁ * F₁ :=
    dvd_sub (dvd_mul_of_dvd_left ⟨_,hJ⟩ _) (dvd_mul_of_dvd_left ⟨_,hK⟩ _)
  obtain ⟨Q,P,U,hP,hU,hpu⟩ := peel X₀ Y₀
  have h₁ : P * (R*Q) = B₁^2 - A₁ * C₁ := by rw [hX,hP]; ring
  have h₂ : U * (R*Q) = A₁ * L₁ - B₁ * F₁ := by rw [hY,hU]; ring
  obtain ⟨V,hV⟩ := divisible_velocity ha hJ hK hrel h₁ h₂
  refine ⟨R,P,Q,U,V,⟨_,hJ⟩,hpu,h₁,?_,h₂,hV.symm⟩
  rw [←h₁] at hΔ hc
  rw [←h₂,mul_comm P,mul_pow,show U^2*(R*Q)^2*W = (R*Q)*((R*Q*W)*U^2) by ring] at hc
  exact hpu.pow_right.dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left (right_ne_zero_of_mul hΔ)).mp hc)

theorem val_bound (P : MvPolynomial Coord E) :
    2 * P.degreeOf 2 ≤ P.weightedTotalDegree Fin.val := by
  rw [degreeOf_eq_sup]
  rw [mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  refine Finset.sup_le fun ν hν => Nat.le_div_iff_mul_le (by decide : 0<2) |>.mpr ?_
  have hi := split_weight (by decide : (2:Coord) ≠ 3) Fin.val ν
  exact le_trans (Nat.le_add_right _ (ν 3 * (3:Coord).val)) <| le_trans hi <|
    Finset.le_sup (f:=Finsupp.weight Fin.val) hν

theorem affine_small (hn : P*Q ≠ 0) (hd : P.degreeOf 2 < Q.degreeOf 2)
    (hi : 2 ≤ (P*Q).degreeOf 2) (hw : (P*Q).weightedTotalDegree Fin.val ≤ 6) :
    P.weightedTotalDegree Fin.val ≤ 2 ∧ 2 ≤ Q.degreeOf 2 := by
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hi
  rw [weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hw
  have hh := val_bound Q
  omega

end Aster71.Plane
end
end

