import ProximityPrize.SubmissionLower.AffineMotion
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



variable {G A₀ B₁ C₁ Δ W : MvPolynomial Coord E}

theorem Flow.generated (hf : Flow φ d₀ D₀) (hφ : Fractions φ.toRingHom)
    (hz : D₀ z = 0) (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z}) (y : Φ) :
    y ∈ IntermediateField.adjoin (base φ 2) {z} := by
  let L := IntermediateField.adjoin (base φ 2) ({z} : Set Φ)
  have hc : floorRing φ ≤ L.toSubalgebra := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs)
  have hr : D₀ (axis φ 2) ∈ L := by
    refine IntermediateField.adjoin_induction (F:=base φ 2)
      (motive:=fun x _ => D₀ x ∈ L) ?_ (fun e => hc (hf.polynomial e)) ?_ ?_ ?_ hs
    · rintro _ rfl; rw [hz]; exact zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro a ha hu; rw [D₀.leibniz_inv,smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hu
    intro a b ha hb hu hv
    rw [D₀.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem ha hv) (mul_mem hb hu)
  have ht (i : Coord) : axis φ i ∈ L := by
    by_cases h : i=3
    · subst i; rw [hf.next 2 (by decide)] at hr; exact hr
    exact hc (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P ∈ L := by
    induction P using MvPolynomial.induction_on with
    | C e => exact hc (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (ht i)
  obtain ⟨P,Q,hq,he⟩ := hφ y
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

theorem low_injective (hp : Banner.principal φ H) (hH : φ (pderiv 3 H) ≠ 0)
    (hP : active P 2) (hQ : active Q 2) (he : φ P = φ Q) : P=Q := by
  have hh : H ∣ P-Q := (hp _).mp (by rw [map_sub,he,sub_self])
  have hd : H.degreeOf 3 ≠ 0 := degree_if_partial (fun h => hH (by rw [h,map_zero]))
  obtain ⟨F,hF⟩ := hh
  by_contra ht
  have hn : H*F ≠ 0 := by rw [←hF]; exact sub_ne_zero.mpr ht
  have h := (degreeOf_sub_le 3 P Q)
  rw [Graph.last_free hP,Graph.last_free hQ,hF,
    degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
  omega

theorem Flow.clear_square (hf : Flow φ d₀ D₀)
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pderiv 3 H) ≠ 0)
    (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hg : φ G ≠ 0) (hΔ : active Δ 2) (hu : active W 2)
    (hb : φ B₁ ∈ floorRing φ) (hc : φ C₁ ∈ floorRing φ)
    (he : φ G ^ 2 = φ Δ)
    (hw : φ W = φ G * (φ B₁ * D₀ (φ G) + φ C₁)) :
    ∃ Q : MvPolynomial Coord E, active Q 1 ∧ Q ≠ 0 ∧ Δ ∣ W^2 * Q := by
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hH) 2
  have hq {x : Φ} (hu : x ∈ floorRing φ) :
      ∃ q : Polynomial (base φ 2), Polynomial.aeval (axis φ 2) q = x := by
    rw [floorRing,Algebra.adjoin_singleton_eq_range_aeval] at hu
    exact hu
  obtain ⟨q,hq₁⟩ := hq (floor_active φ hΔ)
  obtain ⟨a,ha⟩ := hq (floor_active φ hu)
  obtain ⟨b,hb⟩ := hq hb
  obtain ⟨c,hc⟩ := hq hc
  obtain ⟨e,he'⟩ := RegularMotion.squared_divisibility ht hz hx hf.polynomial
    (hf.generated hφ hz hs (φ G)) hg (he.trans hq₁.symm)
    (A:=a) (B:=b) (C:=c) (by rw [ha,hb,hc,hw])
  have hval : φ W ^ 2 = φ Δ * Polynomial.aeval (axis φ 2) e := by
    rw [←ha,←hq₁,←map_pow,he',map_mul]
  have hfe : Polynomial.aeval (axis φ 2) e ∈ floorRing φ := by
    rw [floorRing,Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨_,rfl⟩
  obtain ⟨P,Q,hp₀,hq₀,hn,hv⟩ := chart_floor hfe
  refine ⟨Q,hq₀,fun h => hn (by rw [h,map_zero]),P,?_⟩
  rw [sq]
  apply low_injective hp hH (mult_active (mult_active hu hu) (hq₀.weaken (by decide)))
    (mult_active hΔ hp₀)
  rw [map_mul,map_mul,map_mul,hv,←sq,hval,mul_assoc]

end Aster71.Plane
end
end

