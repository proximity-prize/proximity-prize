import ProximityPrize.SubmissionLower.Arc029
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.RatFunc.AsPolynomial

set_option linter.all false
set_option Elab.async false

section UnitAffineMotion
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Aster71.RegularMotion
open Polynomial
variable {K Φ : Type} [Field K] [Field Φ] [Algebra K Φ]
variable {z x y : Φ} {D : Derivation ℤ Φ Φ}
local notation "ι" => algebraMap K Φ


/-- Over a chart containing the invariant parameter, a reduced presentation of y
also has its inverse denominator on the chart. -/
theorem regular_at (B : Subring Φ) (hz : Transcendental K z) (hz' : z ∈ B) (hd : D z = 0)
    (hK : ∀ a : K, ι a ∈ B) (hdK : ∀ a : K, D (ι a) ∈ B)
    (hy : y ∈ IntermediateField.adjoin K {z}) (hB : y ∈ B) : D y ∈ B := by
  have hp (f : K[X]) : aeval z f ∈ B ∧ D (aeval z f) ∈ B := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add,map_add]
      exact ⟨add_mem hf.1 hg.1,add_mem hf.2 hg.2⟩
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
      refine ⟨mul_mem (hK a) (pow_mem hz' n),?_⟩
      rw [D.leibniz,D.leibniz_pow,hd,smul_zero,smul_zero,smul_zero,zero_add,smul_eq_mul]
      exact mul_mem (pow_mem hz' n) (hdK a)
  obtain ⟨R,hR⟩ := Plane.transfer_rat hz
  obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_simple_iff K y).mp hy
  let f := aeval (RatFunc.X : RatFunc K) r / aeval (RatFunc.X : RatFunc K) s
  have hf : R f = y := by
    rw [he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
  have h₁ : aeval z f.denom ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr f.denom_ne_zero
  have h₂ : y=aeval z f.num/aeval z f.denom := by
    rw [←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
    simpa only [RatFunc.aeval_X_left_eq_algebraMap,RatFunc.num_div_denom] using hf.symm
  have h₃ : (aeval z f.denom)⁻¹ ∈ B := by
    obtain ⟨u,v,huv⟩ := f.isCoprime_num_denom
    have hc := congrArg (aeval z (R:=K)) huv
    rw [map_add,map_mul,map_mul,map_one,←(eq_div_iff h₁).mp h₂,←mul_assoc,←add_mul] at hc
    rw [inv_eq_of_mul_eq_one_left hc]
    exact add_mem (mul_mem (hp u).1 hB) (hp v).1
  rw [h₂,div_eq_mul_inv,D.leibniz,D.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem (hp _).1 (mul_mem (neg_mem (pow_mem h₃ 2)) (hp _).2))
    (mul_mem h₃ (hp _).2)

theorem regular_valuation (B : ValuationSubring Φ) (hz : Transcendental K z) (hd : D z = 0)
    (hK : ∀ a : K, ι a ∈ B) (hdK : ∀ a : K, D (ι a) ∈ B)
    (hy : y ∈ IntermediateField.adjoin K {z}) (hB : y ∈ B) : D y ∈ B := by
  rcases B.mem_or_inv_mem z with h|h
  · exact regular_at B.toSubring hz h hd hK hdK hy hB
  have ht : Transcendental K z⁻¹ := fun hx => hz (IsAlgebraic.inv_iff.mp hx)
  have he : IntermediateField.adjoin K {z} ≤ IntermediateField.adjoin K {z⁻¹} := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using (IntermediateField.adjoin K {z⁻¹}).inv_mem
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton z⁻¹))
  exact regular_at B.toSubring ht h (by rw [D.leibniz_inv,hd,smul_zero]) hK hdK (he hy) hB

theorem integral_from_places {R : Type} [CommRing R] [Algebra R Φ] {w : Φ}
    (h : ∀ B : ValuationSubring Φ, (∀ a, algebraMap R Φ a ∈ B) → w ∈ B) :
    IsIntegral R w := by
  let S := (integralClosure R Φ).toSubring
  haveI : IsIntegrallyClosedIn S Φ := inferInstanceAs (IsIntegrallyClosedIn (integralClosure R Φ) Φ)
  change w ∈ S
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R:=S), Subring.mem_iInf]
  intro B
  exact h B.1 (fun a => B.2 (show algebraMap R Φ a ∈ S from isIntegral_algebraMap))

/-- The derivative of an element integral over the affine line stays integral when the
coefficient field moves polynomially on that line and the parameter is constant. -/
theorem derivative_integral {R : Type} [CommRing R] [Algebra R Φ]
    (hz : Transcendental K z) (hd : D z = 0)
    (hK : ∀ a : K, IsIntegral R (ι a)) (hdK : ∀ a : K, IsIntegral R (D (ι a)))
    (hy : y ∈ IntermediateField.adjoin K {z}) (hB : IsIntegral R y) :
    IsIntegral R (D y) := by
  apply integral_from_places
  intro V hV
  have hmem {a : Φ} (ha : IsIntegral R a) : a ∈ V := by
    let j : R →+* V := (algebraMap R Φ).codRestrict V hV
    letI : Algebra R V := j.toAlgebra
    haveI : IsScalarTower R V Φ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Subring.isIntegrallyClosedIn_iff.mp
      (inferInstance : IsIntegrallyClosedIn V Φ) (ha.tower_top (A:=V))
  exact regular_valuation V hz hd (fun a => hmem (hK a)) (fun a => hmem (hdK a)) hy (hmem hB)

theorem squared_divisibility (hz : Transcendental K z) (hd : D z = 0)
    (hx : Transcendental K x) (hD : ∀ a : K, D (ι a) ∈ Algebra.adjoin K {x})
    (hy : y ∈ IntermediateField.adjoin K {z}) (hny : y ≠ 0)
    {A B C Δ : K[X]} (he : y^2 = aeval x Δ)
    (hu : aeval x A = y * (aeval x B * D y + aeval x C)) :
    Δ ∣ A^2 := by
  letI : Algebra K[X] Φ := (aeval x (R:=K)).toRingHom.toAlgebra
  have int (p : K[X]) : IsIntegral K[X] (aeval x p) :=
    isIntegral_algebraMap (R:=K[X]) (A:=Φ) (x:=p)
  have hc : IsIntegral K[X] y := IsIntegral.of_pow (n:=2) (by decide) (by rw [he];exact int Δ)
  have hw : IsIntegral K[X] (D y) := by
    refine derivative_integral hz hd (fun a => ?_) (fun a => ?_) hy hc
    · simpa only [aeval_C] using int (Polynomial.C a)
    have h := hD a
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨p,hp⟩ := h
    exact hp ▸ int p
  let F : Φ := (aeval x B * D y + aeval x C)^2
  have hf : IsIntegral K[X] F := (((int B).mul hw).add (int C)).pow 2
  have heq : aeval x (A^2) = aeval x Δ * F := by rw [map_pow,hu,mul_pow,he]
  obtain ⟨j,hj⟩ := Plane.transfer_rat hx
  letI : Algebra (RatFunc K) Φ := j.toRingHom.toAlgebra
  have hmap (p : K[X]) : j (algebraMap K[X] (RatFunc K) p) = aeval x p := by
    rw [←RatFunc.aeval_X_left_eq_algebraMap,←hj,aeval_algHom_apply]
  haveI : IsScalarTower K[X] (RatFunc K) Φ :=
    IsScalarTower.of_algebraMap_eq fun p => (hmap p).symm
  let e := algebraMap K[X] (RatFunc K) (A^2) / algebraMap K[X] (RatFunc K) Δ
  have he' : j e = F := by
    unfold e
    rw [map_div₀,hmap,hmap,heq,mul_div_cancel_left₀]
    exact he ▸ pow_ne_zero 2 hny
  have hi : IsIntegral K[X] e := by
    apply IsIntegral.tower_bot (B:=Φ) (A:=RatFunc K) j.injective
    change IsIntegral K[X] (j e)
    rwa [he']
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨q,(transcendental_iff_injective.mp hx) ?_⟩
  rw [map_mul,heq,←he',←hq,hmap]

end Aster71.RegularMotion
end
end UnitAffineMotion

section UnitAffineSheet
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
end UnitAffineSheet

section UnitAffineHalf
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

theorem descended (ht : Transcendental K z) (hr : y ∈ IntermediateField.adjoin K {z})
    (a : K) (h : y^2 = algebraMap K Φ a) : ∃ c : K, y = algebraMap K Φ c := by
  obtain ⟨R,hR⟩ := transfer_rat ht
  obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_simple_iff K y).mp hr
  let f := Polynomial.aeval (RatFunc.X : RatFunc K) r / Polynomial.aeval (RatFunc.X : RatFunc K) s
  have hf : R f = y := by
    rw [he,←hR,Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply,←map_div₀]
  have hsq : f ^ 2 = algebraMap K (RatFunc K) a := by
    apply R.injective
    change R (f^2) = R _
    rw [map_pow,hf,h,R.commutes]
  have hc : ∃ c : K, f = RatFunc.C c := by
    by_contra ht'
    apply RatFunc.transcendental_of_ne_C f ht'
    exact (IsIntegral.of_pow (n:=2) (by decide)
      (by rw [hsq];exact isIntegral_algebraMap)).isAlgebraic
  obtain ⟨c,hc⟩ := hc
  exact ⟨c,by rw [←hf,hc,← RatFunc.algebraMap_eq_C,R.commutes]⟩

theorem short_base (φ : MvPolynomial Coord E →ₐ[E] Φ) (hp : active P 1) : φ P ∈ base φ 2 := by
  rw [as_sum P,map_sum]
  refine (base φ 2).sum_mem fun ν hν => ?_
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod]
  refine (base φ 2).mul_mem ((φ.commutes _).symm ▸ (base φ 2).algebraMap_mem _) ?_
  refine (base φ 2).prod_mem fun i hi => ?_
  rw [map_pow]
  have hh : i ≤ 1 := hp i ((mem_vars_iff_mem_support i).mpr ⟨ν,hν,hi⟩)
  exact pow_mem (base_axis (j:=i) φ ⟨by omega,by omega⟩) _

theorem low_shorten (hp : active P 2) (hd : P.degreeOf 2 = 0) : active P 1 := by
  intro i hi
  have h := hp i hi
  have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
  by_contra he
  have hh : i=2 := by omega
  exact hn (hh.symm ▸ hd)

theorem low_ne (hp : Banner.principal φ H) (hH : φ (pderiv 3 H) ≠ 0)
    (hu : active P 2) (hn : P ≠ 0) : φ P ≠ 0 :=
  fun h => hn (low_injective hp hH hu (kept_iff.mp WeightCap.zero) (by rw [h,map_zero]))

theorem quadratic_out (hp : Banner.principal φ H) (hd : H.degreeOf 3 = 2)
    (hg : G.degreeOf 3 = 1) : φ G ∉ floorRing φ := by
  intro hu
  obtain ⟨P,Q,hp₀,hq₀,hn,hv⟩ := chart_floor hu
  have hq : Q ≠ 0 := fun h => hn (by rw [h,map_zero])
  have hg' : G ≠ 0 := by intro h; simp [h] at hg
  have hdg : (G*Q).degreeOf 3 = 1 := by
    rw [degreeOf_mul_eq hg' hq,hg,Graph.last_free (hq₀.weaken (by decide))]
  have hgq : G*Q ≠ P := by intro h; rw [h,Graph.last_free hp₀] at hdg; contradiction
  obtain ⟨F,hF⟩ := (hp (G*Q-P)).mp (by rw [map_sub,map_mul,hv,sub_self])
  have hn' : H*F ≠ 0 := by rw [←hF]; exact sub_ne_zero.mpr hgq
  have h := degreeOf_sub_le 3 (G*Q) P
  rw [hdg,Graph.last_free hp₀,hF,degreeOf_mul_eq (left_ne_zero_of_mul hn')
    (right_ne_zero_of_mul hn'),hd] at h
  omega

theorem low_factor (hp : active (P*Q) 2) (hn : P*Q ≠ 0) : active P 2 ∧ active Q 2 := by
  have hd := Graph.last_free hp
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hd
  constructor <;> intro i hi <;>
    have h := mem_vars_iff_degreeOf_ne_zero.mp hi <;>
    by_contra hb <;> have he : i=3 := by omega
  · rw [he] at h;omega
  · rw [he] at h;omega

theorem Flow.half (hf : Flow φ d₀ D₀)
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pderiv 3 H) ≠ 0)
    (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hg : φ G ≠ 0) (hΔ : active (P*Q) 2) (hr : active W 1) (hw : W ≠ 0)
    (he : φ G ^ 2 = φ (P*Q)) (hc : φ G ∉ floorRing φ)
    (hd : P ∣ Q * W) : P.degreeOf 2 < Q.degreeOf 2 := by
  have hn : φ (P*Q) ≠ 0 := he ▸ pow_ne_zero 2 hg
  have hn' : P*Q ≠ 0 := fun h => hn (by rw [h,map_zero])
  obtain ⟨hl,hr'⟩ := low_factor hΔ hn'
  have hnq := right_ne_zero_of_mul hn'
  have hnp := left_ne_zero_of_mul hn'
  have ha := low_ne hp hH hl hnp
  have hb := low_ne hp hH (hr.weaken (by decide)) hw
  obtain ⟨F,hF⟩ := hd
  have hnf : P*F ≠ 0 := by rw [←hF];exact mul_ne_zero hnq hw
  have hv := mult_active hr' (hr.weaken (by decide : (1:Coord)≤2))
  rw [hF] at hv
  have hew : W.degreeOf 2 = 0 := by
    by_contra hn
    have := hr 2 (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    contradiction
  have hu := congrArg (degreeOf (2:Coord)) hF
  rw [degreeOf_mul_eq hnq hw,hew,degreeOf_mul_eq hnp (right_ne_zero_of_mul hnf)] at hu
  by_contra hle
  have hj := low_shorten (low_factor hv hnf).2 (by omega)
  have hy : φ F / φ W ∈ base φ 2 := div_mem (short_base φ hj) (short_base φ hr)
  have h₀ : (φ G / φ P)^2 = φ F / φ W := by
    rw [div_pow,he,map_mul,div_eq_div_iff (pow_ne_zero 2 ha) hb]
    have h₂ := congrArg φ hF
    rw [map_mul,map_mul] at h₂
    rw [mul_assoc,h₂];ring
  obtain ⟨c,hc'⟩ := descended ht (hf.generated hφ hz hs (φ G/φ P)) ⟨_,hy⟩ h₀
  apply hc
  rw [(div_eq_iff ha).mp hc']
  exact mul_mem (floor_base c.property) (floor_active φ hl)

end Aster71.Plane
end
end
end UnitAffineHalf

section UnitAffineFactors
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
end UnitAffineFactors
