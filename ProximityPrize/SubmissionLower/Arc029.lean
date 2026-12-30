import ProximityPrize.SubmissionLower.Arc028
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import ProximityPrize.SubmissionLower.Slateord7_8
import ProximityPrize.SubmissionLower.Arc018
import ProximityPrize.SubmissionLower.Arc025

set_option linter.all false
set_option Elab.async false

section UnitArc029
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterPlaneCommute71 -/
section
/-! Commuting the vertical partial with the jet derivative recovers the two remaining partials. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

def previous (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ δ₀ D₀ : Derivation ℤ Φ Φ) :=
  ⁅δ,D₀⁆ - (⁅δ,D₀⁆ (axis φ 2)) • δ₀

theorem previous_apply (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ δ₀ D₀ : Derivation ℤ Φ Φ)
    (z : Φ) : previous φ δ δ₀ D₀ z =
      δ (D₀ z)-D₀ (δ z)-(⁅δ,D₀⁆ (axis φ 2))*δ₀ z := by
  rw [previous,sub_apply,Derivation.commutator_apply,smul_apply,smul_eq_mul]

theorem previous_vanish (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hd : δ z=0) (hw : δ₀ z=0) (hf : D₀ z=0) :
    previous φ δ δ₀ D₀ z=0 := by
  rw [previous_apply,hd,hw,hf,map_zero,map_zero,mul_zero,sub_zero,sub_zero]

theorem Partial.previous {i j : Coord} (hi : i<2) (hj : j.val=i.val+1)
    (hd : Partial φ j δ) (hw : Partial φ 2 δ₀) (hf : Flow φ d₀ D₀) :
    Partial φ i (Plane.previous φ δ δ₀ D₀) := by
  refine ⟨?_,?_,?_⟩
  · intro c
    rw [previous_apply,hf.start,hd.quiet,hd.quiet,hw.quiet,map_zero,mul_zero,sub_zero,sub_zero]
  · have he : D₀ (axis φ i)=axis φ j :=
      (hf.next i (by omega)).trans (congrArg _ (Fin.ext hj.symm))
    rw [previous_apply,he,hd.own,hd.rest i ⟨by omega,by omega⟩,
      hw.rest i ⟨by omega,by omega⟩,map_zero,mul_zero,sub_zero,sub_zero]
  intro k hk
  obtain ⟨hk,hl⟩ := hk
  by_cases he : k=2
  · subst k
    rw [Plane.previous,sub_apply,smul_apply,hw.own,
      smul_eq_mul,mul_one,sub_self]
  have hm : D₀ (δ (axis φ k))=0 := by
    by_cases hjk : k=j
    · rw [hjk,hd.own,D₀.map_one_eq_zero]
    rw [hd.rest k ⟨hjk,hl⟩,map_zero]
  rw [previous_apply,hm,hw.rest k ⟨he,hl⟩,mul_zero,sub_zero,sub_zero,
    hf.next k (by omega)]
  refine hd.rest _ ⟨?_,?_⟩ <;> intro h <;> have ht := congrArg Fin.val h <;>
    simp only [Fin.val_mk] at ht <;> omega

end Aster71.Plane
end
end

/- AsterPlaneAxes71 -/
section
/-! First integrals that are algebraic over the first two jets are algebraic over the coefficient field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

theorem all_partials [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p)
    (ha : IsAlgebraic (base φ 2) z) (hz : δ z=0) :
    ∀ i : Fin 3,∃ Δ,Partial φ i.castSucc Δ ∧ Δ z=0 := by
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  obtain ⟨W,hw⟩ := last_partial hp hφ hn
  have he : φ H=0 := (hp H).mpr (dvd_refl _)
  have hc := make_cut (w₁:=fun _ => 1) (ι:=2) (by decide) (by decide)
    (by decide) (WeightCap.of_total (le_refl H.totalDegree)) he hn
  have hx : Transcendental (base φ 2) (axis φ 2) :=
    axis_trans (independent hp hn) 2
  have hw' := hc.fixed hφ hx hv hw.base ha
  have hv₁ := Partial.previous (i:=1) (by decide) (by decide) hw hw hD
  have hv₁' := previous_vanish φ hw' hw' (hf _ hz)
  have hu := Partial.previous (i:=0) (by decide) (by decide) hv₁ hw hD
  have hu' := previous_vanish φ hv₁' hw' (hf _ hz)
  intro i
  fin_cases i
  · exact ⟨_,hu,hu'⟩
  · exact ⟨_,hv₁,hv₁'⟩
  exact ⟨_,hw,hw'⟩

theorem constant_of_fixed [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p)
    (hr : Ribbon φ (fun _ => 1) z m t) (hm : 0<m) (ht : H.totalDegree*t<p)
    (ha : IsAlgebraic (base φ 2) z) (hz : δ z=0) : IsAlgebraic E z := by
  refine descend (independent hp hn) fun i => ?_
  obtain ⟨Δ,hΔ,he⟩ := all_partials hp hφ hn hd hv ha hz i
  have hc : Cut φ i.castSucc (fun _ => 1) H.totalDegree :=
    make_cut (by fin_cases i <;> decide) (by decide) (by decide)
      (WeightCap.of_total le_rfl) ((hp H).mpr (dvd_refl _)) hn
  exact hc.algebraic hφ hr hm ht hΔ.base he (hΔ.own.trans_ne one_ne_zero)

end Aster71.Plane
end
end

/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

def Multiplicity (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ) (l : ℕ) :=
  ∀ z,δ z=0 → Transcendental (base φ 2) z →
    ∃ u : Fin l → Φ,LinearIndependent (IntermediateField.adjoin (base φ 2) {z}) u

theorem single (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ) :
    Multiplicity φ δ 1 := by
  intro z _ _
  exact ⟨fun _ => 1,linearIndependent_unique_iff.mpr one_ne_zero⟩

theorem double (h : ∀ z,δ z=0 → Transcendental (base φ 2) z →
    axis φ 2∉IntermediateField.adjoin (base φ 2) {z}) : Multiplicity φ δ 2 := by
  intro z hz ht
  refine ⟨fun i => if i=0 then axis φ 2 else 1,linearIndependent_fin2.mpr ?_⟩
  simp only [one_ne_zero,↓reduceIte]
  refine ⟨one_ne_zero,fun a ha => h z hz ht ?_⟩
  rw [←ha,Algebra.smul_def,mul_one]
  exact a.property

theorem guarded [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p) (ht : H.totalDegree*a<p)
    (hm : Multiplicity φ δ l) (hu : Banner.width H*n < 6*l*(k+1))
    (hh : h≠0) (hr : h∈Banner.roof φ r a b (n+1)) : Guarded E δ h k := by
  intro f hf he hk i
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i) (copies_pos hf) ht ?_ hz
  by_contra hx
  obtain ⟨u,hi⟩ := hm _ hz hx
  have hc : Cut φ 2 Banner.scale (Banner.width H) :=
    make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
      ((hp H).mpr (dvd_refl _)) hn
  have hw := hc.width_bound hφ (ribbon_factor hφ hh hf (last_cap hr) i) (trans_block hx hi)
  change l*copies h f*(2*3)≤_ at hw
  rw [show l*copies h f*(2*3)=6*l*copies h f by ring] at hw
  exact hu.not_ge ((Nat.mul_le_mul_left (6*l) hk).trans hw)

end Aster71.Plane
end
end

/- AsterPlaneRing71 -/
section
/-! Every coefficient in the first two jets has a denominator independent of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

variable {G : Graph E}

def Chart (φ : MvPolynomial Coord E →ₐ[E] Φ) (ι : Coord) (x : Φ) :=
  ∃ P Q,active P ι ∧ active Q 1 ∧ φ Q≠0 ∧ φ P=x*φ Q

theorem mult_active (hp : active P ι) (hq : active Q ι) : active (P*Q) ι :=
  kept_iff.mp ((kept_iff.mpr hp).mul (kept_iff.mpr hq))

theorem Chart.image {ι : Coord} (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hp : active P ι) : Chart φ ι (φ P) :=
  ⟨P,1,hp,kept_iff.mp WeightCap.one,by simp,by simp⟩

theorem Chart.axis {j : Coord} (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hj : j≤ ι) : Chart φ ι (axis φ j) :=
  image φ (by intro i hi;simpa using (show i≤ ι by simp at hi;exact hi.symm ▸ hj))

theorem Chart.plus (hi : 1≤ ι) (hx : Chart φ ι x) (hy : Chart φ ι y) :
    Chart φ ι (x+y) := by
  obtain ⟨P,Q,hp,hq,hQ,hx⟩ := hx
  obtain ⟨A,B,ha,hb,hB,hy⟩ := hy
  refine ⟨P*B+A*Q,Q*B,kept_iff.mp ((kept_iff.mpr (mult_active hp (hb.weaken hi))).add
    (kept_iff.mpr (mult_active ha (hq.weaken hi)))),mult_active hq hb,
    by rw [map_mul];exact mul_ne_zero hQ hB,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,hx,hy]
  ring

theorem Chart.times (hx : Chart φ ι x) (hy : Chart φ ι y) : Chart φ ι (x*y) := by
  obtain ⟨P,Q,hp,hq,hQ,hx⟩ := hx
  obtain ⟨A,B,ha,hb,hB,hy⟩ := hy
  exact ⟨P*A,Q*B,mult_active hp ha,mult_active hq hb,by rw [map_mul];exact mul_ne_zero hQ hB,
    by rw [map_mul,map_mul,hx,hy];ring⟩

theorem Chart.inv (hx : Chart φ 1 x) : Chart φ 1 x⁻¹ := by
  by_cases he : x=0
  · simpa [he] using hx
  obtain ⟨P,Q,hp,hq,hQ,hx⟩ := hx
  exact ⟨Q,P,hq,hp,by rw [hx];exact mul_ne_zero he hQ,
    by rw [hx,←mul_assoc,inv_mul_cancel₀ he,one_mul]⟩

theorem chart_base (hx : x∈base φ 2) : Chart φ 1 x := by
  refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _ => Chart φ 1 x)
    ?_ ?_ (fun _ _ _ _ => Chart.plus le_rfl) (fun _ _ => Chart.inv)
    (fun _ _ _ _ => Chart.times) hx
  · rintro _ ⟨i,hi,rfl⟩
    obtain ⟨hi,hj⟩ := hi
    exact Chart.axis φ (by omega)
  intro e
  rw [←φ.commutes]
  exact Chart.image φ (kept_iff.mp (WeightCap.const e))

def floorRing (φ : MvPolynomial Coord E →ₐ[E] Φ) :=
  Algebra.adjoin (base φ 2) ({axis φ 2} : Set Φ)

theorem chart_floor (hx : x∈floorRing φ) : Chart φ 2 x := by
  refine Algebra.adjoin_induction (p:=fun x _ => Chart φ 2 x)
    ?_ ?_ (fun _ _ _ _ => Chart.plus (by decide)) (fun _ _ _ _ => Chart.times) hx
  · rintro _ rfl
    exact Chart.axis φ le_rfl
  intro e
  obtain ⟨P,Q,hP,hQ,hn,he⟩ := chart_base e.property
  exact ⟨P,Q,hP.weaken (by decide),hQ,hn,he⟩

end Aster71.Plane
end
end

/- AsterPlanePole71 -/
section
/-! Dependence of the separant on the second derivative forces a pole in the third derivative. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

variable {G : Graph E}

theorem degree_if_partial {i : Coord} (hn : pderiv i P ≠ 0) : P.degreeOf i ≠ 0 :=
  mem_vars_iff_degreeOf_ne_zero.mp (by by_contra h;exact hn (pderiv_eq_zero_of_notMem_vars h))

theorem proper_pole (hp : Banner.principal φ H)
    (hm : pderiv 2 (pderiv 3 H)≠0) : axis φ 3 ∉ floorRing φ := by
  intro he
  obtain ⟨P,Q,hP,hQ,hn,h⟩ := chart_floor he
  have hd : H∣MvPolynomial.X 3*Q-P := (hp _).mp (by rw [map_sub,map_mul,h,axis,sub_self])
  obtain ⟨R,hR⟩ := hd
  have hh : pderiv 3 H≠0 := fun e => hm (by rw [e,map_zero])
  have h₁ := degree_if_partial hh
  have h₂ := degree_if_partial hm
  have ha : H≠0 := fun e => hh (by rw [e,map_zero])
  have hb : Q≠0 := fun e => hn (by rw [e,map_zero])
  have heq : Q=pderiv 3 H*R+H*pderiv 3 R := by
    have hu := congrArg (pderiv 3) hR
    rw [map_sub,pderiv_mul,pderiv_mul,hP.silent (by decide),hQ.silent (by decide)] at hu
    simpa [pderiv_X] using hu
  have hr : R≠0 := by
    intro h₀
    simp [h₀] at heq
    exact hb heq
  have h₀ : (MvPolynomial.X 3*Q-P).degreeOf 3 ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
    · rw [degreeOf_X_self,Graph.last_free (hQ.weaken (by decide))]
    rw [Graph.last_free hP]
    decide
  rw [hR,degreeOf_mul_eq ha hr] at h₀
  have hR₀ : pderiv 3 R=0 :=
    pderiv_eq_zero_of_notMem_vars (fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) (by omega))
  rw [hR₀,mul_zero,add_zero] at heq
  have hQ₀ : Q.degreeOf 2=0 := by
    by_contra h
    exact absurd (hQ 2 (mem_vars_iff_degreeOf_ne_zero.mpr h)) (by decide)
  rw [heq,degreeOf_mul_eq hh hr] at hQ₀
  omega

end Aster71.Plane
end
end

/- AsterPlaneGraph71 -/
section
/-! The linear graph has a rational coordinate field and the initial derivatives are polynomial. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

variable {G : Graph E}

theorem floor_base (hx : x∈base φ 2) : x∈floorRing φ :=
  (floorRing φ).algebraMap_mem ⟨x,hx⟩

theorem floor_axis (φ : MvPolynomial Coord E →ₐ[E] Φ) {j : Coord} (hj : j≤2) :
    axis φ j ∈ floorRing φ := by
  rcases hj.lt_or_eq with h|h
  · exact floor_base (base_axis φ ⟨h.ne,by omega⟩)
  subst j
  exact Algebra.subset_adjoin (Set.mem_singleton _)

theorem floor_active (φ : MvPolynomial Coord E →ₐ[E] Φ) (hp : active P 2) :
    φ P∈floorRing φ := by
  rw [as_sum P,map_sum]
  refine (floorRing φ).sum_mem fun ν hν => ?_
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod]
  refine (floorRing φ).mul_mem (floor_base ((φ.commutes _).symm ▸ (base φ 2).algebraMap_mem _)) ?_
  refine (floorRing φ).prod_mem fun i hi => ?_
  rw [map_pow]
  exact pow_mem (floor_axis φ (hp i ((mem_vars_iff_mem_support i).mpr ⟨ν,hν,hi⟩))) (ν i)

def roofField (φ : MvPolynomial Coord E →ₐ[E] Φ) :=
  IntermediateField.adjoin (base φ 2) ({axis φ 2} : Set Φ)

theorem floor_le (hx : x∈floorRing φ) : x∈roofField φ :=
  IntermediateField.algebra_adjoin_le_adjoin _ _ hx

theorem graph_axis (hp : Banner.principal φ G.law)
    (hn : φ (pderiv 3 G.law)≠0) : axis φ 3 ∈ roofField φ := by
  have he := (hp G.law).mpr (dvd_refl _)
  rw [Graph.pd_law] at hn
  rw [Graph.law,map_add,map_mul,mul_comm,add_eq_zero_iff_eq_neg] at he
  rw [axis,(eq_div_iff hn).mpr he]
  exact div_mem (neg_mem (floor_le (floor_active φ G.fixed))) (floor_le (floor_active φ G.lower))

theorem graph_all (hp : Banner.principal φ G.law) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 G.law)≠0) (z : Φ) : z∈roofField φ := by
  have hi (i : Coord) : axis φ i∈roofField φ := by
    by_cases h : i=3
    · subst i
      exact graph_axis hp hn
    exact floor_le (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P∈roofField φ := by
    induction P using MvPolynomial.induction_on with
    | C e => exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hi i)
  obtain ⟨P,Q,hq,he⟩ := hφ z
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

theorem Flow.polynomial (hf : Flow φ d₀ D₀) (e : base φ 2) :
    D₀ (algebraMap (base φ 2) Φ e)∈floorRing φ := by
  change D₀ e.val∈floorRing φ
  refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _ => D₀ x∈floorRing φ)
    ?_ ?_ ?_ ?_ ?_ e.property
  · rintro _ ⟨i,hi,rfl⟩
    obtain ⟨hi,hj⟩ := hi
    rw [hf.next i (by omega)]
    exact floor_axis φ (show i.val+1≤(2:ℕ) by omega)
  · intro c
    rw [hf.start]
    exact floor_base ((base φ 2).algebraMap_mem _)
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x hx h
    rw [D₀.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (floor_base (inv_mem hx)) _)) h
  intro x y hx hy h k
  rw [D₀.leibniz,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem (floor_base hx) k) (mul_mem (floor_base hy) h)

end Aster71.Plane
end
end

/- AsterPlaneMobius71 -/
section
/-! Two transcendental generators of the same simple extension differ by a fractional linear map. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Polynomial
open scoped Classical

variable {K Φ : Type} [Field K] [Field Φ] [Algebra K Φ]
   {x y z : Φ}

theorem transfer_rat (hz : Transcendental K z) :
    ∃ R : RatFunc K →ₐ[K] Φ,R RatFunc.X=z := by
  let ρ := Polynomial.aeval z (R:=K)
  have hρ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ
    (transcendental_iff_injective.mp hz)
  exact ⟨RatFunc.liftAlgHom ρ hρ,(RatFunc.liftRingHom_X ρ.toRingHom hρ).trans (aeval_X z)⟩

theorem generator_degree (f : RatFunc K) (hf : RatFunc.X∈IntermediateField.adjoin K {f}) :
    f.num.natDegree≤1 ∧ f.denom.natDegree≤1 := by
  have hh : IntermediateField.adjoin K {f}=⊤ :=
    eq_top_iff.mpr (RatFunc.adjoin_X.symm.le.trans (IntermediateField.adjoin_simple_le_iff.mpr hf))
  apply max_le_iff.mp
  rw [←f.finrank_eq_max_natDegree,IntermediateField.finrank_eq_one_iff_eq_top.mpr hh]

theorem mobius (hz : Transcendental K z) (hx : x∈IntermediateField.adjoin K {z})
    (hz' : z∈IntermediateField.adjoin K {x}) :
    ∃ a b c d : K,
      x*(algebraMap K Φ c*z+algebraMap K Φ d)=algebraMap K Φ a*z+algebraMap K Φ b ∧
      algebraMap K Φ c*z+algebraMap K Φ d≠0 := by
  obtain ⟨R,hR⟩ := transfer_rat hz
  obtain ⟨r,s,hx⟩ := (IntermediateField.mem_adjoin_simple_iff K x).mp hx
  obtain ⟨u,v,hz'⟩ := (IntermediateField.mem_adjoin_simple_iff K z).mp hz'
  let f := aeval (RatFunc.X : RatFunc K) r / aeval (RatFunc.X : RatFunc K) s
  have hf : R f=x := by
    rw [hx,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
  have he : RatFunc.X∈IntermediateField.adjoin K {f} := by
    refine (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨u,v,R.injective ?_⟩
    change R RatFunc.X=R (aeval f u/aeval f v)
    rw [hR,hz',←hf,aeval_algHom_apply,aeval_algHom_apply,map_div₀]
  obtain ⟨hr,hs⟩ := generator_degree f he
  obtain ⟨a,b,ha⟩ := exists_eq_X_add_C_of_natDegree_le_one hr
  obtain ⟨c,d,hc⟩ := exists_eq_X_add_C_of_natDegree_le_one hs
  have h₁ : aeval z f.denom ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr f.denom_ne_zero
  have h₂ : x=aeval z f.num/aeval z f.denom := by
    rw [←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
    simpa only [RatFunc.aeval_X_left_eq_algebraMap,RatFunc.num_div_denom] using hf.symm
  rw [ha,hc,aeval_add,aeval_add,map_mul,map_mul,aeval_C,aeval_C,aeval_C,aeval_C,aeval_X] at h₂
  rw [hc,aeval_add,map_mul,aeval_C,aeval_C,aeval_X] at h₁
  exact ⟨a,b,c,d,(eq_div_iff h₁).mp h₂,h₁⟩

end Aster71.Plane
end
end

/- AsterPlaneMobiusDeriv71 -/
section
/-! A generator fixed by a derivative forces polynomial motion in every other generator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Polynomial
open scoped Classical

variable {K Φ : Type} [Field K] [Field Φ] [Algebra K Φ]
   {x y z : Φ}

variable {D : Derivation ℤ Φ Φ}
local notation "ι" => algebraMap K Φ

theorem trans_cross (hx : Transcendental K x) {a b : K} (hb : ι b≠0) :
    x*ι b≠ι a := by
  intro he
  have h : x=ι (a/b) := by rw [map_div₀];exact (eq_div_iff hb).mpr he
  exact hx (h.symm ▸ isAlgebraic_algebraMap (A:=Φ) (a/b))

theorem denom_ne (hx : Transcendental K x) {a b c d : K}
    (he : x*(ι c*z+ι d)=ι a*z+ι b) (hn : ι c*z+ι d≠0) :
    ι a-x*ι c≠0 := by
  intro h
  have ht := sub_eq_zero.mp h
  by_cases hc : ι c=0
  · rw [hc,zero_mul,zero_add] at he hn
    rw [ht,hc,mul_zero,zero_mul,zero_add] at he
    exact trans_cross hx hn he
  exact trans_cross hx hc ht.symm

theorem slope_identity (a b c d x z : Φ) (he : x*(c*z+d)=a*z+b) (D : Derivation ℤ Φ Φ)
    (hz : D z=0) :
    (a*d-b*c)*D x=(D a-x*D c)*(x*d-b)+(D b-x*D d)*(a-x*c) := by
  have hh := congrArg D he
  simp only [map_add,D.leibniz,hz,smul_zero,zero_add,smul_eq_mul] at hh
  have h₁ : x*d-b=(a-x*c)*z := by linear_combination he
  have h₂ : a*d-b*c=(a-x*c)*(c*z+d) := by linear_combination c*he
  rw [h₁,h₂]
  linear_combination (a-x*c)*hh

theorem polynomial_motion (hx : Transcendental K x) (hz : Transcendental K z)
    (h₁ : x∈IntermediateField.adjoin K {z}) (h₂ : z∈IntermediateField.adjoin K {x})
    (hD : ∀ a : K,D (ι a)∈Algebra.adjoin K {x}) (hv : D z=0) :
    D x∈Algebra.adjoin K {x} := by
  obtain ⟨a,b,c,d,he,hn⟩ := mobius hz h₁ h₂
  let S := Algebra.adjoin K ({x} : Set Φ)
  have hm : x∈S := Algebra.subset_adjoin (Set.mem_singleton x)
  have hk (e : K) : ι e∈S := S.algebraMap_mem e
  have hd : ι (a*d-b*c)≠0 := by
    rw [map_sub,map_mul,map_mul]
    have h : ι a*ι d-ι b*ι c=(ι a-x*ι c)*(ι c*z+ι d) := by linear_combination ι c*he
    rw [h]
    exact mul_ne_zero (denom_ne hx he hn) hn
  have ht : ι (a*d-b*c)*D x∈S := by
    rw [map_sub,map_mul,map_mul,slope_identity _ _ _ _ x z he D hv]
    exact S.add_mem (S.mul_mem (S.sub_mem (hD a) (S.mul_mem hm (hD c)))
      (S.sub_mem (S.mul_mem hm (hk d)) (hk b))) (S.mul_mem
      (S.sub_mem (hD b) (S.mul_mem hm (hD d))) (S.sub_mem (hk a) (S.mul_mem hm (hk c))))
  have ht' := S.mul_mem (hk (a*d-b*c)⁻¹) ht
  rwa [map_inv₀,←mul_assoc,inv_mul_cancel₀ hd,one_mul] at ht'

end Aster71.Plane
end
end

/- AsterPlaneMixed71 -/
section
/-! A mixed graph cannot be generated by an invariant element over the first two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

variable {G : Graph E}

theorem mixed_multiplicity (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ) (hh : Law H 3 b 5)
    (hm : pderiv 2 (pderiv 3 H)≠0) : Multiplicity φ δ 2 := by
  obtain ⟨G,he,_⟩ := graph_decomp (v:=3) (s:=b+3) hh (by decide) (by decide)
    (by omega) (by omega)
  subst H
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hn) 2
  refine double (fun z hz ht h => ?_)
  have hh := polynomial_motion hx ht h (graph_all hp hφ hn z) hD.polynomial (hf z hz)
  rw [hD.next 2 (by decide)] at hh
  exact proper_pole hp hm hh

theorem partial_width (hn : pderiv 3 H≠0) : 3≤Banner.width H := by
  have hi := mem_vars_iff_degreeOf_ne_zero.mpr (degree_if_partial hn)
  obtain ⟨ν,hν,h⟩ := (mem_vars_iff_mem_support 3).mp hi
  have ht : Banner.tail ν≤Banner.width H := Koala73.Loom.highest Banner.scale H _ hν
  rw [Banner.tail_eq] at ht
  have := Finsupp.mem_support_iff.mp h
  omega

theorem mixed_width (hn : pderiv 2 (pderiv 3 H)≠0) : 5≤Banner.width H := by
  have hi := mem_vars_iff_degreeOf_ne_zero.mpr (degree_if_partial hn)
  obtain ⟨ν,hν,h⟩ := (mem_vars_iff_mem_support 2).mp hi
  have hh : ν+Finsupp.single 3 1∈H.support := by
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    rw [coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
  have ht : Banner.tail (ν+Finsupp.single 3 1)≤Banner.width H :=
    Koala73.Loom.highest Banner.scale H _ hh
  rw [Banner.tail_eq] at ht
  simp [Finsupp.single_apply] at ht
  have := Finsupp.mem_support_iff.mp h
  omega

end Aster71.Plane
end
end

/- AsterCoastSimple71 -/
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

def simple (H : MvPolynomial Coord E) (d₀ : Derivation ℤ E E) : Motion E Coord where
  D := pderiv 3 H
  R := dr d₀ 1 (after 3) (pderiv 3 H)
  v := Implicit.W d₀ (after 3) H 3
  value := 0

theorem simple_small (hcap : WeightCap w₁ b H)
    (hnext : ∀ i,WeightCap w₁ (w₁ i+t) (after 3 i : MvPolynomial Coord E))
    (hs : b-w₁ 3+t≤s) (h₀ : w₁ 0≤s) : (simple H d₀).Small w₁ s := by
  refine ⟨(hcap.pd 3).mono (by omega),?_,fun i => ?_,h₀⟩
  · exact (dr_cap d₀ _ _ (WeightCap.one.mono (Nat.zero_le _)) hnext (hcap.pd 3)).mono hs
  exact (Implicit.weight_W d₀ _ _ _ hnext hcap i).mono (Nat.add_le_add_left hs _)

theorem simple_regular (ha : Aligned d₀ u 3) (he : eval u H=0) (hn : eval u (pderiv 3 H)≠0)
    (hv : pderiv 3 (pderiv 3 H)=0) : (simple H d₀).Regular d₀ u := by
  have h (i : Coord) : eval u (Implicit.W d₀ (after 3) H 3 i) = eval u (pderiv 3 H)*d₀ (u i) := by
    have ht := (ha.full_regular he hn).velocity i
    change eval u (pderiv 3 H * Implicit.W d₀ (after 3) H 3 i) =
      eval u (pderiv 3 H*pderiv 3 H) * d₀ (u i) at ht
    rw [eval_mul,eval_mul,mul_assoc] at ht
    exact mul_left_cancel₀ hn ht
  refine ⟨hn,?_,h⟩
  have hh := dr_eval d₀ _ _ u h (pderiv 3 H)
  change eval u (Implicit.delta d₀ (after 3) H 3 (pderiv 3 H))=_ at hh
  rw [Implicit.delta_formula,hv,mul_zero,sub_zero,eval_mul] at hh
  exact mul_left_cancel₀ hn hh

theorem simple_curve (hj : JetData family ξ u₀ d₀ J I₀ 3 n) (hm : Law H 3 b 5)
    (hs : Speeds B₁ l s 3) (hb : b-1≤s) (hh : ∀ z∈I₀,eval (J z) H=0)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) (hr : r₁.Valid basis.d)
    (hn : 2*r₁.beta≤n) (hl : l≤r₁.c) :
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 ((r₁.c:ℚ)/l) := by
  have hv : active (pderiv 3 H) 2 := active_of_cap (hm.index.pd 3)
  have hx := fun z hz => simple_regular (hj.aligned z hz) (hh z hz) (he z hz) (hv.silent (by decide))
  have h₁ : (simple H d₀).Small B₁.S s := by
    rw [hs.first]
    exact simple_small (WeightCap.of_total hm.ordinary) (after_one 3) hb hs.ordinary
  have h₂ : (simple H d₀).Small B₁.T 3 := by
    rw [hs.second]
    exact simple_small hm.index (after_index 3) (by decide) (by decide)
  have hc := (simple H d₀).onCurve hx hj.init hj.constant hj.unit hj.char hj.fresh
    hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
  refine hc.all hr hn hl ?_
  simpa only [Motion.flow,simple,eval_X] using hj.values

end Aster71.Coast
end
end

/- AsterLocus71 -/
section
/-! Sample counts on physical factors and the additive price over all irreducible factors. Index-zero factors are paid for by their ordinary degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def locus (y : K → Coord → E) (T : Finset K) (F : MvPolynomial Coord (Polynomial k)) :=
  T.filter fun z => eval (y z) (toE F) = 0

theorem locus_mul (y : K → Coord → E) (T : Finset K)
    (F G : MvPolynomial Coord (Polynomial k)) :
    locus y T (F*G) = locus y T F ∪ locus y T G := by
  ext z
  simp only [locus,mem_filter,mem_union,map_mul,mul_eq_zero,and_or_left]

theorem locus_unit (hu : IsUnit F) (y : K → Coord → E) (T : Finset K) :
    locus y T F = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  exact ((hu.map toE).map (eval (y z))).ne_zero (mem_filter.mp hz).2

theorem locus_zero (h : Prime H) (hu : index H = 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K)) :
    (locus y T H).card ≤ H.totalDegree := by
  rcases Nat.eq_zero_or_pos H.totalDegree with hz|hb
  · have he := totalDegree_eq_zero_iff_eq_C.mp hz
    have hx : H.coeff 0 ≠ 0 := by
      intro hn
      exact h.ne_zero (by rw [he,hn,map_zero])
    have hq : (ν (H.coeff 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr hx
    have hm : locus y T H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have ht := (mem_filter.mp hz).2
      rw [he,map_C,eval_C] at ht
      exact hq ht
    simp [hm]
  have ht : TypeCap (toE H) H.totalDegree (index H) :=
    ⟨local_prime h hb,base_degree _,base_index _⟩
  exact ht.single hu (hj.mono (show locus y T H ⊆ T from filter_subset _ _))
    (fun z hz => (mem_filter.mp hz).2)

theorem spread (W : Trial) (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (locus y T H).card ≤ W.price (index H)) :
    (locus y T R).card ≤ R.totalDegree + W.price (index R) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [locus_unit hF]
  | h₃ F H hF hp ih =>
    have h₀ : (locus y T H).card ≤ H.totalDegree + W.price (index H) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [locus_mul,totalDegree_mul_of_isDomain hp.ne_zero hF,
      index_mul hp.ne_zero hF,W.price_add]
    exact (card_union_le ..).trans (by omega)

end Aster71.Raw
end
end

/- AsterExcess71 -/
section
/-! If a test cannot pay for the complement, extract an exceptional prime outside all previously selected equations. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def rest (f : Family) (y : K → Coord → E) (D : MvPolynomial Coord (Polynomial k)) :=
  f.labels.filter fun x => eval (y x) (toE D) ≠ 0

def sites (f : Family) (y : K → Coord → E) (D H : MvPolynomial Coord (Polynomial k)) :=
  locus y (rest f y D) H

def hits (f : Family) (y : K → Coord → E) (H : MvPolynomial Coord (Polynomial k)) :=
  locus y f.labels H

theorem site_mem {z : K} :
    z ∈ sites f y D H ↔ (z ∈ f.labels ∧ eval (y z) (toE D) ≠ 0) ∧
      eval (y z) (toE H) = 0 := by
  simp only [sites,locus,rest,mem_filter]

theorem sites_subset (f : Family) (y : K → Coord → E)
    (D H : MvPolynomial Coord (Polynomial k)) :
    sites f y D H ⊆ hits f y H := by
  intro z hz
  obtain ⟨⟨hz,_⟩,hz'⟩ := site_mem.mp hz
  exact mem_filter.mpr ⟨hz,hz'⟩

theorem sites_one (f : Family) (y : K → Coord → E) (H : MvPolynomial Coord (Polynomial k)) :
    sites f y 1 H = hits f y H := by
  simp [sites,rest,hits]

theorem sum_rest (f : Family) (y : K → Coord → E) (D : MvPolynomial Coord (Polynomial k)) :
    (hits f y D).card + (rest f y D).card = f.labels.card :=
  (card_filter_add_card_filter_not (fun z => eval (y z) (toE D) = 0))

structure Reserve (f : Family) (y : K → Coord → E)
    (R D : MvPolynomial Coord (Polynomial k)) (W : Trial) : Prop where
  divides : D ∣ R
  prior : Prior (toE D) f.labels y 144500 63000 W.r W.t W.z

structure Excess (f : Family) (y : K → Coord → E)
    (R D H : MvPolynomial Coord (Polynomial k)) (W : Trial) : Prop extends Atom R H where
  joint : D*H ∣ R
  large : W.price (index H) < (sites f y D H).card

theorem Seed.search (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : 275 + W.price (120-index D) < (rest f y D).card) :
    ∃ H, Excess f y R D H W := by
  obtain ⟨F,rfl⟩ := hd
  have hn := h.ne
  have ht := right_ne_zero_of_mul hn
  have hx : locus y (rest f y D) F = rest f y D := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have he := h.vanishes z hz
    rw [map_mul,map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have hb := (degree_factor hn (dvd_mul_left F D)).trans h.degree
  have hi := h.order
  rw [index_mul (left_ne_zero_of_mul hn) ht] at hi
  have hu := W.price_mono (show index F ≤ 120-index D by omega)
  by_contra! hh
  have ht' : ∀ H,Atom F H → (locus y (rest f y D) H).card ≤ W.price (index H) := by
    intro H hH
    apply le_of_not_gt
    intro he
    exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
      mul_dvd_mul_left _ hH.divides,he⟩
  have hm := spread (T:=rest f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
  rw [hx] at hm
  exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))

end Aster71.Raw
end
end

/- AsterRichAtom71 -/
section
/-! Exceptional factors retain their full set of samples. A new nondivisible factor can be charged in a further test. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def Offset (b u n z : ℕ) :=
  slice b u 144500 63000 < ((z:ℚ)+1)*((n:ℚ)-discard b u)

structure Rich (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    (n : ℕ) : Prop extends Atom R H where
  full : Full f y (toE H) H.totalDegree (index H) (hits f y H)
  large : n < (hits f y H).card

namespace Excess
variable (h : Excess f y R D H W)
include h

theorem incidence :
    Incidence f y (toE H) H.totalDegree (index H) (sites f y D H) :=
  ⟨h.typeCap,fun _ hx => (site_mem.mp hx).1.1,
    card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.large),fun _ hx => (site_mem.mp hx).2⟩

theorem coprime : IsRelPrime (toE D) (toE H) :=
  h.incidence.coprime (fun _ hx => (site_mem.mp hx).1.2)

theorem focus (g : Concrete k f y) (hr : Seed f y R) (hw : W.Checked)
    (hd : Reserve f y R D W) :
    Rich f y R H (W.price (index H)) ∧ H.totalDegree ≤ W.limit (index H) := by
  have hx := (degree_factor hr.ne h.joint).trans hr.degree
  have ht := (index_factor hr.ne h.joint).trans hr.order
  have hn := ne_zero_of_dvd_ne_zero hr.ne hd.divides
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
  rw [index_mul hn h.prime.ne_zero] at ht
  have hb := hd.prior.degree
  have hu := hd.prior.index
  rw [base_degree] at hb
  rw [base_index] at hu
  obtain ⟨hf,_,hl⟩ := hw.focus g h.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by omega) (by omega)
    (h.toAtom.box hr) (by decide) h.large.le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩

end Excess

namespace Rich
variable (h : Rich f y R H n)
include h

theorem prior (g : Setup f y) {z : ℕ} (ho : Offset H.totalDegree (index H) n z) :
    Prior (toE H) f.labels y 144500 63000 H.totalDegree (index H) z := by
  apply h.full.prior g
  exact lt_of_lt_of_le ho (mul_le_mul_of_nonneg_left
    (sub_le_sub (Nat.cast_le.mpr h.large.le) le_rfl) (by positivity))

theorem reserve (g : Setup f y) (hb : W.r ≤ H.totalDegree) (hu : W.t ≤ index H)
    (ho : Offset H.totalDegree (index H) n W.z) : Reserve f y R H W :=
  ⟨h.divides,(h.prior g ho).narrow le_rfl le_rfl hb hu le_rfl⟩

end Rich
end Aster71.Raw
end
end

/- AsterRetry71 -/
section
/-! The first and second complementary tests. Products of selected primes reduce both residual degrees before searching for a further exception. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def target : ℕ := 250150000000000000
def millionBillion (n : ℕ) := n*1000000000000000

theorem Seed.retry (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : (hits f y D).card + 275 + W.price (120-index D) < target) :
    ∃ H, Excess f y R D H W := by
  apply h.search g hd
  have he := sum_rest f y D
  rw [← h.count] at he
  unfold target at hl
  omega

theorem Reserve.one (f : Family) (y : K → Coord → E)
    (R : MvPolynomial Coord (Polynomial k)) (h₁ : W.r = 0) (h₂ : W.t = 0) :
    Reserve f y R 1 W := by
  refine ⟨one_dvd _,?_⟩
  rw [map_one,h₁,h₂]
  exact Prior.none ..

theorem Excess.reserve {V : Trial}
    (h : Excess f y R D H W)
    (g : Setup f y) (hD : Rich f y R D n) (hH : Rich f y R H m)
    (hb : V.r ≤ D.totalDegree + H.totalDegree) (hu : V.t ≤ index D + index H)
    (ho : Offset D.totalDegree (index D) n V.z)
    (he : Offset H.totalDegree (index H) m V.z) :
    Reserve f y R (D*H) V := by
  refine ⟨h.joint,?_⟩
  rw [map_mul]
  exact ((hD.prior g ho).two (hH.prior g he) h.coprime).narrow le_rfl le_rfl hb hu le_rfl

theorem Seed.retry_two {V : Trial}
    (hr : Seed f y R) (g : Setup f y)
    (h : Excess f y R D H W) (hD : Rich f y R D n)
    (hl : (hits f y D).card ≤ i) (hh : (hits f y H).card ≤ j)
    (he : i+j+275+V.price (120-index D-index H) < target) :
    ∃ G,Excess f y R (D*H) G V := by
  apply hr.retry g h.joint
  rw [hits,locus_mul,index_mul hD.prime.ne_zero h.prime.ne_zero,←Nat.sub_sub]
  have hb := (card_union_le (hits f y D) (hits f y H)).trans (Nat.add_le_add hl hh)
  unfold hits at hb
  omega

end Aster71.Raw
end
end

/- AsterGraphStop71 -/
section
/-! Two graph inequalities suffice to rule out a small exceptional factor. At index five the second one is needed only for a mixed leading coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def graphSpeed (b u : ℕ) := max (b-1) (u-2)

structure GraphStop (b u n : ℕ) (both : Bool) : Prop where
  low : 3 ≤ u
  high : u ≤ 5
  degree : b ≤ 19
  main : 568400000000000*firstCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n
  mixed : both = true → u=5 →
     568400000000000*secondCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n

def mixedLead (L : Type) [Field L] [Algebra (Polynomial k) L]
    (H : MvPolynomial Coord (Polynomial k)) :=
  pderiv 2 (pderiv 3 (MvPolynomial.map (algebraMap (Polynomial k) L) H)) ≠ 0

namespace Rich
variable (h : Rich f y R H m)
include h

theorem graph {both : Bool} (g : Concrete k f y) (hr : Seed f y R)
    (hx : GraphStop H.totalDegree (index H) n both)
    (hb : mixedLead E H → both = true) : (hits f y H).card ≤ n := by
  let u := index H
  let b := H.totalDegree
  let A := ((n:ℚ)-discard b u)/568400000000000
  have hu : 3 ≤ u := hx.low
  have hu' : u ≤ 5 := hx.high
  have h₀ : b ≤ 19 := hx.degree
  have h₁ : firstCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.main]
  have h₂ (hd : pderiv 2 (pderiv 3 (toE H)) ≠ 0) (hv : 3 ≤ u-2) :
      secondCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.mixed (hb hd) (show u=5 by omega)]
  have ht := h.full.graph_count g (h.toAtom.short hr)
    (show u=u-2+2 by omega) (show graphSpeed b u ≤ 18 by unfold graphSpeed;omega)
    (by omega) (by omega) (by change b ≤ _;unfold graphSpeed;omega) (le_max_right ..) h₁ h₂
  apply Nat.cast_le (α:=ℚ) |>.mp
  exact ht.trans_eq (by unfold A b u;ring)

theorem reject (g : Concrete k f y) (hr : Seed f y R)
    (hx : GraphStop H.totalDegree (index H) m true) : False :=
  h.large.not_ge (h.graph g hr hx (fun _ => rfl))

end Rich
end Aster71.Raw
end
end

/- AsterPriority71 -/
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def primary : Trial := ⟨2085,0,0,0,[34,31,29,27,24,20,14,7]⟩

def possible (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 120 ∧ u ≤ 3*b ∧ b ≤ W.limit u

theorem Rich.possible (h : Rich f y R H n) (hr : Seed f y R)
    (hw : H.totalDegree ≤ W.limit (index H)) :
    possible W H.totalDegree (index H) :=
  ⟨h.full.low,h.toAtom.bound hr,index_le_degree _,hw⟩

def Favored (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  index H ≤ 4 → ∀ G,Atom R G → 5 ≤ index G →
    (hits f y G).card ≤ primary.price (index G)

structure Leader (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    : Prop extends Rich f y R H (primary.price (index H)) where
  cap : possible primary H.totalDegree (index H)
  choice : Favored f y R H

end Aster71.Raw
end
end

/- AsterCascade71 -/
section
/-! A second exceptional prime reduces the available budget a second time. The last test's exceptions are settled by the graph bounds. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

variable {V : Trial} {e v j₀ : ℕ}

structure Pair (W V : Trial) (b u n e v : ℕ) : Prop where
  degree : V.r ≤ b+e
  order : V.t ≤ u+v
  first : Offset b u (primary.price u) V.z
  second : Offset e v (W.price v) V.z
  fee : ∃ m : ℕ,n+m+275+V.price (120-u-v) < target ∧
    (GraphStop e v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

structure Cascade (W V : Trial) (b u n : ℕ) : Prop where
  degree : W.r ≤ b
  order : W.t ≤ u
  initial : Offset b u (primary.price u) W.z
  need : n+275+W.price (120-u) < target
  candidates : ∀ e v,possible W e v → GraphStop e v (W.price v) true ∨ Pair W V b u n e v
  last : ∀ e v,possible V e v → GraphStop e v (V.price v) true

namespace Leader
variable (h : Leader f y R H) (hr : Seed f y R)
include h hr

end Leader
end Aster71.Raw
end
end

/- AsterIntegerFee71 -/
section
/-! Cleared integer formulas for the chart volume and mixed degree. Each natural subtraction is justified before numerical use. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def hv (b u s : ℕ) :=
  let v := vRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def mv (b u s a w : ℕ) :=
  let v := vRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)

def fee (b u a w : ℕ) := 117790^2*mv b u (originRate b u) a w

theorem hv_eq (hs : 33*vRate u ≤ s) (b : ℕ) : (hv b u s:ℚ) = costH b u s := by
  have he : 220*u*vRate u ≤ 120*b*vRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*vRate u),Nat.zero_le (b*vRate u)]
  unfold hv costH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem mv_eq (hs : 33*vRate u ≤ s) (b a w : ℕ) :
    (mv b u s a w:ℚ) = costM b u s a w := by
  have he : 220*u*w*vRate u ≤ 20*vRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*vRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*vRate u)]
  unfold mv costM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem fee_eq (b u a w : ℕ) : (fee b u a w:ℚ) = 720*slice b u a w := by
  rw [fee,Nat.cast_mul,mv_eq (show 33*vRate u ≤ originRate b u from le_max_left ..),Layers.slice]
  push_cast
  ring

def Below (b u a w n : ℕ) := fee b u a w < 720*n
def Ahead (b u n z : ℕ) :=
  fee b u 144500 63000 + (z+1)*fee b u b u < (z+1)*720*n

instance : Decidable (Below b u a w n) := by unfold Below;infer_instance
instance : Decidable (Ahead b u n z) := by unfold Ahead;infer_instance

theorem Below.sound (h : Below b u a w n) : slice b u a w < n := by
  have he : (fee b u a w:ℚ) < 720*n := by exact_mod_cast (show fee b u a w < 720*n from h)
  rw [fee_eq] at he
  linarith only [he]

theorem Ahead.sound (h : Ahead b u n z) : Offset b u n z := by
  have he : (fee b u 144500 63000:ℚ)+((z:ℚ)+1)*fee b u b u < ((z:ℚ)+1)*720*n := by
    unfold Ahead at h
    exact_mod_cast h
  rw [fee_eq,fee_eq] at he
  unfold Offset Layers.discard
  linarith only [he]

end Aster71.Tests
end
end

/- AsterIntegerGraph71 -/
section
/-! A pair of natural number tests for a graph and one for the projection to fewer variables. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def graphI (b u n : ℕ) (both : Bool) :=
  let s := graphSpeed b u
  let v := u-2
  3 ≤ u ∧ u ≤ 5 ∧ b ≤ 19 ∧
  568400000000000*180*(6*s*v^2)+fee b u b u ≤
    720*n + 568400000000000*180*(3*v^3) ∧
  (both = true → u = 5 →
    568400000000000*180*(4*s*v^2+(2*v-1)*(4*s*v))+fee b u b u ≤
      720*n + 568400000000000*180*((2*v-1)*(3*v^2)))

instance {both : Bool} : Decidable (graphI b u n both) := by
  unfold graphI
  dsimp only
  infer_instance

theorem graph_cleared {p q : ℕ}
    (h : 568400000000000*180*p+fee b u b u ≤ 720*n+568400000000000*180*q) :
    568400000000000*(((p:ℚ)-q)/4)+Layers.discard b u ≤ n := by
  have he : (568400000000000:ℚ)*180*p+fee b u b u ≤ 720*n+568400000000000*180*q := by
    exact_mod_cast h
  rw [fee_eq] at he
  unfold Layers.discard
  linarith only [he]

theorem graph_sound {both : Bool} (h : graphI b u n both) :
    GraphStop b u n both := by
  obtain ⟨hu,hv,hb,h₁,h₂⟩ := h
  refine ⟨hu,hv,hb,?_,fun he hs => ?_⟩
  · have ht := graph_cleared h₁
    push_cast at ht
    exact ht
  have ht := graph_cleared (h₂ he hs)
  push_cast at ht
  rw [Nat.cast_sub (by omega : 1 ≤ 2*(u-2))] at ht
  push_cast at ht
  unfold secondCost
  linarith only [ht]

def projectedI (b u s v n : ℕ) :=
  planeFee s v*(2*b*v^2+4*u*v*s) < 4*n + planeFee s v*(3*u*v^2)

instance : Decidable (projectedI b u s v n) := by unfold projectedI;infer_instance

theorem projected_sound (h : projectedI b u s v n) : projectedCost b u s v < n := by
  have ht : (planeFee s v:ℚ)*(2*b*(v:ℚ)^2+4*u*v*s) <
      4*n+planeFee s v*(3*u*(v:ℚ)^2) := by
    unfold projectedI at h
    exact_mod_cast h
  unfold projectedCost
  linarith only [ht]

end Aster71.Tests
end
end

end
end UnitArc029

section UnitFifthRate
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast

theorem Fifthsimple_global (h : pderiv 3 (pderiv 3 R)=0) (d : Derivation ℤ E E) :
    Normal d (simple R d) := by
  change Implicit.delta d (after 3) R 3 (pderiv 3 R) = pderiv 3 R * dr d 1 (after 3) (pderiv 3 R)
  rw [Implicit.delta_formula,h,mul_zero,sub_zero]

theorem Fifthsimple_parallel (d : Derivation ℤ E E) (R : MvPolynomial Coord E)
    (I : Ideal (MvPolynomial Coord E)) : Parallel d I (simple R d) (scalarMotion d R) := by
  intro F
  rw [sub_eq_zero.mpr (show _ = _ from ?_)]
  · exact I.zero_mem
  simp only [simple,scalarMotion,Implicit.motion,Motion.differential,dr_apply,mul_sum,mul_add,mul_assoc]

structure FifthSleek (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T 7
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

variable {P₀ : Ideal (MvPolynomial Coord E)} {j : K → Coord → E} {basis : f.Basis} {v₂ : ℕ} {B₁ : Box Coord}
  {U : MvPolynomial Coord E}

theorem FifthSleek.reconstruct (h : FifthSleek P₀ T basis ι u d j n r B₁ l s v₂ U)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ r.surface) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P₀ = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d U) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P₀ h.heavy.prime
  have hD : φ (scalarMotion d U).D ≠ 0 := by
    have h₀ : φ (pderiv 3 U) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (r.surface:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

theorem Fifthsimple_scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 49584 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    100000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (49584:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (900000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*49584*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 900000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem FifthSleek.closed (h : FifthSleek D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 3 ≤ v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*7*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=100000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hx : (3:ℚ)*L≤v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
      linarith)
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply Fifthsimple_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]


variable {price extra steps : ℕ}
theorem Heavy.FifthsimpleFresh [CharP E 2130706433]
    (give : b₀ * ((37236*37236+2*37236)*s) ≤ steps*62000)
    (spec : ReserveFresh r b.d b₀ s price extra steps)
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(simple R d).Regular d (j₀ z))
    (hcost : 63000 ≤ r.surface+extra)
    (hs : Speeds B₀ l s v₀) (h₁ : (simple R d).Small B₀.S s)
    (h₂ : (simple R d).Small B₀.T v₀)
    (hv : 3 ≤ v₀) (hs' : v₀ ≤ s) (hmax : s ≤ 54)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ b₀) (hbnd : b₀ ≤ 28)
    (hsep : pderiv 3 R ∉ D)
    (hf : (simple R d).check d b ι u n r.x ∉ Ideal.span {R}) :
    Tangent ((simple R d).differential d) D ∧ (simple R d).check d b ι u n r.x ∈ D := by
  let M₀ := simple R d
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18808 < r.x := by omega
  have he := spec.room
  generalize hδ : (18808:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D steps Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨?_,hQ 0 spec.positive⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by
      change Implicit.delta d (after 3) R 3 R ∈ Ideal.span {R}
      rw [Implicit.delta_Q]; exact Ideal.zero_mem _)
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 62000
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 62000 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 62000 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
  have hd : Q.totalDegree ≤ (37236*37236+2*37236)*s := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    have ha := hr.bounds.2.2.1
    have hw' : r.wt b.d ≤ 37236*37236+2*37236 :=
      (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
    exact (total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ steps*62000 := by
    exact_mod_cast (Nat.mul_le_mul hdeg hd).trans give
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))


theorem JetData.Fifthsimple_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ 6 s 3)
    (hdeg : Law R 3 b₀ 5) (hmax : b₀ ≤ 20)
    (hb₀ : b₀-1 ≤ s) (hs' : 3 ≤ s) (hmax' : s ≤ 19) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((89000:ℚ)^2/(6:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hW : (scalarMotion d R).Small Fin.val 7 := hdeg.second (by decide)
  have hf := h.ambientFresh hb hr ⟨ht,Or.inl (by decide)⟩ hq (hdeg.ordinary.trans (by omega : b₀ ≤ 30))
    hR hv ha hW (by decide) (by decide)
  have h₁ : (simple R d).Small B₀.S s := by
    rw [hs.first]
    exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
  have h₂ : (simple R d).Small B₀.T 3 := by
    rw [hs.second]
    exact simple_small hdeg.index (after_index 3) (by decide) (by decide)
  have h₃ : pderiv 3 (pderiv 3 R) = 0 := (show active (pderiv 3 R) 2 from active_of_cap (hdeg.index.pd 3)).silent (by decide)
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := simple_curve h hdeg hs hb₀ hv ha hr (by omega) (by omega)
  let extra := max 1000 (63000-r.surface)
  let steps := 12000000
  have hcost : 63000 ≤ r.surface+extra := by unfold extra;omega
  have give : b₀*((37236*37236+2*37236)*s) ≤ steps*62000 :=
    (Nat.mul_le_mul hmax (Nat.mul_le_mul_left _ hmax')).trans (by decide)
  have spec : ReserveFresh r b.d b₀ s 89000 extra steps := by
    refine ⟨?_,?_,by decide,by decide,give.trans (Nat.mul_le_mul_left _ (by decide))⟩
    · have h₄ := hr.bounds.2.2.2.2.1
      have h₅ := hr.charges.2.2.1
      by_cases hv : 63000-r.surface ≤ 1000
      · rw [show extra=1000 from max_eq_left hv,Nat.mul_add]
        omega
      rw [show r.surface+extra=63000 by unfold extra;omega]
      exact (Nat.mul_le_mul_right _ h₄).trans (by decide)
    · rw [Nat.mul_add,Nat.mul_comm _ r.surface]
      apply Nat.add_le_add hr.charges.1.le
      exact (show steps≤(31008-18808)*1000 by decide).trans
        (Nat.mul_le_mul (Nat.sub_le_sub_right hr.bounds.2.1 _) (le_max_left ..))
  refine RateCap.mono ?_ (spec.money (l:=6))
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s 3 6 ((r.c+1:ℚ)/6) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hb' : b.d ≤ r.x := by have := hr.bounds; omega
  have hcomp (P : Ideal (MvPolynomial Coord E)) (hp : P.IsPrime) (hu : pderiv 3 R ∉ P)
      (htan : Tangent ((simple R d).differential d) P) :
      (simple R d).check d b ι (ν Polynomial.X) n r.x ∈ P ↔
      (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ P :=
    (Fifthsimple_parallel d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
      (Fifthsimple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
  have hzero : Tangent ((simple R d).differential d) (Ideal.span {R}) :=
    Tangent.principal (by
      change Implicit.delta d (after 3) R 3 R ∈ Ideal.span {R}
      rw [Implicit.delta_Q]; exact Ideal.zero_mem _)
  have haux := mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
    (fun hx => hsep (hD hx)) hzero).mp hf
  have hr' := fun z hz => simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
  obtain ⟨htan,hsing⟩ := hH.FifthsimpleFresh give spec hr (by omega) (h.sub hu (le_refl 3))
    hr' hcost hs h₁ h₂ (by decide) hs' (by omega) hD' hq hdeg.ordinary (by omega) hsep haux
  have hI : FifthSleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 3 R :=
    ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
      by rw [hs.second]; exact hW,(Fifthsimple_parallel d R D).tangent hp le_rfl hsep htan,
      (hcomp _ hp hsep htan).mp hsing⟩
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper (by decide) (by decide)
    (by decide) hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
end UnitFifthRate

section UnitArc030
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterLimits71 -/
section
/-! A finite interval checker for all admissible degrees and indices, bounded by each test's list. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def check (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && check p n

theorem checked {p : ℕ → Bool} (h : check p n = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · exact h.1
    exact ih h.2 he

def limits (W : Trial) (p : ℕ → ℕ → Bool) :=
  check (fun i =>
    let u := i+3
    check (fun j => if u ≤ 3*(j+1) then p (j+1) u else true) (W.limit u)) 118

theorem limits_sound {p : ℕ → ℕ → Bool} (h : limits W p = true)
    (ha : possible W b u) : p b u = true := by
  obtain ⟨hu,hv,ht,hb⟩ := ha
  obtain ⟨i,rfl⟩ : ∃ i,u = i+3 := ⟨u-3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,b = j+1 := ⟨b-1,by omega⟩
  have hh := checked h (show i < 118 by omega)
  have he := checked hh (show j < W.limit (i+3) from hb)
  exact (ite_eq_left ht).symm.trans he

def checkProjection (W : Trial) :=
  check (fun i =>
    let u := i+1
    let s := 2*(W.width-1)
    let v := 2*u-1
    decide (v < s ∧ projectedI W.width u s v (W.price u))) (120-W.t)

theorem projection_sound (h : checkProjection W = true)
    (hu : 0 < u) (hv : u+W.t ≤ 120) :
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < 120-W.t by omega)
  dsimp only at hh
  exact ⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩

def pairI (W V : Trial) (b u n a v : ℕ) :=
  let burden := n+275+V.price (120-u-v)
  let m := target-burden-1
  V.r ≤ b+a ∧ V.t ≤ u+v ∧ Ahead b u (primary.price u) V.z ∧
    Ahead a v (W.price v) V.z ∧ burden < target ∧
    (graphI a v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

instance : Decidable (pairI W V b u n a v) := by
  unfold pairI
  dsimp only
  infer_instance

theorem pair_sound (h : pairI W V b u n a v) : Pair W V b u n a v := by
  obtain ⟨hb,ht,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hb,ht,h₁.sound,h₂.sound,target-(n+275+V.price (120-u-v))-1,by omega,?_⟩
  exact h₄.imp_left graph_sound

end Aster71.Tests
end
end

/- AsterAllocation71 -/
section
/-! Integer certificates for the two complementary tests and the terminal small-factor ranges. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def trial76 : Trial := ⟨760,17,8,4,[]⟩
def trial78 : Trial := ⟨780,13,5,2,[6]⟩
def trial80 : Trial := ⟨800,12,5,1,[7]⟩
def trial88 : Trial := ⟨900,12,8,4,[]⟩
def trial97 : Trial := ⟨970,6,9,6,[]⟩
def trial99 : Trial := ⟨990,8,5,1,[11,5]⟩
def trial107a : Trial := ⟨1070,3,7,6,[4]⟩
def trial107b : Trial := ⟨1070,3,8,8,[]⟩
def trial110 : Trial := ⟨1100,2,6,6,[12,5]⟩
def trial135a : Trial := ⟨1350,2,5,1,[17,11,3]⟩
def trial135b : Trial := ⟨1350,4,8,4,[]⟩
def trial145a : Trial := ⟨1450,7,7,4,[]⟩
def trial145b : Trial := ⟨1450,12,6,4,[2]⟩
def trial160a : Trial := ⟨1600,5,4,2,[18,14,8]⟩
def trial160b : Trial := ⟨1600,11,3,2,[15,12,8,2]⟩

def trials := [primary,trial76,trial78,trial80,trial88,trial97,trial99,trial107a,
  trial107b,trial110,trial135a,trial135b,trial145a,trial145b,trial160a,trial160b]

def Complete := ∀ W ∈ trials,W.Checked

def cascadeI (W V : Trial) (b u n : ℕ) :=
  W ∈ trials ∧ V ∈ trials ∧ W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    n+275+W.price (120-u) < target ∧
    limits W (fun e v => decide (graphI e v (W.price v) true ∨ pairI W V b u n e v)) = true ∧
    limits V (fun e v => decide (graphI e v (V.price v) true)) = true

instance : Decidable (cascadeI W V b u n) := by unfold cascadeI;infer_instance

theorem cascade_sound (h : cascadeI W V b u n) (hc : Complete) :
    W.Checked ∧ V.Checked ∧ Cascade W V b u n := by
  obtain ⟨hw,hv,hb,hu,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hc W hw,hc V hv,hb,hu,h₁.sound,h₂,fun e v he => ?_,fun e v he => ?_⟩
  · exact (of_decide_eq_true (limits_sound h₃ he)).imp graph_sound pair_sound
  exact graph_sound (of_decide_eq_true (limits_sound h₄ he))

def reduced (u : ℕ) : ℕ := ([13,15,17,19,20,20] : List ℕ)[u-3]?.getD 0

def threshold (u : ℕ) : ℕ :=
  millionBillion (([129,110,113,114] : List ℕ)[u-5]?.getD 0)

def terminal (b u : ℕ) :=
  (u=5 ∧ 13 ≤ b ∧ b ≤ 17) ∨ (u=6 ∧ 2 ≤ b ∧ b ≤ 19) ∨
    (u=7 ∧ 3 ≤ b ∧ b ≤ 20) ∨ (u=8 ∧ 3 ≤ b ∧ b ≤ 20)

instance : Decidable (terminal b u) := by unfold terminal;infer_instance

def terminalI (b u n : ℕ) :=
  terminal b u ∧ n = threshold u ∧
  (u=5 → graphI b u n false) ∧ Below b u (275+b) (120+u) n

instance : Decidable (terminalI b u n) := by unfold terminalI;infer_instance

def allocation (b u : ℕ) : Trial × Trial × ℕ :=
  if u=3 then (trial160b,trial145b,millionBillion 40)
  else if u=4 then (trial160a,trial145a,millionBillion 45)
  else if u=5 then
    if b≤7 then (trial135a,trial135b,millionBillion 65)
    else if b≤11 then (trial99,trial88,millionBillion 116)
    else if b=12 then (trial80,trial76,threshold 5)
    else (trial78,trial76,threshold 5)
  else if u=6 then (trial110,trial97,threshold 6)
  else if u=7 then (trial107a,trial76,threshold 7)
  else (trial107b,trial76,threshold 8)

def doneI (b u : ℕ) :=
  let p := allocation b u
  let n := p.2.2
  graphI b u (primary.price u) true ∨
    (cascadeI p.1 p.2.1 b u n ∧ (graphI b u n true ∨ terminalI b u n))

instance : Decidable (doneI b u) := by unfold doneI;dsimp only;infer_instance

def finalI (b u : ℕ) : Bool :=
  if b ≤ reduced u then decide (doneI b u) else true

end Aster71.Tests
end
end

/- AsterAllocationTable71 -/
section
/-! Closed integer checks for every projected test and the complete complementary allocation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

theorem complete_projection (ht : trials.all checkProjection = true) (hw : W ∈ trials) :
    ∀ u : ℕ, 0 < u → u+W.t ≤ 120 →
      2*u-1 < 2*(W.width-1) ∧
      projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u :=
  fun _ hu hv => projection_sound (List.all_eq_true.mp ht W hw) hu hv

end Aster71.Tests
end
end

/- AsterRampSum71 -/
section
/-! Exact sum of a positive-part descending arithmetic progression, with no case omitted at a zero endpoint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def ramp (m s n : ℕ) :=
  let j := min n (m/s+1)
  (2*j*m-j*(j-1)*s)/2

theorem ramp_raw (m s n : ℕ) (h : ∀ i : ℕ,i<n → i*s ≤ m) :
    (2*n*m-n*(n-1)*s)/2 = ∑ i ∈ range n,(m-i*s) := by
  have he : (∑ i ∈ range n,(m-i*s))+(∑ i ∈ range n,i)*s=n*m := by
    rw [sum_mul,←sum_add_distrib]
    conv_rhs => rw [←card_range n,←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi)))
  have hf := congrArg (fun z => z*s) (sum_range_id_mul_two n)
  have hg : 2*n*m = 2*(∑ i ∈ range n,(m-i*s))+n*(n-1)*s := by
    linarith only [he,hf]
  rw [hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem ramp_eq (hs : 0 < s) (m n : ℕ) :
    ramp m s n = ∑ i ∈ range n,(m-i*s) := by
  let j := min n (m/s+1)
  have he (i : ℕ) : i < j ↔ i<n ∧ i*s ≤ m := by
    rw [show j=min n (m/s+1) from rfl,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs]
  refine (ramp_raw m s j (fun i hi => ((he i).mp hi).2)).trans ?_
  refine sum_subset (range_mono (min_le_left ..)) fun i hi hn => ?_
  rw [mem_range] at hi hn
  rw [he] at hn
  omega

theorem cut_range (f : ℕ → ℕ) (hl : l ≤ m) (hm : m ≤ n) :
    ∑ i ∈ range n,f i = ((∑ i ∈ range l,f i)+(∑ i ∈ range (m-l),f (l+i)))+
      ∑ i ∈ range (n-m),f (m+i) := by
  rw [←sum_range_add,Nat.add_sub_of_le hl,←sum_range_add,Nat.add_sub_of_le hm]

end Aster71.Contact
end
end

/- AsterFeeRamp71 -/
section
/-! The bounded contact fee splits into three arithmetic progressions with slopes four, three and one. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.Halyard71

def rowCharge (m n e u : ℕ) :=
  let l := min n (min e (u/3)+1)
  let h := min n (max l ((u-e)/2+1))
  ramp m 4 l + ramp (m-e-3*l) 3 (h-l) + ramp (m-u-h) 1 (n-h)

theorem rowCharge_eq (m n e u : ℕ) :
    rowCharge m n e u = ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+e)) u)) := by
  let l := min n (min e (u/3)+1)
  let h := min n (max l ((u-e)/2+1))
  have hl : l ≤ h := by unfold h l;omega
  have hh : h ≤ n := by unfold h;omega
  unfold rowCharge
  dsimp only
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold l at *
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold h l at *
    omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  unfold h l at *
  omega

def rowFee (a w l m b c d : ℕ) :=
  rowCharge m (a+1-(b+c+d)) (l-d) (Tickets.limit b c (w-(b+2*c+3*d)) (l-d))

def rowCols (a d n b c r : ℕ) :=
  ramp (n-(b+c+r)*d) d (a+1-(b+c+r))

theorem rows_fee (a w l m : ℕ) :
    rows w l (rowFee a w l m) = cost a w l m := by
  refine rows_eq fun b c d _ _ => ?_
  rw [rowFee,rowCharge_eq]
  rfl

theorem rows_cols (hd : 0 < d) (a w l n : ℕ) :
    rows w l (rowCols a d n) = columns a w l d n := by
  refine rows_eq fun b c r _ _ => ?_
  rw [rowCols,ramp_eq hd]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change n-((b+c+r)*d+i*d)=n-d*(i+b+c+r)
  rw [show (b+c+r)*d+i*d=d*(i+b+c+r) by ring]

end Aster71.Contact
end
end

/- AsterSmallRows71 -/
end
end UnitArc030

section UnitBendGuard
set_option autoImplicit false
/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

theorem last_capLin (hp : h∈Banner.roofLin φ l a b (n+1)) :
    cloud E h≤sheet φ Banner.scaleLin Banner.scaleLin n n := by
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  have hv : WeightCap Banner.scaleLin n P := fun x hx =>
    Nat.le_of_lt_succ (Banner.strip_memLin.mp (Banner.tail_memLin.mp hP x hx)).2.2
  exact ⟨P,hv,hv,he⟩

theorem mixed_widthLin (hn : pderiv 2 (pderiv 3 H)≠0) : 3≤Banner.widthLin H := by
  have hi := mem_vars_iff_degreeOf_ne_zero.mpr (degree_if_partial hn)
  obtain ⟨ν,hν,h⟩ := (mem_vars_iff_mem_support 2).mp hi
  have hh : ν+Finsupp.single 3 1∈H.support := by
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    rw [coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
  have ht : Banner.tailLin (ν+Finsupp.single 3 1)≤Banner.widthLin H :=
    Koala73.Loom.highest Banner.scaleLin H _ hh
  rw [Banner.tail_eqLin] at ht
  simp [Finsupp.single_apply] at ht
  have := Finsupp.mem_support_iff.mp h
  omega


theorem bend_full (hr : h ∈ Banner.roofLin φ r a b (n+1)) :
    h ∈ Banner.roof φ r a b (b+1) := by
  refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hr
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨h1,h2,_⟩ := Banner.strip_memLin.mp (Banner.tail_memLin.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw [Banner.tail_eq]
  rw [Contact.ord_eq] at h2
  omega

theorem guardLin [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p) (ht : H.totalDegree*a<p)
    (hm : Multiplicity φ δ l) (hu : Banner.widthLin H*n < 2*l*(k+1))
    (hh : h≠0) (hr : h∈Banner.roofLin φ r a b (n+1)) : Guarded E δ h k := by
  intro f hf he hk i
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf (bend_full hr) i) (copies_pos hf) ht ?_ hz
  by_contra hx
  obtain ⟨u,hi⟩ := hm _ hz hx
  have hc : Cut φ 2 Banner.scaleLin (Banner.widthLin H) :=
    make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
      ((hp H).mpr (dvd_refl _)) hn
  have hw := hc.width_bound hφ (ribbon_factor hφ hh hf (last_capLin hr) i) (trans_block hx hi)
  change l*copies h f*(1*2)≤_ at hw
  rw [show l*copies h f*(1*2)=2*l*copies h f by ring] at hw
  exact hu.not_ge ((Nat.mul_le_mul_left (2*l) hk).trans hw)

end Aster71.Plane
end
end
end UnitBendGuard

section UnitMapleCredit
set_option autoImplicit false
namespace Aster71.Raw

def openingPrice (b u : ℕ) := min (2085*u) (1625*u+200*b) * 1000000000000

theorem opening_le (b u : ℕ) : openingPrice b u ≤ primary.price u :=
  Nat.mul_le_mul_right _ (min_le_left ..)

end Aster71.Raw
end UnitMapleCredit

section UnitTimberRate
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast

structure TimberSleek (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T 9
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

variable {P₀ : Ideal (MvPolynomial Coord E)} {j : K → Coord → E} {basis : f.Basis} {v₂ : ℕ} {B₁ : Box Coord}
  {U : MvPolynomial Coord E}

theorem TimberSleek.reconstruct (h : TimberSleek P₀ T basis ι u d j n r B₁ l s v₂ U)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ r.surface) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P₀ = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d U) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P₀ h.heavy.prime
  have hD : φ (scalarMotion d U).D ≠ 0 := by
    have h₀ : φ (pderiv 3 U) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (r.surface:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

theorem TimberSleek.closed (h : TimberSleek D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 3 ≤ v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*9*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=100000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hx : (3:ℚ)*L≤v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
      linarith)
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply Fifthsimple_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]


variable {price extra steps : ℕ}
theorem JetData.timber_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 90000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ 6 s v₀)
    (hdeg : Law R 3 b₀ w₀) (hmax : b₀ ≤ 20)
    (hb₀ : b₀-1 ≤ s) (hw : w₀ ≤ 7) (hV : 3 ≤ v₀) (hsV : w₀ ≤ v₀+2)
    (h₃ : pderiv 3 (pderiv 3 R) = 0)
    (hs' : v₀ ≤ s) (hmax' : s ≤ 19) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((89000:ℚ)^2/(6:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hW : (scalarMotion d R).Small Fin.val 9 := hdeg.second (by change 2*(w₀-3)+1 ≤ 9; omega)
  have hf := h.ambientFresh hb hr ⟨by omega,Or.inr (Or.inl ⟨by decide,ht⟩)⟩ hq (hdeg.ordinary.trans (by omega : b₀ ≤ 30))
    hR hv ha hW (by decide) (by decide)
  have h₁ : (simple R d).Small B₀.S s := by
    rw [hs.first]
    exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
  have h₂ : (simple R d).Small B₀.T v₀ := by
    rw [hs.second]
    exact simple_small hdeg.index (after_index 3) (by change w₀-3+1≤v₀;omega) (Nat.zero_le _)
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve : RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 ((r.c:ℚ)/6) := by
    have hg := fun z hz => simple_regular (h.aligned z hz) (hv z hz) (ha z hz) h₃
    have hc' := (simple R d).onCurve hg h.init h.constant h.unit h.char h.fresh
      h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
    refine hc'.all hr (by omega) (by omega) ?_
    simpa only [Motion.flow,simple,eval_X] using h.values
  let extra := max 1000 (63000-r.surface)
  let steps := 12000000
  have hcost : 63000 ≤ r.surface+extra := by unfold extra;omega
  have give : b₀*((37236*37236+2*37236)*s) ≤ steps*62000 :=
    (Nat.mul_le_mul hmax (Nat.mul_le_mul_left _ hmax')).trans (by decide)
  have spec : ReserveFresh r b.d b₀ s 89000 extra steps := by
    refine ⟨?_,?_,by decide,by decide,give.trans (Nat.mul_le_mul_left _ (by decide))⟩
    · have h₄ := hr.bounds.2.2.2.2.1
      have h₅ := hr.charges.2.2.1
      by_cases hv : 63000-r.surface ≤ 1000
      · rw [show extra=1000 from max_eq_left hv,Nat.mul_add]
        omega
      rw [show r.surface+extra=63000 by unfold extra;omega]
      exact (Nat.mul_le_mul_right _ h₄).trans (by decide)
    · rw [Nat.mul_add,Nat.mul_comm _ r.surface]
      apply Nat.add_le_add hr.charges.1.le
      exact (show steps≤(31008-18808)*1000 by decide).trans
        (Nat.mul_le_mul (Nat.sub_le_sub_right hr.bounds.2.1 _) (le_max_left ..))
  refine RateCap.mono ?_ (spec.money (l:=6))
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hb' : b.d ≤ r.x := by have := hr.bounds; omega
  have hcomp (P : Ideal (MvPolynomial Coord E)) (hp : P.IsPrime) (hu : pderiv 3 R ∉ P)
      (htan : Tangent ((simple R d).differential d) P) :
      (simple R d).check d b ι (ν Polynomial.X) n r.x ∈ P ↔
      (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ P :=
    (Fifthsimple_parallel d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
      (Fifthsimple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
  have hzero : Tangent ((simple R d).differential d) (Ideal.span {R}) :=
    Tangent.principal (by
      change Implicit.delta d (after 3) R 3 R ∈ Ideal.span {R}
      rw [Implicit.delta_Q]; exact Ideal.zero_mem _)
  have haux := mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
    (fun hx => hsep (hD hx)) hzero).mp hf
  have hr' := fun z hz => simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
  obtain ⟨htan,hsing⟩ := hH.FifthsimpleFresh give spec hr (by omega) (h.sub hu (le_refl 3))
    hr' hcost hs h₁ h₂ hV hs' (by omega) hD' hq hdeg.ordinary (by omega) hsep haux
  have hI : TimberSleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R :=
    ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
      by rw [hs.second]; exact hW,(Fifthsimple_parallel d R D).tangent hp le_rfl hsep htan,
      (hcomp _ hp hsep htan).mp hsing⟩
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hV (by decide)
    (by decide) hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
end UnitTimberRate
