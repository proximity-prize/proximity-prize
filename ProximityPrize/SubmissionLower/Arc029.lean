import ProximityPrize.SubmissionLower.Arc028
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import ProximityPrize.SubmissionLower.Arc026
import ProximityPrize.SubmissionLower.Arc021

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
    (hl : 247 + W.price (106-index D) < (rest f y D).card) :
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
  have hu := W.price_mono (show index F ≤ 106-index D by omega)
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

def target : ℕ := 250220000000000000
def millionBillion (n : ℕ) := n*1000000000000000

theorem Seed.retry (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : (hits f y D).card + 247 + W.price (106-index D) < target) :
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
    (he : i+j+247+V.price (106-index D-index H) < target) :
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
  degree : b ≤ 20
  main : 565000000000000*firstCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n
  mixed : both = true → u=5 →
     565000000000000*secondCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n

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
  let A := ((n:ℚ)-discard b u)/565000000000000
  have hu : 3 ≤ u := hx.low
  have hu' : u ≤ 5 := hx.high
  have h₀ : b ≤ 20 := hx.degree
  have h₁ : firstCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.main]
  have h₂ (hd : pderiv 2 (pderiv 3 (toE H)) ≠ 0) (hv : 3 ≤ u-2) :
      secondCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.mixed (hb hd) (show u=5 by omega)]
  have ht := h.full.graph_count g (h.toAtom.short hr)
    (show u=u-2+2 by omega) (show graphSpeed b u ≤ 19 by unfold graphSpeed;omega)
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

def primary : Trial := ⟨2360,0,0,0,[34,31,29,27,24,20,14,7]⟩

def possible (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 106 ∧ u ≤ 3*b ∧ b ≤ W.limit u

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
  fee : ∃ m : ℕ,n+m+247+V.price (106-u-v) < target ∧
    (GraphStop e v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

structure Cascade (W V : Trial) (b u n : ℕ) : Prop where
  degree : W.r ≤ b
  order : W.t ≤ u
  initial : Offset b u (primary.price u) W.z
  need : n+247+W.price (106-u) < target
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

def fee (b u a w : ℕ) := 117445^2*mv b u (originRate b u) a w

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
  3 ≤ u ∧ u ≤ 5 ∧ b ≤ 20 ∧
  565000000000000*180*(6*s*v^2)+fee b u b u ≤
    720*n + 565000000000000*180*(3*v^3) ∧
  (both = true → u = 5 →
    565000000000000*180*(4*s*v^2+(2*v-1)*(4*s*v))+fee b u b u ≤
      720*n + 565000000000000*180*((2*v-1)*(3*v^2)))

instance {both : Bool} : Decidable (graphI b u n both) := by
  unfold graphI
  dsimp only
  infer_instance

theorem graph_cleared {p q : ℕ}
    (h : 565000000000000*180*p+fee b u b u ≤ 720*n+565000000000000*180*q) :
    565000000000000*(((p:ℚ)-q)/4)+Layers.discard b u ≤ n := by
  have he : (565000000000000:ℚ)*180*p+fee b u b u ≤ 720*n+565000000000000*180*q := by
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
    check (fun j => if u ≤ 3*(j+1) then p (j+1) u else true) (W.limit u)) 110

theorem limits_sound {p : ℕ → ℕ → Bool} (h : limits W p = true)
    (ha : possible W b u) : p b u = true := by
  obtain ⟨hu,hv,ht,hb⟩ := ha
  obtain ⟨i,rfl⟩ : ∃ i,u = i+3 := ⟨u-3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,b = j+1 := ⟨b-1,by omega⟩
  have hh := checked h (show i < 110 by omega)
  have he := checked hh (show j < W.limit (i+3) from hb)
  exact (ite_eq_left ht).symm.trans he

def checkProjection (W : Trial) :=
  check (fun i =>
    let u := i+1
    let s := 2*(W.width-1)
    let v := 2*u-1
    decide (v < s ∧ projectedI W.width u s v (W.price u))) (106-W.t)

theorem projection_sound (h : checkProjection W = true)
    (hu : 0 < u) (hv : u+W.t ≤ 106) :
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < 106-W.t by omega)
  dsimp only at hh
  exact ⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩

def pairI (W V : Trial) (b u n a v : ℕ) :=
  let burden := n+247+V.price (106-u-v)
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
  refine ⟨hb,ht,h₁.sound,h₂.sound,target-(n+247+V.price (106-u-v))-1,by omega,?_⟩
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
    n+247+W.price (106-u) < target ∧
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
  (u=5 → graphI b u n false) ∧ Below b u (247+b) (106+u) n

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
    ∀ u : ℕ, 0 < u → u+W.t ≤ 106 →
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

section UnitJointRamp
set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- The cap on c+d adds the segment of slope two to the original row. -/
def clippedRamp (m n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
    ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j)

theorem by_ranges (m n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
      ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j) =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem clipped_eq (m n r f u : ℕ) (hr : r ≤ f) :
    clippedRamp m n r f u =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact by_ranges m n r f u hr l h j hl hh hj el eh ej

/-- On the inclined boundary the available room for tickets runs backwards.
The first two pieces decrease, the third is constant, and the last increases. -/
def reverseRamp (m z n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
    (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j)

theorem reverse_ranges (m z n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
      (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j) =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · have st (x y : ℕ) : x*y = ∑ _i ∈ range x, y := by simp
    rw [st]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem reverse_eq (m z n r f u : ℕ) (hr : r ≤ f) :
    reverseRamp m z n r f u =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact reverse_ranges m z n r f u hr l h j hl hh hj el eh ej

def baseFee (m b c d : ℕ) :=
  let s := 106-(b+2*c+3*d)
  let f := 46-(c+d)
  let r := min (29-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (204-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (204-(b+c+d)),Tickets.Joint.fee 106 29 46 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 203 the edge n + b + c + d = 309 cuts each row once. -/
def tailLen (g : ℕ) := min (247-203) (106-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 46 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 106 →
      row b c d = ∑ i ∈ range (204-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 106 29 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 46
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 204-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 247+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 247+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t tailLen headroom topCap
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (204-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 106 29 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,ramp_eq hp]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
  rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]

/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (m b c d : ℕ) :=
  let g := b+c+d
  let s := 106-(b+2*c+3*d)
  let f := 46-(c+d)
  let r := min (29-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 309 (106-g) r f u -
    reverseRamp (m+2*g) 309 (106-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 106) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (204-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 106-(b+2*c+3*d)
  let f := 46-(c+d)
  let r := min (29-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 309 (106-g) r f u - reverseRamp (m+2*g) 309 (106-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 106-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 106 := by unfold g;omega
  let i := 106-g-1-j
  let a := 204-g+j
  have he : a+b+c+d=204+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(204+j)-309 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(204+j)-309) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (29-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(309+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 106 29 46 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(204+j)-309)+i=309 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (29-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 106 29 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 106 29 46 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 29 then
    loop (fun c => loop (fun b => g b c d) (106-3*d-2*c+1)) ((106-3*d)/2+1) else 0
def capacity := clipped (rowArea 132078 (183*178344))
def demand := clipped (rowBill 183)

end Aster71.Contact.JointSeed
end
end JointRows
end UnitJointRamp

section UnitJointValuesA
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 7241919511092 ∧ subtotal demand 0 = 24251582 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 5865892073952 ∧ subtotal demand 4 = 20707826 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 4601963808300 ∧ subtotal demand 8 = 17195782 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 3458971900440 ∧ subtotal demand 12 = 13720186 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 2448464310168 ∧ subtotal demand 16 = 10329049 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 1596027705270 ∧ subtotal demand 20 = 7173416 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 914465097198 ∧ subtotal demand 24 = 4388676 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 414040566456 ∧ subtotal demand 28 = 2133753 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 0 ∧ subtotal demand 32 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
end UnitJointValuesA

section UnitJointValuesB
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 6887886638106 ∧ subtotal demand 1 = 23361774 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 5539055507622 ∧ subtotal demand 5 = 19827182 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 4304532845202 ∧ subtotal demand 9 = 16322606 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 3193155837150 ∧ subtotal demand 13 = 12860462 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 2219210042274 ∧ subtotal demand 17 = 9509563 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 1408526067522 ∧ subtotal demand 21 = 6433504 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 771260545392 ∧ subtotal demand 25 = 3764672 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 317757602580 ∧ subtotal demand 29 = 1671175 := by decide +kernel
theorem sum33 : subtotal capacity 33 = 0 ∧ subtotal demand 33 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
end UnitJointValuesB

section UnitJointValuesC
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum2 : subtotal capacity 2 = 6540445720230 ∧ subtotal demand 2 = 22474836 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 5219363220546 ∧ subtotal demand 6 = 18948264 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 4014798485502 ∧ subtotal demand 10 = 15451932 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 2935588701402 ∧ subtotal demand 14 = 12005936 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 2001521582676 ∧ subtotal demand 18 = 8713413 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 1233251713386 ∧ subtotal demand 22 = 5725602 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 640954648800 ∧ subtotal demand 26 = 3183605 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal demand 30 = 0 := by decide +kernel
theorem sum34 : subtotal capacity 34 = 0 ∧ subtotal demand 34 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
end UnitJointValuesC

section UnitJointValuesD
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 6199734838500 ∧ subtotal demand 3 = 21590302 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 4906953293760 ∧ subtotal demand 7 = 18071086 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 3732898810236 ∧ subtotal demand 11 = 14584254 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 2686408574232 ∧ subtotal demand 15 = 11157582 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 1792826503074 ∧ subtotal demand 19 = 7929715 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 1067578695600 ∧ subtotal demand 23 = 5038552 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 520874171454 ∧ subtotal demand 27 = 2634023 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 := by decide +kernel
theorem sum35 : subtotal capacity 35 = 0 ∧ subtotal demand 35 = 0 := by decide +kernel

end Aster71.Contact.JointSeed
end
end UnitJointValuesD

section UnitJointTable
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (7241919511092,24251582),
  (6887886638106,23361774),
  (6540445720230,22474836),
  (6199734838500,21590302),
  (5865892073952,20707826),
  (5539055507622,19827182),
  (5219363220546,18948264),
  (4906953293760,18071086),
  (4601963808300,17195782),
  (4304532845202,16322606),
  (4014798485502,15451932),
  (3732898810236,14584254),
  (3458971900440,13720186),
  (3193155837150,12860462),
  (2935588701402,12005936),
  (2686408574232,11157582),
  (2448464310168,10329049),
  (2219210042274,9509563),
  (2001521582676,8713413),
  (1792826503074,7929715),
  (1596027705270,7173416),
  (1408526067522,6433504),
  (1233251713386,5725602),
  (1067578695600,5038552),
  (914465097198,4388676),
  (771260545392,3764672),
  (640954648800,3183605),
  (520874171454,2634023),
  (414040566456,2133753),
  (317757602580,1671175),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<36) :
    subtotal capacity i = cols i ∧ subtotal demand i = fees i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
  · exact sum29
  · exact sum30
  · exact sum31
  · exact sum32
  · exact sum33
  · exact sum34
  · exact sum35

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<36 → subtotal g i = data i) :
    rows 106 29 g = loop data 36 := by
  unfold rows
  rw [show 106/3+1=36 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+320713482) :
    a = 262144*b+320713482 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132078 (183*178344) = 262144 * bill 183 + 320713482 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132078 by decide) (183*178344)).symm.trans hc
  have hb := (fee_rows 183).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 183 247 106 29 132078 (183*178344),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
end UnitJointTable

section UnitFourthLeftSum
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 245. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 245-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 160 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 160 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 195 85 23).filter
  (fun x => x 2 + x 3 ≤ 37 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 195 ∧ ord x ≤ 85 ∧
    x 3 ≤ 23 ∧ x 2 + x 3 ≤ 37 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 85 23 37 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 195) (hw : b+2*c+3*d ≤ 85)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 85 → d ≤ 23 → c+d ≤ 37 →
      h < Tickets.Joint.fee 85 23 37 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 160 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 195 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 195 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 85 23 37 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 195) (hw : b+2*c+3*d ≤ 85)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 195) (hw : b+2*c+3*d ≤ 85)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 195) hw hd hc
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (top_anti (by omega))))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite

theorem collect_physical : collect k d n ≤ physical k 195 85 23 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

end Aster71.Contact.JointSeed.FourthLeft
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

def baseFee (m b c d : ℕ) :=
  let s := 85-(b+2*c+3*d)
  let f := 37-(c+d)
  let r := min (23-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (161-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (161-(b+c+d)),Tickets.Joint.fee 85 23 37 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed.FourthLeft
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 160 the edge n + b + c + d = 245 cuts each row once. -/
def tailLen (g : ℕ) := min (195-160) (85-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 37 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 85 →
      row b c d = ∑ i ∈ range (161-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 85 23 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 37
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 161-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 195+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 195+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t tailLen headroom topCap
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (161-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 85 23 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,ramp_eq hp]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
  rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]

/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (m b c d : ℕ) :=
  let g := b+c+d
  let s := 85-(b+2*c+3*d)
  let f := 37-(c+d)
  let r := min (23-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 245 (85-g) r f u -
    reverseRamp (m+2*g) 245 (85-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 85) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (161-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 85-(b+2*c+3*d)
  let f := 37-(c+d)
  let r := min (23-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 245 (85-g) r f u - reverseRamp (m+2*g) 245 (85-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 85-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 85 := by unfold g;omega
  let i := 85-g-1-j
  let a := 161-g+j
  have he : a+b+c+d=161+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(161+j)-245 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(161+j)-245) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (23-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(245+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 85 23 37 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(161+j)-245)+i=245 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (23-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 85 23 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 85 23 37 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 23 then
    loop (fun c => loop (fun b => g b c d) (85-3*d-2*c+1)) ((85-3*d)/2+1) else 0
def capacity := clipped (rowArea 132078 (145*178344-0))
def demand (m : ℕ) := clipped (rowBill m)

end Aster71.Contact.JointSeed.FourthLeft
end
end JointRows

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 2938207508502 ∧ subtotal (demand 145) 0 = 9858916 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2760556433850 ∧ subtotal (demand 145) 1 = 9411392 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 2586998258640 ∧ subtotal (demand 145) 2 = 8965648 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 2417642223900 ∧ subtotal (demand 145) 3 = 8521302 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2252597570658 ∧ subtotal (demand 145) 4 = 8078092 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 2091973539942 ∧ subtotal (demand 145) 5 = 7635876 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 1935879372780 ∧ subtotal (demand 145) 6 = 7194632 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1784424310200 ∧ subtotal (demand 145) 7 = 6754458 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum8 : subtotal capacity 8 = 1637717593230 ∧ subtotal (demand 145) 8 = 6315572 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1495868462898 ∧ subtotal (demand 145) 9 = 5878312 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1358986160232 ∧ subtotal (demand 145) 10 = 5443136 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1227179926260 ∧ subtotal (demand 145) 11 = 5010622 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1100559002010 ∧ subtotal (demand 145) 12 = 4581468 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 980929407870 ∧ subtotal (demand 145) 13 = 4164418 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 866724842658 ∧ subtotal (demand 145) 14 = 3752935 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 759772695990 ∧ subtotal (demand 145) 15 = 3356325 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum16 : subtotal capacity 16 = 658485693690 ∧ subtotal (demand 145) 16 = 2968019 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 564712726680 ∧ subtotal (demand 145) 17 = 2597903 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 476845415712 ∧ subtotal (demand 145) 18 = 2239358 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 396754312500 ∧ subtotal (demand 145) 19 = 1902868 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 322810652892 ∧ subtotal (demand 145) 20 = 1581751 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 256909587480 ∧ subtotal (demand 145) 21 = 1287127 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 197405104710 ∧ subtotal (demand 145) 22 = 1012259 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 146218479210 ∧ subtotal (demand 145) 23 = 768933 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal (demand 145) 24 = 0 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal (demand 145) 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal (demand 145) 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 145) 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 145) 28 = 0 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<29 → subtotal g i = data i) :
    rows 85 23 g = loop data 29 := by
  unfold rows
  rw [show 85/3+1=29 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([2938207508502, 2760556433850, 2586998258640, 2417642223900, 2252597570658, 2091973539942, 1935879372780, 1784424310200, 1637717593230, 1495868462898, 1358986160232, 1227179926260, 1100559002010, 980929407870, 866724842658, 759772695990, 658485693690, 564712726680, 476845415712, 396754312500, 322810652892, 256909587480, 197405104710, 146218479210, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([9858916, 9411392, 8965648, 8521302, 8078092, 7635876, 7194632, 6754458, 6315572, 5878312, 5443136, 5010622, 4581468, 4164418, 3752935, 3356325, 2968019, 2597903, 2239358, 1902868, 1581751, 1287127, 1012259, 768933, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<29) :
    subtotal capacity i = value0 i ∧ subtotal (demand 145) i = value1 i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
theorem calc0 : heightSum 132078 (145*178344-0) = 31216159282494 := by
  rw [← col_rows (show 0<132078 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 145 = 119281322 := by
  rw [← fee_rows 145]
  refine Eq.trans (table (demand 145) value1 (fun i hi => (values i hi).2)) ?_
  decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeftSum

section UnitFourthRightSum
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 243. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 243-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 161 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 161 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 194 82 22).filter
  (fun x => x 2 + x 3 ≤ 36 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 194 ∧ ord x ≤ 82 ∧
    x 3 ≤ 22 ∧ x 2 + x 3 ≤ 36 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 82 22 36 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 194) (hw : b+2*c+3*d ≤ 82)
    (hd : d ≤ 22) (hc : c+d ≤ 36) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 82 → d ≤ 22 → c+d ≤ 36 →
      h < Tickets.Joint.fee 82 22 36 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 161 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 194 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 194 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 82 22 36 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 194) (hw : b+2*c+3*d ≤ 82)
    (hd : d ≤ 22) (hc : c+d ≤ 36) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 194) (hw : b+2*c+3*d ≤ 82)
    (hd : d ≤ 22) (hc : c+d ≤ 36) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 194) hw hd hc
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (top_anti (by omega))))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite

theorem collect_physical : collect k d n ≤ physical k 194 82 22 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

end Aster71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

def baseFee (m b c d : ℕ) :=
  let s := 82-(b+2*c+3*d)
  let f := 36-(c+d)
  let r := min (22-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (162-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (162-(b+c+d)),Tickets.Joint.fee 82 22 36 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed.FourthRight
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 161 the edge n + b + c + d = 243 cuts each row once. -/
def tailLen (g : ℕ) := min (194-161) (82-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 36 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 82 →
      row b c d = ∑ i ∈ range (162-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 82 22 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 36
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 162-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 194+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 194+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t tailLen headroom topCap
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (162-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 82 22 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,ramp_eq hp]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
  rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]

/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (m b c d : ℕ) :=
  let g := b+c+d
  let s := 82-(b+2*c+3*d)
  let f := 36-(c+d)
  let r := min (22-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 243 (82-g) r f u -
    reverseRamp (m+2*g) 243 (82-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 82) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (162-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 82-(b+2*c+3*d)
  let f := 36-(c+d)
  let r := min (22-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 243 (82-g) r f u - reverseRamp (m+2*g) 243 (82-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 82-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 82 := by unfold g;omega
  let i := 82-g-1-j
  let a := 162-g+j
  have he : a+b+c+d=162+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(162+j)-243 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(162+j)-243) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (22-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(243+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 82 22 36 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(162+j)-243)+i=243 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (22-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 82 22 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 82 22 36 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 22 then
    loop (fun c => loop (fun b => g b c d) (82-3*d-2*c+1)) ((82-3*d)/2+1) else 0
def capacity := clipped (rowArea 132078 (145*178344-132078))
def demand (m : ℕ) := clipped (rowBill m)

end Aster71.Contact.JointSeed.FourthRight
end
end JointRows

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 2760556433850 ∧ subtotal (demand 145) 0 = 9411392 ∧ subtotal (demand 141) 0 = 8772515 ∧ subtotal (demand 140) 0 = 8616867 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2586998258640 ∧ subtotal (demand 145) 1 = 8965648 ∧ subtotal (demand 141) 1 = 8357248 ∧ subtotal (demand 140) 1 = 8208954 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 2417642223900 ∧ subtotal (demand 145) 2 = 8521302 ∧ subtotal (demand 141) 2 = 7943831 ∧ subtotal (demand 140) 2 = 7803012 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 2252597570658 ∧ subtotal (demand 145) 3 = 8078092 ∧ subtotal (demand 141) 3 = 7531898 ∧ subtotal (demand 140) 3 = 7398649 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2091973539942 ∧ subtotal (demand 145) 4 = 7635876 ∧ subtotal (demand 141) 4 = 7121203 ∧ subtotal (demand 140) 4 = 6995593 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 1935879372780 ∧ subtotal (demand 145) 5 = 7194632 ∧ subtotal (demand 141) 5 = 6711620 ∧ subtotal (demand 140) 5 = 6593692 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 1784424310200 ∧ subtotal (demand 145) 6 = 6754458 ∧ subtotal (demand 141) 6 = 6303143 ∧ subtotal (demand 140) 6 = 6192914 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1637717593230 ∧ subtotal (demand 145) 7 = 6315572 ∧ subtotal (demand 141) 7 = 5895886 ∧ subtotal (demand 140) 7 = 5793347 := by decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum8 : subtotal capacity 8 = 1495868462898 ∧ subtotal (demand 145) 8 = 5878312 ∧ subtotal (demand 141) 8 = 5490083 ∧ subtotal (demand 140) 8 = 5395199 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1358986160232 ∧ subtotal (demand 145) 9 = 5443136 ∧ subtotal (demand 141) 9 = 5086088 ∧ subtotal (demand 140) 9 = 4998798 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1227179926260 ∧ subtotal (demand 145) 10 = 5010622 ∧ subtotal (demand 141) 10 = 4684375 ∧ subtotal (demand 140) 10 = 4604592 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1100559002010 ∧ subtotal (demand 145) 11 = 4581468 ∧ subtotal (demand 141) 11 = 4285538 ∧ subtotal (demand 140) 11 = 4213149 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 980929407870 ∧ subtotal (demand 145) 12 = 4164418 ∧ subtotal (demand 141) 12 = 3897731 ∧ subtotal (demand 140) 12 = 3832478 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 866724842658 ∧ subtotal (demand 145) 13 = 3752935 ∧ subtotal (demand 141) 13 = 3514783 ∧ subtotal (demand 140) 13 = 3456497 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 759772695990 ∧ subtotal (demand 145) 14 = 3356325 ∧ subtotal (demand 141) 14 = 3145398 ∧ subtotal (demand 140) 14 = 3093762 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 658485693690 ∧ subtotal (demand 145) 15 = 2968019 ∧ subtotal (demand 141) 15 = 2783385 ∧ subtotal (demand 140) 15 = 2738174 := by decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum16 : subtotal capacity 16 = 564712726680 ∧ subtotal (demand 145) 16 = 2597903 ∧ subtotal (demand 141) 16 = 2438016 ∧ subtotal (demand 140) 16 = 2398854 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 476845415712 ∧ subtotal (demand 145) 17 = 2239358 ∧ subtotal (demand 141) 17 = 2103062 ∧ subtotal (demand 140) 17 = 2069668 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 396754312500 ∧ subtotal (demand 145) 18 = 1902868 ∧ subtotal (demand 141) 18 = 1788386 ∧ subtotal (demand 140) 18 = 1760328 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 322810652892 ∧ subtotal (demand 145) 19 = 1581751 ∧ subtotal (demand 141) 19 = 1487723 ∧ subtotal (demand 140) 19 = 1464671 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 256909587480 ∧ subtotal (demand 145) 20 = 1287127 ∧ subtotal (demand 141) 20 = 1211571 ∧ subtotal (demand 140) 20 = 1193042 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 197405104710 ∧ subtotal (demand 145) 21 = 1012259 ∧ subtotal (demand 141) 21 = 953623 ∧ subtotal (demand 140) 21 = 939239 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 146218479210 ∧ subtotal (demand 145) 22 = 768933 ∧ subtotal (demand 141) 22 = 725031 ∧ subtotal (demand 140) 22 = 714258 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 0 ∧ subtotal (demand 145) 23 = 0 ∧ subtotal (demand 141) 23 = 0 ∧ subtotal (demand 140) 23 = 0 := by decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal (demand 145) 24 = 0 ∧ subtotal (demand 141) 24 = 0 ∧ subtotal (demand 140) 24 = 0 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal (demand 145) 25 = 0 ∧ subtotal (demand 141) 25 = 0 ∧ subtotal (demand 140) 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal (demand 145) 26 = 0 ∧ subtotal (demand 141) 26 = 0 ∧ subtotal (demand 140) 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 145) 27 = 0 ∧ subtotal (demand 141) 27 = 0 ∧ subtotal (demand 140) 27 = 0 := by decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<28 → subtotal g i = data i) :
    rows 82 22 g = loop data 28 := by
  unfold rows
  rw [show 82/3+1=28 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([2760556433850, 2586998258640, 2417642223900, 2252597570658, 2091973539942, 1935879372780, 1784424310200, 1637717593230, 1495868462898, 1358986160232, 1227179926260, 1100559002010, 980929407870, 866724842658, 759772695990, 658485693690, 564712726680, 476845415712, 396754312500, 322810652892, 256909587480, 197405104710, 146218479210, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([9411392, 8965648, 8521302, 8078092, 7635876, 7194632, 6754458, 6315572, 5878312, 5443136, 5010622, 4581468, 4164418, 3752935, 3356325, 2968019, 2597903, 2239358, 1902868, 1581751, 1287127, 1012259, 768933, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value2 (i : ℕ) := ([8772515, 8357248, 7943831, 7531898, 7121203, 6711620, 6303143, 5895886, 5490083, 5086088, 4684375, 4285538, 3897731, 3514783, 3145398, 2783385, 2438016, 2103062, 1788386, 1487723, 1211571, 953623, 725031, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value3 (i : ℕ) := ([8616867, 8208954, 7803012, 7398649, 6995593, 6593692, 6192914, 5793347, 5395199, 4998798, 4604592, 4213149, 3832478, 3456497, 3093762, 2738174, 2398854, 2069668, 1760328, 1464671, 1193042, 939239, 714258, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<28) :
    subtotal capacity i = value0 i ∧ subtotal (demand 145) i = value1 i ∧ subtotal (demand 141) i = value2 i ∧ subtotal (demand 140) i = value3 i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
theorem calc0 : heightSum 132078 (145*178344-132078) = 28277951773992 := by
  rw [← col_rows (show 0<132078 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 145 = 109422406 := by
  rw [← fee_rows 145]
  refine Eq.trans (table (demand 145) value1 (fun i hi => (values i hi).2.1)) ?_
  decide +kernel
theorem calc2 : bill 141 = 102232137 := by
  rw [← fee_rows 141]
  refine Eq.trans (table (demand 141) value2 (fun i hi => (values i hi).2.2.1)) ?_
  decide +kernel
theorem calc3 : bill 140 = 100475737 := by
  rw [← fee_rows 140]
  refine Eq.trans (table (demand 140) value3 (fun i hi => (values i hi).2.2.2)) ?_
  decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end
end UnitFourthRightSum
