-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc028
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

set_option Elab.async true
section
set_option autoImplicit false
set_option Elab.async true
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
  prior : Prior (toE D) f.labels y 146600 63000 W.r W.t W.z

structure Excess (f : Family) (y : K → Coord → E)
    (R D H : MvPolynomial Coord (Polynomial k)) (W : Trial) : Prop extends Atom R H where
  joint : D*H ∣ R
  large : W.price (index H) < (sites f y D H).card

theorem Seed.search (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : 197 + W.price (84-index D) < (rest f y D).card) :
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
  have hu := W.price_mono (show index F ≤ 84-index D by omega)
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
  slice b u 146600 63000 < ((z:ℚ)+1)*((n:ℚ)-discard b u)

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
    Prior (toE H) f.labels y 146600 63000 H.totalDegree (index H) z := by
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

def target : ℕ := 245600000000000000
def millionBillion (n : ℕ) := n*1000000000000000

theorem Seed.retry (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : (hits f y D).card + 197 + W.price (84-index D) < target) :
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
    (he : i+j+197+V.price (84-index D-index H) < target) :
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
  degree : b ≤ 18
  main : 563950000000000*firstCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n
  mixed : both = true → u=5 →
     563950000000000*secondCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n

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
  let A := ((n:ℚ)-discard b u)/563950000000000
  have hu : 3 ≤ u := hx.low
  have hu' : u ≤ 5 := hx.high
  have h₀ : b ≤ 18 := hx.degree
  have h₁ : firstCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.main]
  have h₂ (hd : pderiv 2 (pderiv 3 (toE H)) ≠ 0) (hv : 3 ≤ u-2) :
      secondCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.mixed (hb hd) (show u=5 by omega)]
  have ht := h.full.graph_count g (h.toAtom.short hr)
    (show u=u-2+2 by omega) (show graphSpeed b u ≤ 17 by unfold graphSpeed;omega)
    (by omega) (by omega) (by change b ≤ _;unfold graphSpeed;omega) (le_max_right ..) h₁ h₂
  apply Nat.cast_le (α:=ℚ) |>.mp
  exact ht.trans_eq (by unfold A b u;ring)

theorem reject (g : Concrete k f y) (hr : Seed f y R)
    (hx : GraphStop H.totalDegree (index H) m true) : False :=
  h.large.not_ge (h.graph g hr hx (fun _ => rfl))

theorem force_mixed (g : Concrete k f y) (hr : Seed f y R)
    (hx : GraphStop H.totalDegree (index H) m false) : mixedLead E H :=
  Classical.byContradiction fun hn => h.large.not_ge (h.graph g hr hx (fun he => (hn he).elim))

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

def primary : Trial := ⟨224,0,0,0,[34,31,29,27,24,20,14,7]⟩

def possible (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 84 ∧ u ≤ 3*b ∧ b ≤ W.limit u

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

theorem Seed.initial (hr : Seed f y R) (g : Setup f y) :
    ∃ H,Excess f y R 1 H primary := by
  apply hr.retry g (one_dvd _)
  have he : hits f y (1 : MvPolynomial Coord (Polynomial k)) = ∅ :=
    locus_unit isUnit_one _ _
  rw [he,card_empty]
  exact lt_of_le_of_lt (Nat.add_le_add_left
    (primary.price_mono (Nat.sub_le 84 _)) _) (by decide)

theorem Seed.select (hr : Seed f y R) (g : Concrete k f y) (hp : primary.Checked) :
    ∃ H,Leader f y R H := by
  have hh : ∃ H,Excess f y R 1 H primary ∧ Favored f y R H := by
    by_cases hn : ∃ H,Excess f y R 1 H primary ∧ 5 ≤ index H
    · obtain ⟨H,h₁,h₂⟩ := hn
      exact ⟨H,h₁,fun h => False.elim (by omega)⟩
    obtain ⟨H,hH⟩ := hr.initial g.toSetup
    refine ⟨H,hH,fun _ G hG hg => le_of_not_gt fun he => ?_⟩
    exact hn ⟨G,⟨hG,by simpa using hG.divides,by rwa [sites_one]⟩,hg⟩
  obtain ⟨H,hH,hc⟩ := hh
  obtain ⟨h₁,h₂⟩ := hH.focus g hr hp (Reserve.one _ _ _ rfl rfl)
  exact ⟨H,h₁,h₁.possible hr h₂,hc⟩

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
  fee : ∃ m : ℕ,n+m+197+V.price (84-u-v) < target ∧
    (GraphStop e v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

structure Cascade (W V : Trial) (b u n : ℕ) : Prop where
  degree : W.r ≤ b
  order : W.t ≤ u
  initial : Offset b u (primary.price u) W.z
  need : n+197+W.price (84-u) < target
  candidates : ∀ e v,possible W e v → GraphStop e v (W.price v) true ∨ Pair W V b u n e v
  last : ∀ e v,possible V e v → GraphStop e v (V.price v) true

namespace Leader
variable (h : Leader f y R H) (hr : Seed f y R)
include h hr

theorem second_fee (g : Concrete k f y)
    (hg : Rich f y R G (W.price (index G)))
    (hp : Pair W V H.totalDegree (index H) n G.totalDegree (index G)) :
    ∃ m : ℕ,(hits f y G).card ≤ m ∧
      n+m+197+V.price (84-index H-index G) < target := by
  obtain ⟨m,hm,hg'⟩ := hp.fee
  refine ⟨m,?_,hm⟩
  rcases hg' with he|⟨hu,hv,he⟩
  · exact hg.graph g hr he (fun _ => rfl)
  exact (h.choice hu G hg.toAtom hv).trans he

theorem accumulate (g : Concrete k f y) (hw : W.Checked) (hv : V.Checked)
    (hc : Cascade W V H.totalDegree (index H) n) : Rich f y R H n := by
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := h.toRich.reserve g.toSetup hc.degree hc.order hc.initial
  obtain ⟨G,hG⟩ := hr.retry g.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 197) _) hc.need)
  obtain ⟨hg,hg'⟩ := hG.focus g hr hw hd
  rcases hc.candidates _ _ (hg.possible hr hg') with he|hp
  · exact hg.reject g hr he
  obtain ⟨m,hm,hl⟩ := h.second_fee hr g hg hp
  have hd' := hG.reserve g.toSetup h.toRich hg hp.degree hp.order hp.first hp.second
  obtain ⟨Q,hQ⟩ := hr.retry_two g.toSetup hG h.toRich hn hm hl
  obtain ⟨hq,hq'⟩ := hQ.focus g hr hv hd'
  exact hq.reject g hr (hc.last _ _ (hq.possible hr hq'))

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

def fee (b u a w : ℕ) := 117034^2*mv b u (originRate b u) a w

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
  fee b u 146600 63000 + (z+1)*fee b u b u < (z+1)*720*n

instance : Decidable (Below b u a w n) := by unfold Below;infer_instance
instance : Decidable (Ahead b u n z) := by unfold Ahead;infer_instance

theorem Below.sound (h : Below b u a w n) : slice b u a w < n := by
  have he : (fee b u a w:ℚ) < 720*n := by exact_mod_cast (show fee b u a w < 720*n from h)
  rw [fee_eq] at he
  linarith only [he]

theorem Ahead.sound (h : Ahead b u n z) : Offset b u n z := by
  have he : (fee b u 146600 63000:ℚ)+((z:ℚ)+1)*fee b u b u < ((z:ℚ)+1)*720*n := by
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
  3 ≤ u ∧ u ≤ 5 ∧ b ≤ 18 ∧
  563950000000000*180*(6*s*v^2)+fee b u b u ≤
    720*n + 563950000000000*180*(3*v^3) ∧
  (both = true → u = 5 →
    563950000000000*180*(4*s*v^2+(2*v-1)*(4*s*v))+fee b u b u ≤
      720*n + 563950000000000*180*((2*v-1)*(3*v^2)))

instance {both : Bool} : Decidable (graphI b u n both) := by
  unfold graphI
  dsimp only
  infer_instance

theorem graph_cleared {p q : ℕ}
    (h : 563950000000000*180*p+fee b u b u ≤ 720*n+563950000000000*180*q) :
    563950000000000*(((p:ℚ)-q)/4)+Layers.discard b u ≤ n := by
  have he : (563950000000000:ℚ)*180*p+fee b u b u ≤ 720*n+563950000000000*180*q := by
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
  117034^2*(2*b*v^2+4*u*v*s) < 4*n + 117034^2*(3*u*v^2)

instance : Decidable (projectedI b u s v n) := by unfold projectedI;infer_instance

theorem projected_sound (h : projectedI b u s v n) : projectedCost b u s v < n := by
  have ht : (117034:ℚ)^2*(2*b*(v:ℚ)^2+4*u*v*s) <
      4*n+117034^2*(3*u*(v:ℚ)^2) := by
    unfold projectedI at h
    exact_mod_cast h
  unfold projectedCost
  linarith only [ht]

end Aster71.Tests
end
end

end
