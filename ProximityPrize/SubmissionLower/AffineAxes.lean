import ProximityPrize.SubmissionLower.AffineRadical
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

variable {D₁ L L' : Derivation ℤ Φ Φ}

def bracketD (δ L : Derivation ℤ Φ Φ) : Derivation ℤ Φ Φ where
  toLinearMap := δ.toLinearMap.comp L.toLinearMap - L.toLinearMap.comp δ.toLinearMap
  map_one_eq_zero' := by change δ (L 1) - L (δ 1)=0;simp
  leibniz' x y := by
    change δ (L (x*y))-L (δ (x*y))=x*(δ (L y)-L (δ y))+y*(δ (L x)-L (δ x))
    simp only [Derivation.leibniz,smul_eq_mul,map_add]
    ring

theorem bracketD_apply (δ L : Derivation ℤ Φ Φ) (x : Φ) :
    bracketD δ L x=δ (L x)-L (δ x) := rfl

def Drops (δ : Derivation ℤ Φ Φ) (n : ℕ) (x : Φ) := δ^[n+1] x=0

theorem Drops.zero (δ : Derivation ℤ Φ Φ) (n : ℕ) : Drops δ n 0 := by
  induction n with
  | zero => exact map_zero δ
  | succ n ih => unfold Drops at *; rw [Function.iterate_succ_apply',ih,map_zero]

theorem Drops.up (h : Drops δ n x) (h' : n ≤ m) : Drops δ m x := by
  induction m,h' using Nat.le_induction with
  | base => exact h
  | succ m h ih => unfold Drops at *;rw [Function.iterate_succ_apply',ih,map_zero]

theorem Drops.step : Drops δ (n+1) x ↔ Drops δ n (δ x) :=
  by unfold Drops; rw [Function.iterate_succ_apply]

theorem Drops.add (h : Drops δ n x) (h' : Drops δ n y) : Drops δ n (x+y) := by
  induction n generalizing x y with
  | zero => exact (map_add δ x y).trans (by rw [show δ x=0 from h,show δ y=0 from h',zero_add])
  | succ n ih =>
    rw [step,map_add]
    exact ih (step.mp h) (step.mp h')

theorem Drops.sub (h : Drops δ n x) (h' : Drops δ n y) : Drops δ n (x-y) := by
  induction n generalizing x y with
  | zero => exact (map_sub δ x y).trans (by rw [show δ x=0 from h,show δ y=0 from h',sub_zero])
  | succ n ih =>
    rw [step,map_sub]
    exact ih (step.mp h) (step.mp h')

namespace Drops
theorem mul {n m : ℕ} {x y : Φ} (h : Drops δ n x) (h' : Drops δ m y) : Drops δ (n+m) (x*y) := by
  cases n with
  | zero =>
    rw [zero_add]
    have hx : δ x=0 := h
    induction m generalizing y with
    | zero =>
      change δ (x*y)=0
      rw [δ.leibniz,hx,show δ y=0 from h',smul_zero,smul_zero,add_zero]
    | succ m ih =>
      rw [step,δ.leibniz,hx,smul_zero,add_zero,smul_eq_mul]
      exact ih (step.mp h')
  | succ n =>
    rw [Nat.succ_add,step,δ.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
    refine Drops.add ?_ (mul (step.mp h) h')
    cases m with
    | zero => rw [show δ y=0 from h',mul_zero];exact Drops.zero ..
    | succ m =>
      rw [show n+(m+1)=n+1+m by omega]
      exact mul h (step.mp h')
termination_by n+m
decreasing_by all_goals omega

end Drops

theorem Drops.left (h : Drops δ 0 y) (h' : Drops δ n x) : Drops δ n (y*x) := by
  simpa only [zero_add] using h.mul h'

namespace Drops
theorem bracket {n : ℕ} {x : Φ} (h : Drops δ n x)
    (hc : ∀ i : ℕ, bracketD δ (bracketD δ L) (δ^[i] x)=0) :
    Drops δ (n+1) (L x) := by
  have hh : Drops δ n (bracketD δ L x) := by
    have hu (j : ℕ) : δ^[j] (bracketD δ L x) = bracketD δ L (δ^[j] x) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
        exact sub_eq_zero.mp (hc j)
    unfold Drops at *
    rw [hu,h,map_zero]
  rw [step,show δ (L x) = bracketD δ L x + L (δ x) by rw [bracketD_apply,sub_add_cancel]]
  apply hh.add
  cases n with
  | zero => rw [show δ x=0 from h,map_zero];exact Drops.zero ..
  | succ n =>
    apply bracket (step.mp h)
    intro i
    rw [←Function.iterate_succ_apply]
    exact hc _
termination_by n
decreasing_by omega

end Drops
set_option backward.isDefEq.respectTransparency false
def firstNormal (H : MvPolynomial Coord E) :
    Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E) :=
  pderiv 3 H • (pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ - pderiv 1 H • (pderiv (R:=E) (σ:=Coord) 3).restrictScalars ℤ

theorem firstNormal_apply (H P : MvPolynomial Coord E) :
    firstNormal H P=pderiv 3 H*pderiv 1 P-pderiv 1 H*pderiv 3 P := rfl

theorem first_partial (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) : ∃ δ,Partial φ 1 δ ∧
      ∀ P, active P 2 → δ (φ P) = φ (pderiv 1 P) := by
  have ht : Tangent (firstNormal H) (RingHom.ker φ.toRingHom) := by
    rw [ker_span hp]
    apply Tangent.principal
    rw [firstNormal_apply,mul_comm,sub_self]
    exact Ideal.zero_mem _
  obtain ⟨D,hD⟩ := hφ.extend ht
  let z := φ (pderiv 3 H)
  have he (P : MvPolynomial Coord E) :
      (z⁻¹ • D) (φ P)=z⁻¹ * φ (firstNormal H P) := congrArg (z⁻¹ * ·) (hD P)
  refine ⟨z⁻¹ • D,⟨?_,?_,?_⟩,?_⟩
  · intro c
    rw [←φ.commutes,he,firstNormal_apply]
    change z⁻¹*φ (pderiv 3 H*pderiv 1 (C c)-pderiv 1 H*pderiv 3 (C c))=0
    simp
  · rw [axis,he,firstNormal_apply]
    simpa [pderiv_X,z] using inv_mul_cancel₀ hn
  · intro i hi
    obtain ⟨hi,hj⟩ := hi
    rw [axis,he,firstNormal_apply]
    simp [pderiv_X,hi,hj]
  intro P hu
  rw [he,firstNormal_apply,hu.silent (show (2:Coord)<3 by decide),mul_zero,sub_zero,map_mul,←mul_assoc,
    inv_mul_cancel₀ hn,one_mul]


def removeAxis (φ : MvPolynomial Coord E →ₐ[E] Φ) (D₀ δ : Derivation ℤ Φ Φ) :=
  D₀ - axis φ 2 • δ

theorem remove_apply (φ : MvPolynomial Coord E →ₐ[E] Φ) (D₀ δ : Derivation ℤ Φ Φ) (x : Φ) :
    removeAxis φ D₀ δ x = D₀ x - axis φ 2 * δ x := rfl

theorem stablePlanar (D₁ : Derivation ℤ Φ Φ)
    (h₀ : ∀ a : E,D₁ (algebraMap E Φ a) ∈ Plane.base φ 2)
    (h₁ : D₁ (axis φ 0) ∈ Plane.base φ 2) (h₂ : D₁ (axis φ 1) ∈ Plane.base φ 2)
    (hx : x ∈ Plane.base φ 2) : D₁ x ∈ Plane.base φ 2 := by
  refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _ => D₁ x ∈ Plane.base φ 2)
    ?_ h₀ ?_ ?_ ?_ hx
  · rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> assumption
  · intro a b _ _ ha hb;rw [map_add]; exact add_mem ha hb
  · intro a ha hu;rw [D₁.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hu
  intro a b ha hb hu hv
  rw [D₁.leibniz,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem ha hv) (mul_mem hb hu)

theorem Partial.keeps (h : Partial φ 1 δ) (hx : x ∈ Plane.base φ 2) : δ x ∈ Plane.base φ 2 :=
  stablePlanar δ (fun a => by rw [h.quiet a];exact zero_mem _)
    (by rw [h.rest 0 ⟨by decide,by decide⟩];exact zero_mem _) (by rw [h.own];exact one_mem _) hx

theorem Flow.removed (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ) (hx : x ∈ Plane.base φ 2) :
    removeAxis φ D₀ δ x ∈ Plane.base φ 2 :=
  stablePlanar _ (fun a => by rw [remove_apply,hf.start,h.quiet a,mul_zero,sub_zero]
                              exact (Plane.base φ 2).algebraMap_mem _)
    (by rw [remove_apply,h.rest 0 ⟨by decide,by decide⟩,hf.next 0 (by decide),mul_zero,sub_zero]
        exact base_axis φ (j:=1) ⟨by decide,by decide⟩)
    (by rw [remove_apply,h.own,hf.next 1 (by decide),mul_one];change axis φ 2 - axis φ 2 ∈ Plane.base φ 2; rw [sub_self];exact zero_mem _) hx

theorem Flow.planar (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ) :
    Quiet (Plane.base φ 2) (bracketD δ (bracketD δ (removeAxis φ D₀ δ))) := by
  have hh : Quiet E (bracketD δ (bracketD δ (removeAxis φ D₀ δ))) := by
    intro a
    have hv : ∀ a : E, δ (algebraMap E Φ a) = 0 := h.quiet
    simp only [bracketD_apply,remove_apply,hv,hf.start,map_zero,mul_zero,sub_zero]
  apply hh.adjoin
  rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
  have h₀ : D₀ (axis φ 0)=axis φ 1 := hf.next _ (by decide)
  have h₁ : D₀ (axis φ 1)=axis φ 2 := hf.next _ (by decide)
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    simp only [bracketD_apply,remove_apply,h.rest 0 ⟨by decide,by decide⟩,h.own,h₀,h₁,Derivation.map_one_eq_zero,map_zero,mul_one,mul_zero,sub_zero,sub_self]

theorem Flow.bound_remove (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ) (hx : x ∈ Plane.base φ 2)
    (hd : Drops δ n x) : Drops δ (n+1) (removeAxis φ D₀ δ x) := by
  apply Drops.bracket hd
  intro i
  have hi : δ^[i] x ∈ Plane.base φ 2 := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply'];exact h.keeps ih
  exact hf.planar h ⟨_,hi⟩

end Aster71.Plane
end
end

