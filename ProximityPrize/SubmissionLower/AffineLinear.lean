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

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

theorem normal_chart (ht : Transcendental (base φ 2) z)
    (hx : x ∉ floorRing φ) (hz : D₀ z=0)
    (hs : x ∈ IntermediateField.adjoin (base φ 2) {z})
    (hg : z ∈ IntermediateField.adjoin (base φ 2) {x}) :
    ∃ Z₁ u v : Φ, Z₁ ∈ base φ 2 ∧ u ∈ base φ 2 ∧ v ∈ base φ 2 ∧ u ≠ 0 ∧
      D₀ Z₁ * (x+u*v)^2 + D₀ u * x - u * D₀ x - u^2 * D₀ v = 0 := by
  let K := base φ 2
  obtain ⟨a,b,c,d,he,hn⟩ := mobius ht hs hg
  have hnz : z ≠ 0 := by
    intro h
    exact ht (by rw [h];exact isAlgebraic_zero)
  have gen : ∃ w A B C' D' : Φ, D₀ w = 0 ∧ w ∉ K ∧ A ∈ K ∧ B ∈ K ∧ C' ∈ K ∧ D' ∈ K ∧ C' ≠ 0 ∧
      x*(C'*w+D') = A*w+B := by
    have hz' : z ∉ K := fun h =>
      ht (show IsAlgebraic K (algebraMap K Φ ⟨z,h⟩) from isIntegral_algebraMap.isAlgebraic)
    change x*((c:Φ)*z+(d:Φ))=(a:Φ)*z+(b:Φ) at he
    change (c:Φ)*z+(d:Φ) ≠ 0 at hn
    by_cases hc : (c:Φ) = 0
    · have hd : (d:Φ) ≠ 0 := by simpa [hc] using hn
      refine ⟨z⁻¹,b,a,d,c,by rw [D₀.leibniz_inv,hz,smul_zero],?_,
        b.property,a.property,d.property,c.property,hd,?_⟩
      · intro hv; exact hz' (by simpa only [inv_inv] using inv_mem hv)
      apply mul_right_cancel₀ hnz
      simp only [mul_assoc,add_mul,inv_mul_cancel₀ hnz,mul_one]
      linear_combination he
    exact ⟨z,a,b,c,d,hz,hz',a.property,b.property,c.property,d.property,hc,he⟩
  obtain ⟨w,A,B,C',D',h₁,h₂,ha,hb,hc,hd,hn,h⟩ := gen
  let Z₁ := -D'/C'
  let Y₁ := -A/C'
  let u := B/C'+Y₁*D'/C'
  have hs : Z₁ ∈ K := div_mem (neg_mem hd) hc
  have ht : Y₁ ∈ K := div_mem (neg_mem ha) hc
  have hi : u ∈ K := by
    unfold u
    exact add_mem (div_mem hb hc) (div_mem (mul_mem ht hd) hc)
  have hm : (w-Z₁)*(x+Y₁) = u := by
    unfold Z₁ u Y₁
    field_simp
    linear_combination C' * h
  have hj : u ≠ 0 := by
    rw [←hm];refine mul_ne_zero (sub_ne_zero.mpr (fun he => h₂ (he.symm ▸ hs))) ?_
    intro h
    exact hx (floor_base (show x ∈ K by rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem ht))
  refine ⟨Z₁,u,Y₁/u,hs,hi,div_mem ht hi,hj,?_⟩
  have hs' : u*(Y₁/u)=Y₁ := by field_simp
  have hv := congrArg D₀ hm
  rw [←hs'] at hm hv
  rw [D₀.leibniz,map_sub,h₁,zero_sub,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul] at hv
  linear_combination -(x+u*(Y₁/u)) * hv + (D₀ x + D₀ u*(Y₁/u)+u*D₀ (Y₁/u)) * hm

theorem disjoint_pair (hp : Banner.principal φ H) (hd : H.degreeOf 3 = 2)
    (hg : G.degreeOf 3 = 1) (hx : x ∈ floorRing φ) (hy : y ∈ floorRing φ)
    (he : x*φ G + y=0) : x=0 ∧ y=0 := by
  suffices hh : x=0 by rw [hh,zero_mul,zero_add] at he;exact ⟨hh,he⟩
  by_contra hn
  obtain ⟨P,Q,hp₀,hq₀,hq,hv⟩ := chart_floor hx
  obtain ⟨U,V,hu₀,hv₀,hv',hy'⟩ := chart_floor hy
  have hp' : P ≠ 0 := fun h => (mul_ne_zero hn hq) (by rw [←hv,h,map_zero])
  have hvn : V ≠ 0 := fun h => hv' (by rw [h,map_zero])
  have hh : H ∣ (P*V)*G+U*Q := by
    refine (hp _).mp ?_
    simp only [map_add,map_mul,hv,hy']
    linear_combination φ V * φ Q * he
  have h₁ := Graph.last_free (mult_active hp₀ (hv₀.weaken (by decide)))
  have h₂ := Graph.last_free (mult_active hu₀ (hq₀.weaken (by decide)))
  have hg' : G≠0 := by intro h;simp [h] at hg
  have h₃ : (P*V*G).degreeOf 3 = 1 := by rw [degreeOf_mul_eq (mul_ne_zero hp' hvn) hg',h₁,hg]
  obtain ⟨R,hR⟩ := hh
  have hr : H*R ≠ 0 := by
    intro hz
    rw [hz] at hR
    have hu := eq_neg_of_add_eq_zero_left hR
    rw [hu,degreeOf_neg,h₂] at h₃
    contradiction
  have h₄ := degreeOf_add_le 3 (P*V*G) (U*Q)
  rw [hR,degreeOf_mul_eq (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr),h₃,h₂,hd] at h₄
  omega

theorem poly_three (ht : Transcendental (base φ 2) (axis φ 2))
    (hx : x ∈ base φ 2) (hy : y ∈ base φ 2) (hz : z ∈ base φ 2)
    (he : x*axis φ 2^2+y*axis φ 2+z=0) : x=0 ∧ y=0 ∧ z=0 := by
  let a : base φ 2 := ⟨x,hx⟩
  let b : base φ 2 := ⟨y,hy⟩
  let c : base φ 2 := ⟨z,hz⟩
  let f := Polynomial.C a * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have h : f=0 := by
    apply transcendental_iff_injective.mp ht
    simp only [f,map_zero,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    exact he
  have h₂ : a=0 := by simpa [f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p : Polynomial (base φ 2) => p.coeff 2) h
  have h₁ : b=0 := by simpa [f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p : Polynomial (base φ 2) => p.coeff 1) h
  have h₀ : c=0 := by simpa [f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p : Polynomial (base φ 2) => p.coeff 0) h
  exact ⟨congrArg Subtype.val h₂,congrArg Subtype.val h₁,congrArg Subtype.val h₀⟩

theorem compare_axes [CharP Φ 2130706433]
    (hp : Banner.principal φ H) (hd : H.degreeOf 3 = 2)
    (hg : G.degreeOf 3 = 1) (ht : Transcendental (base φ 2) (axis φ 2))
    (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ)
    (ha : α₀ ∈ base φ 2) (hb : β₀ ∈ base φ 2) (hc : γ₀ ∈ base φ 2)
    (hh : G₁ ∈ base φ 2) (hh' : G₂ ∈ base φ 2)
    (hZ : Z₀ ∈ base φ 2) (hu : u₀ ∈ base φ 2) (hv : v₀ ∈ base φ 2)
    (hn : u₀ ≠ 0) (ha' : α₀ ≠ 0) (hd' : G₁ ≠ 0)
    (h₁ : (φ G)^2 = G₂ + axis φ 2 * G₁)
    (h₂ : φ G = α₀ * D₀ (axis φ 2) + (β₀ + axis φ 2 * γ₀))
    (h₃ : D₀ Z₀ * (φ G+u₀*v₀)^2 + D₀ u₀ * φ G - u₀ * D₀ (φ G) - u₀^2 * D₀ v₀ = 0) :
    let M := removeAxis φ D₀ δ
    δ Z₀ = 0 ∧ 2*G₁*δ u₀=u₀*δ G₁ ∧ u₀^2*δ v₀=M Z₀*G₁ ∧
    2*α₀*(M Z₀*(G₂+u₀^2*v₀^2)-u₀^2*M v₀)=u₀*G₁ := by
  let M := removeAxis φ D₀ δ
  let s := axis φ 2
  let x := φ G
  let p₂ := 2*α₀*(δ Z₀*G₁)
  let p₁ := 2*α₀*(M Z₀*G₁ + δ Z₀*(G₂+u₀^2*v₀^2) - u₀^2*δ v₀)
  let p₀ := 2*α₀*(M Z₀*(G₂+u₀^2*v₀^2) - u₀^2*M v₀)-u₀*G₁
  let t₁ := 2*u₀*v₀*δ Z₀+δ u₀
  let t₀ := 2*u₀*v₀*M Z₀+M u₀
  let q₂ := 2*α₀*G₁*t₁ - u₀*α₀*δ G₁
  let q₁ := 2*α₀*(G₁*t₀+G₂*t₁) - u₀*α₀*(M G₁+δ G₂)+u₀*G₁*γ₀
  let q₀ := 2*α₀*G₂*t₀ - u₀*α₀*M G₂+u₀*G₁*β₀
  have hP : (p₂* s^2+p₁*s+p₀)*x + (q₂*s^2+q₁*s+q₀) = 0 := by
    have hh₁ := congrArg D₀ h₁
    rw [sq,D₀.leibniz,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh₁
    dsimp only [p₂,p₁,p₀,q₂,q₁,q₀,t₁,t₀,x,M,remove_apply,s]
    linear_combination 2*α₀*(φ G)*h₃ + u₀*α₀*hh₁ - u₀*G₁*h₂ -
      2*α₀*(D₀ Z₀*(φ G+2*u₀*v₀)+D₀ u₀)*h₁
  have hs : s ∈ floorRing φ := floor_axis φ (by decide)
  have he : (2:Φ) ∈ base φ 2 := by simpa using (base φ 2).natCast_mem 2
  have hu' : ∀ a ∈ base φ 2, M a ∈ base φ 2 := fun _ h' => hf.removed h h'
  have hv' : ∀ a ∈ base φ 2, δ a ∈ base φ 2 := fun _ h' => h.keeps h'
  have h₀ : p₂ ∈ base φ 2 ∧ p₁ ∈ base φ 2 ∧ p₀ ∈ base φ 2 ∧ q₂ ∈ base φ 2 ∧
      q₁ ∈ base φ 2 ∧ q₀ ∈ base φ 2 := by
    dsimp only [p₂,p₁,p₀,q₂,q₁,q₀,t₀,t₁]
    repeat' first | assumption | apply hu' | apply hv' | apply And.intro | apply add_mem | apply sub_mem | apply mul_mem |
      apply pow_mem
  obtain ⟨hp₂,hp₁,hp₀,hq₂,hq₁,hq₀⟩ := h₀
  have hi {a b c : Φ} (a' : a ∈ base φ 2) (b' : b ∈ base φ 2) (c' : c ∈ base φ 2) :
      a*s^2+b*s+c ∈ floorRing φ :=
    add_mem (add_mem (mul_mem (floor_base a') (pow_mem hs 2)) (mul_mem (floor_base b') hs))
      (floor_base c')
  obtain ⟨hP,hQ⟩ := disjoint_pair hp hd hg (hi hp₂ hp₁ hp₀) (hi hq₂ hq₁ hq₀) hP
  obtain ⟨hA,hB,hC⟩ := poly_three ht hp₂ hp₁ hp₀ hP
  have hD := (poly_three ht hq₂ hq₁ hq₀ hQ).1
  have htwo : (2:Φ)≠0 := by
    simpa only [Nat.cast_ofNat] using (show (↑(2:ℕ):Φ)≠0 by
      rw [Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide)
  have hZ' := (mul_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left (mul_ne_zero htwo ha'))).resolve_right hd'
  refine ⟨hZ',?_,?_,sub_eq_zero.mp hC⟩
  · apply mul_left_cancel₀ ha'
    dsimp only [q₂,t₁] at hD
    rw [hZ'] at hD
    linear_combination hD
  dsimp only [p₁] at hB
  rw [hZ',zero_mul,add_zero] at hB
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left (mul_ne_zero htwo ha'))).symm

end Aster71.Plane
end
end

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

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

theorem short_root (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ)
    (hZ : Z₀ ∈ base φ 2) (hv : v₀ ∈ base φ 2)
    (hn : u₀ ≠ 0) (hd' : G₁ ≠ 0)
    (ha : δ α₀=0) (hg₁ : Drops δ 4 G₁) (hg₂ : Drops δ 6 G₂)
    (h₁ : δ Z₀ = 0) (h₂ : 2*G₁*δ u₀=u₀*δ G₁)
    (h₃ : u₀^2*δ v₀=removeAxis φ D₀ δ Z₀*G₁)
    (h₄ : 2*α₀*(removeAxis φ D₀ δ Z₀*(G₂+u₀^2*v₀^2)-u₀^2*removeAxis φ D₀ δ v₀)=u₀*G₁) :
    Drops δ 9 (u₀ * G₁) := by
  let M := removeAxis φ D₀ δ
  have he : δ (u₀^2/G₁)=0 := by
    rw [δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,sq u₀,δ.leibniz,smul_eq_mul]
    suffices h : G₁ * (u₀ * δ u₀ + u₀ * δ u₀) - u₀ * u₀ * δ G₁=0 by rw [h,mul_zero]
    linear_combination u₀ * h₂
  have hi : Drops δ 4 (u₀^2) := by
    have hh := Drops.left (show Drops δ 0 (u₀^2/G₁) from he) hg₁
    rwa [div_mul_cancel₀ _ hd'] at hh
  have hz : Drops δ 1 (M Z₀) := hf.bound_remove h hZ (n:=0) h₁
  have ht : Drops δ 2 v₀ := by
    rw [Drops.step]
    have hb : Drops δ 0 (u₀^2/G₁)⁻¹ := by
      change δ ((u₀^2/G₁)⁻¹)=0
      rw [δ.leibniz_inv,he,smul_zero]
    have he' : (u₀^2/G₁)⁻¹ * M Z₀ = δ v₀ := by
      rw [inv_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 hn),mul_comm G₁,←h₃,mul_comm]
    rw [←he']; exact hb.left hz
  have hu : Drops δ 3 (M v₀) := hf.bound_remove h hv ht
  have hr : Drops δ 0 (2*α₀) := by
    change δ (2*α₀)=0
    rw [δ.leibniz,ha,smul_zero,show (2:Φ)=1+1 by norm_num,map_add];simp
  rw [←h₄]
  have hx : Drops δ 8 (G₂+u₀^2*v₀^2) := (hg₂.up (by decide)).add (hi.mul (show Drops δ 4 (v₀^2) by rw [sq];exact ht.mul ht))
  exact hr.left ((hz.mul hx).sub ((hi.mul hu).up (by decide)))

def Evaluates (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ) :=
  ∀ R, active R 2 → δ (φ R) = φ (pderiv 1 R)

theorem low_partial (hp : active P 2) (ι : Coord) : active (pderiv ι P) 2 := by
  intro i hi
  apply hp i
  exact mem_vars_iff_degreeOf_ne_zero.mpr fun he =>
    (mem_vars_iff_degreeOf_ne_zero.mp hi)
      (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ι i P).trans_eq he))

theorem vanish_rate (h : Evaluates φ δ) (hp : active P 2) (hd : P.degreeOf 1 ≤ n) :
    Drops δ n (φ P) := by
  induction n generalizing P with
  | zero =>
    change δ (φ P)=0
    rw [h _ hp,pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hd),map_zero]
  | succ n ih =>
    rw [Drops.step,h _ hp]
    exact ih (low_partial hp 1) ((degreeOf_pderiv_le_sub_one ..).trans (by omega))

def oddSteps : ℕ → ℤ
  | 0 => 1
  | n+1 => (3-2*n)*oddSteps n

theorem square_rate (h : Evaluates φ δ) (hp : active P 2)
    (hy : 2*φ P *δ y=3*δ (φ P)*y) (n : ℕ) :
    ∃ R : MvPolynomial Coord E, active R 2 ∧
      (2*φ P)^n * δ^[n] y = φ R * y ∧
      P ∣ R - C (oddSteps n : E)*(pderiv 1 P)^n := by
  induction n with
  | zero => exact ⟨1,kept_iff.mp WeightCap.one,by simp,by simp [oddSteps]⟩
  | succ n ih =>
    obtain ⟨R,hr,he,hdiv⟩ := ih
    let B := C (3-2*(n:E)) * pderiv 1 P
    refine ⟨B*R+C 2*P*pderiv 1 R,?_,?_,?_⟩
    · have hB : active B 2 := mult_active (kept_iff.mp (WeightCap.const _)) (low_partial hp 1)
      exact kept_iff.mp ((kept_iff.mpr (mult_active hB hr)).add (kept_iff.mpr
        (mult_active (mult_active (kept_iff.mp (WeightCap.const _)) hp) (low_partial hr 1))))
    · have h₀ : (2*φ P)*δ ((2*φ P)^n) = n*(2*φ P)^n*(2*δ (φ P)) := by
        cases n with
        | zero => simp
        | succ k =>
          rw [δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,δ.leibniz,smul_eq_mul,smul_eq_mul]
          simp only [show δ 2=0 by rw [show (2:Φ)=1+1 by norm_num,map_add];simp, mul_zero,add_zero]
          rw [pow_succ];ring
      have hh := congrArg δ he
      rw [δ.leibniz,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,h _ hr] at hh
      rw [Function.iterate_succ_apply',pow_succ,map_add,map_mul φ B R,
        show φ B=(3-2*(n:Φ))*δ (φ P) by
          unfold B
          rw [map_mul,h _ hp,← algebraMap_eq,φ.commutes];simp [map_ofNat]]
      rw [map_mul φ (C 2*P),map_mul φ (C 2),show φ (C 2)=2 by rw [← algebraMap_eq,φ.commutes];simp [map_ofNat]]
      linear_combination 2*φ P * hh - δ^[n] y * h₀ - n*(2*δ (φ P)) * he + φ R * hy
    · have he' : B * R + C 2 * P * pderiv 1 R - C (oddSteps (n+1) : E) * (pderiv 1 P)^(n+1) =
          B*(R-C (oddSteps n : E) * (pderiv 1 P)^n)+C 2 * P * pderiv 1 R := by
        unfold B
        rw [oddSteps,Int.cast_mul,map_mul,pow_succ]
        push_cast
        ring
      rw [he']
      exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)

theorem power_constraint [CharP E 2130706433]
    (hp : Banner.principal φ H) (hH : φ (pderiv 3 H) ≠ 0) (h : Evaluates φ δ)
    (hu : active P 2) (hy : 2*φ P *δ y=3*δ (φ P)*y) (hn : y ≠ 0) (hd : Drops δ 9 y) :
    P ∣ (pderiv 1 P)^10 := by
  obtain ⟨R,hr,he,hdiv⟩ := square_rate h hu hy 10
  have hh : φ R=0 := by
    have hz : δ^[10] y=0 := hd
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hn
  have hc : (oddSteps 10 : E) ≠ 0 := by
    rw [show oddSteps 10 = (6081075:ℕ) by decide,Int.cast_natCast,Ne,CharP.cast_eq_zero_iff E 2130706433]
    decide
  have hi : IsUnit (C (oddSteps 10 : E) : MvPolynomial Coord E) := (isUnit_iff_ne_zero.mpr hc).map C
  have he' : R=0 := by by_contra hf;exact low_ne hp hH hr hf hh
  rw [he',zero_sub,dvd_neg] at hdiv
  exact hi.dvd_mul_left.mp hdiv

theorem Flow.linear_restriction [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pderiv 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hall : z ∈ IntermediateField.adjoin (base φ 2) {φ G})
    (ha : active A₀ 0) (hb : β₀ ∈ base φ 2) (hc : γ₀ ∈ base φ 2)
    (hh : active P 1) (hh' : active Q 1)
    (ha' : φ A₀ ≠ 0) (hd' : φ P ≠ 0)
    (hl : P.degreeOf 1 ≤ 4) (hq : Q.degreeOf 1 ≤ 6)
    (h₁ : (φ G)^2 = φ Q + axis φ 2 * φ P)
    (h₂ : φ G = φ A₀ * D₀ (axis φ 2) + (β₀ + axis φ 2 * γ₀)) :
    P ∣ (pderiv 1 P)^10 := by
  obtain ⟨δ,h,hδ⟩ := first_partial hp hφ hH
  obtain ⟨Z₀,u₀,v₀,hZ,hu,hv,hn,he⟩ := normal_chart ht (quadratic_out hp hd hg) hz
    (hf.generated hφ hz hs (φ G)) hall
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hH) 2
  obtain ⟨h₀,h₁',h₂',h₃'⟩ := compare_axes hp hd hg hx hf h (short_base φ (ha.weaken (by decide)))
    hb hc (short_base φ hh) (short_base φ hh') hZ hu hv hn ha' hd' h₁ h₂ he
  have hA : δ (φ A₀)=0 := by
    rw [hδ _ (ha.weaken (by decide)),ha.silent (by decide),map_zero]
  have h₄ := short_root hf h hZ hv hn hd' hA
    (vanish_rate hδ (hh.weaken (by decide)) hl) (vanish_rate hδ (hh'.weaken (by decide)) hq)
    h₀ h₁' h₂' h₃'
  apply power_constraint hp hH hδ (hh.weaken (by decide)) _ (mul_ne_zero hn hd') h₄
  rw [δ.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination φ P * h₁'

end Aster71.Plane
end
end
