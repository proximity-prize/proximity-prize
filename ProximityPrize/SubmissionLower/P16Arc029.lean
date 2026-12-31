import ProximityPrize.SubmissionLower.P16Arc025
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

section PackP16Arc026
set_option linter.all false
set_option Elab.async false

section UnitArc026
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSprigSecant71 -/
section
/-! Divided differences in the last coordinate and the separant at a smooth sample. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Z₀ : Polynomial k} {y₀ y₁ : Coord → MvPolynomial Coord E}
  {ψ : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
  {u₀ : MvPolynomial Coord E} {Φ : Type} [Field Φ]
  {φ : MvPolynomial Coord E →+* Φ}

variable {σ₀ : Form k →+* MvPolynomial Coord E}

theorem secant (hc : ∀ a,σ₀ (cc a)=CE (ν a)) (hu : eval (point E P) u₀=0)
    (ht : ∀ i,σ₀ (xx i)=XE i+toE (pderiv 3 (xx i))*u₀) (F : Form k) :
    ∃ U : MvPolynomial Coord E,σ₀ F=toE F+U*u₀ ∧
      eval (point E P) U=eval (point E P) (toE (pderiv 3 F)) := by
  induction F using MvPolynomial.induction_on with
  | C p => exact ⟨0,by simp [hc],by simp⟩
  | add F G h₁ h₂ =>
    obtain ⟨U,hU,eU⟩ := h₁
    obtain ⟨V,hV,eV⟩ := h₂
    refine ⟨U+V,?_,?_⟩
    · rw [map_add,map_add,hU,hV,add_mul,add_add_add_comm]
    simp only [map_add,eU,eV]
  | mul_X F i ih =>
    obtain ⟨U,hU,eU⟩ := ih
    refine ⟨U*XE i+σ₀ F*toE (pderiv 3 (xx i)),?_,?_⟩
    · rw [map_mul,map_mul,map_X,ht,hU]
      ring
    simp only [pderiv_mul,map_add,map_mul,map_X,eU,hU,hu,mul_zero,add_zero]

theorem transfer (hc : ∀ a,σ₀ (cc a)=CE (ν a)) (hu : eval (point E P) u₀=0)
    (ht : ∀ i,σ₀ (xx i)=XE i+toE (pderiv 3 (xx i))*u₀)
    (hreg : eval (state P) (pderiv 3 H)≠0) (hφ : φ (toE H)=0)
    (hh : σ₀ H ∈ thick (point E P) n) (hf : σ₀ F ∈ thick (point E P) n) :
    Near φ (point E P) n (toE F) := by
  obtain ⟨U,hU,eU⟩ := secant hc hu ht H
  obtain ⟨V,hV,_⟩ := secant hc hu ht F
  have hs : Near φ (point E P) n (U*u₀) := by
    rw [eq_sub_of_add_eq' hU.symm]
    exact Ideal.sub_mem _ (Ideal.mem_sup_right hh) (Ideal.mem_sup_left (RingHom.mem_ker.mpr hφ))
  have hx := hs.cancel (show eval (point E P) U ≠ 0 by rw [eU];exact mt read_zero.mp hreg)
  rw [eq_sub_of_add_eq hV.symm]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right hf) (Ideal.mul_mem_left _ _ hx)

end Pine71.Sprig
end
end

/- AsterSprigOrder71 -/
section
/-! Vanishing on the corrected chart becomes intrinsic order on the hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Z₀ : Polynomial k} {y₀ y₁ : Coord → MvPolynomial Coord E}
  {ψ : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
  {u₀ : MvPolynomial Coord E} {Φ : Type} [Field Φ]
  {φ : MvPolynomial Coord E →+* Φ}

variable {δ ε γ : ℕ}
theorem Lift.local_order [CharP k 2130706433]
    (hl : Lift P Z₀ W H γ g p n A Q) (hz : Z₀ ≠ 0)
    (hreg : eval (state P) (pderiv 3 H)≠0) (hφ : φ (toE H)=0)
    (hf : Deep (n+1) (aeval (corrected P Z₀ A W Q) F)) :
    Near φ (point E P) (n+1) (toE F) := by
  obtain ⟨ψ,hψ,ht⟩ := reverse_motion (E:=E) hz hl.ne P
  let u₀ := ψ (toE (cc W*Q))
  let σ₀ : Form k →+* MvPolynomial Coord E :=
    ψ.toRingHom.comp ((toE).comp (aeval (corrected P Z₀ A W Q)).toRingHom)
  have hu : u₀ ∈ thick (point E P) 1 :=
    hψ _ _ ((deep_one.mpr hl.zero).left _)
  rw [thick_one,aeval_eq_eval] at hu
  refine transfer (σ₀:=σ₀) ?_ hu ?_ hreg hφ (hψ _ _ hl.depth) (hψ _ _ hf)
  · intro a
    change ψ (toE (aeval (corrected P Z₀ A W Q) (cc a)))=_
    rw [aeval_C,algebraMap_eq,map_C,algHom_C,algebraMap_eq]
  intro i
  change ψ (toE (aeval (corrected P Z₀ A W Q) (xx i)))=_
  rw [aeval_X,corrected]
  fin_cases i <;> simp [raise,pderiv_X,ht,u₀]

end Pine71.Sprig
end
end

/- AsterSprigAt71 -/
section
/-! Weighted contact in the label chart and the jet chart at a regular sample. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem here (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
    (hb : b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift hh he j
  refine hl.local_order hz ctx.regular hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.cancel hl hd hz' hs hc hr hp hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left ε hu).trans h₂)

end Hit

theorem label_coeff (φ : MvPolynomial Coord E →ₐ[E] Φ) (T : Labels k) (z : k) (i : ℕ) :
    (Polynomial.taylor (algebraMap E Φ (ν (Polynomial.C z))) (project k φ T)).coeff i=
      φ (toE (atLabel z i T)) := by
  have h : castJet k φ (cc (Polynomial.C z))=algebraMap E Φ (ν (Polynomial.C z)) := by
    rw [castJet,RingHom.comp_apply,map_C]
    exact φ.commutes _
  rw [←h,label_eq]
  have hx := (show ((Polynomial.taylor (cc (Polynomial.C z)) T).map (castJet k φ)).coeff i =
    castJet k φ ((Polynomial.taylor (cc (Polynomial.C z)) T).coeff i)
      from Polynomial.coeff_map ..)
  rw [Polynomial.map_taylor] at hx
  exact hx

end Pine71.Sprig
end
end

/- AsterSprigTouch71 -/
section
/-! Subspace of label polynomials with one specified Taylor coefficient vanishing. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}

def germ (φ : MvPolynomial Coord E →ₐ[E] Φ) (y : Coord → E) (n : ℕ) :=
  ((thick y n).restrictScalars E).map φ.toLinearMap

def touch (φ : MvPolynomial Coord E →ₐ[E] Φ) (y : Coord → E) (ζ : Φ) (i n : ℕ) :=
  (germ φ y n).comap (((Polynomial.lcoeff Φ i).comp (Polynomial.taylor ζ)).restrictScalars E)

theorem touch_iff : U ∈ touch φ y₀ ζ i n ↔
    (Polynomial.taylor ζ U).coeff i ∈ germ φ y₀ n := Iff.rfl

theorem germ_iff {u₀ : MvPolynomial Coord E} :
    φ u₀ ∈ germ φ y₀ n ↔ Near φ.toRingHom y₀ n u₀ := by
  constructor
  · rintro ⟨F,hF,h⟩
    exact near_of_equal (q:=F) (Eq.symm h) hF
  intro hu
  obtain ⟨F,hF,G,hG,he⟩ := Submodule.mem_sup.mp hu
  refine ⟨G,hG,?_⟩
  change φ F=0 at hF
  change φ G=φ u₀
  rw [←he,map_add,hF,zero_add]

end Pine71.Sprig
end
end

/- AsterSprigFleet71 -/
section
/-! Pass the local contact triangle to the full rational span used for dimension comparison. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem triangle (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hb : b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b r ≤
      touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  rw [SetLike.mem_coe,touch_iff,label_coeff,germ_iff]
  exact ctx.here hz hφ hh he hd hz' hs hc hr hT hb h₁ h₂

end Hit
end Pine71.Sprig
end
end

/- AsterPoolSmall71 -/
section
/-! Reduction of a product of coefficient spaces to coefficients of the product. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

theorem times (h₁ : S≤T) (h₂ : U≤V) : S*U≤T*V :=
  Submodule.mul_le.mpr fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem times_pow (h : S≤T) (n : ℕ) : S^n≤T^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih => rw [pow_succ,pow_succ]; exact times ih h

def Small (S T U : Submodule E Φ) := U≤S ∧ ∃ n : ℕ,U^n*S≤T*S^n

theorem Small.mono (ha : Small S T U) (hb : V≤U) : Small S T V := by
  obtain ⟨ha,n,he⟩ := ha
  exact ⟨hb.trans ha,n,(times (times_pow hb _) le_rfl).trans he⟩

theorem Small.refl (h : T≤S) : Small S T T := ⟨h,1,by rw [pow_one,pow_one]⟩

theorem Small.square (hu : U≤S) (hv : Small S T V) (he : U^2≤V*S) :
    Small S T U := by
  obtain ⟨_,n,hv⟩ := hv
  refine ⟨hu,2*n,?_⟩
  rw [pow_mul,pow_mul,sq S,mul_pow]
  apply (times (times_pow he n) (le_refl S)).trans
  rw [mul_pow,mul_right_comm,←mul_assoc T]
  exact times hv le_rfl

theorem pair_power (ha : A≤S) (hb : B≤S) (m n : ℕ) :
    (A⊔B)^(m+n)≤A^m*S^n ⊔ B^n*S^m := by
  induction m generalizing n with
  | zero =>
    rw [zero_add,pow_zero,one_mul]
    exact (times_pow (sup_le ha hb) n).trans le_sup_left
  | succ m ih =>
    induction n with
    | zero =>
      rw [add_zero,pow_zero B,one_mul]
      exact (times_pow (sup_le ha hb) (m+1)).trans le_sup_right
    | succ n jh =>
      rw [←add_assoc,pow_succ (A⊔B),Submodule.mul_sup]
      apply sup_le
      · rw [show m+1+n=m+(n+1) by omega]
        refine (times (ih (n+1)) (le_refl A)).trans ?_
        rw [Submodule.sup_mul,pow_succ A,pow_succ S m,mul_right_comm (A^m),mul_assoc (B^(n+1))]
        exact sup_le_sup le_rfl (times le_rfl (times le_rfl ha))
      refine (times jh (le_refl B)).trans ?_
      rw [Submodule.sup_mul,pow_succ B,pow_succ S n,mul_right_comm (B^n),mul_assoc (A^(m+1))]
      exact sup_le_sup (times le_rfl (times le_rfl hb)) le_rfl

theorem Small.sup (ha : Small S T A) (hb : Small S T B) : Small S T (A⊔B) := by
  obtain ⟨ha,m,hm⟩ := ha
  obtain ⟨hb,n,hn⟩ := hb
  refine ⟨sup_le ha hb,m+n,(times (pair_power ha hb m n) (le_refl S)).trans ?_⟩
  rw [Submodule.sup_mul,pow_add S,mul_right_comm (A^m),mul_right_comm (B^n)]
  apply sup_le
  · rw [←mul_assoc T]
    exact times hm le_rfl
  rw [mul_comm (S^m),←mul_assoc T]
  exact times hn le_rfl

end Pine71.Pool
end
end

/- AsterPoolReduce71 -/
section
/-! Elementary rules for replacing coefficient spaces up to one fixed denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

def Reduces (S T : Submodule E Φ) := T≤S ∧ ∃ n : ℕ,S^(n+1)≤T*S^n

theorem fixed_power (h : S^(n+1)≤T*S^n) (k : ℕ) :
    S^(n+k)≤T^k*S^n := by
  induction k with
  | zero => rw [add_zero,pow_zero,one_mul]
  | succ k ih =>
    rw [←add_assoc,pow_succ S]
    refine (times ih (le_refl S)).trans ?_
    rw [mul_assoc,←pow_succ,pow_succ T,mul_assoc]
    exact times le_rfl h

theorem fixed_gap (h : S^(n+1)≤T*S^n) (k : ℕ) :
    S^(n+k+1)≤T*S^(n+k) := by
  rw [add_right_comm n k 1,pow_add,pow_add S n k,←mul_assoc]
  exact times h le_rfl

namespace Reduces

theorem refl (S : Submodule E Φ) : Reduces S S :=
  ⟨le_rfl,0,by rw [pow_zero,pow_one,mul_one]⟩

theorem mul (h₁ : Reduces S T) (h₂ : Reduces U V) : Reduces (S*U) (T*V) := by
  obtain ⟨h₁,m,hm⟩ := h₁
  obtain ⟨h₂,n,hn⟩ := h₂
  refine ⟨times h₁ h₂,m+n,?_⟩
  have ht := fixed_gap hn m
  rw [add_comm n m] at ht
  rw [mul_pow,mul_pow,mul_mul_mul_comm T]
  exact times (fixed_gap hm n) ht

theorem trans (h₁ : Reduces S T) (h₂ : Reduces T U) : Reduces S U := by
  obtain ⟨h₁,m,hm⟩ := h₁
  obtain ⟨h₂,n,hn⟩ := h₂
  refine ⟨h₂.trans h₁,m+n,?_⟩
  rw [add_assoc]
  refine (fixed_power hm (n+1)).trans ((times hn (le_refl (S^m))).trans ?_)
  rw [mul_assoc,add_comm m n,pow_add]
  exact times le_rfl (times (times_pow h₁ n) le_rfl)

theorem pow (ha : Reduces S T) (n : ℕ) : Reduces (S^n) (T^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact refl _
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul ha

theorem clear (ha : Reduces S T) (hx : x∈T) (hx' : x≠0) :
    ∃ d : ℕ,x^d≠0 ∧ ∀ n : ℕ,∀ y∈S^n,x^d*y∈T^n*S^d := by
  obtain ⟨ht,d,h⟩ := ha
  refine ⟨d,pow_ne_zero _ hx',fun n y hy => fixed_power h n ?_⟩
  rw [pow_add]
  exact Submodule.mul_mem_mul (Submodule.pow_mem_pow S (ht hx) _) hy

end Reduces
end Pine71.Pool
end
end

/- AsterPoolCloud71 -/
section
/-! The subspace of coefficient products below a chosen total index. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

theorem Small.span {s : Set Φ} (hs : s.Finite)
    (h : ∀ x∈s,Small S T (Submodule.span E {x})) : Small S T (Submodule.span E s) := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    rw [Submodule.span_empty]
    exact ⟨bot_le,1,by rw [pow_one,Submodule.bot_mul];exact bot_le⟩
  | @insert x s hx hfin ih =>
    rw [Submodule.span_insert]
    exact (h x (Set.mem_insert ..)).sup (ih fun y hy => h _ (Set.mem_insert_of_mem _ hy))

def cloud (E : Type) [Field E] [Algebra E Φ] (f : Polynomial Φ) :=
  Submodule.span E (Set.range f.coeff)

theorem cloud_coeff (E : Type) [Field E] [Algebra E Φ] (f : Polynomial Φ) (i : ℕ) :
    f.coeff i ∈ cloud E f := Submodule.subset_span ⟨_,rfl⟩

theorem cloud_le : cloud E f≤S ↔ ∀ i,f.coeff i∈S := by
  constructor
  · exact fun h i => h (cloud_coeff E _ i)
  refine fun h => Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact h i

theorem cloud_mul (E : Type) [Field E] [Algebra E Φ] (f g : Polynomial Φ) :
    cloud E (f*g)≤cloud E f*cloud E g := by
  apply cloud_le.mpr
  intro i
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun _ _ => Submodule.mul_mem_mul (cloud_coeff E _ _) (cloud_coeff E _ _)

instance cloud_finite : Module.Finite E (cloud E f) :=
  Module.Finite.span_of_finite E f.finite_range_coeff

def prior (f g : Polynomial Φ) (n : ℕ) :=
  {x | ∃ i j : ℕ,i+j<n ∧ x=f.coeff i*g.coeff j}

theorem prior_finite (f g : Polynomial Φ) (n : ℕ) : (prior f g n).Finite := by
  refine (f.finite_range_coeff.mul g.finite_range_coeff).subset ?_
  rintro _ ⟨i,j,_,rfl⟩
  exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩

theorem cross {i j a b : ℕ} (h : a+b=i+j) (he : (a,b)≠(i,j)) :
    f.coeff a*g.coeff b*(f.coeff i*g.coeff j) ∈
      Submodule.span E (prior f g (i+j))*(cloud E f*cloud E g) := by
  rcases lt_or_ge a i with ha|ha
  · rw [show ∀ x y z w : Φ,x*y*(z*w)=x*w*(z*y) by intros;ring]
    exact Submodule.mul_mem_mul (Submodule.subset_span ⟨a,j,by omega,rfl⟩)
      (Submodule.mul_mem_mul (cloud_coeff E _ _) (cloud_coeff E _ _))
  have hb : b<j := by
    by_contra! h'
    exact he (Prod.ext (by change a=i;omega) (by change b=j;omega))
  rw [mul_mul_mul_comm,show ∀ x y z w : Φ,x*y*(z*w)=y*z*(x*w) by intros;ring]
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨i,b,by omega,rfl⟩)
    (Submodule.mul_mem_mul (cloud_coeff E _ _) (cloud_coeff E _ _))

end Pine71.Pool
end
end

/- AsterPoolStep71 -/
section
/-! Squaring any coefficient pair lowers one of the total indices modulo a product coefficient. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

theorem diagonal {i j : ℕ} :
    Submodule.span E {f.coeff i*g.coeff j} ^ 2 ≤
      (cloud E (f*g) ⊔ Submodule.span E (prior f g (i+j)))*(cloud E f*cloud E g) := by
  rw [sq,Submodule.span_mul_span,Set.singleton_mul_singleton,Submodule.span_singleton_le_iff_mem,
    Submodule.sup_mul]
  have h := Submodule.mul_mem_mul (cloud_coeff E (f*g) (i+j))
    (Submodule.mul_mem_mul (cloud_coeff E f i) (cloud_coeff E g j))
  rw [coeff_mul,←sum_erase_add _ _ (show (i,j) ∈ antidiagonal (i+j) from mem_antidiagonal.mpr rfl),
    add_mul,sum_mul] at h
  suffices ∑ p ∈ (antidiagonal (i+j)).erase (i,j),
      f.coeff p.1*g.coeff p.2*(f.coeff i*g.coeff j) ∈
      Submodule.span E (prior f g (i+j))*(cloud E f*cloud E g) by
    simpa only [add_sub_cancel_left] using sub_mem (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right this)
  exact Submodule.sum_mem _ fun x hx =>
    cross (mem_antidiagonal.mp (mem_erase.mp hx).2) (mem_erase.mp hx).1

theorem pair (i j : ℕ) :
    Small (cloud E f*cloud E g) (cloud E (f*g))
      (Submodule.span E {f.coeff i*g.coeff j}) := by
  generalize h : i+j=n
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    refine Small.square (Submodule.span_singleton_le_iff_mem .. |>.mpr
      (Submodule.mul_mem_mul (cloud_coeff E _ _) (cloud_coeff E _ _)))
      ((Small.refl (cloud_mul E _ _)).sup (Small.span (prior_finite f g (i+j)) ?_)) diagonal
    rintro _ ⟨r,s,hs,rfl⟩
    exact ih (r+s) (by omega) r s rfl

theorem product (E : Type) [Field E] [Algebra E Φ] (f g : Polynomial Φ) :
    Reduces (cloud E f*cloud E g) (cloud E (f*g)) := by
  have hs : Small (cloud E f*cloud E g) (cloud E (f*g)) (cloud E f*cloud E g) := by
    conv => arg 3;unfold cloud;rw [Submodule.span_mul_span]
    refine Small.span ((Finsupp.finite_range f.coeff).mul (Finsupp.finite_range g.coeff)) ?_
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact pair i j
  obtain ⟨_,n,h⟩ := hs
  exact ⟨cloud_mul E _ _,n,by rw [pow_succ];exact h⟩

end Pine71.Pool
end
end

/- AsterPoolParts71 -/
section
/-! Distinct monic factors and multiplicity budgets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

open UniqueFactorizationMonoid

def parts (h : Polynomial Φ) := (normalizedFactors h).toFinset

def copies (h f : Polynomial Φ) := (normalizedFactors h).count f

theorem good (hh : h≠0) (hf : f∈parts h) : Irreducible f ∧ f.Monic ∧ f∣h :=
  (Polynomial.mem_normalizedFactors_iff hh).mp (Multiset.mem_toFinset.mp hf)

theorem size_pos (hh : h≠0) (hf : f∈parts h) : 0<f.natDegree :=
  Irreducible.natDegree_pos (good hh hf).1

theorem copies_pos (hf : f∈parts h) : 0<copies h f :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hf)

theorem rebuild (h : Polynomial Φ) :
    C h.leadingCoeff*(∏ f ∈ parts h,f^(copies h f))=h := by
  have hx := h.leadingCoeff_mul_prod_normalizedFactors
  rw [←(normalizedFactors h).map_id,Finset.prod_multiset_map_count] at hx
  exact hx

theorem budget (h : Polynomial Φ) :
    (∑ f ∈ parts h,copies h f*f.natDegree)=h.natDegree := by
  have hx := h.sum_natDegree_normalizedFactors
  rw [Finset.sum_multiset_map_count] at hx
  simpa only [smul_eq_mul,parts,copies] using hx

theorem size_le (hf : f∈parts h) : copies h f*f.natDegree≤h.natDegree := by
  conv => rhs;rw [←budget]
  exact Finset.single_le_sum (f:=fun f => copies h f*f.natDegree) (fun _ _ => Nat.zero_le _) hf

theorem copies_le (hh : h≠0) (hf : f∈parts h) : copies h f≤h.natDegree :=
  (Nat.le_mul_of_pos_right _ (size_pos hh hf)).trans (size_le hf)

theorem distinct (hh : h≠0) (hf : f∈parts h) (hg : g∈parts h) (he : f≠g) : IsCoprime f g := by
  have h₁ := (good hh hf).1
  have h₂ := (good hh hg).1
  apply (h₁.coprime_iff_not_dvd).mpr
  intro hd
  exact he (eq_of_monic_of_associated (good hh hf).2.1 (good hh hg).2.1
    (h₁.associated_of_dvd h₂ hd))

end Pine71.Pool
end
end

/- AsterPoolSpread71 -/
section
/-! A single reduced subspace contains the simultaneous choices of factor coefficients. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {ι : Type} {I : Finset ι}

theorem product_mem {v : ι → Φ} {U : ι → Submodule E Φ} (hv : ∀ i∈I,v i∈U i) :
    ∏ i∈I,v i ∈ ∏ i∈I,U i := by
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty];exact Submodule.one_le.mp le_rfl
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact Submodule.mul_mem_mul (hv i (mem_insert_self ..))
      (ih (fun j hj => hv _ (mem_insert_of_mem hj)))

theorem product_one {U : ι → Submodule E Φ} (hv : ∀ i∈I,1∈U i) :
    (1:Φ) ∈ ∏ i∈I,U i := by
  simpa using product_mem (v:=fun _ => 1) hv

theorem one_up (h : (1:Φ)∈S) (hm : m≤n) : S^m≤S^n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]
  exact (mul_one (S^m)).symm.le.trans (times le_rfl (Submodule.one_le.mpr
    (by simpa using Submodule.pow_mem_pow S h n)))

theorem monic_cloud (E : Type) [Field E] [Algebra E Φ] (hf : Monic f) :
    (1:Φ)∈cloud E f := by rw [←show f.leadingCoeff=1 from hf];exact cloud_coeff E f f.natDegree

theorem cloud_constant (E : Type) [Field E] [Algebra E Φ] (x : Φ) :
    cloud E (C x)=Submodule.span E {x} := by
  apply le_antisymm
  · refine cloud_le.mpr fun i => ?_
    rw [coeff_C]
    split
    · exact Submodule.mem_span_singleton_self _
    exact zero_mem _
  rw [Submodule.span_singleton_le_iff_mem]
  simpa using cloud_coeff E (C x) 0

theorem cloud_one (E : Type) [Field E] [Algebra E Φ] :
    cloud E (1:Polynomial Φ)=1 := by
  rw [←map_one (C (R:=Φ)),cloud_constant,Submodule.one_eq_span]

theorem cloud_pow (E : Type) [Field E] [Algebra E Φ] (f : Polynomial Φ) (n : ℕ) :
    Reduces (cloud E f^n) (cloud E (f^n)) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,cloud_one];exact Reduces.refl _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (ih.mul (Reduces.refl _)).trans (product E _ _)

theorem cloud_prod (E : Type) [Field E] [Algebra E Φ] (I : Finset ι)
    (f : ι → Polynomial Φ) (m : ι → ℕ) :
    Reduces (∏ i∈I,cloud E (f i)^m i) (cloud E (∏ i∈I,f i^m i)) := by
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,cloud_one];exact Reduces.refl _
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact ((cloud_pow E _ _).mul ih).trans (product E _ _)

def spread (E : Type) [Field E] [Algebra E Φ] (h : Polynomial Φ) :=
  Submodule.span E {h.leadingCoeff} * ∏ f ∈ parts h,cloud E f^copies h f

theorem tight (E : Type) [Field E] [Algebra E Φ] (h : Polynomial Φ) :
    Reduces (spread E h) (cloud E h) := by
  unfold spread
  rw [←cloud_constant]
  have hu := ((Reduces.refl (cloud E (C h.leadingCoeff))).mul
    (cloud_prod E (parts h) id (copies h))).trans (product E _ _)
  simp only [id_eq,rebuild] at hu
  exact hu

end Pine71.Pool
end
end

/- AsterPoolDet71 -/
section
/-! The Sylvester determinant uses exactly the indicated numbers of columns from each space. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

theorem product_fixed {v : Fin m → Φ} (hv : ∀ i,v i∈S) : (∏ i,v i)∈S^m := by
  simpa using product_mem (I:=univ) (v:=v) (U:=fun _ => S) (fun i _ => hv i)

theorem resultant_mem (hf : cloud E f≤S) (hg : cloud E g≤T) (m n : ℕ) :
    resultant f g m n ∈ S^n*T^m := by
  rw [resultant,Matrix.det_apply,mul_comm (S^n)]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def,Fin.prod_univ_add]
  rw [←Int.cast_smul_eq_zsmul E]
  apply Submodule.smul_mem
  apply Submodule.mul_mem_mul
  · refine product_fixed fun i => ?_
    rw [sylvester,Matrix.of_apply,Fin.addCases_left]
    split
    · exact cloud_le.mp hg _
    exact zero_mem _
  refine product_fixed fun i => ?_
  rw [sylvester,Matrix.of_apply,Fin.addCases_right]
  split
  · exact cloud_le.mp hf _
  exact zero_mem _

theorem derivative_cloud (E : Type) [Field E] [Algebra E Φ] (f : Polynomial Φ) :
    cloud E (derivative f)≤cloud E f := by
  refine cloud_le.mpr fun i => ?_
  rw [coeff_derivative,mul_comm,←Nat.cast_succ,←nsmul_eq_mul,←Nat.cast_smul_eq_nsmul E]
  exact Submodule.smul_mem _ _ (cloud_coeff E _ _)

theorem determinant (E : Type) [Field E] [Algebra E Φ] (f g : Polynomial Φ) :
    resultant f g ∈ cloud E f^g.natDegree*cloud E g^f.natDegree :=
  resultant_mem le_rfl le_rfl _ _

end Pine71.Pool
end
end

/- AsterPoolTranslate71 -/
section
/-! Translation of both label forms preserves the resultant, including redundant degrees on the right. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

theorem resultant_shift_split (hf : f.Splits) (hg : g.natDegree≤n) (z : Φ) :
    resultant (taylor z f) (taylor z g) f.natDegree n=resultant f g f.natDegree n := by
  have hx : (taylor z f).roots.map (fun x=>x+z)=f.roots := by
    simpa only [map_one,one_mul,taylor_apply] using
      f.map_roots_comp_C_mul_X_add_C 1 z isUnit_one
  have ht := resultant_eq_prod_eval (taylor z f) (taylor z g) n (by simpa using hg)
    (hf.taylor z)
  rw [natDegree_taylor,leadingCoeff_taylor] at ht
  rw [ht,resultant_eq_prod_eval _ _ _ hg hf,←hx,Multiset.map_map]
  congr 2
  exact congrArg (fun w => (taylor z f).roots.map w) (funext fun x => taylor_eval z g x)

theorem resultant_shift (f : Polynomial Φ) (hg : g.natDegree≤n) (z : Φ) :
    resultant (taylor z f) (taylor z g) f.natDegree n=resultant f g f.natDegree n := by
  let ι := algebraMap Φ (SplittingField f)
  apply ι.injective
  have ht := resultant_shift_split (SplittingField.splits f)
    (show (g.map ι).natDegree≤n by simpa using hg) (ι z)
  rw [natDegree_map] at ht
  rw [←resultant_map_map,←resultant_map_map,map_taylor,map_taylor]
  exact ht

end Pine71.Pool
end
end

/- AsterPoolPulse71 -/
section
/-! A square array of pair resultants with padded derivative resultants on its diagonal. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

theorem resultant_long (hf : f≠0) (hg : g.natDegree≤n) (hc : IsCoprime f g) :
    resultant f g f.natDegree n ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)) (resultant_ne_zero _ _ hc)

theorem derivative_regular [CharP Φ 2130706433] (hf : Irreducible f)
    (h : f.natDegree<2130706433) : IsCoprime f (derivative f) := by
  have hd : 0<f.natDegree := Irreducible.natDegree_pos hf
  have he : (f.natDegree:Φ)≠0 :=
    (CharP.cast_eq_zero_iff Φ 2130706433 f.natDegree).not.mpr
      (Nat.not_dvd_of_pos_of_lt hd h)
  have hn : derivative f≠0 := by
    intro hz
    have hx := coeff_derivative f (f.natDegree-1)
    rw [hz,coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hd] at hx
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero) he hx.symm
  refine hf.coprime_iff_not_dvd.mpr fun h' => ?_
  have h₁ := natDegree_le_of_dvd h' hn
  have h₂ := natDegree_derivative_le f
  omega

def partner (f g : Polynomial Φ) := if f=g then derivative g else g

def pulse (f g : Polynomial Φ) := resultant f (partner f g) f.natDegree g.natDegree

theorem partner_degree (f g : Polynomial Φ) : (partner f g).natDegree≤g.natDegree := by
  unfold partner
  split
  · exact (natDegree_derivative_le _).trans (Nat.sub_le ..)
  exact le_rfl

theorem pulse_space (E : Type) [Field E] [Algebra E Φ] (f g : Polynomial Φ) :
    pulse f g ∈ cloud E f^g.natDegree * cloud E g^f.natDegree := by
  apply resultant_mem le_rfl
  unfold partner
  split
  · exact derivative_cloud _ _
  exact le_rfl

theorem pulse_ne [CharP Φ 2130706433] (hh : h≠0) (hd : h.natDegree<2130706433)
    (hf : f∈parts h) (hg : g∈parts h) : pulse f g ≠ 0 := by
  apply resultant_long (good hh hf).1.ne_zero (partner_degree f g)
  unfold partner
  split
  next he =>
    subst g
    exact derivative_regular (good hh hf).1
      ((natDegree_le_of_dvd (good hh hf).2.2 hh).trans_lt hd)
  next he => exact distinct hh hf hg he

def cluster (h : Polynomial Φ) :=
  ∏ f ∈ parts h,∏ g ∈ parts h,pulse f g^(copies h f*copies h g)

def collision (h : Polynomial Φ) (l : ℕ) := h.leadingCoeff^(2*l)*cluster h

theorem collision_ne [CharP Φ 2130706433] (hh : h≠0) (hd : h.natDegree<2130706433)
    (l : ℕ) : collision h l ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hh))
    (prod_ne_zero_iff.mpr fun _ hf => prod_ne_zero_iff.mpr fun _ hg =>
      pow_ne_zero _ (pulse_ne hh hd hf hg))

end Pine71.Pool
end
end

/- AsterPoolBundle71 -/
section
/-! Both copies of the coefficient degree budget suffice for every pair resultant. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

theorem square_product {M ι : Type} [CommMonoid M] (s : Finset ι)
    (v : ι → M) (p q : ι → ℕ) :
    (∏ i∈s, ∏ j∈s,(v i^q j*v j^q i)^(p i*p j))=
      (∏ i∈s,v i^p i)^(2*∑ i∈s,p i*q i) := by
  have h : (∏ i∈s,∏ j∈s,(v i^p i)^(p j*q j))=
      (∏ i∈s,v i^p i)^(∑ j∈s,p j*q j) := by
    simp_rw [prod_pow_eq_pow_sum]
    rw [prod_pow]
  have h' : (∏ j∈s,∏ i∈s,(v i^p i)^(p j*q j))=
      (∏ i∈s,v i^p i)^(∑ j∈s,p j*q j) := by rw [prod_comm,h]
  have h'' (i j : ι) : (v i^q j*v j^q i)^(p i*p j)=
      (v i^p i)^(p j*q j)*(v j^p j)^(p i*q i) := by
    simp only [mul_pow,←pow_mul]
    congr 2 <;> ring
  simp_rw [h'',prod_mul_distrib]
  rw [h,h',two_mul,pow_add]

def swarm (E : Type) [Field E] [Algebra E Φ] (h : Polynomial Φ) :=
  ∏ f∈parts h,cloud E f^copies h f

theorem cluster_space (E : Type) [Field E] [Algebra E Φ] (h : Polynomial Φ) :
    cluster h ∈ swarm E h^(2*h.natDegree) := by
  unfold swarm cluster
  rw [←budget h,←square_product]
  exact product_mem fun f _ => product_mem fun g _ =>
    Submodule.pow_mem_pow _ (pulse_space E f g) _

theorem swarm_one (E : Type) [Field E] [Algebra E Φ] (hh : h≠0) :
    (1:Φ)∈swarm E h := by
  refine product_one fun f hf => ?_
  simpa using Submodule.pow_mem_pow _ (monic_cloud E (good hh hf).2.1) (copies h f)

theorem collision_space (E : Type) [Field E] [Algebra E Φ] (hh : h≠0)
    (hl : h.natDegree≤l) : collision h l ∈ spread E h^(2*l) := by
  change h.leadingCoeff^(2*l)*cluster h ∈ (Submodule.span E {h.leadingCoeff}*swarm E h)^(2*l)
  rw [mul_pow]
  exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _)
    (one_up (swarm_one E hh) (Nat.mul_le_mul_left 2 hl) (cluster_space E _))

end Pine71.Pool
end
end

/- AsterPoolPeel71 -/
section
/-! Repeated differentiation detects exactly the multiplicity of a moving factor. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {δ : Derivation ℤ Φ Φ}

def turn (δ : Derivation ℤ Φ Φ) (n : ℕ) (f : Polynomial Φ) :=
  (coeffDer δ)^[n] f

theorem turn_coeff (δ : Derivation ℤ Φ Φ) (n : ℕ) (f : Polynomial Φ) (i : ℕ) :
    (turn δ n f).coeff i=δ^[n] (f.coeff i) := by
  unfold turn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',coeffDer_coeff,ih,Function.iterate_succ_apply']

theorem turn_degree (δ : Derivation ℤ Φ Φ) (n : ℕ) (f : Polynomial Φ) :
    (turn δ n f).natDegree≤f.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [turn_coeff,coeff_eq_zero_of_natDegree_lt hi]
  exact Function.iterate_fixed (map_zero δ) _

theorem smaller (hm : Monic f) (hp : 0<f.natDegree) (δ : Derivation ℤ Φ Φ) :
    (coeffDer δ f).natDegree<f.natDegree := by
  have h : (coeffDer δ f).natDegree≤f.natDegree := turn_degree δ 1 f
  by_contra! h'
  have he := le_antisymm h h'
  have hn : coeffDer δ f ≠0 := fun hz => by rw [hz,natDegree_zero] at he;omega
  apply leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff,he,coeffDer_coeff,coeff_natDegree,hm.leadingCoeff]
  exact δ.map_one_eq_zero

theorem regular (hi : Irreducible f) (hm : Monic f) (ha : coeffDer δ f ≠0) :
    IsCoprime f (coeffDer δ f) := by
  exact hi.coprime_iff_not_dvd.mpr fun hd =>
    (smaller hm (Irreducible.natDegree_pos hi) δ).not_ge (natDegree_le_of_dvd hd ha)

theorem peel (D : Derivation ℤ (Polynomial Φ) (Polynomial Φ)) (f g : Polynomial Φ) (n : ℕ) :
    ∃ v,D^[n] (f^n*g)=(n.factorial:Polynomial Φ)*(D f)^n*g+f*v := by
  induction n generalizing g with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    have he : D (f^(n+1)*g)=f^n*(f*D g+(n+1:Polynomial Φ)*D f*g) := by
      rw [D.leibniz,D.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,
        Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      ring
    rw [Function.iterate_succ_apply,he]
    obtain ⟨v,hv⟩ := ih (f*D g+(n+1:Polynomial Φ)*D f*g)
    refine ⟨v+(n.factorial:Polynomial Φ)*D f^n*D g,?_⟩
    rw [hv,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

end Pine71.Pool
end
end

/- AsterPoolMoving71 -/
section
/-! Moving factors are coprime to the first derivative of the product that can detect them. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {δ : Derivation ℤ Φ Φ}

def rest (h f : Polynomial Φ) :=
  C h.leadingCoeff*∏ g∈(parts h).erase f,g^copies h g

theorem join (hf : f∈parts h) : f^copies h f*rest h f=h := by
  rw [rest,mul_left_comm,Finset.mul_prod_erase _ (fun g=>g^copies h g) hf,rebuild]

theorem coprime_const (f : Polynomial Φ) (hx : x≠0) : IsCoprime f (C x) := by
  refine ⟨0,C x⁻¹,?_⟩
  rw [zero_mul,zero_add,←map_mul,inv_mul_cancel₀ hx,map_one]

theorem coprime_rest (hh : h≠0) (hf : f∈parts h) : IsCoprime f (rest h f) :=
  (coprime_const f (leadingCoeff_ne_zero.mpr hh)).mul_right
    (IsCoprime.prod_right fun _ hg => (distinct hh hf (mem_erase.mp hg).2
      (Ne.symm (mem_erase.mp hg).1)).pow_right)

theorem factorial_good [CharP Φ 2130706433] (hn : n<2130706433) :
    (n.factorial:Φ)≠0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero ((CharP.cast_eq_zero_iff Φ 2130706433 _).not.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hn)) (ih (by omega))

def trial (δ : Derivation ℤ Φ Φ) (h f : Polynomial Φ) (l : ℕ) :=
  resultant f (turn δ (copies h f) h) f.natDegree l

theorem first_turn (hf : f∈parts h) (δ : Derivation ℤ Φ Φ) :
    ∃ v,turn δ (copies h f) h=
      C ((copies h f).factorial:Φ)*(coeffDer δ f)^(copies h f)*rest h f+f*v := by
  have he := peel (coeffDer δ) f (rest h f) (copies h f)
  rw [join hf] at he
  simpa only [turn,map_natCast] using he

theorem trial_ne [CharP Φ 2130706433] (hh : h≠0) (hd : h.natDegree<2130706433)
    (hf : f∈parts h) (ha : coeffDer δ f≠0) (hl : h.natDegree≤l) : trial δ h f l≠0 := by
  have h₀ := regular (good hh hf).1 (good hh hf).2.1 ha
  refine resultant_long (good hh hf).1.ne_zero ((turn_degree _ _ _).trans hl) ?_
  obtain ⟨v,hv⟩ := first_turn hf δ
  rw [hv]
  exact (((coprime_const _ (factorial_good ((copies_le hh hf).trans_lt hd))).mul_right
    h₀.pow_right).mul_right (coprime_rest hh hf)).add_mul_left_right _

end Pine71.Pool
end
end

/- AsterPoolIdentity71 -/
section
/-! The derivative resultant decomposes into a power and a complementary resultant over the field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {δ : Derivation ℤ Φ Φ}

variable {p₀ v : Polynomial Φ}
theorem split_mod (hs : f.Splits) (hf : f.Monic)
    (hg : g.natDegree≤m) (hh : h.natDegree≤n) (hp : p₀.natDegree≤l)
    (he : p₀=C x*g^k*h+f*v) :
    resultant f p₀ f.natDegree l=
      x^f.natDegree*(resultant f g f.natDegree m)^k*resultant f h f.natDegree n := by
  rw [resultant_eq_prod_eval _ _ _ hp hs,resultant_eq_prod_eval _ _ _ hg hs,
      resultant_eq_prod_eval _ _ _ hh hs,hf.leadingCoeff]
  have ht : f.roots.map p₀.eval=f.roots.map (fun z=>x*(g.eval z)^k*h.eval z) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hx : f.eval z=0 := (mem_roots hf.ne_zero).mp hz
    rw [he,eval_add,eval_mul,eval_mul,eval_mul,eval_C,eval_pow,hx,zero_mul,add_zero]
  rw [ht,Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.prod_map_pow,
    Multiset.map_const',Multiset.prod_replicate,←hs.natDegree_eq_card_roots]
  simp

theorem resultant_mod (hf : f.Monic)
    (hg : g.natDegree≤m) (hh : h.natDegree≤n) (hp : p₀.natDegree≤l)
    (he : p₀=C x*g^k*h+f*v) :
    resultant f p₀ f.natDegree l=
      x^f.natDegree*(resultant f g f.natDegree m)^k*resultant f h f.natDegree n := by
  let ι := algebraMap Φ (SplittingField f)
  have ht := split_mod (SplittingField.splits f) (hf.map ι)
    (show (g.map ι).natDegree≤m by simpa using hg)
    (show (h.map ι).natDegree≤n by simpa using hh)
    (show (p₀.map ι).natDegree≤l by simpa using hp)
    (x:=ι x) (k:=k) (v:=v.map ι)
    (by rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_pow])
  apply ι.injective
  simp only [map_mul,map_pow,←resultant_map_map]
  simp only [natDegree_map] at ht
  exact ht

theorem trial_identity (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l)
    (δ : Derivation ℤ Φ Φ) : trial δ h f l =
    ((copies h f).factorial:Φ)^f.natDegree *
      (resultant f (coeffDer δ f) f.natDegree f.natDegree)^(copies h f) *
      resultant f (rest h f) := by
  obtain ⟨v,hv⟩ := first_turn hf δ
  exact resultant_mod (good hh hf).2.1 (turn_degree δ 1 _) le_rfl
    ((turn_degree δ _ _).trans hl) hv

end Pine71.Pool
end
end

/- AsterPoolTrail71 -/
section
/-! One product of derivative resultants for all moving factors of large multiplicity. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {δ : Derivation ℤ Φ Φ}

def quota (δ : Derivation ℤ Φ Φ) (h : Polynomial Φ) (a : ℕ) (f : Polynomial Φ) :=
  if a≤copies h f ∧ coeffDer δ f≠0 then a else 0

theorem quota_le (δ : Derivation ℤ Φ Φ) (h : Polynomial Φ) (a : ℕ) (f : Polynomial Φ) :
    quota δ h a f≤copies h f ∧ quota δ h a f≤a := by
  unfold quota
  split
  next h => exact ⟨h.1,le_rfl⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

def moving (δ : Derivation ℤ Φ Φ) (h : Polynomial Φ) (l a : ℕ) :=
  h.leadingCoeff^l*∏ f∈parts h,trial δ h f l^quota δ h a f

def trail (E : Type) [Field E] [Algebra E Φ] (δ : Derivation ℤ Φ Φ) (h : Polynomial Φ) (a : ℕ) :=
  ∏ f∈parts h,cloud E (turn δ (copies h f) h)^(f.natDegree*quota δ h a f)

theorem moving_ne [CharP Φ 2130706433] (hh : h≠0) (hd : h.natDegree<2130706433)
    (hl : h.natDegree≤l) (δ : Derivation ℤ Φ Φ) (a : ℕ) : moving δ h l a≠0 := by
  refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hh))
    (prod_ne_zero_iff.mpr fun f hf => ?_)
  unfold quota
  split
  next he => exact pow_ne_zero _ (trial_ne hh hd hf he.2 hl)
  rw [pow_zero]
  exact one_ne_zero

theorem moving_space (E : Type) [Field E] [Algebra E Φ] (hh : h≠0)
    (δ : Derivation ℤ Φ Φ) (l a : ℕ) :
    moving δ h l a ∈ spread E h^l*trail E δ h a := by
  unfold moving spread trail
  rw [mul_pow,mul_assoc,←prod_pow,←prod_mul_distrib]
  refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _)
    (product_mem fun f hf => ?_)
  have he : trial δ h f l∈cloud E f^l*cloud E (turn δ (copies h f) h)^f.natDegree :=
    resultant_mem le_rfl le_rfl _ _
  have ht := Submodule.pow_mem_pow _ he (quota δ h a f)
  rw [mul_pow,←pow_mul,←pow_mul] at ht
  rw [←pow_mul,mul_comm (copies h f)]
  exact times (one_up (monic_cloud E (good hh hf).2.1)
    (Nat.mul_le_mul_left _ (quota_le δ h a f).1)) le_rfl ht

end Pine71.Pool
end
end

/- AsterGaugeScale71 -/
section
/-! Discrete orders on rational sections. An inequality at zero is automatic. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

structure Scale (Φ : Type) [Field Φ] where
  val : Φ→ℚ
  integral : ∀ x,∃ m : ℤ,val x=m
  times : ∀ x y,x≠0 → y≠0 → val (x*y)=val x+val y
  plus : ∀ x y,x≠0 → y≠0 → x+y≠0 → min (val x) (val y) ≤ val (x+y)

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem Scale.one (v : Scale Φ) : v.val 1=0 := by
  have h := v.times _ _ one_ne_zero one_ne_zero
  rw [one_mul] at h
  linarith

theorem Scale.minus_one (v : Scale Φ) : v.val (-1)=0 := by
  have h := v.times _ _ (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_mul_neg,one_mul,v.one] at h
  linarith

theorem Scale.neg (v : Scale Φ) (x : Φ) : v.val (-x)=v.val x := by
  by_cases hx : x=0
  · simp [hx]
  simpa only [neg_one_mul,v.minus_one,zero_add] using
    v.times _ _ (neg_ne_zero.mpr one_ne_zero) hx

theorem Scale.jump (hv : v.val x < v.val y) : v.val x+1 ≤ v.val y := by
  obtain ⟨a,ha⟩ := v.integral x
  obtain ⟨b,hb⟩ := v.integral y
  rw [ha,hb] at hv ⊢
  exact_mod_cast Int.add_one_le_iff.mpr (show a<b by exact_mod_cast hv)

def Holds (v : Scale Φ) (x : Φ) (r : ℚ) := x≠0 → r≤v.val x

namespace Holds

theorem zero (v : Scale Φ) (q : ℚ) : Holds v 0 q := fun h => (h rfl).elim
theorem one (v : Scale Φ) : Holds v 1 0 := fun _ => v.one.ge
theorem self (v : Scale Φ) (x : Φ) : Holds v x (v.val x) := fun _ => le_rfl
theorem mono (h : Holds v x α) (he : β≤α) : Holds v x β := fun hx => he.trans (h hx)

theorem neg (h : Holds v x α) : Holds v (-x) α := by
  intro hx
  rw [v.neg]
  exact h (neg_ne_zero.mp hx)

theorem add (ha : Holds v x α) (hb : Holds v y α) : Holds v (x+y) α := by
  by_cases hx : x=0
  · simpa [hx] using hb
  by_cases hy : y=0
  · simpa [hy] using ha
  exact fun he => (le_min (ha hx) (hb hy)).trans (v.plus x y hx hy he)

theorem sub (ha : Holds v x α) (hb : Holds v y α) : Holds v (x-y) α := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem mul (ha : Holds v x α) (hb : Holds v y β) : Holds v (x*y) (α+β) := by
  intro he
  have hx := left_ne_zero_of_mul he
  have hy := right_ne_zero_of_mul he
  rw [v.times _ _ hx hy]
  exact add_le_add (ha hx) (hb hy)

theorem pow (ha : Holds v x α) (n : ℕ) : Holds v (x^n) (n*α) := by
  induction n with
  | zero => simpa using one v
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul ha

theorem nat (v : Scale Φ) (n : ℕ) : Holds v (n:Φ) 0 := by
  induction n with
  | zero => rw [Nat.cast_zero];exact zero _ _
  | succ n ih => rw [Nat.cast_succ];exact ih.add (one _)

theorem int (v : Scale Φ) (n : ℤ) : Holds v (n:Φ) 0 := by
  cases n with
  | ofNat i => simpa using nat v i
  | negSucc i => simpa using (nat v (i+1)).neg

end Holds
end Pine71.Gauge
end
end

/- AsterGaugeSum71 -/
section
/-! Finite sums and products for ordinary and strict valuation inequalities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

variable {ι : Type} {I : Finset ι} {b₀ : ι → Φ} {b₁ : ι → ℚ}

theorem Holds.sum (hx : ∀ i∈I,Holds v (b₀ i) α) : Holds v (∑ i∈I,b₀ i) α := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty];exact zero _ _
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (hx _ (mem_insert_self ..)).add (ih fun j hj => hx j (mem_insert_of_mem hj))

theorem Holds.prod (hx : ∀ i∈I,Holds v (b₀ i) (b₁ i)) :
    Holds v (∏ i∈I,b₀ i) (∑ i∈I,b₁ i) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty];exact one _
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hx _ (mem_insert_self ..)).mul (ih fun j hj => hx j (mem_insert_of_mem hj))

def Above (v : Scale Φ) (x : Φ) (r : ℚ) := x≠0 → r<v.val x

theorem Above.add (ha : Above v x α) (hb : Above v y α) : Above v (x+y) α := by
  by_cases hx : x=0
  · simpa [hx] using hb
  by_cases hy : y=0
  · simpa [hy] using ha
  exact fun he => (lt_min (ha hx) (hb hy)).trans_le (v.plus x y hx hy he)

theorem Above.sub (ha : Above v x α) (hb : Above v y α) : Above v (x-y) α := by
  rw [sub_eq_add_neg]
  exact ha.add (fun hn => by rw [v.neg];exact hb (neg_ne_zero.mp hn))

theorem Above.sum (hx : ∀ i∈I,Above v (b₀ i) α) : Above v (∑ i∈I,b₀ i) α := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty];exact fun h => (h rfl).elim
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (hx _ (mem_insert_self ..)).add (ih fun j hj => hx j (mem_insert_of_mem hj))

theorem Above.single {i : ι} (hi : i∈I) (hx : Above v (∑ j∈I,b₀ j) α)
    (hy : ∀ j∈I,j≠i → Above v (b₀ j) α) : Above v (b₀ i) α := by
  rw [←sum_erase_add _ _ hi] at hx
  have hh := hx.sub (Above.sum (I:=I.erase i) (b₀:=b₀)
    (fun j hj => hy _ (mem_erase.mp hj).2 (mem_erase.mp hj).1))
  rwa [add_sub_cancel_left] at hh

end Pine71.Gauge
end
end

/- AsterGaugeScore71 -/
section
/-! Weighted Gauss order and its first minimizing coefficient. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

def cost (v : Scale Φ) (μ : ℚ) (f : Polynomial Φ) (i : ℕ) := v.val (f.coeff i)+μ*i

def score (v : Scale Φ) (μ : ℚ) (f : Polynomial Φ) :=
  if h : f.support.Nonempty then f.support.inf' h (cost v μ f) else 0

theorem Scale.le_cost (v : Scale Φ) (μ : ℚ) (hi : f.coeff i≠0) :
    score v μ f≤v.val (f.coeff i)+μ*i := by
  have hm := mem_support_iff.mpr hi
  rw [score,dite_eq_left (show f.support.Nonempty from ⟨_,hm⟩)]
  exact Finset.inf'_le _ hm

theorem Scale.coeff (v : Scale Φ) (μ : ℚ) (f : Polynomial Φ) (i : ℕ) :
    Holds v (f.coeff i) (score v μ f-μ*i) := by
  exact fun hi => sub_le_iff_le_add.mpr (v.le_cost μ hi)

theorem Scale.first (v : Scale Φ) (μ : ℚ) (hf : f≠0) :
    ∃ i,f.coeff i≠0 ∧ v.val (f.coeff i)+μ*i=score v μ f ∧
      ∀ j,f.coeff j≠0 → v.val (f.coeff j)+μ*j=score v μ f → i≤j := by
  have he : f.support.Nonempty := support_nonempty.mpr hf
  obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_eq_inf' he (cost v μ f)
  let J := f.support.filter fun j => cost v μ f j=score v μ f
  have hj : J.Nonempty := ⟨i,mem_filter.mpr ⟨hi,by rw [score,dite_eq_left he,hi']⟩⟩
  obtain ⟨hu,hv⟩ := mem_filter.mp (J.min'_mem hj)
  exact ⟨_,mem_support_iff.mp hu,hv,fun j h h' =>
    Finset.min'_le J j (mem_filter.mpr ⟨mem_support_iff.mpr h,h'⟩)⟩

theorem le_score (hf : f≠0) (h : ∀ i,Holds v (f.coeff i) (α-μ*i)) : α≤score v μ f := by
  obtain ⟨i,hi,he,_⟩ := v.first μ hf
  rw [←he]
  exact sub_le_iff_le_add.mp (h i hi)

theorem Scale.plain (v : Scale Φ) (f : Polynomial Φ) (i : ℕ) :
    Holds v (f.coeff i) (score v 0 f) := by simpa using v.coeff 0 f i

theorem Scale.low (v : Scale Φ) (hm : 0≤μ) (hf : f≠0) : score v 0 f≤score v μ f :=
  le_score hf fun i => (v.plain _ _).mono (sub_le_self _ (by positivity))

theorem Scale.high (v : Scale Φ) (hm : 0≤μ) (hf : f≠0) :
    score v μ f≤score v 0 f+μ*f.natDegree := by
  obtain ⟨i,hi,he,_⟩ := v.first 0 hf
  simp only [zero_mul,add_zero] at he
  have h := v.le_cost μ hi
  rw [he] at h
  exact h.trans (by gcongr; exact le_natDegree_of_ne_zero hi)

end Pine71.Gauge
end
end

/- AsterGaugeGauss71 -/
section
/-! Multiplicativity of the weighted Gauss order, breaking ties by the smallest label index. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem Scale.product (v : Scale Φ) (μ : ℚ) (hf : f≠0) (hg : g≠0) :
    score v μ (f*g)=score v μ f+score v μ g := by
  apply le_antisymm
  · by_contra! he
    obtain ⟨i,hi,hi',hi₀⟩ := v.first μ hf
    obtain ⟨j,hj,hj',hj₀⟩ := v.first μ hg
    have h : Above v ((f*g).coeff (i+j)) (score v μ f+score v μ g-μ*((i+j:ℕ):ℚ)) :=
      fun ht => (sub_lt_sub_right he _).trans_le (v.coeff _ _ _ ht)
    rw [coeff_mul] at h
    have hh : (i,j) ∈ antidiagonal (i+j) := mem_antidiagonal.mpr rfl
    suffices Above v (f.coeff i*g.coeff j) (score v μ f+score v μ g-μ*((i+j:ℕ):ℚ)) by
      have h₁ := this (mul_ne_zero hi hj)
      rw [v.times _ _ hi hj,Nat.cast_add] at h₁
      linarith
    refine Above.single (b₀:=fun p:ℕ×ℕ=>f.coeff p.1*g.coeff p.2) hh h ?_
    rintro ⟨r,s⟩ hrs hne hv
    have h₁ := left_ne_zero_of_mul hv
    have h₂ := right_ne_zero_of_mul hv
    have h₃ : r+s=i+j := mem_antidiagonal.mp hrs
    have h₄ := v.le_cost μ h₁
    have h₅ := v.le_cost μ h₂
    rw [v.times _ _ h₁ h₂,←h₃,Nat.cast_add]
    by_contra! h₆
    have h₇ := hi₀ r h₁ (by linarith)
    have h₈ := hj₀ s h₂ (by linarith)
    exact hne (Prod.ext (by change r=i;omega) (by change s=j;omega))
  refine le_score (mul_ne_zero hf hg) fun i => ?_
  rw [coeff_mul]
  refine Holds.sum fun p hp => ?_
  apply ((v.coeff μ f p.1).mul (v.coeff μ g p.2)).mono
  rw [←mem_antidiagonal.mp hp,Nat.cast_add]
  linarith

end Pine71.Gauge
end
end

end
end UnitArc026

section UnitSpireBranch
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

theorem result_shift (F : Curve k) (hg : G.natDegree ≤ n) (x : Polynomial k) :
    resultant (Polynomial.taylor x F) (Polynomial.taylor x G) F.natDegree n =
      resultant F G F.natDegree n := by
  let L := FractionRing (Polynomial k)
  let ν := algebraMap (Polynomial k) L
  have hi : Function.Injective ν := IsFractionRing.injective _ _
  apply hi
  have he := Pool.resultant_shift (F.map ν)
    (show (G.map ν).natDegree ≤ n by rwa [natDegree_map_eq_of_injective hi]) (ν x)
  rw [natDegree_map_eq_of_injective hi] at he
  rw [←resultant_map_map,←resultant_map_map,map_taylor,map_taylor,he]

def plainAt (α β : k) (F : Curve k) := pitch 1 α β F
def extraAt (α β : k) (F : Curve k) := pitch 2 α β F - pitch 1 α β F
def counts (α β : k) (F G : Curve k) :=
  plainAt α β F * plainAt α β G + extraAt α β F * extraAt α β G

def loops (α β : k) (F : Curve k) :=
  plainAt α β F * (plainAt α β F - 1) + extraAt α β F * extraAt α β F

theorem pitch_add (hf : F ≠ 0) (α β : k) :
    plainAt α β F + extraAt α β F = pitch 2 α β F := by
  unfold plainAt extraAt
  have h := pitch_compare hf α β
  omega

theorem counts_eq (hf : F ≠ 0) (hg : G ≠ 0) (α β : k) :
    (pitch 2 α β F * pitch 2 α β G +
      (2*pitch 1 α β F - pitch 2 α β F) * (2*pitch 1 α β G - pitch 2 α β G) + 1)/2 =
      counts α β F G := by
  unfold counts plainAt extraAt
  have ⟨hl,hu⟩ := pitch_compare hf α β
  have ⟨hl',hu'⟩ := pitch_compare hg α β
  have he : pitch 2 α β F * pitch 2 α β G +
      (2*pitch 1 α β F - pitch 2 α β F) * (2*pitch 1 α β G - pitch 2 α β G) =
      2*(pitch 1 α β F * pitch 1 α β G +
        (pitch 2 α β F - pitch 1 α β F) * (pitch 2 α β G - pitch 1 α β G)) := by
    zify [hl,hu,hl',hu']
    ring
  omega

theorem loops_eq (hf : F ≠ 0) (α β : k) :
    (pitch 2 α β F * (pitch 2 α β F - 1) +
      (2*pitch 1 α β F - pitch 2 α β F) * (2*pitch 1 α β F - pitch 2 α β F - 1) + 1)/2 =
    loops α β F := by
  have hh (n : ℕ) : n*(n-1)+n=n*n := by cases n with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel];ring
  have ⟨hl,hu⟩ := pitch_compare hf α β
  have h := counts_eq hf hf α β
  unfold counts loops plainAt at *
  have ht := hh (pitch 1 α β F)
  have ht' := hh (pitch 2 α β F)
  have ht'' := hh (2*pitch 1 α β F - pitch 2 α β F)
  omega

theorem counts_dvd (hf : F ≠ 0) (hg : G ≠ 0) (hp : F.IsPrimitive) (hq : G.IsPrimitive)
    (α β : k) :
    localX α ^ counts α β F G ∣ resultant F G F.natDegree G.natDegree := by
  rw [←result_shift F le_rfl (C β),←counts_eq hf hg]
  have h₁ := pitch_top hf hp α β
  have h₂ := pitch_top hg hq α β
  have h₃ := pitch_compare hf α β
  have h₄ := pitch_compare hg α β
  exact roof_price (roof_site hf α β) (roof_site hg α β) h₁ (by omega) h₂ (by omega)

theorem loops_dvd (hf : F ≠ 0) (hp : F.IsPrimitive) (α β : k) :
    localX α ^ loops α β F ∣ resultant F (derivative F) F.natDegree (F.natDegree-1) := by
  rw [←result_shift F (natDegree_derivative_le _) (C β),taylor_derivative,←loops_eq hf]
  have h₁ := pitch_top hf hp α β
  have h₂ := pitch_compare hf α β
  exact roof_price (roof_site hf α β) (roof_deriv (roof_site hf α β)) h₁
    (by omega) (by omega) (by omega)

end Pine71.Spire
end
end UnitSpireBranch

section UnitSpireGlobal
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

def excess (d : ℕ) (F : Curve k) := ridge d F - d*F.natDegree

theorem ridge_split (d : ℕ) (hf : F ≠ 0) : ridge d F = d*F.natDegree + excess d F :=
  (Nat.add_sub_of_le (ridge_bound d hf)).symm

theorem ridge_derivative (d : ℕ) (hf : F ≠ 0) (hm : 0 < F.natDegree) :
    ridge d (derivative F) ≤ d * (F.natDegree-1) + excess d F := by
  apply ridge_iff.mpr
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have hh := ridge_iff.mp (show ridge d F ≤ ridge d F from le_rfl) _ (left_ne_zero_of_mul hi)
  have he := (natDegree_mul_le (p:=F.coeff (i+1)) (q:=((i+1 : ℕ) : Polynomial k)))
  rw [natDegree_natCast,add_zero,Nat.cast_add,Nat.cast_one] at he
  rw [ridge_split d hf,mul_add,mul_one] at hh
  rw [Nat.mul_sub_left_distrib,mul_one]
  refine (Nat.add_le_add_right he (d*i)).trans ?_
  omega

variable {ι : Type} {pin msg : ι → k} {J : Finset ι}

theorem pair_bound (d : ℕ) (hf : F ≠ 0) (hg : G ≠ 0) (hp : F.IsPrimitive) (hq : G.IsPrimitive)
    (hi : Function.Injective pin) (hn : resultant F G F.natDegree G.natDegree ≠ 0) :
    ∑ i ∈ J,counts (pin i) (msg i) F G ≤
      d*F.natDegree*G.natDegree + G.natDegree*excess d F + F.natDegree*excess d G := by
  have hd := degree_price (show ridge d F ≤ ridge d F from le_rfl)
    (show ridge d G ≤ ridge d G from le_rfl) hn
  rw [ridge_split d hf,ridge_split d hg] at hd
  refine (roots_bound hi hn (fun i _ => counts_dvd hf hg hp hq _ _)).trans ?_
  linarith only [hd]

theorem single_bound (d : ℕ) (hf : F ≠ 0) (hp : F.IsPrimitive) (hm : 0 < F.natDegree)
    (hi : Function.Injective pin)
    (hn : resultant F (derivative F) F.natDegree (F.natDegree-1) ≠ 0) :
    ∑ i ∈ J,loops (pin i) (msg i) F ≤
      d*F.natDegree*(F.natDegree-1) + (2*F.natDegree-1)*excess d F := by
  have hd := degree_price (ridge_split d hf).le (ridge_derivative d hf hm) hn
  refine (roots_bound hi hn (fun i _ => loops_dvd hf hp _ _)).trans ?_
  have he : 2*F.natDegree-1 = F.natDegree+(F.natDegree-1) := by omega
  rw [he]
  linarith only [hd]

end Pine71.Spire
end
end UnitSpireGlobal

section UnitSpireFringe
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

theorem der_top (F : Curve k) (hm : m=n+1) :
    (derivative F).coeff n = F.coeff m * (m:Polynomial k) := by
  rw [coeff_derivative,hm,Nat.cast_add,Nat.cast_one]

theorem fringe (F : Curve k) (hm : m=n+1) (i j : Fin (m+n)) (hi : i.val+1=m+n)
    (d r : ℕ) :
    F.coeff m ∣ sylvester F (derivative F) m n i j ∧
    (sylvester F (derivative F) m n i j ≠ 0 →
      (sylvester F (derivative F) m n i j).natDegree + d*i.val + r ≤
      budget d (d*m+r) (d*n+r) m n j + (F.coeff m).natDegree) := by
  rw [sylvester,Matrix.of_apply]
  unfold budget
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.addCases_left,Fin.addCases_left]
    split
    next hj =>
      have h := hj.2
      have hh : i.val=j.val+n := by omega
      rw [hh,Nat.add_sub_cancel_left,der_top F hm]
      refine ⟨dvd_mul_right ..,fun _ => ?_⟩
      have hc := natDegree_mul_le (p:=F.coeff m) (q:=(m:Polynomial k))
      rw [natDegree_natCast,add_zero] at hc
      rw [mul_add]
      omega
    exact ⟨dvd_zero _,fun hn => False.elim (hn rfl)⟩
  | right j =>
    rw [Fin.addCases_right,Fin.addCases_right]
    split
    next hj =>
      have h := hj.2
      have hh : i.val=j.val+m := by omega
      rw [hh,Nat.add_sub_cancel_left]
      exact ⟨dvd_refl _,fun _ => le_of_eq (by ring)⟩
    exact ⟨dvd_zero _,fun hn => False.elim (hn rfl)⟩

theorem end_row (m n : ℕ) (h : 0 < m+n) :
    ∃ i : Fin (m+n), i.val+1 = m+n := ⟨⟨m+n-1,by omega⟩,by simp [Nat.sub_add_cancel h]⟩

theorem final_factor (hf : Roof α F a b) (hg : Roof α (derivative F) c d)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ n) (hd : d ≤ n) (hm : m=n+1) :
    localX α ^ ((a*c + b*d + 1)/2) * F.coeff m ∣ resultant F (derivative F) m n := by
  rw [resultant,Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul]
  let I := Fin (m+n)
  let r := fun j : I => slope (a+c) (b+d) (σ j).val
  let l := offsets a b c d m n
  let w := fun j : I => (r j - l j + 1)/2
  have hh : ∑ j,w j * 2 + ∑ j,l j ≥ ∑ j,r j := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold w
    omega
  have he : ∑ j,r j = (∑ j,l j) + (a*c + b*d) := by
    exact (Equiv.sum_comp σ (fun j => slope (a+c) (b+d) j.val)).trans (slope_gap ha hb hc hd)
  rw [←Finset.sum_mul,he] at hh
  obtain ⟨z,hz⟩ := end_row m n (by omega)
  let t := σ.symm z
  have ht : (σ t).val+1=m+n := by simp [t,hz]
  let M := fun i => sylvester F (derivative F) m n (σ i) i
  by_cases hn : M t = 0
  · have hh₀ : ∏ i,M i = 0 := prod_eq_zero (mem_univ t) hn
    rw [show (∏ i,sylvester F (derivative F) m n (σ i) i)=0 from hh₀,mul_zero]
    exact dvd_zero _
  have aux (i j : Fin (m+n)) (hi : i.val+1=m+n) (hj : sylvester F (derivative F) m n i j ≠ 0) :
      slope (a+c) (b+d) i.val ≤ offsets a b c d m n j := by
    rw [sylvester,Matrix.of_apply] at hj
    unfold offsets slope
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left] at hj ⊢
      split at hj
      next h => have := h.2;omega
      contradiction
    | right j =>
      rw [Fin.addCases_right] at hj ⊢
      split at hj
      next h => have := h.2;omega
      contradiction
  have hw : w t = 0 := by
    have hr : r t ≤ l t := aux _ _ ht hn
    unfold w
    omega
  have h₁ : localX α ^ (∑ j ∈ univ.erase t,w j) ∣ ∏ j ∈ univ.erase t,M j :=
    power_product _ _ _ _ (fun j => roof_entry hf hg (σ j) j)
  have he' : (∑ j ∈ univ.erase t,w j) = ∑ j,w j := by
    rw [←add_sum_erase univ w (mem_univ t),hw,zero_add]
  rw [he'] at h₁
  apply dvd_mul_of_dvd_right
  change _ ∣ ∏ j,M j
  rw [←prod_erase_mul _ _ (mem_univ t)]
  exact mul_dvd_mul ((pow_dvd_pow _ (by omega : (a*c+b*d+1)/2 ≤ ∑ j,w j)).trans h₁)
    (fringe F hm (σ t) t ht 0 0).1

end Pine71.Spire
end
end UnitSpireFringe

section UnitSpireBranchExact
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)


theorem best_summand {ι : Type} [Fintype ι] (g : ι → Polynomial k) (v : ι → ℤˣ)
    (h : ∑ i,v i • g i ≠ 0) :
    ∃ i,g i ≠ 0 ∧ (∑ i,v i • g i).natDegree ≤ (g i).natDegree := by
  let S := univ.filter fun i => g i ≠ 0
  have hn : S.Nonempty := by
    by_contra hh
    exact h (sum_eq_zero fun i hi => by
      have h₀ : g i = 0 := by_contra fun h₀ => hh ⟨i,mem_filter.mpr ⟨hi,h₀⟩⟩
      rw [h₀,smul_zero])
  obtain ⟨i,hi,he⟩ := S.exists_max_image (fun j => (g j).natDegree) hn
  refine ⟨i,(mem_filter.mp hi).2,natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_smul_le _ _).trans ?_⟩
  by_cases hx : g j=0
  · rw [hx,natDegree_zero];exact Nat.zero_le _
  exact he _ (mem_filter.mpr ⟨hj,hx⟩)

theorem final_degree (hm : m=n+1) (hf : ridge d F≤d*m+r)
    (hg : ridge d (derivative F)≤d*n+r) (h : resultant F (derivative F) m n ≠ 0) :
    (resultant F (derivative F) m n).natDegree + d*m*n + r ≤
      m*(d*n+r)+n*(d*m+r)+(F.coeff m).natDegree := by
  rw [resultant,Matrix.det_apply] at h ⊢
  obtain ⟨σ,hn,hs⟩ := best_summand _ _ h
  obtain ⟨z,hz⟩ := end_row m n (by omega)
  let t := σ.symm z
  have ht : (σ t).val+1=m+n := by simp [t,hz]
  let M := fun i => sylvester F (derivative F) m n (σ i) i
  have hh : ∀ i,M i ≠ 0 := fun i => prod_ne_zero_iff.mp hn i (mem_univ _)
  have he (j) : (M j).natDegree + d*(σ j).val + (if t=j then r else 0) ≤
      budget d (d*m+r) (d*n+r) m n j + (if t=j then (F.coeff m).natDegree else 0) := by
    split
    next htj => subst j;exact (fringe _ hm (σ t) t ht d r).2 (hh t)
    rw [add_zero,add_zero]
    exact budget_entry hf hg _ _ (hh j)
  have hi := sum_le_sum (s:=univ) (fun j _ => he j)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] at hi
  have hx := Equiv.sum_comp σ (fun i => d*i.val)
  have hb := budget_total d (d*m+r) (d*n+r) m n
  have h₁ : (∏ i,M i).natDegree ≤ ∑ i,(M i).natDegree := natDegree_prod_le ..
  refine (Nat.add_le_add_right (Nat.add_le_add_right (hs.trans h₁) _) _).trans ?_
  omega

theorem loops_fringe (hf : F ≠ 0) (hp : F.IsPrimitive) (hn : F.natDegree=n+1) (α β : k) :
    localX α ^ loops α β F * F.coeff F.natDegree ∣ resultant F (derivative F) F.natDegree n := by
  have hh : (derivative F).natDegree ≤ n :=
    (natDegree_derivative_le _).trans (by omega)
  rw [←result_shift F hh (C β),taylor_derivative,←loops_eq hf]
  have h₁ := pitch_top hf hp α β
  have h₂ := pitch_compare hf α β
  have ht : (Polynomial.taylor (C β) F).coeff F.natDegree = F.coeff F.natDegree := by
    simpa only [leadingCoeff,natDegree_taylor] using leadingCoeff_taylor (C β) F
  conv => lhs;rhs;rw [←ht]
  exact final_factor (roof_site hf α β) (roof_deriv (roof_site hf α β)) h₁
    (by omega) (by omega) (by omega) hn

variable {ι : Type} {pin msg : ι → k} {J : Finset ι}

theorem branch_bound (d : ℕ) (hf : F ≠ 0) (hp : F.IsPrimitive) (hm : 0 < F.natDegree)
    (hi : Function.Injective pin)
    (hne : resultant F (derivative F) F.natDegree (F.natDegree-1) ≠ 0) :
    ∑ i ∈ J,loops (pin i) (msg i) F ≤
      d*F.natDegree*(F.natDegree-1) + 2*(F.natDegree-1)*excess d F := by
  have he : F.natDegree=F.natDegree-1+1 := by omega
  have hd := final_degree he (ridge_split d hf).le (ridge_derivative d hf hm) hne
  obtain ⟨P,hP⟩ := (dvd_mul_left ..).trans (loops_fringe hf hp he 0 0)
  rw [hP] at hne hd
  have hc := left_ne_zero_of_mul hne
  have hn := right_ne_zero_of_mul hne
  rw [natDegree_mul hc hn] at hd
  have hdiv (i) (h : i ∈ J) : localX (pin i) ^ loops (pin i) (msg i) F ∣ P := by
    have hh := loops_fringe hf hp he (pin i) (msg i)
    rw [hP,mul_comm _ (F.coeff _),mul_dvd_mul_iff_left hc] at hh
    exact hh
  have hr := roots_bound hi hn hdiv
  have hh : F.natDegree*excess d F=(F.natDegree-1)*excess d F+excess d F := by
    have := congrArg (fun a => a * excess d F) he
    simpa only [add_mul,one_mul] using this
  linarith only [hd,hh,hr]

end Pine71.Spire
end
end UnitSpireBranchExact

section UnitThirdRamp
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire.Third
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)


theorem compare (hf : F ≠ 0) (α β : k) :
    pitch 2 α β F ≤ pitch 3 α β F ∧ pitch 3 α β F + pitch 1 α β F ≤ 2*pitch 2 α β F := by
  constructor
  · exact (pitch_iff (by decide : 0<3) hf).mpr fun i j h =>
      (pitch_iff (by decide : 0<2) hf).mp le_rfl i j (by omega)
  by_contra! h
  have ht : pitch 2 α β F + 1 ≤ pitch 2 α β F := by
    refine (pitch_iff (by decide) hf).mpr fun i j hij => ?_
    by_cases h₀ : i*3+j<pitch 3 α β F
    · exact (pitch_iff (by decide : 0<3) hf).mp le_rfl i j h₀
    exact (pitch_iff (by decide : 0<1) hf).mp le_rfl i j (by omega)
  omega

theorem top (hf : F ≠ 0) (hF : F.IsPrimitive) (α β : k) :
    pitch 3 α β F ≤ F.natDegree := by
  by_contra! h
  have he : C (localX α) ∣ Polynomial.taylor (C β) F := by
    refine (Polynomial.C_dvd_iff_dvd_coeff ..).mpr fun j => ?_
    by_cases hj : F.natDegree < j
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
      exact dvd_zero _
    simpa only [pow_one,localCoeff] using
      pitch_dvd (by decide : 0<3) hf h (j:=j) (m:=1) (fun i hi => by omega)
  obtain ⟨G,hg⟩ := he
  have hs := congrArg (Polynomial.taylor (-(C β))) hg
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at hs
  have ht := isPrimitive_iff_isUnit_of_C_dvd.mp hF (localX α) ⟨_,hs⟩
  exact not_isUnit_X_sub_C α ht


def slope (p q r i : ℕ) := 2*(p-i)+(q-i)+3*(r-i)
theorem slope_add (a b e c d f i j : ℕ) :
    slope (a+c) (b+d) (e+f) (i+j) ≤ slope a b e i + slope c d f j := by
  unfold slope
  omega
theorem slope_sum (hp : p ≤ n) (hq : q ≤ n) (hr : r ≤ n) :
    (∑ i : Fin n,slope p q r i.val)*2 = 2*(p*(p+1))+q*(q+1)+3*(r*(r+1)) := by
  unfold slope
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,add_mul,add_mul,mul_assoc,
    mul_assoc 3,ramp_sum hp,ramp_sum hq,ramp_sum hr]

def offsets (a b e c d f m n : ℕ) (j : Fin (m+n)) : ℕ :=
  Fin.addCases (fun t : Fin m => slope a b e t.val) (fun t : Fin n => slope c d f t.val) j

theorem slope_gap (ha : a ≤ m) (hb : b ≤ m) (he : e ≤ m) (hc : c ≤ n) (hd : d ≤ n) (hf : f ≤ n) :
    (∑ i : Fin (m+n),slope (a+c) (b+d) (e+f) i.val) =
      (∑ j,offsets a b e c d f m n j) + (2*(a*c) + b*d + 3*(e*f)) := by
  conv => rhs;lhs;rw [Fin.sum_univ_add]
  simp only [offsets,Fin.addCases_left,Fin.addCases_right]
  have h := slope_sum (Nat.add_le_add ha hc) (Nat.add_le_add hb hd) (Nat.add_le_add he hf)
  nlinarith only [h,slope_sum ha hb he,slope_sum hc hd hf]

def Roof (α : k) (F : Curve k) (p q r : ℕ) :=
  ∀ i,localX α ^ ((slope p q r i + 5)/6) ∣ F.coeff i

theorem roof_site (hf : F ≠ 0) (α β : k) : Roof α (Polynomial.taylor (C β) F)
    (pitch 3 α β F) (3*pitch 2 α β F - 2*pitch 3 α β F)
    (2*pitch 1 α β F - pitch 2 α β F) := by
  intro i
  have hh := pitch_compare hf α β
  have hg := compare hf α β
  by_cases hi : i ≤ 2*pitch 1 α β F - pitch 2 α β F
  · exact pitch_dvd (by decide : 0<1) hf le_rfl (fun j hj => by unfold slope at hj;omega)
  by_cases hj : i ≤ 3*pitch 2 α β F - 2*pitch 3 α β F
  · exact pitch_dvd (by decide : 0<2) hf le_rfl (fun j hj => by unfold slope at hj;omega)
  exact pitch_dvd (by decide : 0<3) hf le_rfl (fun j hj => by unfold slope at hj;omega)

theorem roof_deriv (hf : Roof α F p q r) : Roof α (derivative F) (p-1) (q-1) (r-1) := by
  intro i
  rw [coeff_derivative]
  have he : slope (p-1) (q-1) (r-1) i = slope p q r (i+1) := by unfold slope;omega
  rw [he]
  exact dvd_mul_of_dvd_left (hf _) _

theorem roof_column (hf : Roof α F a b e) (hi : j ≤ i) (c d f : ℕ) :
    localX α ^ ((slope (a+c) (b+d) (e+f) i - slope c d f j + 5)/6) ∣ F.coeff (i-j) := by
  have h := slope_add a b e c d f (i-j) j
  rw [Nat.sub_add_cancel hi] at h
  exact (pow_dvd_pow _ (by omega : (slope (a+c) (b+d) (e+f) i - slope c d f j + 5)/6 ≤
    (slope a b e (i-j) + 5)/6)).trans (hf _)

theorem roof_entry (hf : Roof α F a b e) (hg : Roof α G c d f) (i j : Fin (m+n)) :
    localX α ^ ((slope (a+c) (b+d) (e+f) i.val - offsets a b e c d f m n j + 5)/6) ∣
      sylvester F G m n i j := by
  rw [sylvester,Matrix.of_apply]
  unfold offsets
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.addCases_left,Fin.addCases_left]
    split
    next hj => rw [Nat.add_comm a c,Nat.add_comm b d,Nat.add_comm e f];exact roof_column hg hj.1 _ _ _
    exact dvd_zero _
  | right j =>
    rw [Fin.addCases_right,Fin.addCases_right]
    split
    next hj => exact roof_column hf hj.1 _ _ _
    exact dvd_zero _

end Pine71.Spire.Third
end
end UnitThirdRamp

section UnitThirdPrice
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire.Third
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

theorem roof_price (hf : Roof α F a b e) (hg : Roof α G c d f)
    (ha : a ≤ m) (hb : b ≤ m) (he₀ : e ≤ m) (hc : c ≤ n) (hd : d ≤ n) (hf₀ : f ≤ n) :
    localX α ^ ((2*(a*c) + b*d + 3*(e*f) + 5)/6) ∣ resultant F G m n := by
  rw [resultant,Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul]
  let I := Fin (m+n)
  let r := fun j : I => slope (a+c) (b+d) (e+f) (σ j).val
  let l := offsets a b e c d f m n
  let w := fun j : I => (r j - l j + 5)/6
  have hh : ∑ j,w j * 6 + ∑ j,l j ≥ ∑ j,r j := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold w
    omega
  have he : ∑ j,r j = (∑ j,l j) + (2*(a*c) + b*d + 3*(e*f)) := by
    exact (Equiv.sum_comp σ (fun j => slope (a+c) (b+d) (e+f) j.val)).trans (slope_gap ha hb he₀ hc hd hf₀)
  rw [←Finset.sum_mul,he] at hh
  refine dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : (2*(a*c) + b*d + 3*(e*f) + 5)/6 ≤ ∑ j,w j)).trans ?_) _
  exact power_product _ _ _ _ (fun j => roof_entry hf hg (σ j) j)

theorem final_factor (hf : Roof α F a b e) (hg : Roof α (derivative F) c d f)
    (ha : a ≤ m) (hb : b ≤ m) (he₀ : e ≤ m) (hc : c ≤ n) (hd : d ≤ n) (hf₀ : f ≤ n) (hm : m=n+1) :
    localX α ^ ((2*(a*c) + b*d + 3*(e*f) + 5)/6) * F.coeff m ∣ resultant F (derivative F) m n := by
  rw [resultant,Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul]
  let I := Fin (m+n)
  let r := fun j : I => slope (a+c) (b+d) (e+f) (σ j).val
  let l := offsets a b e c d f m n
  let w := fun j : I => (r j - l j + 5)/6
  have hh : ∑ j,w j * 6 + ∑ j,l j ≥ ∑ j,r j := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold w
    omega
  have he : ∑ j,r j = (∑ j,l j) + (2*(a*c) + b*d + 3*(e*f)) := by
    exact (Equiv.sum_comp σ (fun j => slope (a+c) (b+d) (e+f) j.val)).trans (slope_gap ha hb he₀ hc hd hf₀)
  rw [←Finset.sum_mul,he] at hh
  obtain ⟨z,hz⟩ := end_row m n (by omega)
  let t := σ.symm z
  have ht : (σ t).val+1=m+n := by simp [t,hz]
  let M := fun i => sylvester F (derivative F) m n (σ i) i
  by_cases hn : M t = 0
  · have hh₀ : ∏ i,M i = 0 := prod_eq_zero (mem_univ t) hn
    rw [show (∏ i,sylvester F (derivative F) m n (σ i) i)=0 from hh₀,mul_zero]
    exact dvd_zero _
  have aux (i j : Fin (m+n)) (hi : i.val+1=m+n) (hj : sylvester F (derivative F) m n i j ≠ 0) :
      slope (a+c) (b+d) (e+f) i.val ≤ offsets a b e c d f m n j := by
    rw [sylvester,Matrix.of_apply] at hj
    unfold offsets slope
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left] at hj ⊢
      split at hj
      next h => have := h.2;omega
      contradiction
    | right j =>
      rw [Fin.addCases_right] at hj ⊢
      split at hj
      next h => have := h.2;omega
      contradiction
  have hw : w t = 0 := by
    have hr : r t ≤ l t := aux _ _ ht hn
    unfold w
    omega
  have h₁ : localX α ^ (∑ j ∈ univ.erase t,w j) ∣ ∏ j ∈ univ.erase t,M j :=
    power_product _ _ _ _ (fun j => roof_entry hf hg (σ j) j)
  have he' : (∑ j ∈ univ.erase t,w j) = ∑ j,w j := by
    rw [←add_sum_erase univ w (mem_univ t),hw,zero_add]
  rw [he'] at h₁
  apply dvd_mul_of_dvd_right
  change _ ∣ ∏ j,M j
  rw [←prod_erase_mul _ _ (mem_univ t)]
  exact mul_dvd_mul ((pow_dvd_pow _ (by omega : (2*(a*c) + b*d + 3*(e*f) + 5)/6 ≤ ∑ j,w j)).trans h₁)
    (fringe F hm (σ t) t ht 0 0).1

end Pine71.Spire.Third
end
end UnitThirdPrice

section UnitThirdCost
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire.Third
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)


def lateAt (α β : k) (F : Curve k) := pitch 3 α β F - pitch 2 α β F
def counts (α β : k) (F G : Curve k) :=
  plainAt α β F * plainAt α β G + extraAt α β F * extraAt α β G + lateAt α β F * lateAt α β G
def loops (α β : k) (F : Curve k) :=
  plainAt α β F * (plainAt α β F - 1) + extraAt α β F * extraAt α β F + lateAt α β F * lateAt α β F

theorem pitch_sum (hf : F ≠ 0) (α β : k) :
    plainAt α β F + extraAt α β F + lateAt α β F = pitch 3 α β F := by
  rw [pitch_add hf]
  unfold lateAt
  have := compare hf α β
  omega

theorem gap (ha : a ≤ b) (hb : b ≤ 2*a) (he : b ≤ e) (hf : e+a ≤ 2*b)
    (hc : c ≤ d) (hd : d ≤ 2*c) (hg : d ≤ f) (hh : f+c ≤ 2*d) :
    (2*(e*f) + (3*b-2*e)*(3*d-2*f) + 3*((2*a-b)*(2*c-d)) + 5)/6 =
      a*c + (b-a)*(d-c) + (e-b)*(f-d) := by
  have hx : 2*e ≤ 3*b := by omega
  have hy : 2*f ≤ 3*d := by omega
  have ht : 2*(e*f) + (3*b-2*e)*(3*d-2*f) + 3*((2*a-b)*(2*c-d)) =
      6*(a*c + (b-a)*(d-c) + (e-b)*(f-d)) := by
    zify [ha,hb,hc,hd,he,hg,hx,hy]
    ring
  omega

theorem loop_gap (ha : a ≤ b) (hb : b ≤ 2*a) (he : b ≤ e) (hf : e+a ≤ 2*b) :
    (2*(e*(e-1)) + (3*b-2*e)*(3*b-2*e-1) + 3*((2*a-b)*(2*a-b-1)) + 5)/6 =
      a*(a-1) + (b-a)*(b-a) + (e-b)*(e-b) := by
  have hh (n : ℕ) : n*(n-1)+n=n*n := by cases n with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel];ring
  have h := gap ha hb he hf ha hb he hf
  have h₁ := hh a
  have h₂ := hh e
  have h₃ := hh (3*b-2*e)
  have h₄ := hh (2*a-b)
  omega

theorem counts_dvd (hf : F ≠ 0) (hg : G ≠ 0) (hp : F.IsPrimitive) (hq : G.IsPrimitive)
    (α β : k) :
    localX α ^ counts α β F G ∣ resultant F G F.natDegree G.natDegree := by
  have h₁ := top hf hp α β
  have h₂ := top hg hq α β
  obtain ⟨hl,hu⟩ := pitch_compare hf α β
  obtain ⟨hl',hu'⟩ := pitch_compare hg α β
  obtain ⟨hc,hd⟩ := compare hf α β
  obtain ⟨hc',hd'⟩ := compare hg α β
  rw [←result_shift F le_rfl (C β),counts,plainAt,plainAt,extraAt,extraAt,lateAt,lateAt,
     ←gap hl hu hc hd hl' hu' hc' hd']
  exact roof_price (roof_site hf α β) (roof_site hg α β) h₁ (by omega) (by omega) h₂ (by omega) (by omega)

theorem loops_fringe (hf : F ≠ 0) (hp : F.IsPrimitive) (hn : F.natDegree=n+1) (α β : k) :
    localX α ^ loops α β F * F.coeff F.natDegree ∣ resultant F (derivative F) F.natDegree n := by
  have hh : (derivative F).natDegree ≤ n :=
    (natDegree_derivative_le _).trans (by omega)
  have h₁ := top hf hp α β
  obtain ⟨hl,hu⟩ := pitch_compare hf α β
  obtain ⟨hc,hd⟩ := compare hf α β
  rw [←result_shift F hh (C β),taylor_derivative,loops,plainAt,extraAt,lateAt,←loop_gap hl hu hc hd]
  have ht : (Polynomial.taylor (C β) F).coeff F.natDegree = F.coeff F.natDegree := by
    simpa only [leadingCoeff,natDegree_taylor] using leadingCoeff_taylor (C β) F
  conv => lhs;rhs;rw [←ht]
  exact final_factor (roof_site hf α β) (roof_deriv (roof_site hf α β)) h₁
    (by omega) (by omega) (by omega) (by omega) (by omega) hn

variable {ι : Type} {pin msg : ι → k} {J : Finset ι}

theorem branch_bound (d : ℕ) (hf : F ≠ 0) (hp : F.IsPrimitive) (hm : 0 < F.natDegree)
    (hi : Function.Injective pin)
    (hne : resultant F (derivative F) F.natDegree (F.natDegree-1) ≠ 0) :
    ∑ i ∈ J,loops (pin i) (msg i) F ≤
      d*F.natDegree*(F.natDegree-1) + 2*(F.natDegree-1)*excess d F := by
  have he : F.natDegree=F.natDegree-1+1 := by omega
  have hd := final_degree he (ridge_split d hf).le (ridge_derivative d hf hm) hne
  obtain ⟨P,hP⟩ := (dvd_mul_left ..).trans (loops_fringe hf hp he 0 0)
  rw [hP] at hne hd
  have hc := left_ne_zero_of_mul hne
  have hn := right_ne_zero_of_mul hne
  rw [natDegree_mul hc hn] at hd
  have hdiv (i) (h : i ∈ J) : localX (pin i) ^ loops (pin i) (msg i) F ∣ P := by
    have hh := loops_fringe hf hp he (pin i) (msg i)
    rw [hP,mul_comm _ (F.coeff _),mul_dvd_mul_iff_left hc] at hh
    exact hh
  have hr := roots_bound hi hn hdiv
  have hh : F.natDegree*excess d F=(F.natDegree-1)*excess d F+excess d F := by
    have := congrArg (fun a => a * excess d F) he
    simpa only [add_mul,one_mul] using this
  linarith only [hd,hh,hr]

theorem pair_bound (d : ℕ) (hf : F ≠ 0) (hg : G ≠ 0) (hp : F.IsPrimitive) (hq : G.IsPrimitive)
    (hi : Function.Injective pin) (hn : resultant F G F.natDegree G.natDegree ≠ 0) :
    ∑ i ∈ J,counts (pin i) (msg i) F G ≤
      d*F.natDegree*G.natDegree + G.natDegree*excess d F + F.natDegree*excess d G := by
  have hd := degree_price (show ridge d F ≤ ridge d F from le_rfl)
    (show ridge d G ≤ ridge d G from le_rfl) hn
  rw [ridge_split d hf,ridge_split d hg] at hd
  refine (roots_bound hi hn (fun i _ => counts_dvd hf hg hp hq _ _)).trans ?_
  linarith only [hd]

end Pine71.Spire.Third
end
end UnitThirdCost

section UnitSpirePure
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

abbrev castK (k : Type) [Field k] := algebraMap (Polynomial k) (FractionRing (Polynomial k))

theorem cast_inj (k : Type) [Field k] : Function.Injective (castK k) :=
  IsFractionRing.injective _ _

def lifted (F : Curve k) := F.map (castK k)

structure Clean (F : Curve k) : Prop where
  prim : F.IsPrimitive
  sep : (lifted F).Separable

def Apart (F G : Curve k) : Prop := IsCoprime (lifted F) (lifted G)

theorem Clean.ne (hf : Clean F) : F ≠ 0 :=
  (Polynomial.map_ne_zero_iff (cast_inj _)).mp hf.sep.ne_zero

theorem clean_one : Clean (1 : Curve k) := by
  refine ⟨isPrimitive_one,?_⟩
  simpa only [lifted,Polynomial.map_one] using (separable_one (R:=FractionRing (Polynomial k)))

theorem lift_mul (F G : Curve k) : lifted (F*G) = lifted F * lifted G := Polynomial.map_mul ..

theorem Clean.mul (hf : Clean F) (hg : Clean G) (hh : Apart F G) : Clean (F*G) :=
  ⟨hf.prim.mul hg.prim,by rw [lift_mul];exact hf.sep.mul hg.sep hh⟩

theorem apart_of_irred (hf : Irreducible F) (hp : F.IsPrimitive) (hn : ¬ F ∣ G) :
    Apart F G := by
  have he : Irreducible (lifted F) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  exact he.coprime_iff_not_dvd.mpr fun h => hn
    ((hp.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Polynomial k))).mpr h)

theorem clean_of_irred [CharP k 2130706433] (hf : Irreducible F) (hp : F.IsPrimitive)
    (hu : F.natDegree < 2130706433) (hl : 0 < F.natDegree) : Clean F := by
  have he : Irreducible (lifted F) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  refine ⟨hp,(separable_iff_derivative_ne_zero he).mpr ?_⟩
  rw [lifted,derivative_map,Polynomial.map_ne_zero_iff (cast_inj _)]
  have hc : (F.natDegree : k) ≠ 0 := fun h =>
    (not_lt_of_ge (Nat.le_of_dvd hl ((CharP.cast_eq_zero_iff k 2130706433 _).mp h))) hu
  have hc' : (F.natDegree : Polynomial k) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero_iff (C (R:=k)) C_injective).mpr hc
  intro hn
  have hs := coeff_derivative F (F.natDegree-1)
  rw [hn,coeff_zero,←Nat.cast_one (R:=Polynomial k),←Nat.cast_add,Nat.sub_add_cancel hl] at hs
  exact (mul_ne_zero (show F.coeff F.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero)
    hc') hs.symm

theorem res_ne (hf : F ≠ 0) (hg : G.natDegree ≤ n) (ha : Apart F G) :
    resultant F G F.natDegree n ≠ 0 := by
  have hm := Polynomial.natDegree_map_eq_of_injective (cast_inj k)
  have he := Pool.resultant_long ((Polynomial.map_ne_zero_iff (cast_inj k)).mpr hf)
    (show (G.map (castK k)).natDegree ≤ n by rwa [hm]) ha
  rw [hm,Polynomial.resultant_map_map] at he
  exact fun h => he (by rw [h,map_zero])

theorem Clean.res (hf : Clean F) :
    resultant F (derivative F) F.natDegree (F.natDegree-1) ≠ 0 := by
  refine res_ne hf.ne (natDegree_derivative_le _) ?_
  have h := (separable_def _).mp hf.sep
  rw [lifted,derivative_map] at h
  exact h

end Pine71.Spire
end
end UnitSpirePure

section UnitSpireLayers
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

open UniqueFactorizationMonoid

theorem clean_prod (S : Finset (Curve k)) (hf : ∀ F ∈ S,Clean F)
    (hp : ∀ F ∈ S,∀ G ∈ S,F≠G → Apart F G) : Clean (∏ F ∈ S,F) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty];exact clean_one
  | insert F S hF ih =>
    rw [prod_insert hF]
    have hs : S ⊆ insert F S := subset_insert ..
    refine (hf _ (mem_insert_self ..)).mul (ih (fun _ hx => hf _ (hs hx))
      (fun _ hx _ hy => hp _ (hs hx) _ (hs hy))) ?_
    unfold Apart lifted
    rw [Polynomial.map_prod]
    refine IsCoprime.prod_right fun G hG => hp _ (mem_insert_self ..) G (hs hG) ?_
    exact fun h => hF (h.symm ▸ hG)

structure LayersOf (F : Curve k) where
  base : Polynomial k
  terms : ℕ → Curve k
  degrees : Finset ℕ
  decomp : F = C base * ∏ i ∈ degrees,terms i ^ i
  nonzero : base ≠ 0
  positive : ∀ i ∈ degrees,0 < i
  members : ∀ i ∈ degrees,Clean (terms i)
  large : ∀ i ∈ degrees,0<(terms i).natDegree
  disjoint : ∀ i ∈ degrees,∀ j ∈ degrees,i≠j → Apart (terms i) (terms j)

theorem prim_pos (hf : Irreducible F) (hp : F.IsPrimitive) : 0 < F.natDegree := by
  by_contra! h
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have hc := isPrimitive_iff_isUnit_of_C_dvd.mp hp (F.coeff 0) (dvd_of_eq he.symm)
  exact hf.not_isUnit (Polynomial.isUnit_iff.mpr ⟨_,hc,he.symm⟩)

theorem layers_exist [CharP k 2130706433] (hf : F ≠ 0) (hu : F.natDegree < 2130706433) :
    Nonempty (LayersOf F) := by
  let M := normalizedFactors F.primPart
  let S := M.toFinset
  let l := fun x => Multiset.count x M
  let T := S.image l
  let E := fun i => S.filter fun x => l x = i
  let P := fun i => ∏ x ∈ E i,x
  have h₀ (x) (hx : x∈S) : x ∈ normalizedFactors F.primPart :=
    Multiset.mem_toFinset.mp hx
  have hr (x) (hx : x∈S) := irreducible_of_normalized_factor x (h₀ x hx)
  have hd (x) (hx : x∈S) := dvd_of_mem_normalizedFactors (h₀ x hx)
  have hp (x) (hx : x∈S) := isPrimitive_of_dvd F.isPrimitive_primPart (hd x hx)
  have ha (x) (hx : x∈S) (y) (hy : y∈S) (hne : x≠y) : Apart x y :=
    apart_of_irred (hr x hx) (hp x hx) fun hd =>
      hne (normalizedFactors_eq_of_dvd _ _ (h₀ x hx) _ (h₀ y hy) hd)
  have hc (x) (hx : x∈S) : Clean x := by
    refine clean_of_irred (hr x hx) (hp x hx) ?_ (prim_pos (hr x hx) (hp x hx))
    exact (natDegree_le_of_dvd ((hd x hx).trans F.primPart_dvd) hf).trans_lt hu
  have he : M.prod = ∏ i ∈ T,P i ^ i := by
    rw [Finset.prod_multiset_count,
      ←Finset.prod_fiberwise_of_maps_to (s:=S) (t:=T) (g:=l)
        (fun i hi => mem_image_of_mem l hi) (fun x => x ^ l x)]
    refine prod_congr rfl fun i _ => ?_
    unfold P
    rw [←Finset.prod_pow]
    exact prod_congr rfl fun x hx => congrArg (fun n => x^n) (mem_filter.mp hx).2
  obtain ⟨u,hu⟩ := prod_normalizedFactors (F.primPart_ne_zero)
  obtain ⟨r,_,he'⟩ := Polynomial.isUnit_iff.mp u.isUnit
  change M.prod * u.val = F.primPart at hu
  have eq : F = C (F.content*r)*∏ i ∈ T,P i ^ i := by
    calc F = C F.content*F.primPart := F.eq_C_content_mul_primPart
         _ = _ := by rw [←hu,←he',he,map_mul];ring
  have hb : F.content*r ≠ 0 := by intro h;rw [h,map_zero,zero_mul] at eq;contradiction
  have hS (i) : E i ⊆ S := filter_subset ..
  refine ⟨⟨F.content*r,P,T,eq,hb,?_,?_,?_,?_⟩⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact Multiset.count_pos.mpr (h₀ _ hx)
  · intro i _
    exact clean_prod (E i) (fun _ hx => hc _ (hS i hx))
      (fun _ hx _ hy => ha _ (hS i hx) _ (hS i hy))
  · intro i hi
    obtain ⟨x,hx,hxi⟩ := mem_image.mp hi
    have hm : x ∈ E i := mem_filter.mpr ⟨hx,hxi⟩
    unfold P
    rw [natDegree_prod _ _ (fun y hy => (hc y (hS i hy)).ne)]
    exact (prim_pos (hr x hx) (hp x hx)).trans_le
      (single_le_sum (f:=fun a : Curve k => a.natDegree) (fun _ _ => Nat.zero_le _) hm)
  · intro i _ j _ hij
    unfold Apart lifted P
    rw [Polynomial.map_prod,Polynomial.map_prod]
    refine IsCoprime.prod_left fun x hx => IsCoprime.prod_right fun y hy =>
      ha _ (hS i hx) _ (hS j hy) ?_
    intro h
    subst y
    exact hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

end Pine71.Spire
end
end UnitSpireLayers

section UnitSpireTally
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

variable {v₀ : Polynomial k}

theorem ridge_const (d : ℕ) (v₀ : Polynomial k) :
    ridge d (C v₀) = v₀.natDegree := by
  rw [ridge,frame,C_comp,swap_C,natDegree_map]

theorem pitch_const (hw : 0<w) (α β : k) (hv : v₀ ≠ 0) :
    pitch w α β (C v₀) ≤ v₀.rootMultiplicity α*w := by
  by_contra! h
  have hf : C v₀ ≠ (0 : Curve k) := (map_ne_zero_iff _ C_injective).mpr hv
  have ht := pitch_dvd hw hf le_rfl (α:=α) (β:=β)
    (j:=0) (m:=v₀.rootMultiplicity α+1) (fun i hi => by
      simpa using lt_of_le_of_lt (Nat.mul_le_mul_right w (Nat.le_of_lt_succ hi)) h)
  rw [localCoeff,taylor_C,coeff_C_zero,localX,←le_rootMultiplicity_iff hv] at ht
  omega

theorem prod_cost (g : Curve k → ℕ)
    (hg : ∀ {P Q : Curve k}, P≠0 → Q≠0 → g (P*Q) = g P + g Q)
    (S : Finset ℕ) (f : ℕ → Curve k) (hf : ∀ i ∈ S,f i≠0) :
    g (∏ i ∈ S,f i ^ i) = ∑ i ∈ S,i*g (f i) := by
  have h₀ : g 1 = 0 := by
    have := hg one_ne_zero one_ne_zero
    rw [one_mul] at this
    omega
  have h₁ (x : Curve k) (hx : x≠0) (n : ℕ) : g (x^n) = n*g x := by
    induction n with
    | zero => rw [pow_zero,h₀,zero_mul]
    | succ n ih => rw [pow_succ,hg (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,h₀]
  | insert i S hi ih =>
    have hh : ∀ j ∈ S,f j ≠ 0 := fun j hj => hf j (mem_insert_of_mem hj)
    have he := hf _ (mem_insert_self ..)
    rw [prod_insert hi,sum_insert hi,hg (pow_ne_zero _ he)
      (prod_ne_zero_iff.mpr (fun j hj => pow_ne_zero _ (hh j hj))),h₁ _ he,ih hh]

namespace LayersOf
variable (L : LayersOf F)

theorem tally (g : Curve k → ℕ)
    (hg : ∀ {P Q : Curve k}, P≠0 → Q≠0 → g (P*Q) = g P + g Q) :
    g F = g (C L.base) + ∑ i ∈ L.degrees,i*g (L.terms i) := by
  have hn : C L.base ≠ (0 : Curve k) := (map_ne_zero_iff _ C_injective).mpr L.nonzero
  conv => lhs;rw [L.decomp]
  rw [hg hn (prod_ne_zero_iff.mpr (fun i hi => pow_ne_zero _ (L.members _ hi).ne)),
    prod_cost g hg _ _ (fun i hi => (L.members _ hi).ne)]

theorem sizes : F.natDegree = ∑ i ∈ L.degrees,i*(L.terms i).natDegree := by
  simpa only [natDegree_C,zero_add] using L.tally natDegree (fun h g => natDegree_mul h g)

theorem allowance (d : ℕ) (hf : F ≠ 0) :
    excess d F = L.base.natDegree + ∑ i ∈ L.degrees,i*excess d (L.terms i) := by
  have ht := L.tally (ridge d) (fun h g => ridge_mul d h g)
  rw [ridge_const,ridge_split d hf,L.sizes,mul_sum] at ht
  have he : (∑ i ∈ L.degrees,i*ridge d (L.terms i)) =
      (∑ i ∈ L.degrees,d*(i*(L.terms i).natDegree)) +
      ∑ i ∈ L.degrees,i*excess d (L.terms i) := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [ridge_split d (L.members i hi).ne]
    ring
  omega

theorem local_bound (hw : 0<w) (α β : k) :
    pitch w α β F ≤ L.base.rootMultiplicity α*w +
      ∑ i ∈ L.degrees,i*pitch w α β (L.terms i) := by
  exact (L.tally (pitch w α β) (fun h g => pitch_mul hw α β h g)).le.trans
    (Nat.add_le_add_right (pitch_const hw _ _ L.nonzero) _)

end LayersOf
end Pine71.Spire
end
end UnitSpireTally

section UnitSpireSource
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact Raw
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Curve k} {H : Form k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
theorem source [CharP k 2130706433] (d : ℕ) {j₀ : Slot}
    (hu : Raw.index H ≤ j₀.load) (hp : Peak j₀) (hn : pencil H j₀ ≠ 0)
    (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) H) :
    ∃ F : Curve k,F ≠ 0 ∧ F.natDegree + j₀.size ≤ H.totalDegree ∧
      excess d F + d*(F.natDegree+j₀.size) ≤ altitude d H ∧
      ∀ i,μ i ≤ pitch 1 (pin i) (msg i) F + j₀.size ∧ μ i ≤ pitch 2 (pin i) (msg i) F := by
  let G := pencil H j₀
  have he : G.natDegree+j₀.size ≤ H.totalDegree := by
    have hc : G.coeff G.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
    rw [show G=pencil H j₀ from rfl,pencil_read] at hc
    have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
    have hl := triplet_degree (recorded j₀ G.natDegree)
    rw [record_triplet,record_zero] at hl
    exact (Nat.add_comm ..).trans_le (hl.le.trans hd)
  have hg : G ≠ 0 := hn
  refine ⟨G,hg,he,?_,fun i => peak_valuations hu (ht i) hp hn⟩
  rw [mul_add,add_comm (excess ..),Nat.add_right_comm,←ridge_split d hg]
  exact ridge_pencil H d j₀ hn

end Pine71.Spire
end
end UnitSpireSource

section UnitThirdSource
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire.Third
open Polynomial Polynomial.Bivariate Finset
open Contact Raw
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Curve k} {H : Form k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}

theorem three_at [CharP k 2130706433] {j₀ : Slot}
    (hu : Raw.index H ≤ j₀.load) (hf : lineX α ^ m ∣ tube α β H)
    (hc : Ceiling H j₀.load j₀.size) (hp : Broad j₀) (hn : pencil H j₀ ≠ 0) :
    m ≤ pitch 1 α β (pencil H j₀) + j₀.size ∧
    m ≤ pitch 2 α β (pencil H j₀) + adjTwo j₀.size ∧
    m ≤ pitch 3 α β (pencil H j₀) + adjThree j₀.size := by
  refine ⟨?_,?_,?_⟩ <;> rw [←Nat.sub_le_iff_le_add] <;>
    refine (pitch_iff (by decide) hn).mpr fun i j h => ?_
  · have he := plain hu hf j
    rw [localX,X_sub_C_pow_dvd_iff,←taylor_apply,X_pow_dvd_iff] at he
    exact he i (by omega)
  · have he := high hc hu hf hp j i (Or.inl (by omega))
    rw [localX,X_sub_C_pow_dvd_iff,←taylor_apply,X_pow_dvd_iff] at he
    exact he i (by omega)
  have he := high hc hu hf hp j i (Or.inr (by omega))
  rw [localX,X_sub_C_pow_dvd_iff,←taylor_apply,X_pow_dvd_iff] at he
  exact he i (by omega)

theorem source [CharP k 2130706433] (d : ℕ) {j₀ : Slot}
    (hu : Raw.index H ≤ j₀.load) (hc : Ceiling H j₀.load j₀.size) (hp : Broad j₀) (hn : pencil H j₀ ≠ 0)
    (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) H) :
    ∃ F : Curve k,F ≠ 0 ∧ F.natDegree + j₀.size ≤ H.totalDegree ∧
      excess d F + d*(F.natDegree+j₀.size) ≤ altitude d H ∧
      ∀ i,μ i ≤ pitch 1 (pin i) (msg i) F + j₀.size ∧ 
        μ i ≤ pitch 2 (pin i) (msg i) F + adjTwo j₀.size ∧
        μ i ≤ pitch 3 (pin i) (msg i) F + adjThree j₀.size := by
  let G := pencil H j₀
  have he : G.natDegree+j₀.size ≤ H.totalDegree := by
    have hc : G.coeff G.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
    rw [show G=pencil H j₀ from rfl,pencil_read] at hc
    have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
    have hl := triplet_degree (recorded j₀ G.natDegree)
    rw [record_triplet,record_zero] at hl
    exact (Nat.add_comm ..).trans_le (hl.le.trans hd)
  have hg : G ≠ 0 := hn
  refine ⟨G,hg,he,?_,fun i => three_at hu (ht i) hc hp hn⟩
  rw [mul_add,add_comm (excess ..),Nat.add_right_comm,←ridge_split d hg]
  exact ridge_pencil H d j₀ hn

end Pine71.Spire.Third
end
end UnitThirdSource

section UnitSpireCap
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def Cap (d l u : ℕ) (F : Form k) := Height d l F ∧ Raw.index F ≤ u

namespace Cap

theorem mono (hf : Cap d l u F) (hl : l ≤ m) (hu : u ≤ v) : Cap d m v F :=
  ⟨altitude_iff.mp ((altitude_iff.mpr hf.1).trans hl),hf.2.trans hu⟩

theorem zero (d l u : ℕ) : Cap d l u (0 : Form k) := by
  simp [Cap,Height,Raw.index,weightedTotalDegree]

theorem const (d : ℕ) (M : Polynomial k) : Cap d M.natDegree 0 (cc M) := by
  constructor
  · intro x hx
    have := Finset.mem_singleton.mp (support_C_subset hx)
    subst x
    simp
  unfold Raw.index weightedTotalDegree
  apply Finset.sup_le
  intro x hx
  have := Finset.mem_singleton.mp (support_C_subset hx)
  subst x
  simp

theorem var (d : ℕ) (i : Coord) : Cap d d i.val (xx i : Form k) := by
  constructor
  · intro x hx
    rw [support_X,Finset.mem_singleton] at hx
    subst x
    simp
  unfold Raw.index weightedTotalDegree
  rw [support_X,Finset.sup_singleton,Finsupp.weight_single,one_smul]

theorem add (hf : Cap d l u F) (hg : Cap d l u G) : Cap d l u (F+G) := by
  constructor
  · intro x hx
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    by_cases h : x∈F.support
    · by_cases h' : x∈G.support
      · have hG := hg.1 _ h'
        have ht := Polynomial.natDegree_add_le (F.coeff x) (G.coeff x)
        have hs := hf.1 _ h
        refine (Nat.add_le_add_right ht _).trans ?_
        rw [←max_add_add_right]
        exact max_le hs hG
      simp only [MvPolynomial.mem_support_iff,not_not] at h'
      rw [h',add_zero]
      exact hf.1 _ h
    have hs := (mem_union.mp (support_add hx)).resolve_left h
    simp only [MvPolynomial.mem_support_iff,not_not] at h
    rw [h,zero_add]
    exact hg.1 _ hs
  unfold Raw.index weightedTotalDegree
  refine Finset.sup_le fun x hx => ?_
  rcases mem_union.mp (support_add hx) with ha|ha
  · exact (Finset.le_sup (f:=ord) ha).trans hf.2
  exact (Finset.le_sup (f:=ord) ha).trans hg.2

theorem mul (hf : Cap d l u F) (hg : Cap d m v G) : Cap d (l+m) (u+v) (F*G) := by
  by_cases h : F=0
  · rw [h,zero_mul];exact zero ..
  by_cases g : G=0
  · rw [g,mul_zero];exact zero ..
  constructor
  · apply altitude_iff.mp
    rw [altitude_mul h g]
    exact Nat.add_le_add (altitude_iff.mpr hf.1) (altitude_iff.mpr hg.1)
  unfold Raw.index weightedTotalDegree
  refine Finset.sup_le fun x hx => ?_
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul F G hx)
  rw [map_add]
  exact Nat.add_le_add ((Finset.le_sup (f:=ord) ha).trans hf.2)
    ((Finset.le_sup (f:=ord) hb).trans hg.2)

theorem power (hf : Cap d l u F) (n : ℕ) : Cap d (n*l) (n*u) (F^n) := by
  induction n with
  | zero => simpa using const d (1:Polynomial k)
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul]
    exact ih.mul hf

theorem sum {ι : Type} (S : Finset ι) (g : ι → Form k)
    (h : ∀ i ∈ S,Cap d l u (g i)) : Cap d l u (∑ i ∈ S,g i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact zero ..
  | insert x S hx ih =>
    rw [sum_insert hx]
    exact (h x (mem_insert_self ..)).add (ih (fun _ hi => h _ (mem_insert_of_mem hi)))

end Cap
end Pine71.Spire
end
end UnitSpireCap
end PackP16Arc026

section PackP16Arc027
set_option linter.all false
set_option Elab.async false

section UnitArc027
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterGaugeTranslate71 -/
section
/-! The gain over the coefficient minimum at a translated label lies in the degree interval. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem taylor_ne (z : Φ) (hf : f≠0) : taylor z f ≠0 := by simpa using hf

theorem translate_plain (hz : Holds v z 0) (hf : f≠0) : score v 0 f≤score v 0 (taylor z f) := by
  refine le_score (taylor_ne z hf) fun i => ?_
  rw [zero_mul,sub_zero,taylor_coeff,eval_eq_sum_range]
  refine Holds.sum fun j _ => ?_
  rw [hasseDeriv_coeff]
  exact (((Holds.nat v _).mul (v.plain f _)).mul (hz.pow _)).mono (by simp)

theorem translated (hz : Holds v z 0) (hf : f≠0) : score v 0 (taylor z f)=score v 0 f := by
  apply le_antisymm _ (translate_plain hz hf)
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero] using
    translate_plain hz.neg (taylor_ne z hf)

def gain (v : Scale Φ) (μ : ℚ) (z : Φ) (f : Polynomial Φ) :=
  score v μ (taylor z f)-score v 0 f

theorem gain_nonneg (hz : Holds v z 0) (hm : 0≤μ) (hf : f≠0) : 0≤gain v μ z f := by
  rw [gain,sub_nonneg,←translated hz hf]
  exact v.low hm (taylor_ne z hf)

theorem gain_le (hz : Holds v z 0) (hm : 0≤μ) (hf : f≠0) : gain v μ z f≤μ*f.natDegree := by
  have h := v.high hm (taylor_ne z hf)
  rw [natDegree_taylor,translated hz hf] at h
  exact sub_le_iff_le_add'.mpr h

theorem gain_mul (v : Scale Φ) (μ : ℚ) (z : Φ) (hf : f≠0) (hg : g≠0) :
    gain v μ z (f*g)=gain v μ z f+gain v μ z g := by
  unfold gain
  rw [taylor_mul,v.product μ (taylor_ne z hf) (taylor_ne z hg),v.product 0 hf hg]
  ring

theorem score_const (v : Scale Φ) (μ : ℚ) (hx : x≠0) : score v μ (C x)=v.val x := by
  have hn : C x≠0 := C_ne_zero.mpr hx
  obtain ⟨i,hi,he,_⟩ := v.first μ hn
  have hi₀ : i=0 := Nat.eq_zero_of_le_zero ((le_natDegree_of_ne_zero hi).trans_eq (natDegree_C _))
  simpa [hi₀] using he.symm

theorem gain_const (v : Scale Φ) (μ : ℚ) (z : Φ) (hx : x≠0) : gain v μ z (C x)=0 := by
  rw [gain,taylor_C,score_const v _ hx,score_const v _ hx,sub_self]

end Pine71.Gauge
end
end

/- AsterGaugeLog71 -/
section
/-! The ordinary and weighted Gauss orders decompose over the monic factors. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem log_sum (L : Polynomial Φ→ℚ) (hm : ∀ f g,f≠0 → g≠0 → L (f*g)=L f+L g)
    (hh : h≠0) :
    L h=L (C h.leadingCoeff)+∑ f∈parts h,(copies h f:ℚ)*L f := by
  have hu : L 1=0 := by
    have he := hm 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at he
    linarith
  have hf (f) (h₁ : f ∈ parts h) : f≠0 := (good hh h₁).1.ne_zero
  have hp (f : Polynomial Φ) (hn : f≠0) (i : ℕ) : L (f^i)=i*L f := by
    induction i with
    | zero => simp [hu]
    | succ i ih =>
      rw [pow_succ,hm _ _ (pow_ne_zero _ hn) hn,ih,Nat.cast_succ,add_mul,one_mul]
  have hm' (s : Finset (Polynomial Φ)) (hs : s⊆parts h) :
      (∏ f∈s,f^copies h f)≠0 := prod_ne_zero_iff.mpr fun f h₁ => pow_ne_zero _ (hf _ (hs h₁))
  have ha (s : Finset (Polynomial Φ)) (hs : s⊆parts h) :
      L (∏ f∈s,f^copies h f)=∑ f∈s,(copies h f:ℚ)*L f := by
    induction s using Finset.induction_on with
    | empty => simp [hu]
    | @insert f I hi ih =>
      have hn := hf f (hs (mem_insert_self ..))
      have hs' := (insert_subset_iff.mp hs).2
      rw [prod_insert hi,sum_insert hi,hm _ _ (pow_ne_zero _ hn) (hm' I hs'),ih hs',hp f hn]
  conv => lhs;rw [←rebuild h]
  rw [hm _ _ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh)) (hm' _ le_rfl),ha _ le_rfl]

theorem score_sum (v : Scale Φ) (hh : h≠0) :
    score v 0 h=v.val h.leadingCoeff+∑ f∈parts h,(copies h f:ℚ)*score v 0 f := by
  rw [log_sum (score v 0) (fun _ _ => v.product 0) hh,
    score_const v _ (leadingCoeff_ne_zero.mpr hh)]

theorem gain_sum (v : Scale Φ) (μ : ℚ) (z : Φ) (hh : h≠0) :
    gain v μ z h=∑ f∈parts h,(copies h f:ℚ)*gain v μ z f := by
  rw [log_sum (gain v μ z) (fun _ _ => gain_mul v μ z) hh,
    gain_const v _ _ (leadingCoeff_ne_zero.mpr hh),zero_add]

theorem monic_nonpos (v : Scale Φ) (hm : Monic f) : score v 0 f≤0 := by
  have hh := v.plain f f.natDegree
  rw [coeff_natDegree,hm.leadingCoeff] at hh
  exact (hh one_ne_zero).trans_eq v.one

end Pine71.Gauge
end
end

/- AsterGaugeRamp71 -/
section
/-! The discrete clipped ramp after a fractional displacement dominates its telescoping interpolation. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

def ramp (β : ℚ) (i : ℕ) := max 0 (β-i)
def stairs (β : ℚ) (n : ℕ) := ∑ i∈range n,ramp β i

theorem ramp_ge (β : ℚ) (i : ℕ) : 0 ≤ ramp β i := le_max_left _ _
theorem ramp_ge' (β : ℚ) (i : ℕ) : β-i ≤ ramp β i := le_max_right _ _

theorem ramp_zero (h : β≤n) : ramp β n=0 :=
  max_eq_left (sub_nonpos.mpr h)

theorem ramp_start (h : 0≤β) : ramp β 0=β := by simp [ramp,h]

theorem ramp_step (ha : 0≤α) (ha' : α≤1) (β : ℚ) (i : ℕ) :
    α*(ramp β i-ramp β (i+1)) ≤ ramp β i-ramp (β-α) i := by
  have h₁ := mul_le_mul_of_nonneg_left (ramp_ge' β i) (sub_nonneg.mpr ha')
  have h₂ := mul_le_mul_of_nonneg_left (ramp_ge' β (i+1)) ha
  rw [Nat.cast_add,Nat.cast_one] at h₂
  have h₃ : ramp (β-α) i ≤ (1-α)*ramp β i+α*ramp β (i+1) :=
    max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') (ramp_ge _ _))
      (mul_nonneg ha (ramp_ge _ _))) (by linarith only [h₁,h₂])
  linarith only [h₃]

theorem drop_stairs (ha : 0≤α) (ha' : α≤1) (hb : 0≤β) (hb' : β≤n) :
    α*β≤stairs β n-stairs (β-α) n := by
  have hx := sum_le_sum (s:=range n) (fun i _ => ramp_step ha ha' β i)
  rw [←mul_sum,sum_range_sub',ramp_start hb,ramp_zero hb',sub_zero,sum_sub_distrib] at hx
  exact hx

theorem stairs_mono (β : ℚ) (h : m≤n) : stairs β m≤stairs β n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => ramp_ge _ _)

theorem stairs_end (h : m≤n) : stairs m m=stairs m n := by
  apply sum_subset (range_mono h)
  intro i _ hi
  exact ramp_zero (by exact_mod_cast (not_lt.mp (mt mem_range.mpr hi)))

theorem stairs_split (hb : 0≤β) (m n : ℕ) :
    stairs (m+β) (m+n)=stairs m m+m*β+stairs β n := by
  have he (i : ℕ) (hi : i∈range m) : ramp (m+β) i=ramp m i+β := by
    have h : (i:ℚ)≤m := by exact_mod_cast (mem_range.mp hi).le
    rw [ramp,ramp,max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  have hh (i : ℕ) : ramp (m+β) (m+i)=ramp β i := by
    rw [ramp,ramp,Nat.cast_add,add_sub_add_left_eq_sub]
  rw [stairs,sum_range_add,sum_congr rfl he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  simp_rw [hh]
  rfl

end Pine71.Gauge
end
end

/- AsterGaugeRows71 -/
section
/-! Fractional ramp inequality and a valuation bound using a row and column potential. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem ramp_add (h : i≤j) (α β : ℚ) :
    ramp (α+β) j ≤ ramp α (j-i)+ramp β i := by
  refine max_le (add_nonneg (ramp_ge _ _) (ramp_ge _ _)) ?_
  have h₁ := ramp_ge' α (j-i)
  rw [Nat.cast_sub h] at h₁
  linarith only [h₁,ramp_ge' β i]

theorem stairs_gap (ha : 0≤α) (ha' : α≤m) (hb : 0≤β) (hb' : β≤n) :
    ∃ c : ℕ,c≤m ∧ α*β≤stairs (c+β) (m+n)-stairs c m-stairs (β-(α-c)) n := by
  let c := ⌊α⌋₊
  have hc : (c:ℚ)≤α := Nat.floor_le ha
  have hcm : c≤m := by exact_mod_cast hc.trans ha'
  have h₁ := drop_stairs (sub_nonneg.mpr hc) (show α-c≤1 by
    have h : α<(c:ℚ)+1 := Nat.lt_floor_add_one α
    linarith) hb hb'
  have h₂ := stairs_mono (c+β) (Nat.add_le_add_right hcm n)
  rw [stairs_split hb] at h₂
  refine ⟨c,hcm,?_⟩
  rw [←stairs_end hcm]
  linarith only [h₁,h₂]

theorem det_rows (M : Matrix (Fin m) (Fin m) Φ) (r c : Fin m → ℚ)
    (h : ∀ i j,Holds v (M i j) (r i+c j)) :
    Holds v M.det ((∑ i,r i)+∑ i,c i) := by
  rw [Matrix.det_apply']
  apply Holds.sum
  intro σ _
  have hp := Holds.prod (I:=univ) (b₀:=fun i => M (σ i) i) (b₁:=fun i => r (σ i)+c i)
    (fun i _ => h (σ i) i)
  rw [sum_add_distrib,Equiv.sum_comp σ r] at hp
  exact ((Holds.int v _).mul hp).mono (by simp)

theorem row_total (α μ : ℚ) (m : ℕ) :
    (∑ i:Fin m, μ*ramp α i)=μ*stairs α m := by
  rw [←mul_sum,stairs,←Fin.sum_univ_eq_sum_range]

theorem col_total (α μ γ : ℚ) (m : ℕ) :
    (∑ i:Fin m,(γ-μ*ramp α i))=m*γ-μ*stairs α m := by
  rw [sum_sub_distrib,row_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Pine71.Gauge
end
end

/- AsterGaugeSylvester71 -/
section
/-! Weighted resultant estimates follow directly from shifted columns for fractional label costs. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

structure Prices (v : Scale Φ) (μ : ℚ) (f : Polynomial Φ) (m : ℕ) (q₀ α : ℚ) : Prop where
  low : 0≤α
  high : α≤m
  plain : ∀ i,Holds v (f.coeff i) q₀
  tilt : ∀ i,Holds v (f.coeff i) (q₀+μ*α-μ*i)

theorem Prices.column (hf : Prices v μ f m q₀ α) (hμ : 0≤μ) (β : ℚ) (h : i≤j) :
    Holds v (f.coeff (j-i)) (μ*ramp (α+β) j+(q₀-μ*ramp β i)) := by
  have he := mul_le_mul_of_nonneg_left (ramp_add h α β) hμ
  rw [mul_add] at he
  by_cases hi : α≤((j-i:ℕ):ℚ)
  · rw [ramp_zero hi] at he
    exact (hf.plain _).mono (by linarith)
  rw [show ramp α (j-i)=α-((j-i:ℕ):ℚ) from max_eq_right (sub_nonneg.mpr (le_of_not_ge hi))] at he
  exact (hf.tilt _).mono (by linarith)

theorem resultant_price (hf : Prices v μ f m q₀ α) (hg : Prices v μ g n q₁ β)
    (hμ : 0≤μ) :
    Holds v (resultant f g m n) (n*q₀+m*q₁+μ*(α*β)) := by
  obtain ⟨c,_,hc⟩ := stairs_gap hf.low hf.high hg.low hg.high
  let R := fun i:Fin (m+n) => μ*ramp (c+β) i
  let D : Fin (m+n) → ℚ := fun j:Fin (m+n) => j.addCases
    (fun u:Fin m => q₁-μ*ramp c u) (fun u:Fin n => q₀-μ*ramp (β-(α-c)) u)
  have h (i j : Fin (m+n)) : Holds v (sylvester f g m n i j) (R i+D j) := by
    unfold sylvester R D
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj => rw [add_comm (c:ℚ) β];exact hg.column hμ c hj.1
      exact Holds.zero _ _
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        rw [show (c:ℚ)+β=α+(β-(α-c)) by ring]
        exact hf.column hμ _ hj.1
      exact Holds.zero _ _
  refine (det_rows _ R D h).mono ?_
  unfold R D
  rw [row_total,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,col_total]
  linarith only [mul_le_mul_of_nonneg_left hc hμ]

end Pine71.Gauge
end
end

/- AsterGaugePrices71 -/
section
/-! Prices after translation and after the derivative in the label variable. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

def lift (v : Scale Φ) (μ : ℚ) (z : Φ) (f : Polynomial Φ) :=
  gain v μ z f / μ

theorem gain_eq (hμ : 0<μ) (v : Scale Φ) (z : Φ) (f : Polynomial Φ) :
    μ*lift v μ z f=gain v μ z f := mul_div_cancel₀ _ hμ.ne'

theorem Prices.base (h : ∀ i,Holds v (f.coeff i) q₀) (hμ : 0≤μ) (m : ℕ) :
    Prices v μ f m q₀ 0 := by
  refine ⟨le_rfl,Nat.cast_nonneg _,h,fun i => (h i).mono ?_⟩
  rw [mul_zero,add_zero]
  exact sub_le_self _ (by positivity)

theorem price_shift (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) :
    Prices v μ (taylor z f) f.natDegree (score v 0 f) (lift v μ z f) := by
  refine ⟨div_nonneg (gain_nonneg hz hμ.le hf) hμ.le,?_,?_,?_⟩
  · rw [lift,div_le_iff₀' hμ]
    exact gain_le hz hμ.le hf
  · intro i
    rw [←translated hz hf]
    exact v.plain _ _
  intro i
  rw [gain_eq hμ,gain,add_sub_cancel]
  exact v.coeff _ _ _

theorem Prices.derivative_form (hf : Prices v μ f m q₀ α) (hμ : 0<μ) :
    Prices v μ (derivative f) m q₀ (max 0 (α-1)) := by
  have hh (i : ℕ) {γ : ℚ} (hi : Holds v (f.coeff (i+1)) γ) :
      Holds v ((derivative f).coeff i) γ := by
    rw [coeff_derivative,←Nat.cast_succ]
    exact (hi.mul (Holds.nat _ _)).mono (by simp)
  refine ⟨le_max_left _ _,max_le (Nat.cast_nonneg _) (by linarith only [hf.high]),
    fun i => hh _ (hf.plain _),fun i => ?_⟩
  rcases le_total 0 (α-1) with he|he
  · rw [max_eq_right he]
    apply (hh i (hf.tilt _)).mono
    push_cast
    linarith
  rw [max_eq_left he,mul_zero,add_zero]
  exact (hh i (hf.plain _)).mono (sub_le_self _ (by positivity))

end Pine71.Gauge
end
end

/- AsterGaugePulse71 -/
section
/-! Gain on the pair and derivative resultants after translating the label. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem lift_nonneg (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) : 0≤lift v μ z f :=
  (price_shift hz hμ hf).low

theorem lift_sum (v : Scale Φ) (μ : ℚ) (z : Φ) (hh : h≠0) :
    lift v μ z h=∑ f∈parts h,(copies h f:ℚ)*lift v μ z f := by
  unfold lift
  rw [gain_sum v μ z hh,sum_div]
  exact sum_congr rfl fun f _ => by rw [mul_div_assoc]

def price (v : Scale Φ) (μ : ℚ) (z : Φ) (f g : Polynomial Φ) :=
  g.natDegree*score v 0 f+f.natDegree*score v 0 g+
    μ*(lift v μ z f*lift v μ z g-(if g=f then lift v μ z f else 0))

theorem pulse_price (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) (hg : g≠0) :
    Holds v (pulse f g) (price v μ z f g) := by
  have h₁ := price_shift hz hμ hf
  have h₂ := price_shift hz hμ hg
  rw [pulse,←resultant_shift f (partner_degree f g) z,price,partner]
  by_cases he : f=g
  · subst g
    rw [ite_eq_left rfl,ite_eq_left rfl,taylor_derivative]
    refine (resultant_price h₁ (h₁.derivative_form hμ) hμ.le).mono ?_
    apply add_le_add_right
    rw [←mul_sub_one]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h₁.low) hμ.le
  rw [ite_eq_right he,ite_eq_right (Ne.symm he),sub_zero]
  exact resultant_price h₁ h₂ hμ.le

theorem simple_price (v : Scale Φ) (f g : Polynomial Φ) :
    Holds v (resultant f g) (g.natDegree*score v 0 f+f.natDegree*score v 0 g) := by
  simpa using resultant_price (Prices.base (v.plain f) (le_refl 0) f.natDegree)
    (Prices.base (v.plain g) (le_refl 0) g.natDegree) le_rfl

end Pine71.Gauge
end
end

/- AsterGaugePairSum71 -/
section
/-! The double sum is a square with just one diagonal correction at each factor. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

variable {ι : Type} {I : Finset ι} {b₀ : ι → Φ} {b₁ : ι → ℚ}

theorem rectangle (I : Finset ι) (a b : ι → ℚ) :
    (∑ i∈I, ∑ j∈I,a i*b j)=(∑ i∈I,a i)*(∑ j∈I,b j) := by
  simp_rw [←mul_sum]
  rw [sum_mul]

variable [DecidableEq ι]

theorem diagonal_tax (I : Finset ι) (a b : ι → ℚ) :
    (∑ i∈I, ∑ j∈I,(if j=i then a i*(a i*b i) else 0)) =
      ∑ i∈I,a i*(a i*b i) := by
  exact sum_congr rfl fun i hi => by rw [sum_ite_eq',ite_eq_left hi]

theorem pair_charge (I : Finset ι) (a b c d : ι → ℚ) (μ : ℚ) :
    (∑ i∈I,∑ j∈I, a i*a j*(d j*c i+d i*c j+μ*(b i*b j-(if j=i then b i else 0)))) =
      2*(∑ i∈I,a i*d i)*(∑ i∈I,a i*c i) +
        μ*((∑ i∈I,a i*b i)^2-∑ i∈I,a i*(a i*b i)) := by
  have he (i j : ι) :
      a i*a j*(d j*c i+d i*c j+μ*(b i*b j-(if j=i then b i else 0))) =
      (a i*c i)*(a j*d j)+(a i*d i)*(a j*c j)+
        μ*((a i*b i)*(a j*b j)-(if j=i then a i*(a i*b i) else 0)) := by
    by_cases hx : j=i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
      ring
    rw [ite_eq_right hx,ite_eq_right hx]
    ring
  simp_rw [he,sum_add_distrib,←mul_sum,sum_sub_distrib]
  rw [←sum_mul,←sum_mul,
    rectangle I (fun i => a i*b i) (fun j => a j*b j),diagonal_tax]
  ring

theorem units (h : Polynomial Φ) :
    (∑ f∈parts h,(copies h f:ℚ)*f.natDegree)=h.natDegree := by
  exact_mod_cast budget h

theorem total_price (v : Scale Φ) (μ : ℚ) (z : Φ) (hh : h≠0) :
    (∑ f∈parts h,∑ g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g) =
      2*h.natDegree*(score v 0 h-v.val h.leadingCoeff)+
        μ*((lift v μ z h)^2-∑ f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) := by
  simp only [Nat.cast_mul,price]
  rw [pair_charge (parts h) (fun f => (copies h f:ℚ)) (lift v μ z) (score v 0)
    (fun f => (f.natDegree:ℚ)) μ,units,←lift_sum _ _ _ hh,score_sum _ hh,add_sub_cancel_left]

end Pine71.Gauge
end
end

/- AsterGaugeRetain71 -/
section
/-! At a point free of high multiplicities the aggregate collision has the full target order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem total_nonpos (v : Scale Φ) (hh : h≠0) : score v 0 h-v.val h.leadingCoeff≤0 := by
  rw [score_sum v hh,add_sub_cancel_left]
  exact sum_nonpos fun _ hf =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (monic_nonpos v (good hh hf).2.1)

def free (v : Scale Φ) (μ : ℚ) (z : Φ) (h : Polynomial Φ) (a : ℕ) :=
  ∀ f∈parts h,0<lift v μ z f → copies h f≤a

theorem free.tax (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0) :
    (∑ f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) ≤ a*lift v μ z h := by
  rw [lift_sum _ _ _ hh,mul_sum]
  apply sum_le_sum
  intro f hf
  rw [mul_left_comm (a:ℚ)]
  have hv := lift_nonneg hz hμ (good hh hf).1.ne_zero
  rcases hv.eq_or_lt with he|he
  · simp [←he]
  have h₁ := ht f hf he
  gcongr

theorem baseline (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) :
    Holds v (collision h l) (2*l*score v 0 h+μ*((lift v μ z h)^2-a*lift v μ z h)) := by
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    exact (pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
  rw [total_price _ _ _ hh] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have h₁ := mul_le_mul_of_nonneg_left (ht.tax hz hμ hh) hμ.le
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  push_cast
  linarith only [h₁,h₂]

theorem supporting (hu : 0≤ω) (hμ : 0≤μ) (ha : 0≤α) (hτ : α≤τ) (hl : τ≤γ)
    (hs : μ*τ≤ω+μ*β) :
    μ*τ*(τ-α) ≤ 2*γ*ω+μ*(β^2-α*β) := by
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0≤2*τ-α by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (show 2*τ-α≤2*γ by linarith) hu
  have h₃ := mul_nonneg hμ (sq_nonneg (τ-β))
  linarith only [h₁,h₂,h₃]

theorem retained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) (hu : 0≤score v 0 h) (ha : (a:ℚ)≤τ) (hl' : τ≤l)
    (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*τ*(τ-a)) := by
  refine (baseline ht hz hμ hh hl).mono (supporting hu hμ.le (Nat.cast_nonneg _) ha hl' ?_)
  rw [gain_eq hμ,gain,add_sub_cancel]
  exact hs

end Pine71.Gauge
end
end

/- AsterGaugeSteady71 -/
section
/-! A derivation preserving the point and its order detects every positive label gain. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

def Steady (v : Scale Φ) (δ : Derivation ℤ Φ Φ) :=
  ∀ x q,Holds v x q → Holds v (δ x) q

theorem shift_fixed (hz : δ z=0) (f : Polynomial Φ) :
    taylor z (coeffDer δ f)=coeffDer δ (taylor z f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    induction n with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,coeffDer_C,taylor_C,taylor_C,coeffDer_C]
    | succ n ih =>
      have hX : coeffDer δ Polynomial.X=0 := by ext i;rw [coeffDer_coeff,coeff_X];split <;> simp
      rw [mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hX,mul_zero,zero_add,taylor_mul,ih,
        taylor_X,map_add _ Polynomial.X,hX,coeffDer_C,hz,map_zero,add_zero,mul_zero,zero_add]

theorem Prices.steady (hv : Steady v δ) (hf : Prices v μ f m q₀ α) :
    Prices v μ (coeffDer δ f) m q₀ α :=
  ⟨hf.low,hf.high,fun i => hv _ _ (hf.plain i),fun i => hv _ _ (hf.tilt i)⟩

theorem first_positive (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) (hp : 0<f.natDegree)
    (ha : 0<lift v μ z f) :
    Prices v 1 (taylor z f) f.natDegree (score v 0 f) 1 := by
  have hh := price_shift hz hμ hf
  refine ⟨zero_le_one,by exact_mod_cast hp,hh.plain,fun i => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · intro hv
    have h₁ := hh.tilt 0 hv
    rw [Nat.cast_zero,mul_zero,sub_zero] at h₁ ⊢
    obtain ⟨j,hj,he,_⟩ := v.first 0 hf
    simp only [zero_mul,add_zero] at he
    rw [←he] at h₁ ⊢
    rw [one_mul]
    exact Scale.jump ((lt_add_of_pos_right _ (mul_pos hμ ha)).trans_le h₁)
  refine (hh.plain i).mono ?_
  have h₁ : (1:ℚ)≤ i := by exact_mod_cast hi
  linarith

theorem paired (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hf : f≠0) (hp : 0<f.natDegree) (ha : 0<lift v μ z f) :
    Holds v (resultant f (coeffDer δ f) f.natDegree f.natDegree)
      (2*f.natDegree*score v 0 f+1) := by
  have h₁ := first_positive hz hμ hf hp ha
  rw [←resultant_shift f (show (coeffDer δ f).natDegree≤f.natDegree from turn_degree δ 1 _) z,
    shift_fixed hc]
  exact (resultant_price h₁ (h₁.steady hv) zero_le_one).mono (by linarith)

end Pine71.Gauge
end
end

/- AsterGaugeTrial71 -/
section
/-! A positive moving occurrence gains at least its multiplicity beyond the baseline resultant order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem Steady.turns (hv : Steady v δ) (hx : Holds v x α) (n : ℕ) :
    Holds v (δ^[n] x) α := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply'];exact hv _ _ ih

theorem basic_trial (hv : Steady v δ) (hu : 0≤score v 0 h) (f : Polynomial Φ) (l : ℕ) :
    Holds v (trial δ h f l) (l*score v 0 f) := by
  have hg (i : ℕ) : Holds v ((turn δ (copies h f) h).coeff i) 0 := by
    rw [turn_coeff]
    exact hv.turns ((v.plain h _).mono hu) _
  simpa [trial] using resultant_price (Prices.base (v.plain f) (le_refl 0) f.natDegree)
    (Prices.base hg (le_refl 0) l) le_rfl

theorem Scale.power (v : Scale Φ) (μ : ℚ) (hf : f≠0) (n : ℕ) :
    score v μ (f^n)=n*score v μ f := by
  induction n with
  | zero =>
    rw [pow_zero,←map_one (C (R:=Φ)),score_const _ _ one_ne_zero,v.one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,v.product _ (pow_ne_zero _ hf) hf,ih,Nat.cast_succ,add_mul,one_mul]

theorem rest_formula (v : Scale Φ) (hh : h≠0) (hf : f∈parts h) :
    ((rest h f).natDegree:ℚ)=h.natDegree-(copies h f:ℚ)*f.natDegree ∧
    score v 0 (rest h f)=score v 0 h-copies h f*score v 0 f := by
  have hf₀ := (good hh hf).1.ne_zero
  have hr := right_ne_zero_of_mul (show f^copies h f*rest h f≠0 by rw [Pool.join hf];exact hh)
  have hd := natDegree_mul (pow_ne_zero (copies h f) hf₀) hr
  have hs := v.product 0 (pow_ne_zero (copies h f) hf₀) hr
  rw [Pool.join hf,natDegree_pow] at hd
  rw [Pool.join hf,v.power _ hf₀] at hs
  exact ⟨eq_sub_of_add_eq' (by exact_mod_cast hd.symm),eq_sub_of_add_eq' hs.symm⟩

theorem strong_trial (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l)
    (ha : 0<lift v μ z f) :
    Holds v (trial δ h f l) (l*score v 0 f+copies h f) := by
  have h₁ := paired hv hz hc hμ (good hh hf).1.ne_zero (size_pos hh hf) ha
  rw [trial_identity hh hf hl]
  refine ((((Holds.nat v _).pow _).mul (h₁.pow _)).mul (simple_price _ _ _)).mono ?_
  obtain ⟨hd,hs⟩ := rest_formula v hh hf
  rw [hd,hs]
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.natDegree) hu
  have h₃ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (monic_nonpos v (good hh hf).2.1)
  linarith only [h₂,h₃]

end Pine71.Gauge
end
end

/- AsterGaugeMoving71 -/
section
/-! A large moving factor contributes the square of the multiplicity threshold. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem moving_gain (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l)
    (ha : 0<lift v μ z f) (hb : a≤copies h f) (he : coeffDer δ f≠0) :
    Holds v (moving δ h l a) (a^2:ℚ) := by
  have step (g) (hg : g ∈ parts h) :
      Holds v (trial δ h g l^quota δ h a g)
        (l*(copies h g*score v 0 g)+(if g=f then (a^2:ℚ) else 0)) := by
    by_cases hgf : g=f
    · subst g
      rw [quota,ite_eq_left ⟨hb,he⟩,ite_eq_left rfl]
      refine ((strong_trial hv hz hc hμ hu hh hf hl ha).pow a).mono ?_
      have h₁ : (a:ℚ)≤copies h f := by exact_mod_cast hb
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg a)
      have h₃ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
        (monic_nonpos v (good hh hf).2.1)
      have h₄ := mul_le_mul_of_nonpos_right h₁ h₃
      linarith only [h₂,h₄]
    rw [ite_eq_right hgf,add_zero]
    refine ((basic_trial hv hu g l).pow (quota δ h a g)).mono ?_
    have h₁ : (quota δ h a g:ℚ)≤copies h g := by exact_mod_cast (quota_le δ h a g).1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
      (monic_nonpos v (good hh hg).2.1)
    rw [mul_left_comm (l:ℚ)]
    exact mul_le_mul_of_nonpos_right h₁ h₂
  have hs := Holds.prod step
  rw [sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
  refine (((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
  rw [score_sum _ hh] at h₁
  linarith only [h₁]

end Pine71.Gauge
end
end

/- AsterGaugeDepth71 -/
section
/-! The least degree of a normal representative computes the intrinsic point order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →+* Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

def Depth (φ : MvPolynomial Coord E →+* Φ) (u : Coord → E) (x : Φ) (n : ℕ) :=
  ∃ P a,φ P=x ∧ Leaf (RingHom.ker φ) u (Ideal.Quotient.mk _ P) a ∧ a.degree=n

namespace Depth

theorem exists_at (hm : Marked (RingHom.ker φ) u) (hp : φ P≠0) : ∃ n,Depth φ u (φ P) n := by
  have h : Ideal.Quotient.mk (RingHom.ker φ) P≠0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hp
  obtain ⟨a,ha⟩ := hm.leaf h
  exact ⟨_,P,a,rfl,ha,rfl⟩

theorem one (φ : MvPolynomial Coord E →+* Φ) (u : Coord → E) : Depth φ u 1 0 := by
  refine ⟨1,0,map_one _,?_,map_zero _⟩
  rw [map_one]
  exact Leaf.one u

theorem mul (hx : Depth φ u x m) (hy : Depth φ u y n) : Depth φ u (x*y) (m+n) := by
  obtain ⟨A,a,rfl,h₁,rfl⟩ := hx
  obtain ⟨B,b,rfl,h₂,rfl⟩ := hy
  exact ⟨A*B,a+b,map_mul ..,by rw [map_mul];exact h₁.mul h₂,map_add ..⟩

theorem ne (hx : Depth φ u x m) (hm : Marked (RingHom.ker φ) u) : x≠0 := by
  obtain ⟨A,a,rfl,h₁,_⟩ := hx
  exact fun h => h₁.ne hm (Ideal.Quotient.eq_zero_iff_mem.mpr h)

theorem same (hx : Depth φ u x m) (hy : Depth φ u x n)
    (hm : Marked (RingHom.ker φ) u) : m=n := by
  obtain ⟨A,a,rfl,h₁,rfl⟩ := hx
  obtain ⟨B,b,hb,h₂,rfl⟩ := hy
  have hh : Ideal.Quotient.mk (RingHom.ker φ) B=Ideal.Quotient.mk _ A :=
    Ideal.Quotient.eq.mpr (by rw [RingHom.mem_ker,map_sub,hb,sub_self])
  rw [hh] at h₂
  rw [h₁.unique h₂ hm]

theorem near (hx : Depth φ u (φ P) m) (hm : Marked (RingHom.ker φ) u) :
    Near φ u n P ↔ n≤m := by
  obtain ⟨A,a,ha,h₁,rfl⟩ := hx
  have hh : Ideal.Quotient.mk (RingHom.ker φ) A=Ideal.Quotient.mk _ P :=
    Ideal.Quotient.eq.mpr (by rw [RingHom.mem_ker,map_sub,ha,sub_self])
  rw [hh] at h₁
  constructor
  · rintro hp
    obtain ⟨B,hB,C₀,hC,rfl⟩ := Submodule.mem_sup.mp hp
    have he : Ideal.Quotient.mk (RingHom.ker φ) C₀=Ideal.Quotient.mk _ (B+C₀) := by
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hB,zero_add]
    have hn : C₀≠0 := fun he' => h₁.ne hm (by rw [←he,he',map_zero])
    obtain ⟨b,hb⟩ := Stem.of_ne (around_ne u hn)
    have h' := h₁.bound hm he hb
    have hn' : n≤b.degree := le_of_not_gt fun h => hb.nonzero (in_thick.mp hC _ h)
    exact hn'.trans (le_of_not_gt fun h => h'.not_gt (Finsupp.DegLex.lt_iff.mpr (.inl h)))
  intro hn
  obtain ⟨Q,hQ,hq⟩ := h₁.2
  have h₀ := RingHom.mem_ker.mp (Ideal.Quotient.eq.mp hQ)
  rw [map_sub,sub_eq_zero] at h₀
  exact near_of_equal h₀.symm (thick_anti u hn hq.thick)

end Depth
end Pine71.Gauge
end
end

/- AsterGaugeFraction71 -/
section
/-! Extend intrinsic order to rational functions by clearing a common denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →+* Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Depth.plus (hx : Depth φ u x m) (hy : Depth φ u y n) (hz : Depth φ u (x+y) i)
    (hm : Marked (RingHom.ker φ) u) : min m n≤ i := by
  obtain ⟨A,hA⟩ : ∃ A,φ A=x := by obtain ⟨A,_,ha,_⟩ := hx;exact ⟨A,ha⟩
  obtain ⟨B,hB⟩ : ∃ B,φ B=y := by obtain ⟨B,_,hb,_⟩ := hy;exact ⟨B,hb⟩
  subst x y
  rw [←map_add] at hz
  exact (hz.near hm).mp (Ideal.add_mem _ ((hx.near hm).mpr (min_le_left _ _))
    ((hy.near hm).mpr (min_le_right _ _)))

def RationalDepth (φ : MvPolynomial Coord E →+* Φ) (u : Coord → E) (x : Φ) (α : ℚ) :=
  ∃ y m n,Depth φ u (x*y) m ∧ Depth φ u y n ∧ α=(m:ℚ)-n

theorem Depth.rational (hx : Depth φ u x m) : RationalDepth φ u x m :=
  ⟨1,m,0,by rw [mul_one];exact hx,Depth.one ..,by simp⟩

namespace RationalDepth
theorem exists_at (hm : Marked (RingHom.ker φ) u) (hφ : Fractions φ) (hx : x≠0) :
    ∃ α,RationalDepth φ u x α := by
  obtain ⟨A,B,hb,he⟩ := hφ x
  obtain ⟨m,hm₁⟩ := Depth.exists_at hm (show φ A≠0 by rw [he];exact mul_ne_zero hx hb)
  obtain ⟨n,hn⟩ := Depth.exists_at hm hb
  rw [he] at hm₁
  exact ⟨_,_,m,n,hm₁,hn,rfl⟩

theorem integral (hx : RationalDepth φ u x α) : ∃ i : ℤ,α=i := by
  obtain ⟨_,m,n,_,_,rfl⟩ := hx
  exact ⟨(m:ℤ)-n,by push_cast;rfl⟩

theorem same (hx : RationalDepth φ u x α) (hy : RationalDepth φ u x β)
    (hm : Marked (RingHom.ker φ) u) : α=β := by
  obtain ⟨s,m,n,h₀,h₁,rfl⟩ := hx
  obtain ⟨t,i,j,h₂,h₃,rfl⟩ := hy
  have h := h₀.mul h₃
  rw [mul_right_comm] at h
  have he := h.same (h₂.mul h₁) hm
  have h' : (m:ℚ)+j=i+n := by exact_mod_cast he
  linarith

theorem mul (hx : RationalDepth φ u x α) (hy : RationalDepth φ u y β) :
    RationalDepth φ u (x*y) (α+β) := by
  obtain ⟨s,m,n,h₀,h₁,rfl⟩ := hx
  obtain ⟨t,i,j,h₂,h₃,rfl⟩ := hy
  refine ⟨s*t,m+i,n+j,?_,h₁.mul h₃,by push_cast;ring⟩
  rw [mul_mul_mul_comm]
  exact h₀.mul h₂

theorem plus (hx : RationalDepth φ u x α) (hy : RationalDepth φ u y β)
    (hz : RationalDepth φ u (x+y) γ) (hm : Marked (RingHom.ker φ) u) : min α β ≤ γ := by
  obtain ⟨s,m,n,h₀,h₁,rfl⟩ := hx
  obtain ⟨t,i,j,h₂,h₃,rfl⟩ := hy
  obtain ⟨w,k,l,h₄,h₅,rfl⟩ := hz
  have hh := h₄.mul (h₁.mul h₃)
  rw [show (x+y)*w*(s*t)=x*s*(t*w)+y*t*(s*w) by ring] at hh
  have he := (h₀.mul (h₃.mul h₅)).plus (h₂.mul (h₁.mul h₅)) hh hm
  rcases min_le_iff.mp he with h|h
  · refine min_le_of_left_le ?_
    have : (m:ℚ)+(j+l)≤k+(n+j) := by exact_mod_cast h
    linarith
  refine min_le_of_right_le ?_
  have : (i:ℚ)+(n+l)≤k+(n+j) := by exact_mod_cast h
  linarith

end RationalDepth
end Pine71.Gauge
end
end

/- AsterGaugeLocal71 -/
section
/-! Intrinsic order at a smooth sample is a discrete valuation on the coordinate field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →+* Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

structure Local (v : Scale Φ) (φ : MvPolynomial Coord E →+* Φ) (u : Coord → E) : Prop where
  marked : Marked (RingHom.ker φ) u
  exact_order : ∀ x n,Depth φ u x n → v.val x=n

theorem has_local (hφ : Fractions φ) (hm : Marked (RingHom.ker φ) u) :
    ∃ v,Local v φ u := by
  have ht (x : Φ) : ∃ α,(x=0 → α=0) ∧ (x≠0 → RationalDepth φ u x α) := by
    by_cases hx : x=0
    · exact ⟨0,fun _ => rfl,fun h => (h hx).elim⟩
    obtain ⟨α,ha⟩ := RationalDepth.exists_at hm hφ hx
    exact ⟨α,fun h => (hx h).elim,fun _ => ha⟩
  choose w hw₀ hw using ht
  have hi (x : Φ) : ∃ i : ℤ,w x=i := by
    by_cases hx : x=0
    · exact ⟨0,by rw [hw₀ x hx,Int.cast_zero]⟩
    exact (hw x hx).integral
  let v : Scale Φ := {
    val := w
    integral := hi
    times := fun x y hx hy =>
      (hw _ (mul_ne_zero hx hy)).same ((hw x hx).mul (hw y hy)) hm
    plus := fun x y hx hy hxy => (hw x hx).plus (hw y hy) (hw _ hxy) hm }
  exact ⟨v,hm,fun x _ h => (hw x (h.ne hm)).same h.rational hm⟩

namespace Local

theorem order (hv : Local v φ u) (hn : φ P≠0) : ∃ m : ℕ,v.val (φ P)=m ∧ Near φ u m P := by
  obtain ⟨m,hm⟩ := Depth.exists_at hv.marked hn
  exact ⟨m,hv.exact_order _ _ hm,(hm.near hv.marked).mpr le_rfl⟩

theorem iff_near (hv : Local v φ u) : Holds v (φ P) n ↔ Near φ u n P := by
  by_cases hn : φ P=0
  · exact iff_of_true (fun he => (he hn).elim)
      (Ideal.mem_sup_left (RingHom.mem_ker.mpr hn))
  obtain ⟨m,hm⟩ := Depth.exists_at hv.marked hn
  rw [hm.near hv.marked,Holds,hv.exact_order _ _ hm]
  simp [hn]

theorem positive (hv : Local v φ u) (P : MvPolynomial Coord E) : Holds v (φ P) 0 := by
  intro hn
  obtain ⟨m,he,_⟩ := hv.order hn
  rw [he]
  positivity

theorem unit (hv : Local v φ u) (hn : φ P≠0) (hu : MvPolynomial.eval u P ≠ 0) : v.val (φ P)=0 := by
  obtain ⟨m,he,hm⟩ := hv.order hn
  rw [he]
  suffices m=0 by simp [this]
  by_contra h
  have ht : P ∈ thick u 1 :=
    (sup_le hv.marked.incident (thick_anti u (Nat.pos_of_ne_zero h))) hm
  rw [thick_one,aeval_eq_eval] at ht
  exact hu ht

end Local
end Pine71.Gauge
end
end

/- AsterGaugePreserve71 -/
section
/-! A tangent polynomial derivation preserves the discrete order even on fractions. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →+* Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

namespace Local

theorem polynomial_derivative (hv : Local v φ u)
    (hd : ∀ P,δ (φ P)=φ (D P)) (ht : ∀ n,Tangent D (thick u n))
    (hn : φ P≠0) : Holds v (δ (φ P)) (v.val (φ P)) := by
  obtain ⟨m,he,hm⟩ := hv.order hn
  obtain ⟨A,hA,B,hB,heq⟩ := Submodule.mem_sup.mp hm
  rw [he,←heq,map_add,RingHom.mem_ker.mp hA,zero_add,hd,hv.iff_near]
  exact Ideal.mem_sup_right (ht m _ hB)

theorem steady (hv : Local v φ u) (hφ : Fractions φ)
    (hd : ∀ P,δ (φ P)=φ (D P)) (ht : ∀ n,Tangent D (thick u n)) :
    Steady v δ := by
  intro x q hx hn
  have hx' : x≠0 := fun he => hn (by rw [he,map_zero])
  obtain ⟨A,B,hb,he⟩ := hφ x
  have ha : φ A≠0 := by rw [he];exact mul_ne_zero hx' hb
  have h₁ := hv.polynomial_derivative hd ht ha
  have h₂ := hv.polynomial_derivative hd ht hb
  rw [show v.val (φ A)=v.val x+v.val (φ B) by rw [he,v.times _ _ hx' hb]] at h₁
  have h₃ := h₁.sub ((Holds.self v x).mul h₂)
  rw [he,δ.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left] at h₃
  have h₄ := h₃ (mul_ne_zero hb hn)
  rw [v.times _ _ hb hn] at h₄
  linarith only [hx hx',h₄]

theorem constant {φ : MvPolynomial Coord E →ₐ[E] Φ}
    (hv : Local v φ.toRingHom u) (a : E) : Holds v (algebraMap E Φ a) 0 := by
  rw [←φ.commutes]
  exact hv.positive _

theorem germ {φ : MvPolynomial Coord E →ₐ[E] Φ}
    (hv : Local v φ.toRingHom u) (hx : x∈Sprig.germ φ u n) : Holds v x n := by
  obtain ⟨A,hA,rfl⟩ := hx
  exact hv.iff_near.mpr (Ideal.mem_sup_right hA)

end Local
end Pine71.Gauge
end
end

/- AsterGaugeTriangle71 -/
section
/-! Transfer the integer contact triangle on a rational label polynomial to a weighted Gauss order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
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

open Sprig Banner

def slanted (φ : MvPolynomial Coord E →ₐ[E] Φ) (u : Coord → E)
    (μ τ : ℚ) (z : Φ) (h : Polynomial Φ) :=
  ∀ i j : ℕ,j+μ*i<μ*τ → h∈touch φ u z i (j+1)

theorem Scale.whole (hv : 0≤v.val x) : ∃ i : ℕ,v.val x=i := by
  obtain ⟨m,hm⟩ := v.integral x
  rw [hm] at hv ⊢
  have he : 0≤m := by exact_mod_cast hv
  exact ⟨m.toNat,by exact_mod_cast (Int.toNat_of_nonneg he).symm⟩

theorem Local.roof (hv : Local v φ.toRingHom u) (hh : h≠0)
    (hp : h∈Banner.roof φ l a b n) : 0≤score v 0 h := by
  refine le_score hh fun i => ?_
  obtain ⟨P,_,he⟩ := (mem_palette.mp hp).2 i
  rw [zero_mul,sub_zero,←he]
  exact hv.positive _

theorem Local.sloped (hv : Local v φ.toRingHom u) (hz : Holds v z 0)
    (hh : h≠0) (hu : 0≤score v 0 h) (hs : slanted φ u μ τ z h) :
    μ*τ≤score v μ (taylor z h) := by
  refine le_score (taylor_ne z hh) fun i hi => ?_
  have h₁ := hu.trans ((translate_plain hz hh).trans (v.plain _ i hi))
  obtain ⟨j,hj⟩ := Scale.whole h₁
  rw [hj,sub_le_iff_le_add]
  by_contra! he
  have h₂ := hv.germ (touch_iff.mp (hs i j he)) hi
  rw [hj] at h₂
  exact_mod_cast (Nat.not_succ_le_self j) (by exact_mod_cast h₂ : j+1≤j)

theorem slant_index {g h r e ε : ℕ} (hκ : 0<κ) (hg : (g:ℚ)≤κ) (hh : (h:ℚ)≤κ*μ)
    (hμ : 0≤μ) (hr : κ*(μ*τ)<r+1) (he : ε*(μ*τ)≤e)
    (ht : j+μ*i<μ*τ) : g*j+h*i≤r ∧ ε*j≤e := by
  have h₁ := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg j)
  have h₂ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg i)
  have h₃ := mul_lt_mul_of_pos_left ht hκ
  have h₄ : (g:ℚ)*j+h*i<r+1 := by linarith only [h₁,h₂,h₃,hr]
  have h₅ : (ε:ℚ)*j≤e := (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg hμ (Nat.cast_nonneg i))).trans ht.le)
      (Nat.cast_nonneg ε)).trans he
  exact ⟨Nat.le_of_lt_succ (by exact_mod_cast h₄),by exact_mod_cast h₅⟩

end Pine71.Gauge
end
end

/- AsterGaugeAlgebraic71 -/
section
/-! The sample valuation is trivial on every nonzero element algebraic over the base. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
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

namespace Local
theorem scalar (hv : Local v φ.toRingHom u) {a : E} (ha : a≠0) :
    v.val (algebraMap E Φ a)=0 := by
  have hn : algebraMap E Φ a≠0 := (map_ne_zero_iff _ (algebraMap E Φ).injective).mpr ha
  rw [←φ.commutes] at hn ⊢
  exact hv.unit (P:=MvPolynomial.C a) hn (by rw [MvPolynomial.eval_C];exact ha)

theorem alg_upper (hv : Local v φ.toRingHom u) (hx : IsAlgebraic E x) (hn : x≠0) :
    v.val x≤0 := by
  by_contra! hp
  let p := minpoly E x
  let t (j : ℕ) := algebraMap E Φ (p.coeff j)*x^j
  let I := range (p.natDegree+1)
  have he : ∑ j∈I,t j=0 := by
    rw [←minpoly.aeval E x,Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range]
  have hh : Above v (∑ j∈I,t j) 0 := by rw [he];exact fun h => (h rfl).elim
  have ht (j) (_ : j∈I) (hj : j≠0) : Above v (t j) 0 := by
    intro hne
    exact (show (0:ℚ)<0+j*v.val x by have := Nat.pos_of_ne_zero hj;positivity).trans_le
      (((hv.constant _).mul ((Holds.self v x).pow j)) hne)
  have h₀ : (0:ℕ)∈I := mem_range.mpr (Nat.succ_pos _)
  have h₁ := Above.single h₀ hh ht
  have hc : p.coeff 0≠0 := minpoly.coeff_zero_ne_zero hx.isIntegral hn
  unfold t at h₁
  rw [pow_zero,mul_one] at h₁
  have h₂ := h₁ ((map_ne_zero_iff _ (algebraMap E Φ).injective).mpr hc)
  rw [hv.scalar hc] at h₂
  exact lt_irrefl _ h₂

theorem algebraic (hv : Local v φ.toRingHom u) (hx : IsAlgebraic E x) (hn : x≠0) :
    v.val x=0 := by
  have hi := hv.alg_upper hx.inv (inv_ne_zero hn)
  have he := v.times _ _ hn (inv_ne_zero hn)
  rw [mul_inv_cancel₀ hn,v.one] at he
  linarith only [he,hi,hv.alg_upper hx hn]

end Local
end Pine71.Gauge
end
end

/- AsterGaugeChoice71 -/
section
/-! Outside the label roots one of the two aggregate resultants carries the assigned charge. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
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

def Guarded (E : Type) [Field E] [Algebra E Φ] (δ : Derivation ℤ Φ Φ)
    (h : Polynomial Φ) (a : ℕ) :=
  ∀ f∈parts h,coeffDer δ f=0 → a<copies h f → ∀ i,IsAlgebraic E (f.coeff i)

theorem alg_eval (hf : ∀ i,IsAlgebraic E (f.coeff i)) (hz : IsAlgebraic E z) :
    IsAlgebraic E (f.eval z) := by
  rw [Polynomial.eval_eq_sum_range]
  exact (IsIntegral.sum _ fun i _ =>
    ((hf i).isIntegral.mul (hz.isIntegral.pow i))).isAlgebraic

theorem Local.no_gain (hv : Local v φ.toRingHom u) (hz : IsAlgebraic E z)
    (hμ : 0<μ) (hf : f≠0) (he : f.eval z≠0)
    (ha : ∀ i,IsAlgebraic E (f.coeff i)) : lift v μ z f≤0 := by
  have hu : 0≤score v 0 f := by
    refine le_score hf fun i hi => ?_
    rw [hv.algebraic (ha i) hi,zero_mul,sub_zero]
  have he₀ : (taylor z f).coeff 0≠0 := by rw [taylor_coeff_zero];exact he
  have hh := v.le_cost μ he₀
  rw [taylor_coeff_zero,hv.algebraic (alg_eval ha hz) he,Nat.cast_zero,mul_zero,add_zero] at hh
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hh.trans hu)) hμ.le

theorem Local.choice (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    Holds v (collision h l) (μ*τ*(τ-a)) ∨ Holds v (moving δ h l (a+1)) ((a+1:ℚ)^2) := by
  by_cases ht : free v μ z h a
  · exact Or.inl (retained ht hz hμ hh hl hu ha hl' (hv.sloped hz hh hu hs))
  unfold free at ht
  push Not at ht
  obtain ⟨f,hf,hg,hb⟩ := ht
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb))
  right
  simpa only [Nat.cast_add,Nat.cast_one] using
    moving_gain hd hz hc hμ hu hh hf hl hg (show a+1≤copies h f from hb) hd'

end Pine71.Gauge
end
end

/- AsterDeckBase71 -/
section
/-! Two simultaneous degree caps on representatives in the coordinate field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

def sheet (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ) (a b : ℕ) :
    Submodule E Φ where
  carrier := {x | ∃ P,WeightCap w₁ a P ∧ WeightCap w₂ b P ∧ φ P=x}
  zero_mem' := ⟨0,WeightCap.zero,WeightCap.zero,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨P,h₀,h₁,rfl⟩ ⟨Q,h₂,h₃,rfl⟩
    exact ⟨P+Q,h₀.add h₂,h₁.add h₃,map_add ..⟩
  smul_mem' := by
    rintro x _ ⟨P,h₀,h₁,rfl⟩
    refine ⟨MvPolynomial.C x*P,h₀.scal _,h₁.scal _,?_⟩
    rw [map_mul,Algebra.smul_def]
    exact congrArg (· * φ P) (φ.commutes x)

theorem frame : x∈sheet φ B₀.S B₀.T a b ↔ ∃ P∈B₀.frame E a b,φ P=x := by
  constructor
  · rintro ⟨P,h₁,h₂,rfl⟩
    exact ⟨P,B₀.mem_frame.mpr ⟨h₁,h₂⟩,rfl⟩
  rintro ⟨P,hP,rfl⟩
  exact ⟨P,(B₀.mem_frame.mp hP).1,(B₀.mem_frame.mp hP).2,rfl⟩

theorem wider (ha : a≤c) (hb : b≤d) : sheet φ w₁ w₂ a b≤sheet φ w₁ w₂ c d := by
  rintro _ ⟨P,h₁,h₂,rfl⟩
  exact ⟨P,h₁.mono ha,h₂.mono hb,rfl⟩

theorem one (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ) (a b : ℕ) :
    (1:Φ)∈sheet φ w₁ w₂ a b :=
  ⟨1,WeightCap.one.mono (Nat.zero_le _),WeightCap.one.mono (Nat.zero_le _),map_one _⟩

theorem combine (hx : x∈sheet φ w₁ w₂ a b) (hy : y∈sheet φ w₁ w₂ c d) :
    x*y∈sheet φ w₁ w₂ (a+c) (b+d) := by
  obtain ⟨P,h₁,h₂,rfl⟩ := hx
  obtain ⟨Q,h₃,h₄,rfl⟩ := hy
  exact ⟨P*Q,h₁.mul h₃,h₂.mul h₄,map_mul ..⟩

theorem mul (hS : S≤sheet φ w₁ w₂ a b) (hT : T≤sheet φ w₁ w₂ c d) :
    S*T≤sheet φ w₁ w₂ (a+c) (b+d) :=
  Submodule.mul_le.mpr fun _ hx _ hy => combine (hS hx) (hT hy)

theorem pow (hS : S≤sheet φ w₁ w₂ a b) (n : ℕ) :
    S^n≤sheet φ w₁ w₂ (n*a) (n*b) := by
  induction n with
  | zero => rw [pow_zero];exact Submodule.one_le.mpr (one ..)
  | succ n ih => rw [pow_succ,Nat.succ_mul,Nat.succ_mul];exact mul ih hS

theorem prod {ι : Type} {I : Finset ι} {S : ι → Submodule E Φ} {a b : ι → ℕ}
    (hS : ∀ i∈I,S i≤sheet φ w₁ w₂ (a i) (b i)) :
    (∏ i∈I,S i)≤sheet φ w₁ w₂ (∑ i∈I,a i) (∑ i∈I,b i) := by
  induction I using Finset.induction_on with
  | empty => rw [prod_empty];exact Submodule.one_le.mpr (one ..)
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    exact mul (hS i (mem_insert_self ..)) (ih fun j hj => hS j (mem_insert_of_mem hj))

end Pine71.Deck
end
end

/- AsterDeckClear71 -/
section
/-! A single polynomial denominator clears any finite family with a fixed loss in both weights. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

open Koala73.Loom

theorem available (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ)
    (P : MvPolynomial Coord E) : ∃ c,φ P∈sheet φ w₁ w₂ c c :=
  ⟨max (weightedTotalDegree w₁ P) (weightedTotalDegree w₂ P),P,
    cap_equiv.mp (le_max_left ..),cap_equiv.mp (le_max_right ..),rfl⟩

def Clears (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ) (S : Submodule E Φ) :=
  ∃ c z,z≠0 ∧ z∈sheet φ w₁ w₂ c c ∧ ∀ x∈S,z*x∈sheet φ w₁ w₂ c c

theorem clears_single (hφ : Fractions φ.toRingHom) (x : Φ) :
    Clears φ w₁ w₂ (Submodule.span E {x}) := by
  obtain ⟨P,Q,hQ,he⟩ := hφ x
  change φ P=x*φ Q at he
  obtain ⟨a,hp⟩ := available φ w₁ w₂ P
  obtain ⟨b,hq⟩ := available φ w₁ w₂ Q
  refine ⟨a+b,φ Q,hQ,wider (Nat.le_add_left ..) (Nat.le_add_left ..) hq,?_⟩
  intro y hy
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [mul_smul_comm,mul_comm,←he]
  exact Submodule.smul_mem _ _ (wider (Nat.le_add_right ..) (Nat.le_add_right ..) hp)

theorem Clears.sup (hS : Clears φ w₁ w₂ S) (hT : Clears φ w₁ w₂ T) :
    Clears φ w₁ w₂ (S⊔T) := by
  obtain ⟨a,x,hx,ha,hs⟩ := hS
  obtain ⟨b,y,hy,hb,ht⟩ := hT
  refine ⟨a+b,x*y,mul_ne_zero hx hy,combine ha hb,?_⟩
  intro z hz
  obtain ⟨r,hr,s,hs',rfl⟩ := Submodule.mem_sup.mp hz
  rw [mul_add,mul_right_comm x y r,mul_assoc x y s]
  exact add_mem (combine (hs _ hr) hb) (combine ha (ht _ hs'))

theorem clears (hφ : Fractions φ.toRingHom) (hs : S.FG) : Clears φ w₁ w₂ S := by
  exact Submodule.fg_induction (motive:=fun S _ => Clears φ w₁ w₂ S)
    (clears_single hφ) (fun _ _ _ _ hx hy => hx.sup hy) S hs

theorem finite_spread (E : Type) [Field E] [Algebra E Φ] (h : Polynomial Φ) :
    (spread E h).FG := by
  refine (Submodule.fg_span_singleton _).mul ?_
  generalize parts h=I
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,Submodule.one_eq_span];exact Submodule.fg_span_singleton _
  | @insert f I hi ih =>
    rw [prod_insert hi]
    exact ((Submodule.fg_span (Finsupp.finite_range f.coeff)).pow _).mul ih

end Pine71.Deck
end
end

end
end UnitArc027

section UnitFacet
set_option autoImplicit false

section Facet
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {a b c j k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {q₀ q₁ μ α β τ : ℚ}

-- A fixed row break at one keeps the two lowest terms of the diagonal resultant.
theorem rampResult (hf : Prices v μ f m q₀ α) (hg : Prices v μ g n q₁ β)
    (hμ : 0≤μ) (c : ℕ)
    (hc : τ≤stairs (c+β) (m+n)-stairs c m-stairs (β-(α-c)) n) :
    Holds v (resultant f g m n) (n*q₀+m*q₁+μ*τ) := by
  let R := fun i:Fin (m+n) => μ*ramp (c+β) i
  let D : Fin (m+n) → ℚ := fun j:Fin (m+n) => j.addCases
    (fun u:Fin m => q₁-μ*ramp c u) (fun u:Fin n => q₀-μ*ramp (β-(α-c)) u)
  have h (i j : Fin (m+n)) : Holds v (sylvester f g m n i j) (R i+D j) := by
    unfold sylvester R D
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj => rw [add_comm (c:ℚ) β];exact hg.column hμ c hj.1
      exact Holds.zero _ _
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        rw [show (c:ℚ)+β=α+(β-(α-c)) by ring]
        exact hf.column hμ _ hj.1
      exact Holds.zero _ _
  refine (det_rows _ R D h).mono ?_
  unfold R D
  rw [row_total,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,col_total]
  linarith only [mul_le_mul_of_nonneg_left hc hμ]


theorem pulse_extra (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0)
    (hL : 1 ≤ lift v μ z f) :
    Holds v (pulse f f)
      (f.natDegree*score v 0 f+f.natDegree*score v 0 f+μ*(2*(lift v μ z f-1))) := by
  have h₁ := price_shift hz hμ hf
  have h₂ := h₁.derivative_form hμ
  rw [max_eq_right (sub_nonneg.mpr hL)] at h₂
  rw [pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
  refine rampResult h₁ h₂ hμ.le 1 ?_
  have hn : 1 ≤ f.natDegree := by exact_mod_cast hL.trans h₁.high
  have hc := stairs_mono (lift v μ z f) (Nat.add_le_add hn hn)
  have he : stairs 0 f.natDegree=0 := by
    simpa [stairs] using (stairs_end (m:=0) (Nat.zero_le f.natDegree)).symm
  have hOne : stairs 1 f.natDegree=1 := by
    have h := (stairs_end hn).symm
    norm_num [stairs,sum_range_succ,ramp] at h
    exact h
  norm_num only [hOne,Nat.cast_one,sub_self,he,show (1:ℚ)+(lift v μ z f-1)=lift v μ z f by ring]
  norm_num [stairs,sum_range_succ,ramp,max_eq_right h₁.low,
    max_eq_right (sub_nonneg.mpr hL)] at hc ⊢
  linarith only [hc]

theorem pulse_plain (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) :
    Holds v (pulse f f) (f.natDegree*score v 0 f+f.natDegree*score v 0 f) := by
  have h₁ := price_shift hz hμ hf
  rw [pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
  refine (resultant_price h₁ (h₁.derivative_form hμ) hμ.le).mono ?_
  exact le_add_of_nonneg_right (mul_nonneg hμ.le (mul_nonneg h₁.low (le_max_left ..)))

-- The upper bound on what the diagonal can subtract is superadditive.
def taxCap (q x : ℚ) := min (x^2) (q^2+(x-q)^2)

theorem tax_add {q x y : ℚ} (_hq : 0≤q) (hx : 0≤x) (hy : 0≤y) :
    taxCap q x+taxCap q y≤taxCap q (x+y) := by
  unfold taxCap
  apply le_min
  · exact (add_le_add (min_le_left ..) (min_le_left ..)).trans
      (by nlinarith only [mul_nonneg hx hy])
  rcases le_total q x with h|h
  · exact (add_le_add (min_le_right ..) (min_le_left ..)).trans
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) hy])
  rcases le_total q y with h'|h'
  · exact (add_le_add (min_le_left ..) (min_le_right ..)).trans
      (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr h')])
  exact (add_le_add (min_le_left ..) (min_le_left ..)).trans
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')])

theorem tax_sum {ι : Type} (I : Finset ι) (w : ι → ℚ) (q : ℚ) (hq : 0≤q)
    (hw : ∀ i ∈ I,0≤w i) :
    ∑ i ∈ I,taxCap q (w i) ≤ taxCap q (∑ i ∈ I,w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [taxCap,sq_nonneg]
  | @insert i I hi ih =>
    have ht : ∀ j ∈ I,0≤w j := fun j hj => hw _ (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add le_rfl (ih ht)).trans
      (tax_add hq (hw _ (mem_insert_self ..)) (sum_nonneg ht))

end Pine71.Gauge
end
end Facet

section FacetPrice
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {a b c j k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {q₀ q₁ μ α β τ : ℚ}


-- Keep the ordinary product of pairwise resultants, but strengthen its diagonal.
theorem diagonalLift (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0)
    (hc : 0 < lift v μ z f → m≤a) :
    Holds v (pulse f f^(m*m))
      (((m*m:ℕ):ℚ)*price v μ z f f+μ*((m:ℚ)*(m*lift v μ z f)-taxCap a (m*lift v μ z f))) := by
  let x := (m:ℚ)*lift v μ z f
  have ha : (0:ℚ)≤a := Nat.cast_nonneg _
  have hl := lift_nonneg hz hμ hf
  have hn := Nat.cast_nonneg (α:=ℚ) m
  rcases le_total x (a:ℚ) with h|h
  · have hc' : taxCap a x=x^2 := min_eq_left (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)])
    refine ((pulse_plain hz hμ hf).pow (m*m)).mono ?_
    rw [show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
    unfold x
    push_cast
    exact le_of_eq (by ring)
  rcases hl.eq_or_lt with h₀|h₀
  · refine ((pulse_price hz hμ hf hf).pow (m*m)).mono ?_
    rw [←h₀,mul_zero,mul_zero,taxCap]
    simp
  have hm : (m:ℚ)≤a := by exact_mod_cast hc h₀
  have hc' : taxCap a x=(a:ℚ)^2+(x-a)^2 :=
    min_eq_right (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)])
  rcases le_total ((a:ℚ)+m) x with hx|hx
  · refine ((pulse_price hz hμ hf hf).pow (m*m)).mono (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr ?_)))
    rw [show taxCap a (m*lift v μ z f)=_ from hc']
    change (m:ℚ)*x≤_
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
      mul_nonneg ha (sub_nonneg.mpr hm)]
  by_cases he : m=0
  · subst m
    refine ((pulse_price hz hμ hf hf).pow (0*0)).mono ?_
    simp [taxCap]
  have hL : 1≤lift v μ z f := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<m by positivity)
    rw [mul_one]
    exact hm.trans h
  refine ((pulse_extra hz hμ hf hL).pow (m*m)).mono ?_
  rw [show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
  have hd := mul_nonneg hμ.le (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx))
  unfold x at hd ⊢
  push_cast
  linarith only [hd]

theorem compressed (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) :
    Holds v (collision h l)
      (2*l*score v 0 h+μ*(2*a*(lift v μ z h-a))) := by
  let wgt := fun f => (copies h f:ℚ)*lift v μ z f
  let adjFee := fun f => μ*(copies h f*wgt f-taxCap a (wgt f))
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
        (if g=f then adjFee f else 0))) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    by_cases he : g=f
    · subst g
      rw [ite_eq_left rfl]
      exact diagonalLift hz hμ (good hh hf).1.ne_zero (ht f hf)
    rw [ite_eq_right he,add_zero]
    exact (pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
  have hdiag (f) (hf : f ∈ parts h) :
      (∑ g∈parts h,if g=f then adjFee f else 0)=adjFee f := by rw [sum_ite_eq',ite_eq_left hf]
  simp only [sum_add_distrib] at hp
  rw [sum_congr rfl hdiag,total_price _ _ _ hh] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have hx : (∑ f∈parts h,wgt f)=lift v μ z h := (lift_sum v μ z hh).symm
  have hd := tax_sum (parts h) wgt a (Nat.cast_nonneg _)
    (fun f hf => mul_nonneg (Nat.cast_nonneg _) (lift_nonneg hz hμ (good hh hf).1.ne_zero))
  rw [hx] at hd
  have h₁ := mul_le_mul_of_nonneg_left (hd.trans (min_le_right ..)) hμ.le
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  unfold adjFee wgt
  unfold wgt at h₁
  rw [←mul_sum,sum_sub_distrib]
  push_cast
  linarith only [h₁,h₂]

theorem strongRetained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) (hu : 0≤score v 0 h) (ha : (a:ℚ)≤τ) (hl' : τ≤l)
    (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*(2*a)*(τ-a)) := by
  refine (compressed ht hz hμ hh hl).mono ?_
  have hw : μ*τ≤score v 0 h+μ*lift v μ z h := by rw [gain_eq hμ,gain,add_sub_cancel];exact hs
  have h₁ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) a)
  have h₂ := mul_le_mul_of_nonneg_right (ha.trans hl') hu
  linarith only [h₁,h₂]

end Pine71.Gauge
end
end FacetPrice
end UnitFacet
end PackP16Arc027

section PackP16Arc028
set_option linter.all false
set_option Elab.async false

section UnitArc028
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterDeckAsymptotic71 -/
section
/-! Clearing reduced coefficient spaces before taking arbitrary powers costs only an additive constant. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

def Asymptotic (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ) (a b : ℕ)
    (S : Submodule E Φ) :=
  ∃ y c,y≠0 ∧ ∀ n,∀ x∈S^n,y*x∈sheet φ w₁ w₂ (n*a+c) (n*b+c)

theorem Asymptotic.of_bound (h : S≤sheet φ w₁ w₂ a b) : Asymptotic φ w₁ w₂ a b S :=
  ⟨1,0,one_ne_zero,fun n x hx => by rw [one_mul,add_zero,add_zero];exact pow h n hx⟩

theorem bound_supplied (h : T≤sheet φ w₁ w₂ a b) (hu : ∀ x∈U,z*x∈sheet φ w₁ w₂ c d)
    (hx : x∈T*U) : z*x∈sheet φ w₁ w₂ (a+c) (b+d) := by
  refine Submodule.mul_induction_on hx (fun t ht u hu' => ?_) (fun p q hp hq => ?_)
  · rw [mul_left_comm z t]
    exact combine (h ht) (hu u hu')
  rw [mul_add]
  exact add_mem hp hq

theorem Asymptotic.of_reduction (hφ : Fractions φ.toRingHom) (hS : S.FG)
    (hs : Reduces S T) (h : T≤sheet φ w₁ w₂ a b) (hx : x∈T) (hn : x≠0) :
    Asymptotic φ w₁ w₂ a b S := by
  obtain ⟨d,hd,he⟩ := hs.clear hx hn
  obtain ⟨c,z,hz,_,hu⟩ := clears (w₁:=w₁) (w₂:=w₂) hφ (hS.pow d)
  refine ⟨z*x^d,c,mul_ne_zero hz hd,fun n y hy => ?_⟩
  rw [mul_assoc]
  exact bound_supplied (pow h n) hu (he n y hy)

theorem Asymptotic.mul (hx : Asymptotic φ w₁ w₂ a b S) (hy : Asymptotic φ w₁ w₂ c d T) :
    Asymptotic φ w₁ w₂ (a+c) (b+d) (S*T) := by
  obtain ⟨x,p,hx,hs⟩ := hx
  obtain ⟨y,q,hy,ht⟩ := hy
  refine ⟨x*y,p+q,mul_ne_zero hx hy,fun n z hz => ?_⟩
  rw [mul_pow] at hz
  rw [Nat.mul_add,Nat.mul_add,add_add_add_comm (n*a),add_add_add_comm (n*b)]
  refine Submodule.mul_induction_on hz (fun s hs' t ht' => ?_) (fun i j hi hj => ?_)
  · rw [mul_mul_mul_comm]
    exact combine (hs _ _ hs') (ht _ _ ht')
  rw [mul_add]
  exact add_mem hi hj

theorem Asymptotic.pow (hx : Asymptotic φ w₁ w₂ a b S) (n : ℕ) :
    Asymptotic φ w₁ w₂ (n*a) (n*b) (S^n) := by
  obtain ⟨x,p,hx,hs⟩ := hx
  refine ⟨x,p,hx,fun j y hy => ?_⟩
  rw [←pow_mul,mul_comm n j] at hy
  rw [←mul_assoc j,←mul_assoc j n b]
  exact hs _ _ hy

theorem asymptotic_spread (hφ : Fractions φ.toRingHom) (hh : h≠0)
    (hp : cloud E h≤sheet φ w₁ w₂ a b) :
    Asymptotic φ w₁ w₂ a b (spread E h) :=
  Asymptotic.of_reduction hφ (finite_spread _ _) (tight _ _) hp
    (cloud_coeff E _ h.natDegree) (leadingCoeff_ne_zero.mpr hh)

end Pine71.Deck
end
end

/- AsterDeckCount71 -/
section
/-! The local order of every nonzero section is summable over any regular subset. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

structure Setting (B₀ : Box Coord) (H : MvPolynomial Coord E)
    (φ : MvPolynomial Coord E →ₐ[E] Φ) (b₀ u₀ l₀ : ℕ)
    (I₀ : Finset J) (j₀ : J → Coord → E) (v₀ : J → Scale Φ) (A₀ C₀ : ℚ) : Prop where
  size : 0 < l₀
  model : Census.Model B₀ H b₀ u₀
  scene : Box.Scene B₀ H I₀ j₀ (fun _ => 1) (A₀/(l₀:ℚ)^2) C₀
  ker : RingHom.ker φ.toRingHom = Ideal.span {H}
  points : ∀ z∈I₀,Local (v₀ z) φ.toRingHom (j₀ z)

theorem Setting.order_bound (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hp : x∈sheet φ B₀.S B₀.T a b) (hx : x≠0) (hs : I₁⊆I₀) :
    (∑ z∈I₁,(v₀ z).val x) ≤ A₀/720 * charge B₀ l₀ b₀ u₀ a b := by
  obtain ⟨P,hP,rfl⟩ := frame.mp hp
  have hn : φ.toRingHom P≠0 := hx
  have hn' : P∉Ideal.span {H} := by
    rw [←hb.ker,RingHom.mem_ker]
    exact hn
  have ho := fun z (hz : z∈I₀) => (hb.points z hz).order hn
  choose! m hm he using ho
  unfold Near at he
  rw [hb.ker] at he
  have hu := hb.scene.proper hn' hP (hb.model.cost a b) he
  simp only [mul_one,Nat.cast_sum,renormalize hb.size] at hu
  calc
    _ = ∑ z∈I₁,(m z:ℚ) := Finset.sum_congr rfl fun z hz => hm z (hs hz)
    _ ≤ ∑ z∈I₀,(m z:ℚ) := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := hu

theorem coefficient_le {a b c d : ℚ} (h : ∀ n : ℕ,c+n*a ≤ n*b+d) : a≤b := by
  by_contra! hr
  obtain ⟨n,hn⟩ := exists_nat_gt ((d-c)/(a-b))
  rw [div_lt_iff₀ (sub_pos.mpr hr)] at hn
  linarith only [h n,hn]

end Pine71.Deck
end
end

/- AsterDeckTrail71 -/
section
/-! Subtracting the multiplicity against both resultant factors bounds the total moving cost. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

theorem trail_sum (hl : h.natDegree≤l) (δ : Derivation ℤ Φ Φ) (a s k : ℕ) :
    (∑ f∈parts h,f.natDegree*quota δ h k f*(a+copies h f*s)) ≤ l*a+(k*l)*s := by
  calc
    _ ≤ ∑ f∈parts h,copies h f*f.natDegree*(a+k*s) := by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨hm,hk⟩ := quota_le δ h k f
      rw [mul_add,mul_add]
      refine Nat.add_le_add ?_ ?_
      · rw [mul_comm f.natDegree]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
      calc
        _ = copies h f*f.natDegree*(quota δ h k f*s) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    _ = h.natDegree*(a+k*s) := by rw [←Finset.sum_mul,budget]
    _ ≤ l*(a+k*s) := Nat.mul_le_mul_right _ hl
    _ = _ := by ring

theorem trail_cost (hl : h.natDegree≤l) (k : ℕ)
    (hg : ∀ n,cloud E (turn δ n h)≤sheet φ w₁ w₂ (a+n*s) (b+n*t)) :
    trail E δ h k≤sheet φ w₁ w₂ (l*a+(k*l)*s) (l*b+(k*l)*t) := by
  exact (prod (I:=parts h) (fun f _ => pow (hg (copies h f)) (f.natDegree*quota δ h k f))).trans
    (wider (trail_sum hl δ a s k) (trail_sum hl δ b t k))

theorem moving_cost (hφ : Fractions φ.toRingHom) (hh : h≠0) (hl : h.natDegree≤l) (k : ℕ)
    (hp : cloud E h≤sheet φ w₁ w₂ a b)
    (hg : ∀ n,cloud E (turn δ n h)≤sheet φ w₁ w₂ (a+n*s) (b+n*t)) :
    Asymptotic φ w₁ w₂ (2*l*a+(k*l)*s) (2*l*b+(k*l)*t)
      (spread E h^l*trail E δ h k) := by
  rw [show 2*l*a+(k*l)*s=l*a+(l*a+(k*l)*s) by ring,
    show 2*l*b+(k*l)*t=l*b+(l*b+(k*l)*t) by ring]
  exact ((asymptotic_spread hφ hh hp).pow l).mul
    (Asymptotic.of_bound (trail_cost hl k hg))

end Pine71.Deck
end
end

/- AsterDeckPairs71 -/
section
/-! Two aggregate resultants charge the samples that are not constant label roots. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

def ticket (B₀ : Box Coord) (l₀ b₀ u₀ : ℕ) (A₀ : ℚ) (a b : ℕ) :=
  A₀/720 * charge B₀ l₀ b₀ u₀ a b

def toll (l k : ℕ) (μ τ M N : ℚ) :=
  (l:ℚ)+2*l*M/(μ*τ*(τ-k))+(2*l*M+(k+1:ℚ)*l*N)/(k+1:ℚ)^2

end Pine71.Deck
end
end

/- AsterDeckShift71 -/
section
/-! One partial clears the differential equation for each successive coefficient derivative. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

variable {d₀ : Derivation ℤ E E}
open Koala73.Loom

theorem main_cap (hB : B₀.Standard) (hp : h∈Banner.roof φ l a b n) :
    cloud E h≤sheet φ B₀.S B₀.T a b := by
  rw [hB.first,hB.second]
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  refine ⟨P,fun x hx => ?_,fun x hx => ?_,he⟩
  · rw [←Finsupp.degree_eq_weight_one]
    exact (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).1
  exact (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).2.1

theorem last_cap (hp : h∈Banner.roof φ l a b (n+1)) :
    cloud E h≤sheet φ Banner.scale Banner.scale n n := by
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  have hv : WeightCap Banner.scale n P := fun x hx =>
    Nat.le_of_lt_succ (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).2.2
  exact ⟨P,hv,hv,he⟩

def shift (d₀ : Derivation ℤ E E) (H : MvPolynomial Coord E) :=
  Implicit.delta d₀ (after 3) H 3

def Follows (φ : MvPolynomial Coord E →ₐ[E] Φ) (H : MvPolynomial Coord E)
    (d₀ : Derivation ℤ E E) (δ : Derivation ℤ Φ Φ) :=
  ∀ P,δ (φ P)=φ (shift d₀ H P)

theorem Follows.constant (hd : Follows φ H d₀ δ) {e : E} (he : d₀ e=0) :
    δ (algebraMap E Φ e)=0 := by
  rw [←φ.commutes,show algebraMap E (MvPolynomial Coord E) e=MvPolynomial.C e by rfl,hd,shift,Implicit.delta,dr_C,he,map_zero,mul_zero,map_zero]

theorem shift_site (ha : Aligned d₀ u 3) (he : MvPolynomial.eval u H=0) (m : ℕ) :
    Tangent (shift d₀ H) (thick u m) := by
  have hi : ∀ j : Coord,j≠3 → MvPolynomial.eval u (after 3 j)=d₀ (u j) := by
    simpa only [freeze_full] using ha.trimmed
  refine Tangent.thickened (d:=d₀) (A:=pderiv 3 H) (V:=Implicit.W d₀ (after 3) H 3) ?_ m
  intro j
  by_cases hj : j=3
  · subst j
    rw [Implicit.W,ite_eq_left rfl,MvPolynomial.eval_sub,MvPolynomial.eval_mul,Implicit.correction d₀ _ _ _ u hi he]
    ring
  rw [Implicit.W,ite_eq_right hj,sub_zero,MvPolynomial.eval_mul,hi j hj]

theorem Follows.growth (hd : Follows φ H d₀ δ) (hB : B₀.Standard) (hH : Law H 3 b₀ u₀)
    (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hp : cloud E h≤sheet φ B₀.S B₀.T a b) (n : ℕ) :
    cloud E (turn δ n h)≤sheet φ B₀.S B₀.T (a+n*s) (b+n*t) := by
  rw [hB.first,hB.second] at hp ⊢
  refine cloud_le.mpr fun i => ?_
  rw [turn_coeff]
  induction n with
  | zero => simpa using hp (cloud_coeff E h i)
  | succ n ih =>
    obtain ⟨P,hP,hP',he⟩ := ih
    rw [Function.iterate_succ_apply',←he,hd,Nat.succ_mul,Nat.succ_mul,←add_assoc,←add_assoc]
    exact ⟨shift d₀ H P,(Implicit.weight_delta d₀ _ _ _ (after_one 3)
      (WeightCap.of_total hH.ordinary) hP).mono (Nat.add_le_add_left (by simpa using hs) _),
      (Implicit.weight_delta d₀ _ _ _ (after_index 3) hH.index hP').mono
        (Nat.add_le_add_left ht _),rfl⟩

end Pine71.Deck
end
end

/- AsterDeckSetting71 -/
section
/-! Pass from a regular collection of jets to a single upper bound for an interpolated polynomial. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

variable {d₀ : Derivation ℤ E E}
open Koala73.Loom

theorem ker_span (hp : Banner.principal φ H) :
    RingHom.ker φ.toRingHom = Ideal.span {H} := by
  ext P
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  exact hp P

theorem has_shift (hp : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (d₀ : Derivation ℤ E E) : ∃ δ,Follows φ H d₀ δ := by
  refine hf.extend (D:=shift d₀ H) ?_
  rw [ker_span hp]
  refine Tangent.principal ?_
  rw [shift,Implicit.delta_Q]
  exact Ideal.zero_mem _

theorem has_setting (hp : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hm : Census.Model B₀ H b₀ u₀) (hl : 0<l₀)
    (hc : B₀.Scene H I₀ j₀ (fun _ => 1) (A₀/(l₀:ℚ)^2) C₀)
    (he : ∀ z∈I₀,MvPolynomial.eval (j₀ z) (pderiv 3 H)≠0) :
    ∃ v₀,Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀ := by
  have ho (z : J) (hz : z∈I₀) : ∃ v,Local v φ.toRingHom (j₀ z) := by
    apply has_local hf
    rw [ker_span hp]
    apply Pine71.marked hm.prime _ (he z hz)
    have hh := hc.orders z hz
    rw [thick_one,aeval_eq_eval] at hh
    exact hh
  obtain ⟨z,hz⟩ := Finset.nonempty_of_ne_empty (s:=I₀) (fun h => by
    have ht := hc.weight
    rw [h,sum_empty] at ht
    exact lt_irrefl _ ht)
  haveI : Nonempty (Scale Φ) := ⟨(ho z hz).choose⟩
  choose! v₀ hv using ho
  exact ⟨v₀,hl,hm,hc,ker_span hp,hv⟩

end Pine71.Deck
end
end

/- AsterPlaneLead71 -/
section
/-! A nonzero first derivative of a vanishing polynomial gives a leading monomial relation. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

abbrev Cell (a b r : ℕ) := {ij : ℕ × ℕ // ij.1*a+ij.2*b≤r}

def Prior (a b i j c d : ℕ) :=
  i*a+j*b<c*a+d*b ∨ i*a+j*b=c*a+d*b ∧ i<c

def Lower (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b c d : ℕ) :=
  Submodule.span K {z | ∃ i j,Prior a b i j c d ∧ z=x^i*y^j}

structure Lead (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b q c d : ℕ) : Prop where
  fits : c*a+d*b≤q
  lower : x^c*y^d ∈ Lower K x y a b c d

def dot (x y : Φ) (i j : ℕ) : Φ × Φ :=
  (x^i*y^j,x^i*(j*y^(j-1)))

def trace (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b q : ℕ) :=
  Submodule.span K (Set.range (fun ij : Cell a b q => dot x y ij.val.1 ij.val.2))

theorem maximal (hb : 0<b) {I : Finset (Cell a b q)} (hi : I.Nonempty) :
    ∃ p∈I,∀ t∈I,t≠p → Prior a b t.val.1 t.val.2 p.val.1 p.val.2 := by
  let wt (t : Cell a b q) := t.val.1*a+t.val.2*b
  obtain ⟨u,hu,hw⟩ := exists_max_image I wt hi
  obtain ⟨p,hp,hf⟩ := exists_max_image (I.filter fun t => wt t=wt u) (fun t => t.val.1)
    ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  refine ⟨p,hp,fun t ht hn => ?_⟩
  rcases (hw t ht).lt_or_eq with hw'|hw'
  · exact Or.inl (hw'.trans_eq he.symm)
  refine Or.inr ⟨hw'.trans he.symm,lt_of_le_of_ne (hf t (mem_filter.mpr ⟨ht,hw'⟩)) ?_⟩
  intro h
  have h' : t.val.1*a+t.val.2*b=p.val.1*a+p.val.2*b := hw'.trans he.symm
  rw [h] at h'
  exact hn (Subtype.ext (Prod.ext h (Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel h'))))

theorem lead (hb : 0<b) (hz : z≠0) (ht : (0,z)∈trace K x y a b q) :
    ∃ c d,Lead K x y a b q c d := by
  obtain ⟨v,hv⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ht
  unfold Finsupp.sum at hv
  have hi : v.support.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at hv
    exact hz (congrArg Prod.snd hv.symm)
  have he : ∑ p∈v.support,v p • (x^p.val.1*y^p.val.2)=0 := by
    simpa only [Prod.fst_sum,Prod.smul_fst,dot] using congrArg Prod.fst hv
  obtain ⟨p,hp,hh⟩ := maximal hb hi
  refine ⟨p.val.1,p.val.2,p.property,?_⟩
  rw [←Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.mp hp)]
  rw [←sum_erase_add _ _ hp,add_eq_zero_iff_neg_eq] at he
  rw [←he]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun t ht' => ?_))
  obtain ⟨hne,hmem⟩ := mem_erase.mp ht'
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_,hh t hmem hne,rfl⟩)

end Pine71.Plane
end
end

/- AsterPlaneRows71 -/
section
/-! A single leading relation reduces all monomials to two boundary strips. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

abbrev Strips (a b c d r : ℕ) := (Fin c × Fin (r/b+1)) ⊕ (Fin (r/a+1) × Fin d)

def value (x y : Φ) (a b c d r : ℕ) : Strips a b c d r → Φ :=
  Sum.elim (fun ij => x^ij.1.val*y^ij.2.val) (fun ij => x^ij.1.val*y^ij.2.val)

def rows (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b c d r : ℕ) :=
  Submodule.span K (Set.range (value x y a b c d r))

instance : Module.Finite K (rows K x y a b c d r) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem count (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b c d r : ℕ) :
    finrank K (rows K x y a b c d r) ≤ c*(r/b+1)+(r/a+1)*d := by
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  refine (Fintype.card_range_le _).trans ?_
  simp [Strips]

theorem Prior.shift (h : Prior a b i j c d) (m n : ℕ) :
    Prior a b (i+m) (j+n) (c+m) (d+n) := by
  unfold Prior at *
  simp only [add_mul]
  omega

theorem Lead.recur (h : Lead K x y a b q c d) (hc : c≤ i) (hd : d≤j)
    (V : Submodule K Φ) (hr : ∀ u v,Prior a b u v i j → x^u*y^v∈V) :
    x^i*y^j∈V := by
  let L := LinearMap.mul K Φ (x^(i-c)*y^(j-d))
  have hh : Lower K x y a b c d ≤ V.comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,v,hp,rfl⟩
    change x^(i-c)*y^(j-d)*(x^u*y^v)∈V
    rw [mul_comm,mul_mul_mul_comm,←pow_add,←pow_add]
    have ht := hp.shift (i-c) (j-d)
    rw [Nat.add_sub_of_le hc,Nat.add_sub_of_le hd] at ht
    exact hr _ _ ht
  have hx : x^(i-c)*y^(j-d)*(x^c*y^d)∈V := hh h.lower
  rwa [mul_comm,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le hc,Nat.add_sub_of_le hd] at hx

theorem Lead.row (h : Lead K x y a b q c d) (ha : 0<a) (hb : 0<b)
    (hr : i*a+j*b≤r) : x^i*y^j∈rows K x y a b c d r := by
  suffices hh : ∀ n i j,n≤r → i*a+j*b=n → x^i*y^j∈rows K x y a b c d r from
    hh _ i j hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n hn =>
    intro i
    induction i using Nat.strong_induction_on with
    | ind i hi =>
      intro j hn' he
      rcases lt_or_ge i c with hc|hc
      · have hj : j≤r/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
        exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl
          (⟨i,hc⟩,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩)
      rcases lt_or_ge j d with hd|hd
      · have hj : i≤r/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
        exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr
          (⟨i,Nat.lt_succ_of_le hj⟩,⟨j,hd⟩),rfl⟩)
      refine h.recur hc hd _ fun u v hv => ?_
      rcases hv with hlt|⟨he',hu⟩
      · exact hn _ (hlt.trans_eq he) _ _ (hlt.le.trans (he.le.trans hn')) rfl
      exact hi _ hu _ hn' (he'.trans he)

end Pine71.Plane
end
end

/- AsterPlaneProjection71 -/
section
/-! Project the polynomial and its last partial onto a plane over the other coordinates. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

def axis (φ : MvPolynomial Coord E →ₐ[E] Φ) (ι : Coord) := φ (MvPolynomial.X ι)

def outside (ι : Coord) := {i : Coord | i ≠ ι ∧ i≠3}

def base (φ : MvPolynomial Coord E →ₐ[E] Φ) (ι : Coord) :=
  IntermediateField.adjoin E (axis φ '' outside ι)

theorem base_axis (φ : MvPolynomial Coord E →ₐ[E] Φ) {j : Coord} (hj : j∈outside ι) :
    axis φ j∈base φ ι := IntermediateField.subset_adjoin _ _ ⟨j,hj,rfl⟩

theorem base_coeff (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hι : ν ι=0) (h₃ : ν 3=0) (e : E) :
    φ (monomial ν e) ∈ base φ ι := by
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod]
  refine (base φ ι).mul_mem ((φ.commutes e).symm ▸ (base φ ι).algebraMap_mem e) ?_
  refine (base φ ι).prod_mem fun j hj => ?_
  rw [map_pow]
  have hn := Finsupp.mem_support_iff.mp hj
  exact pow_mem (base_axis (ι:=ι) (j:=j) φ ⟨fun h => hn (h.symm ▸ hι),fun h => hn (h.symm ▸ h₃)⟩) (ν j)

theorem split_weight (hi : ι ≠ 3) (w₁ : Coord → ℕ) (ν : Coord →₀ ℕ) :
    ν ι*w₁ ι+ν 3*w₁ 3≤ Finsupp.weight w₁ ν := by
  have h : Finsupp.single ι (ν ι)+Finsupp.single 3 (ν 3)+(ν.erase 3).erase ι=ν := by
    rw [add_assoc,add_comm (Finsupp.single 3 _),←add_assoc,
      ←Finsupp.erase_ne hi (f:=ν),Finsupp.single_add_erase,add_comm,Finsupp.single_add_erase]
  have he := congrArg (Finsupp.weight w₁) h
  rw [map_add,map_add,Finsupp.weight_single,Finsupp.weight_single,smul_eq_mul,smul_eq_mul] at he
  exact (Nat.le_add_right _ _).trans_eq he

theorem split_axis (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hi : ι≠3) (ν : Coord →₀ ℕ) (e : E) :
    ∃ k : base φ ι,
      (φ (monomial ν e),φ (pderiv 3 (monomial ν e))) =
      k • dot (axis φ ι) (axis φ 3) (ν ι) (ν 3) := by
  let P := monomial ((ν.erase 3).erase ι) e
  have h₃ : ((ν.erase 3).erase ι) 3=0 := by rw [Finsupp.erase_ne hi.symm,Finsupp.erase_same]
  have hp : pderiv 3 P = 0 := by simp [P,pderiv_monomial,h₃]
  have he : monomial ν e=P*(MvPolynomial.X ι^(ν ι)*MvPolynomial.X 3^(ν 3)) := by
    rw [←mul_assoc,mul_comm P,mul_comm _ (MvPolynomial.X 3 ^ _),
      X_pow_eq_monomial,X_pow_eq_monomial]
    unfold P
    rw [monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul,
      ←Finsupp.erase_ne hi (f:=ν),Finsupp.single_add_erase,Finsupp.single_add_erase]
  refine ⟨⟨φ P,base_coeff φ (Finsupp.erase_same ..) h₃ _⟩,?_⟩
  rw [he,pderiv_mul,pderiv_mul,pderiv_pow,pderiv_pow,hp]
  simp [pderiv_X,hi,dot,axis,Algebra.smul_def]


theorem into_trace (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hi : ι≠3) (hp : WeightCap w₁ r P) :
    (φ P,φ (pderiv 3 P)) ∈ trace (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) r := by
  have he : (φ P,φ (pderiv 3 P)) = ∑ ν∈P.support,
      (φ (monomial ν (P.coeff ν)),φ (pderiv 3 (monomial ν (P.coeff ν)))) := by
    conv_lhs => rw [as_sum P,map_sum,map_sum,map_sum]
    ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  rw [he]
  refine Submodule.sum_mem _ fun ν hν => ?_
  obtain ⟨k,hk⟩ := split_axis φ hi ν (P.coeff ν)
  rw [hk]
  exact Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨(ν ι,ν 3),(split_weight hi w₁ ν).trans (hp ν hν)⟩,rfl⟩))

theorem exists_lead (hi : ι≠3) (hb : 0<w₁ 3) (hp : WeightCap w₁ q H)
    (he : φ H=0) (hn : φ (pderiv 3 H)≠0) :
    ∃ c d,Lead (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) q c d := by
  have hh := into_trace φ hi hp
  rw [he] at hh
  exact lead hb hn hh

end Pine71.Plane
end
end

/- AsterPlaneMatroid71 -/
section
/-! Every independent coordinate hyperplane can be used for testing algebraic constancy. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

def first (φ : MvPolynomial Coord E →ₐ[E] Φ) (i : Fin 3) := axis φ i.castSucc

theorem independent (hp : Banner.principal φ H) (hn : φ (pderiv 3 H)≠0) :
    AlgebraicIndependent E (first φ) := by
  have he : MvPolynomial.aeval (first φ) = φ.comp (Projection.lower E) := by
    ext i
    simp [first,axis,Projection.lower]
  rw [algebraicIndependent_iff,he]
  intro F hF
  by_contra h
  have h₀ : Projection.lower E F≠0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr h
  exact Projection.independent h₀ (Projection.lower_degree3 _)
    (show pderiv 3 H≠0 by intro e;exact hn (by rw [e,map_zero]))
    (Ideal.mem_span_singleton.mpr ((hp _).mp hF))

theorem base_eq (φ : MvPolynomial Coord E →ₐ[E] Φ) (i : Fin 3) :
    base φ i.castSucc = IntermediateField.adjoin E (first φ '' ({i}ᶜ : Set (Fin 3))) := by
  unfold base
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hji,hj₃⟩ := hj
    let k : Fin 3 := ⟨j.val,by omega⟩
    have he : k.castSucc=j := Fin.ext rfl
    refine ⟨k,fun h => hji (he.symm.trans (congrArg Fin.castSucc h)),?_⟩
    rw [first,he]
  rintro ⟨j,hj,rfl⟩
  exact ⟨j.castSucc,⟨fun h => hj (Fin.castSucc_injective 3 h),by fin_cases j <;> decide⟩,rfl⟩

theorem axis_trans (hi : AlgebraicIndependent E (first φ)) (i : Fin 3) :
    Transcendental (base φ i.castSucc) (axis φ i.castSucc) := by
  rw [base_eq,IntermediateField.transcendental_adjoin_iff]
  exact hi.transcendental_adjoin (i:=i) (by simp)

open AlgebraicIndependent in
theorem intersect {I : Type} [Nonempty I] {u : I → Φ} (hu : AlgebraicIndependent E u)
    (hz : ∀ i,IsAlgebraic (IntermediateField.adjoin E (u '' ({i}ᶜ : Set I))) z) :
    IsAlgebraic E z := by
  let B (i : I) := u '' ({i}ᶜ : Set I)
  have hb : (matroid E Φ).Indep (⋃ i,B i) :=
    (matroid_indep_iff.mpr hu.to_subtype_range).subset
      (Set.iUnion_subset fun _ => Set.image_subset_range _ _)
  have he : (⋂ i,B i)=∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨j,_,rfl⟩ := Set.mem_iInter.mp hx (Classical.arbitrary I)
    obtain ⟨k,hk,he⟩ := Set.mem_iInter.mp hx j
    exact hk (hu.injective he)
  have hc : z∈ (matroid E Φ).closure (⋂ i,B i) := by
    rw [Matroid.closure_iInter_eq_iInter_closure_of_iUnion_indep B hb]
    refine Set.mem_iInter.mpr fun i => ?_
    rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (hz i)
  rw [he,matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty] at hc
  exact Subalgebra.isAlgebraic_of_isAlgebraic_bot hc

theorem descend (hi : AlgebraicIndependent E (first φ))
    (hz : ∀ i : Fin 3,IsAlgebraic (base φ i.castSucc) z) : IsAlgebraic E z := by
  exact intersect hi (fun i => by rw [←base_eq];exact hz i)

end Pine71.Plane
end
end

/- AsterPlaneCapacity71 -/
section
/-! Over the remaining coordinates, a filtered section has at most linear dimension. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

structure Cut (φ : MvPolynomial Coord E →ₐ[E] Φ) (ι : Coord) (w₁ : Coord → ℕ) (q : ℕ) : Prop where
  diff : ι≠3
  pos₁ : 0<w₁ ι
  pos₂ : 0<w₁ 3
  leads : ∃ c d,Lead (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) q c d

theorem make_cut (hi : ι≠3) (ha : 0<w₁ ι) (hb : 0<w₁ 3) (hp : WeightCap w₁ q H)
    (he : φ H=0) (hn : φ (pderiv 3 H)≠0) : Cut φ ι w₁ q :=
  ⟨hi,ha,hb,exists_lead hi hb hp he hn⟩

theorem Lead.rows (h : Lead K x y a b q c d) (ha : 0<a) (hb : 0<b)
    {z z' : Φ} (hz : (z,z')∈trace K x y a b r) : z∈Plane.rows K x y a b c d r := by
  have hs : trace K x y a b r ≤ (Plane.rows K x y a b c d r).comap (LinearMap.fst K Φ Φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ij,rfl⟩
    exact h.row ha hb ij.property
  exact hs hz

theorem strip_bound (ha : 0<a) (hb : 0<b) (hq : c*a+d*b≤q) (r : ℕ) :
    (c*(r/b+1)+(r/a+1)*d)*(a*b) ≤ q*(r+a*b) := by
  have h₁ : r/b*b+b ≤ r+a*b := Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.le_mul_of_pos_left _ ha)
  have h₂ : r/a*a+a ≤ r+a*b := Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.le_mul_of_pos_right _ hb)
  calc
    _ = c*a*(r/b*b+b)+d*b*(r/a*a+a) := by ring
    _ ≤ c*a*(r+a*b)+d*b*(r+a*b) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ ≤ _ := by rw [←add_mul];exact Nat.mul_le_mul_right _ hq

theorem Cut.capacity {J : Type} [Fintype J] {u : J → Φ}
    (hc : Cut φ ι w₁ q) (hl : LinearIndependent (base φ ι) u)
    (hu : ∀ j,u j∈sheet φ w₁ w₂ r s) :
    Fintype.card J*(w₁ ι*w₁ 3) ≤ q*(r+w₁ ι*w₁ 3) := by
  obtain ⟨c,d,h⟩ := hc.leads
  have hs : Submodule.span (base φ ι) (Set.range u) ≤
      rows (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) c d r := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨P,hP,_,he⟩ := hu j
    rw [←he]
    exact h.rows hc.pos₁ hc.pos₂ (into_trace φ hc.diff hP)
  have ht := (Submodule.finrank_mono hs).trans (count ..)
  rw [finrank_span_eq_card hl] at ht
  exact (Nat.mul_le_mul_right _ ht).trans (strip_bound hc.pos₁ hc.pos₂ h.fits r)

end Pine71.Plane
end
end

/- AsterPlaneRibbon71 -/
section
/-! Bound independent products by passing to large powers with one shared denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

def Ribbon (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ : Coord → ℕ) (z : Φ) (m t : ℕ) :=
  ∃ c,∀ n : ℕ,∃ d : Φ,d≠0 ∧ ∀ i≤n*m,d*z^i∈sheet φ w₁ w₁ (n*t+c) (n*t+c)

theorem ribbon_axis (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ : Coord → ℕ) (ι : Coord) :
    Ribbon φ w₁ (axis φ ι) 1 (w₁ ι) := by
  refine ⟨0,fun n => ⟨1,one_ne_zero,fun i hi => ?_⟩⟩
  rw [Nat.mul_one] at hi
  rw [one_mul,add_zero]
  have hc : WeightCap w₁ (n*w₁ ι) (MvPolynomial.X ι^i : MvPolynomial Coord E) :=
    ((WeightCap.var ι).pow i).mono (Nat.mul_le_mul_right _ hi)
  exact ⟨_,hc,hc,map_pow ..⟩

theorem natural_coeff (hc : ∀ n : ℕ,n*a ≤ n*b+c) : a≤b := by
  by_contra! he
  have hh := Nat.mul_le_mul_left (c+1) (show b+1≤a from he)
  rw [Nat.mul_succ] at hh
  have hh' := hh.trans (hc (c+1))
  omega

theorem independent_times {J : Type} {u : J → Φ} (hu : LinearIndependent K u) (hx : x≠0) :
    LinearIndependent K (fun j => x*u j) :=
  hu.map' (LinearMap.mul K Φ x) (LinearMap.ker_eq_bot.mpr
    (fun _ _ he => mul_left_cancel₀ hx he))

theorem Cut.width_bound (hc : Cut φ ι w₁ q) (hφ : Fractions φ.toRingHom)
    (hz : Ribbon φ w₁ z m t) {u : Fin l → Φ}
    (hi : ∀ r,LinearIndependent (base φ ι) (fun p : Fin l × Fin r => u p.1*z^p.2.val)) :
    l*m*(w₁ ι*w₁ 3) ≤ q*t := by
  obtain ⟨c,hs⟩ := hz
  obtain ⟨a,y,hy,_,hu⟩ := clears (w₁:=w₁) (w₂:=w₁) hφ
    (S:=Submodule.span E (Set.range u)) (Submodule.fg_span (Set.finite_range _))
  apply natural_coeff (c:=q*(a+c+w₁ ι*w₁ 3))
  intro n
  obtain ⟨d,hd,hv⟩ := hs n
  have he := hc.capacity (w₂:=w₁) (r:=a+(n*t+c)) (s:=a+(n*t+c))
    (independent_times (hi (n*m)) (mul_ne_zero hy hd)) (fun p => by
      change y*d*(u p.1*z^p.2.val)∈_
      rw [mul_mul_mul_comm]
      exact combine (hu _ (Submodule.subset_span (Set.mem_range_self p.1))) (hv _ p.2.isLt.le))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  convert he using 1 <;> ring

end Pine71.Plane
end
end

/- AsterPlaneSpread71 -/
section
/-! A coefficient of a monic factor supplies a ribbon whose length is the factor multiplicity. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

theorem factor_member (E : Type) [Field E] [Algebra E Φ] (hh : h≠0) (hf : f∈parts h)
    (i n j : ℕ) (hj : j≤n*copies h f) :
    h.leadingCoeff^n*f.coeff i^j ∈ spread E h^n := by
  unfold Pool.spread
  rw [mul_pow,←prod_pow]
  refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _) ?_
  rw [←Finset.prod_erase_mul _ _ hf]
  have he : (1:Φ) ∈ ∏ g∈(parts h).erase f,(cloud E g ^ copies h g)^n := by
    refine product_one fun g hg => ?_
    have hm := monic_cloud E (good hh (mem_of_mem_erase hg)).2.1
    simpa using Submodule.pow_mem_pow _ (Submodule.pow_mem_pow _ hm (copies h g)) n
  have ht : f.coeff i^j∈ (cloud E f ^ copies h f)^n := by
    rw [←pow_mul,mul_comm (copies h f)]
    exact one_up (monic_cloud E (good hh hf).2.1) hj
      (Submodule.pow_mem_pow _ (cloud_coeff E f i) j)
  simpa only [one_mul] using Submodule.mul_mem_mul he ht

theorem ribbon_factor (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hp : cloud E h≤sheet φ w₁ w₁ t t) (i : ℕ) :
    Ribbon φ w₁ (f.coeff i) (copies h f) t := by
  obtain ⟨y,c,hy,hs⟩ := asymptotic_spread hφ hh hp
  refine ⟨c,fun n => ⟨y*h.leadingCoeff^n,mul_ne_zero hy
    (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh)),fun j hj => ?_⟩⟩
  rw [mul_assoc]
  exact hs n _ (factor_member E hh hf i n j hj)

theorem ribbon_total (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hp : h∈Banner.roof φ l a b n) (i : ℕ) :
    Ribbon φ (fun _ => 1) (f.coeff i) (copies h f) a := by
  apply ribbon_factor hφ hh hf _ i
  refine cloud_le.mpr fun j => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 j
  have hv : WeightCap (fun _ => 1) a P := by
    intro x hx
    rw [←Finsupp.degree_eq_weight_one]
    exact (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).1
  exact ⟨P,hv,hv,he⟩

end Pine71.Plane
end
end

/- AsterPlaneTensor71 -/
section
/-! Independent powers over a field remain independent blocks over a smaller field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

theorem trans_powers (hx : Transcendental K x) (r : ℕ) :
    LinearIndependent K (fun i : Fin r => x^i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have he : ∑ j : Fin r,Polynomial.C (f j)*Polynomial.X^j.val=0 := by
    apply transcendental_iff_injective.mp hx
    simpa only [map_sum,map_mul,map_pow,map_zero,Polynomial.aeval_C,Polynomial.aeval_X]
      using (show (Polynomial.aeval x) (∑ j : Fin r,Polynomial.C (f j)*Polynomial.X^j.val)=
        (Polynomial.aeval x) (0:Polynomial K) by
          simpa only [map_sum,map_mul,map_pow,map_zero,Polynomial.aeval_C,Polynomial.aeval_X,
            Algebra.smul_def] using hf)
  have ht := congrArg (fun p : Polynomial K => p.coeff i.val) he
  simpa [Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using ht

theorem tensor {I J : Type} [Fintype I] [Fintype J] {u : I → Φ} {v : J → Φ}
    {L : IntermediateField K Φ} (hu : LinearIndependent L u) (hv : LinearIndependent K v)
    (hm : ∀ j,v j∈L) :
    LinearIndependent K (fun ij : I×J => u ij.1*v ij.2) := by
  rw [Fintype.linearIndependent_iff] at hu hv ⊢
  intro f hf ij
  have h (i : I) : (∑ j : J,f (i,j) • v j)∈L :=
    L.sum_mem (fun j _ => by
      rw [Algebra.smul_def]
      exact L.mul_mem (L.algebraMap_mem _) (hm j))
  let d (i : I) : L := ⟨_,h i⟩
  have hd : ∑ i,d i • u i=0 := by
    rw [Fintype.sum_prod_type] at hf
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) hf
    change (∑ j : J,f (i,j) • v j)*u i=_
    rw [sum_mul]
    exact sum_congr rfl (fun j _ => by rw [smul_mul_assoc,mul_comm])
  have he : ∑ j : J,f (ij.1,j) • v j=0 := congrArg Subtype.val (hu d hd ij.1)
  exact hv _ he ij.2

theorem tensor_reverse {I J : Type} [Fintype I] [Fintype J] {u : I → Φ} {v : J → Φ}
    {L : IntermediateField K Φ} (hu : LinearIndependent L u) (hv : LinearIndependent K v)
    (hm : ∀ j,v j∈L) :
    LinearIndependent K (fun ij : J×I => v ij.1*u ij.2) := by
  simpa only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,mul_comm]
    using (tensor hu hv hm).comp Prod.swap (Equiv.prodComm J I).injective

end Pine71.Plane
end
end

/- AsterPlaneDerive71 -/
section
/-! A derivative killing the base separates the first characteristic-many powers of a moving element. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

def Quiet (K : Type) [Field K] [Algebra K Φ] (δ : Derivation ℤ Φ Φ) :=
  ∀ k,δ (algebraMap K Φ k)=0

theorem Quiet.adjoin (hd : Quiet K δ) {s : Set Φ} (hs : ∀ y∈s,δ y=0) :
    Quiet (IntermediateField.adjoin K s) δ := by
  intro z
  change δ z.val=0
  refine IntermediateField.adjoin_induction (F:=K) (motive:=fun v _ => δ v=0)
    hs hd ?_ ?_ ?_ z.property
  · intro x y _ _ hx hy
    rw [map_add,hx,hy,add_zero]
  · intro x _ hx
    rw [Derivation.leibniz_inv,hx]
    simp
  intro x y _ _ hx hy
  rw [δ.leibniz,hx,hy,smul_zero,smul_zero,add_zero]

theorem Quiet.step (hd : Quiet K δ) (c : K) (i : ℕ) (x : Φ) :
    δ (c • (x^(i+1))) = δ x * ((c*(↑(i+1:ℕ):K)) • x^i) := by
  rw [Algebra.smul_def,Algebra.smul_def,δ.leibniz,δ.leibniz_pow,hd,map_mul,map_natCast,
    smul_zero,add_zero,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,Nat.add_sub_cancel]
  ring

theorem Quiet.powers [CharP Φ p] (hd : Quiet K δ) (hx : δ x≠0)
    (hn : n≤p) : LinearIndependent K (fun i : Fin n => x^i.val) := by
  induction n with
  | zero => rw [Fintype.linearIndependent_iff];intro _ _ i;exact Fin.elim0 i
  | succ n ih =>
    rw [Fintype.linearIndependent_iff]
    intro f hf
    let g (i : Fin n) : K := f i.succ * (↑(i.val+1:ℕ):K)
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero] at hf
    have he : ∑ i : Fin n,g i • x^i.val=0 := by
      apply mul_left_cancel₀ hx
      rw [mul_zero,Finset.mul_sum]
      have h := congrArg δ hf
      rw [map_add,map_sum,map_zero,Algebra.smul_def,mul_one,hd,zero_add] at h
      exact Eq.trans (sum_congr rfl fun i _ => (hd.step (f i.succ) i.val x).symm) h
    have hg := Fintype.linearIndependent_iff.mp (ih (by omega)) g he
    have hs (i : Fin n) : f i.succ=0 := by
      have h₀ : (↑(i.val+1:ℕ):K)≠0 := by
        intro h
        have h' := congrArg (algebraMap K Φ) h
        rw [map_natCast,map_zero] at h'
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          ((CharP.cast_eq_zero_iff Φ p _).mp h')
      exact (mul_eq_zero.mp (hg i)).resolve_right h₀
    exact Fin.cases (by simpa [hs,Algebra.smul_def] using hf) hs

end Pine71.Plane
end
end

/- AsterPlaneVariation71 -/
section
/-! Derivatives detect variations larger than the permitted filtered dimension in characteristic p. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

theorem trans_block {u : Fin l → Φ} (hx : Transcendental K x)
    (hu : LinearIndependent (IntermediateField.adjoin K {x}) u) (r : ℕ) :
    LinearIndependent K (fun p : Fin l × Fin r => u p.1*x^p.2.val) :=
  tensor hu (trans_powers hx r)
    (fun i => pow_mem (IntermediateField.mem_adjoin_simple_self K x) i.val)

theorem algebraic_block [CharP Φ p] (hx : Transcendental K x)
    (hz : IsAlgebraic K z) (hd : Quiet K δ) (hv : δ z≠0)
    (hl : l≤p) (r : ℕ) :
    LinearIndependent K (fun p : Fin l × Fin r => z^p.1.val*x^p.2.val) := by
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {z}) :=
    IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  exact tensor_reverse (trans_powers (hx.extendScalars (IntermediateField.adjoin K {z})) r)
    (hd.powers hv hl) (fun i => pow_mem (IntermediateField.mem_adjoin_simple_self K z) i.val)

theorem Cut.fixed [CharP Φ p] (hc : Cut φ ι w₁ q) (hφ : Fractions φ.toRingHom)
    (ht : Transcendental (base φ ι) (axis φ ι)) (hq : q<p)
    (hd : Quiet (base φ ι) δ) (hz : IsAlgebraic (base φ ι) z) : δ z=0 := by
  by_contra hv
  have hh := hc.width_bound hφ (ribbon_axis φ w₁ ι) (u:=fun i : Fin p => z^i.val)
    (algebraic_block ht hz hd hv le_rfl)
  have he := Nat.mul_lt_mul_of_pos_right hq hc.pos₁
  rw [Nat.mul_one,←Nat.mul_assoc] at hh
  exact he.not_ge ((Nat.le_mul_of_pos_right _ hc.pos₂).trans hh)

theorem Cut.algebraic [CharP Φ p] (hc : Cut φ ι w₁ q)
    (hφ : Fractions φ.toRingHom) (hr : Ribbon φ w₁ z m t) (hm : 0<m) (hq : q*t<p)
    (hd : Quiet (base φ ι) δ) (hz : δ z=0) (hx : δ x≠0) :
    IsAlgebraic (base φ ι) z := by
  by_contra ht
  have hv : Quiet (IntermediateField.adjoin (base φ ι) {z}) δ :=
    hd.adjoin (by rintro _ rfl;exact hz)
  have hh := hc.width_bound hφ hr (u:=fun i : Fin p => x^i.val)
    (trans_block ht (hv.powers hx le_rfl))
  exact hq.not_ge ((Nat.le_mul_of_pos_right _ hm).trans
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hc.pos₁ hc.pos₂)).trans hh))

end Pine71.Plane
end
end

/- AsterPlanePartial71 -/
section
/-! A free partial derivative and the normalized jet derivative extend to the section field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

structure Partial (φ : MvPolynomial Coord E →ₐ[E] Φ) (ι : Coord) (δ : Derivation ℤ Φ Φ) : Prop where
  quiet : Quiet E δ
  own : δ (axis φ ι)=1
  rest : ∀ i∈outside ι,δ (axis φ i)=0

theorem Partial.base (hd : Partial φ ι δ) : Quiet (Plane.base φ ι) δ :=
  hd.quiet.adjoin (by rintro _ ⟨i,hi,rfl⟩;exact hd.rest i hi)

def transverse (H : MvPolynomial Coord E) :
    Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E) :=
  pderiv 3 H • (pderiv (R:=E) (σ:=Coord) 2).restrictScalars ℤ - pderiv 2 H • (pderiv (R:=E) (σ:=Coord) 3).restrictScalars ℤ

theorem transverse_apply (H P : MvPolynomial Coord E) :
    transverse H P=pderiv 3 H*pderiv 2 P-pderiv 2 H*pderiv 3 P := rfl

theorem last_partial (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) : ∃ δ,Partial φ 2 δ := by
  have ht : Tangent (transverse H) (RingHom.ker φ.toRingHom) := by
    rw [ker_span hp]
    apply Tangent.principal
    rw [transverse_apply,mul_comm,sub_self]
    exact Ideal.zero_mem _
  obtain ⟨D,hD⟩ := hφ.extend ht
  let z := φ (pderiv 3 H)
  have he (P : MvPolynomial Coord E) :
      (z⁻¹ • D) (φ P)=z⁻¹ * φ (transverse H P) := congrArg (z⁻¹ * ·) (hD P)
  refine ⟨z⁻¹ • D,?_,?_,?_⟩
  · intro c
    rw [←φ.commutes,he,transverse_apply]
    change z⁻¹*φ (pderiv 3 H*pderiv 2 (C c)-pderiv 2 H*pderiv 3 (C c))=0
    simp
  · rw [axis,he,transverse_apply]
    simpa [pderiv_X,z] using inv_mul_cancel₀ hn
  intro i hi
  obtain ⟨hi,hj⟩ := hi
  rw [axis,he,transverse_apply]
  simp [pderiv_X,hi,hj]

structure Flow (φ : MvPolynomial Coord E →ₐ[E] Φ) (d₀ : Derivation ℤ E E)
    (D₀ : Derivation ℤ Φ Φ) : Prop where
  start : ∀ c,D₀ (algebraMap E Φ c)=algebraMap E Φ (d₀ c)
  next : ∀ i : Coord,∀ h : i<3,D₀ (axis φ i)=axis φ ⟨i.val+1,by omega⟩

theorem has_flow (hd : Follows φ H d₀ δ) (hn : φ (pderiv 3 H)≠0) :
    ∃ D₀,Flow φ d₀ D₀ ∧ ∀ z,δ z=0 → D₀ z=0 := by
  let z := φ (pderiv 3 H)
  have he (P : MvPolynomial Coord E) :
      (z⁻¹ • δ) (φ P)=z⁻¹*φ (Deck.shift d₀ H P) := congrArg (z⁻¹ * ·) (hd P)
  refine ⟨z⁻¹ • δ,⟨?_,?_⟩,fun x hx => by rw [smul_apply,hx,smul_zero]⟩
  · intro c
    rw [←φ.commutes,←φ.commutes,he,Deck.shift,Implicit.delta]
    change z⁻¹*φ (dr d₀ _ _ (C c))=φ (C (d₀ c))
    rw [dr_C,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  intro i hi
  rw [axis,he,Deck.shift,Implicit.delta,dr_X,Implicit.W,ite_eq_right hi.ne,sub_zero,
    after,dite_eq_left hi,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  rfl

end Pine71.Plane
end
end

end
end UnitArc028

section UnitJointToll
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem moving_gain_exact (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l)
    (ha : 0<lift v μ z f) (hb : a≤copies h f) (he : coeffDer δ f≠0) :
    Holds v (moving δ h l a) ((a:ℚ)*copies h f) := by
  have step (g) (hg : g ∈ parts h) :
      Holds v (trial δ h g l^quota δ h a g)
        (l*(copies h g*score v 0 g)+(if g=f then ((a:ℚ)*copies h f) else 0)) := by
    by_cases hgf : g=f
    · subst g
      rw [quota,ite_eq_left ⟨hb,he⟩,ite_eq_left rfl]
      refine ((strong_trial hv hz hc hμ hu hh hf hl ha).pow a).mono ?_
      have h₁ : (a:ℚ)≤copies h f := by exact_mod_cast hb
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg a)
      have h₃ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
        (monic_nonpos v (good hh hf).2.1)
      have h₄ := mul_le_mul_of_nonpos_right h₁ h₃
      linarith only [h₄]
    rw [ite_eq_right hgf,add_zero]
    refine ((basic_trial hv hu g l).pow (quota δ h a g)).mono ?_
    have h₁ : (quota δ h a g:ℚ)≤copies h g := by exact_mod_cast (quota_le δ h a g).1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
      (monic_nonpos v (good hh hg).2.1)
    rw [mul_left_comm (l:ℚ)]
    exact mul_le_mul_of_nonpos_right h₁ h₂
  have hs := Holds.prod step
  rw [sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
  refine (((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
  rw [score_sum _ hh] at h₁
  linarith only [h₁]

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Local.combined (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
      v.val (collision h l) ≤ x → v.val (moving δ h l (a+1)) ≤ y →
      collision h l ≠ 0 → moving δ h l (a+1) ≠ 0 →
      (a:ℚ) < τ → 1 ≤ x/(μ*τ*(τ-a)) + y/((a+1:ℚ)*τ) := by
  intro x y hx hy hxy hyx hn₁ hn₂ hlt
  have ht := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have h₁ := mul_pos (mul_pos hμ ht) (sub_pos.mpr hlt)
  have h₂ : 0 < (a+1:ℚ)*τ := by positivity
  have h₃ := hv.sloped hz hh hu hs
  by_cases ht' : free v μ z h a
  · have hr := (retained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
    exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
  let F := (parts h).filter (fun f => 0 < lift v μ z f)
  have ha' : ∃ f ∈ F, a < copies h f := by
    unfold free at ht'
    push Not at ht'
    obtain ⟨f,hf,hg,hb⟩ := ht'
    exact ⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
  obtain ⟨g,hg,hb⟩ := ha'
  obtain ⟨f,hf,hmax⟩ := exists_max_image F (copies h) ⟨g,hg⟩
  have hb' := hb.trans_le (hmax g hg)
  obtain ⟨hf,hg⟩ := mem_filter.mp hf
  have hfree : free v μ z h (copies h f) := fun j hj pos =>
    hmax j (mem_filter.mpr ⟨hj,pos⟩)
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb'))
  have hm' := (moving_gain_exact hd hz hc hμ hu hh hf hl hg
    (show a+1≤copies h f from hb') hd' hn₂).trans hyx
  rw [Nat.cast_add,Nat.cast_one] at hm'
  have hz₁ : (copies h f:ℚ)/τ ≤ y/((a+1:ℚ)*τ) := by
    rw [le_div_iff₀ h₂]
    field_simp
    linarith only [hm']
  by_cases ht'' : (copies h f:ℚ)≤τ
  · have hc' := (retained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
    have hz₂ : (τ-copies h f)/τ ≤ x/(μ*τ*(τ-a)) := by
      rw [le_div_iff₀ h₁]
      calc
        _ = μ*(τ-copies h f)*(τ-a) := by field_simp
        _ ≤ μ*(τ-copies h f)*τ := mul_le_mul_of_nonneg_left (by simp)
          (mul_nonneg hμ.le (sub_nonneg.mpr ht''))
        _ ≤ x := by linarith only [hc']
    refine le_trans ?_ (add_le_add hz₂ hz₁)
    rw [← add_div,sub_add_cancel,div_self ht.ne']
  exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le)
    (le_trans ((one_le_div ht).mpr (le_of_not_ge ht'')) hz₁)

end Pine71.Gauge
end
end UnitJointToll

section UnitJointDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

theorem Setting.totalOrder (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hp : Asymptotic φ B₀.S B₀.T a b S) (hm : x∈S) (hx : x≠0)
    (hs : I₁⊆I₀) :
    (∑ z∈I₁,(v₀ z).val x) ≤ A₀/720 * charge B₀ l₀ b₀ u₀ a b := by
  obtain ⟨y,c,hy,hp⟩ := hp
  refine coefficient_le (c:=∑ z∈I₁,(v₀ z).val y) (d:=A₀/720 * charge B₀ l₀ b₀ u₀ c c) ?_
  intro n
  have hn := mul_ne_zero hy (pow_ne_zero n hx)
  have hu := hb.order_bound (hp n _ (Submodule.pow_mem_pow _ hm n)) hn hs
  rw [charge_add,charge_mul] at hu
  have hv' : (∑ z∈I₁,((v₀ z).val y+n*(v₀ z).val x)) ≤ ∑ z∈I₁,(v₀ z).val (y*x^n) :=
    Finset.sum_le_sum fun z hz => ((Holds.self _ _).mul ((Holds.self (v₀ z) x).pow n)) hn
  rw [sum_add_distrib,←mul_sum] at hv'
  linarith only [hu,hv']

theorem Setting.sumPlus (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hp : Asymptotic φ B₀.S B₀.T a b S) (hm : x∈S) (hx : x≠0)
    (hs : I₁⊆I₀) :
    (∑ z∈I₁,max 0 ((v₀ z).val x)) ≤ A₀/720 * charge B₀ l₀ b₀ u₀ a b := by
  have ht := hb.totalOrder hp hm hx
    ((filter_subset (fun z => 0 ≤ (v₀ z).val x) I₁).trans hs)
  rw [sum_filter] at ht
  simpa only [max_def] using ht

def shared (l k : ℕ) (μ τ M N : ℚ) :=
  (l:ℚ)+2*l*M/(μ*τ*(τ-k))+(2*l*M+(k+1:ℚ)*l*N)/((k+1:ℚ)*τ)

variable {d₀ : Derivation ℤ E E}

theorem Setting.combined [CharP Φ 2130706433]
    (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hf : Fractions φ.toRingHom) (hd : Follows φ H d₀ δ)
    (hi : Function.Injective ζ) (hz : ∀ z,d₀ (ζ z)=0)
    (ha : ∀ z∈I₀,Aligned d₀ (j₀ z) 3) (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hh : h≠0) (hp : h∈Banner.roof φ l a b n) (hl : l<2130706433)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hguard : Guarded E δ h k)
    (hslant : ∀ z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h) :
    (I₀.card:ℚ) ≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t) := by
  have hcap := main_cap hb.scene.standard hp
  have hlen := (Banner.mem_palette.mp hp).1
  let I := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))≠0
  let J₀ := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))=0
  have hsI : I ⊆ I₀ := filter_subset ..
  have ht₀ : J₀.card ≤ l := by
    have hg := (algebraMap E Φ).injective.comp hi
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
      (fun z hz => (mem_filter.mp hz).2)).trans hlen
  have hsplit : J₀.card + I.card = I₀.card :=
    card_filter_add_card_filter_not (s:=I₀) _
  have hg := hd.growth hb.scene.standard hb.model.law hs ht hcap
  have he := collision_ne hh (hlen.trans_lt hl) l
  have he' := moving_ne hh (hlen.trans_lt hl) hlen δ (k+1)
  have hx := hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
    (collision_space E hh hlen) he hsI
  have hy := hb.sumPlus (moving_cost hf hh hlen (k+1) hcap hg)
    (moving_space E hh δ l (k+1)) he' hsI
  rw [charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  rw [charge_add,charge_mul,charge_mul] at hy
  push_cast at hy
  let L := collision h l
  let R := moving δ h l (k+1)
  let x := fun z => max 0 ((v₀ z).val L)
  let y := fun z => max 0 ((v₀ z).val R)
  have h₁ : (∑ z∈I,x z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b := by
    unfold ticket x L
    linarith only [hx]
  have h₂ : (∑ z∈I,y z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
      (k+1:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t := by
    unfold ticket y R
    linarith only [hy]
  have h₃ : ∀ z ∈ I, 1 ≤ x z/(μ*τ*(τ-k)) + y z/((k+1:ℚ)*τ) := by
    intro z hI
    obtain ⟨hZ,hne⟩ := mem_filter.mp hI
    have hv := hb.points z hZ
    have hh₀ := hb.scene.orders z hZ
    rw [thick_one,aeval_eq_eval] at hh₀
    exact hv.combined (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
      (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
      hguard hk.le hτ (hslant z hZ) (x z) (y z)
      (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk
  have h₄ := sum_le_sum h₃
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
  have hpτ := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  rw [←hsplit,Nat.cast_add,shared,add_assoc]
  refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
  exact div_le_div_of_nonneg_right h₂ (by positivity)

end Pine71.Deck
end
end UnitJointDeck

section UnitFacetToll
set_option autoImplicit false

section FacetToll
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Gauge
open Pool
open Finset Polynomial Module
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

theorem Local.facet (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
      v.val (collision h l) ≤ x → v.val (moving δ h l (a+1)) ≤ y →
      collision h l ≠ 0 → moving δ h l (a+1) ≠ 0 →
      0<a → (a:ℚ) < τ → 1 ≤ x/(μ*(2*a)*(τ-a)) + y/((a+1:ℚ)*τ) := by
  intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
  have ht := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have h₁ := mul_pos (mul_pos hμ (show (0:ℚ)<2*a by positivity)) (sub_pos.mpr hlt)
  have h₂ : 0 < (a+1:ℚ)*τ := by positivity
  have h₃ := hv.sloped hz hh hu hs
  by_cases ht' : free v μ z h a
  · have hr := (strongRetained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
    exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
  let F := (parts h).filter (fun f => 0 < lift v μ z f)
  have ha' : ∃ f ∈ F, a < copies h f := by
    unfold free at ht'
    push Not at ht'
    obtain ⟨f,hf,hg,hb⟩ := ht'
    exact ⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
  obtain ⟨g,hg,hb⟩ := ha'
  obtain ⟨f,hf,hmax⟩ := exists_max_image F (copies h) ⟨g,hg⟩
  have hb' := hb.trans_le (hmax g hg)
  obtain ⟨hf,hg⟩ := mem_filter.mp hf
  have hfree : free v μ z h (copies h f) := fun j hj pos =>
    hmax j (mem_filter.mpr ⟨hj,pos⟩)
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb'))
  have hm' := (moving_gain_exact hd hz hc hμ hu hh hf hl hg
    (show a+1≤copies h f from hb') hd' hn₂).trans hyx
  rw [Nat.cast_add,Nat.cast_one] at hm'
  have hz₁ : (copies h f:ℚ)/τ ≤ y/((a+1:ℚ)*τ) := by
    rw [le_div_iff₀ h₂]
    field_simp
    linarith only [hm']
  by_cases ht'' : (copies h f:ℚ)≤τ
  · have hc' := (retained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
    have hz₂ : (τ-copies h f)/τ ≤ x/(μ*(2*a)*(τ-a)) := by
      rw [le_div_iff₀ h₁]
      have hq : (2:ℚ)*a*(τ-a)≤τ*τ := by
        nlinarith only [sq_nonneg (τ-a),sq_nonneg (a:ℚ)]
      calc
        _ = μ*(τ-copies h f)*(2*a*(τ-a))/τ := by field_simp
        _ ≤ μ*(τ-copies h f)*(τ*τ)/τ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq
            (mul_nonneg hμ.le (sub_nonneg.mpr ht''))) ht.le
        _ = μ*τ*(τ-copies h f) := by field_simp
        _ ≤ x := hc'
    refine le_trans ?_ (add_le_add hz₂ hz₁)
    rw [← add_div,sub_add_cancel,div_self ht.ne']
  exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le)
    (le_trans ((one_le_div ht).mpr (le_of_not_ge ht'')) hz₁)

end Pine71.Gauge
end
end FacetToll

section FacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Pine71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

def sharpened (l k : ℕ) (μ τ M N : ℚ) :=
  (l:ℚ)+2*l*M/(μ*(2*k)*(τ-k))+(2*l*M+(k+1:ℚ)*l*N)/((k+1:ℚ)*τ)

variable {d₀ : Derivation ℤ E E}

theorem Setting.facet [CharP Φ 2130706433]
    (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hf : Fractions φ.toRingHom) (hd : Follows φ H d₀ δ)
    (hi : Function.Injective ζ) (hz : ∀ z,d₀ (ζ z)=0)
    (ha : ∀ z∈I₀,Aligned d₀ (j₀ z) 3) (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hh : h≠0) (hp : h∈Banner.roof φ l a b n) (hl : l<2130706433)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hguard : Guarded E δ h k)
    (hslant : ∀ z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h) :
    (I₀.card:ℚ) ≤ sharpened l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t) := by
  have hcap := main_cap hb.scene.standard hp
  have hlen := (Banner.mem_palette.mp hp).1
  let I := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))≠0
  let J₀ := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))=0
  have hsI : I ⊆ I₀ := filter_subset ..
  have ht₀ : J₀.card ≤ l := by
    have hg := (algebraMap E Φ).injective.comp hi
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
      (fun z hz => (mem_filter.mp hz).2)).trans hlen
  have hsplit : J₀.card + I.card = I₀.card :=
    card_filter_add_card_filter_not (s:=I₀) _
  have hg := hd.growth hb.scene.standard hb.model.law hs ht hcap
  have he := collision_ne hh (hlen.trans_lt hl) l
  have he' := moving_ne hh (hlen.trans_lt hl) hlen δ (k+1)
  have hx := hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
    (collision_space E hh hlen) he hsI
  have hy := hb.sumPlus (moving_cost hf hh hlen (k+1) hcap hg)
    (moving_space E hh δ l (k+1)) he' hsI
  rw [charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  rw [charge_add,charge_mul,charge_mul] at hy
  push_cast at hy
  let L := collision h l
  let R := moving δ h l (k+1)
  let x := fun z => max 0 ((v₀ z).val L)
  let y := fun z => max 0 ((v₀ z).val R)
  have h₁ : (∑ z∈I,x z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b := by
    unfold ticket x L
    linarith only [hx]
  have h₂ : (∑ z∈I,y z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
      (k+1:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t := by
    unfold ticket y R
    linarith only [hy]
  have h₃ : ∀ z ∈ I, 1 ≤ x z/(μ*(2*k)*(τ-k)) + y z/((k+1:ℚ)*τ) := by
    intro z hI
    obtain ⟨hZ,hne⟩ := mem_filter.mp hI
    have hv := hb.points z hZ
    have hh₀ := hb.scene.orders z hZ
    rw [thick_one,aeval_eq_eval] at hh₀
    exact hv.facet (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
      (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
      hguard hk.le hτ (hslant z hZ) (x z) (y z)
      (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
  have h₄ := sum_le_sum h₃
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
  have hpτ := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  rw [←hsplit,Nat.cast_add,sharpened,add_assoc]
  refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
  exact div_le_div_of_nonneg_right h₂ (by positivity)

end Pine71.Deck
end
end FacetDeck
end UnitFacetToll
end PackP16Arc028

section PackP16Arc029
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
namespace Pine71.Plane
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

end Pine71.Plane
end
end

/- AsterPlaneAxes71 -/
section
/-! First integrals that are algebraic over the first two jets are algebraic over the coefficient field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

end Pine71.Plane
end
end

/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

end Pine71.Plane
end
end

/- AsterPlaneRing71 -/
section
/-! Every coefficient in the first two jets has a denominator independent of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

end Pine71.Plane
end
end

/- AsterPlanePole71 -/
section
/-! Dependence of the separant on the second derivative forces a pole in the third derivative. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

end Pine71.Plane
end
end

/- AsterPlaneGraph71 -/
section
/-! The linear graph has a rational coordinate field and the initial derivatives are polynomial. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

end Pine71.Plane
end
end

/- AsterPlaneMobius71 -/
section
/-! Two transcendental generators of the same simple extension differ by a fractional linear map. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

end Pine71.Plane
end
end

/- AsterPlaneMobiusDeriv71 -/
section
/-! A generator fixed by a derivative forces polynomial motion in every other generator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

end Pine71.Plane
end
end

/- AsterPlaneMixed71 -/
section
/-! A mixed graph cannot be generated by an invariant element over the first two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Plane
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

end Pine71.Plane
end
end

/- AsterCoastSimple71 -/
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Coast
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

end Pine71.Coast
end
end

/- AsterLocus71 -/
section
/-! Sample counts on physical factors and the additive price over all irreducible factors. Index-zero factors are paid for by their ordinary degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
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

end Pine71.Raw
end
end

/- AsterExcess71 -/
section
/-! If a test cannot pay for the complement, extract an exceptional prime outside all previously selected equations. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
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

end Pine71.Raw
end
end

/- AsterRichAtom71 -/
section
/-! Exceptional factors retain their full set of samples. A new nondivisible factor can be charged in a further test. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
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
end Pine71.Raw
end
end

/- AsterRetry71 -/
section
/-! The first and second complementary tests. Products of selected primes reduce both residual degrees before searching for a further exception. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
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

end Pine71.Raw
end
end

/- AsterGraphStop71 -/
section
/-! Two graph inequalities suffice to rule out a small exceptional factor. At index five the second one is needed only for a mixed leading coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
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
end Pine71.Raw
end
end

/- AsterPriority71 -/
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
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

end Pine71.Raw
end
end

/- AsterCascade71 -/
section
/-! A second exceptional prime reduces the available budget a second time. The last test's exceptions are settled by the graph bounds. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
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
end Pine71.Raw
end
end

/- AsterIntegerFee71 -/
section
/-! Cleared integer formulas for the chart volume and mixed degree. Each natural subtraction is justified before numerical use. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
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

end Pine71.Tests
end
end

/- AsterIntegerGraph71 -/
section
/-! A pair of natural number tests for a graph and one for the projection to fewer variables. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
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

end Pine71.Tests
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
namespace Pine71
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
  have hw : 18818 < r.x := by omega
  have he := spec.room
  generalize hδ : (18818:ℕ) = δ₁ at hw he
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
      exact (show steps≤(31008-18818)*1000 by decide).trans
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

end Pine71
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
namespace Pine71.Tests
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

end Pine71.Tests
end
end

/- AsterAllocation71 -/
section
/-! Integer certificates for the two complementary tests and the terminal small-factor ranges. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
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

end Pine71.Tests
end
end

/- AsterAllocationTable71 -/
section
/-! Closed integer checks for every projected test and the complete complementary allocation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

theorem complete_projection (ht : trials.all checkProjection = true) (hw : W ∈ trials) :
    ∀ u : ℕ, 0 < u → u+W.t ≤ 120 →
      2*u-1 < 2*(W.width-1) ∧
      projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u :=
  fun _ hu hv => projection_sound (List.all_eq_true.mp ht W hw) hu hv

end Pine71.Tests
end
end

/- AsterRampSum71 -/
section
/-! Exact sum of a positive-part descending arithmetic progression, with no case omitted at a zero endpoint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterFeeRamp71 -/
section
/-! The bounded contact fee splits into three arithmetic progressions with slopes four, three and one. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.HalyardP16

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

end Pine71.Contact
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
namespace Pine71.Plane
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

end Pine71.Plane
end
end
end UnitBendGuard

section UnitMapleCredit
set_option autoImplicit false
namespace Pine71.Raw

def openingPrice (b u : ℕ) := min (2085*u) (1625*u+200*b) * 1000000000000

theorem opening_le (b u : ℕ) : openingPrice b u ≤ primary.price u :=
  Nat.mul_le_mul_right _ (min_le_left ..)

end Pine71.Raw
end UnitMapleCredit

section UnitTimberRate
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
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
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((88200:ℚ)^2/(6:ℚ)^2) := by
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
  let extra := max 500 (63000-r.surface)
  let steps := 8600000
  have hcost : 63000 ≤ r.surface+extra := by unfold extra;omega
  have give : b₀*((37236*37236+2*37236)*s) ≤ steps*62000 :=
    (Nat.mul_le_mul hmax (Nat.mul_le_mul_left _ hmax')).trans (by decide)
  have spec : ReserveFresh r b.d b₀ s 88200 extra steps := by
    refine ⟨?_,?_,by decide,by decide,give.trans (Nat.mul_le_mul_left _ (by decide))⟩
    · have h₄ := hr.bounds.2.2.2.2.1
      have h₅ := hr.charges.2.2.1
      by_cases hv : 63000-r.surface ≤ 500
      · rw [show extra=500 from max_eq_left hv,Nat.mul_add]
        omega
      rw [show r.surface+extra=63000 by unfold extra;omega]
      exact (Nat.mul_le_mul_right _ h₄).trans (by decide)
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      have h₃' : 500 ≤ extra := le_max_left ..
      have h₄ := Nat.mul_le_mul_left (r.x-18818) h₃'
      omega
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

end Pine71
end
end UnitTimberRate
end PackP16Arc029
