import ProximityPrize.SubmissionLower.Arc025
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ProximityPrize.SubmissionLower.Arc024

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
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Sprig
end
end

/- AsterSprigOrder71 -/
section
/-! Vanishing on the corrected chart becomes intrinsic order on the hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Sprig
end
end

/- AsterSprigAt71 -/
section
/-! Weighted contact in the label chart and the jet chart at a regular sample. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Sprig
end
end

/- AsterSprigTouch71 -/
section
/-! Subspace of label polynomials with one specified Taylor coefficient vanishing. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Sprig
end
end

/- AsterSprigFleet71 -/
section
/-! Pass the local contact triangle to the full rational span used for dimension comparison. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
end Aster71.Sprig
end
end

/- AsterPoolSmall71 -/
section
/-! Reduction of a product of coefficient spaces to coefficients of the product. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolReduce71 -/
section
/-! Elementary rules for replacing coefficient spaces up to one fixed denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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
end Aster71.Pool
end
end

/- AsterPoolCloud71 -/
section
/-! The subspace of coefficient products below a chosen total index. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolStep71 -/
section
/-! Squaring any coefficient pair lowers one of the total indices modulo a product coefficient. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolParts71 -/
section
/-! Distinct monic factors and multiplicity budgets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolSpread71 -/
section
/-! A single reduced subspace contains the simultaneous choices of factor coefficients. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolDet71 -/
section
/-! The Sylvester determinant uses exactly the indicated numbers of columns from each space. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolTranslate71 -/
section
/-! Translation of both label forms preserves the resultant, including redundant degrees on the right. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolPulse71 -/
section
/-! A square array of pair resultants with padded derivative resultants on its diagonal. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolBundle71 -/
section
/-! Both copies of the coefficient degree budget suffice for every pair resultant. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolPeel71 -/
section
/-! Repeated differentiation detects exactly the multiplicity of a moving factor. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolMoving71 -/
section
/-! Moving factors are coprime to the first derivative of the product that can detect them. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolIdentity71 -/
section
/-! The derivative resultant decomposes into a power and a complementary resultant over the field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterPoolTrail71 -/
section
/-! One product of derivative resultants for all moving factors of large multiplicity. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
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

end Aster71.Pool
end
end

/- AsterGaugeScale71 -/
section
/-! Discrete orders on rational sections. An inequality at zero is automatic. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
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
end Aster71.Gauge
end
end

/- AsterGaugeSum71 -/
section
/-! Finite sums and products for ordinary and strict valuation inequalities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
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

end Aster71.Gauge
end
end

/- AsterGaugeScore71 -/
section
/-! Weighted Gauss order and its first minimizing coefficient. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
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

end Aster71.Gauge
end
end

/- AsterGaugeGauss71 -/
section
/-! Multiplicativity of the weighted Gauss order, breaking ties by the smallest label index. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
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

end Aster71.Gauge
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
namespace Aster71.Spire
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

end Aster71.Spire
end
end UnitSpireBranch

section UnitSpireGlobal
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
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

end Aster71.Spire
end
end UnitSpireGlobal

section UnitSpireFringe
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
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

end Aster71.Spire
end
end UnitSpireFringe

section UnitSpireBranchExact
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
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

end Aster71.Spire
end
end UnitSpireBranchExact

section UnitThirdRamp
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third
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

end Aster71.Spire.Third
end
end UnitThirdRamp

section UnitThirdPrice
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third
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

end Aster71.Spire.Third
end
end UnitThirdPrice

section UnitThirdCost
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third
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

end Aster71.Spire.Third
end
end UnitThirdCost

section UnitSpirePure
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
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

end Aster71.Spire
end
end UnitSpirePure

section UnitSpireLayers
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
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

end Aster71.Spire
end
end UnitSpireLayers

section UnitSpireTally
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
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
end Aster71.Spire
end
end UnitSpireTally

section UnitSpireSource
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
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

end Aster71.Spire
end
end UnitSpireSource

section UnitThirdSource
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third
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

end Aster71.Spire.Third
end
end UnitThirdSource

section UnitSpireCap
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
end Aster71.Spire
end
end UnitSpireCap
