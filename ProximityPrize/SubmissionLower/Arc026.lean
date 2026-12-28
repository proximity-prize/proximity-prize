import ProximityPrize.SubmissionLower.Arc024
import Mathlib.RingTheory.Polynomial.Resultant.Basic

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
  if coeffDer δ f≠0 then min a (copies h f) else 0

theorem quota_le (δ : Derivation ℤ Φ Φ) (h : Polynomial Φ) (a : ℕ) (f : Polynomial Φ) :
    quota δ h a f≤copies h f ∧ quota δ h a f≤a := by
  unfold quota
  split
  next h => exact ⟨min_le_right ..,min_le_left ..⟩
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
  next he => exact pow_ne_zero _ (trial_ne hh hd hf he hl)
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

section UnitBendStrip
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def scaleLin (i : Coord) := i.val-1

def tailLin (x : Shape) := Finsupp.weight scaleLin x

theorem tail_eqLin (x : Shape) : tailLin x=x 2+2*x 3 := by
  rw [tailLin,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul,scaleLin]
  omega

def widthLin (F : MvPolynomial Coord E) := weightedTotalDegree scaleLin F

def stripLin (a w r : ℕ) := (Contact.entries a w w).filter (fun x => tailLin x<r)

def tailBoxLin (E : Type) [Field E] (a w r : ℕ) :=
  restrictSupport E (↑(stripLin a w r) : Set Shape)

theorem strip_memLin : x∈stripLin a w r ↔ x.degree≤a ∧ ord x≤w ∧ tailLin x<r := by
  rw [stripLin,mem_filter,entry,ord_eq]
  omega

theorem tail_memLin : F∈tailBoxLin E a w r ↔ ∀ x∈F.support,x∈stripLin a w r :=
  mem_restrictSupport_iff E

theorem tail_monoLin (a w : ℕ) : Monotone (tailBoxLin E a w) := by
  intro r s hrs F hF
  refine tail_memLin.mpr fun x hx => ?_
  obtain ⟨hx,hh,ht⟩ := strip_memLin.mp (tail_memLin.mp hF x hx)
  exact strip_memLin.mpr ⟨hx,hh,ht.trans_le hrs⟩

theorem tail_iffLin (hn : F≠0) : F∈tailBoxLin E a w r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ widthLin F<r := by
  rw [tail_memLin]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scaleLin y)
    refine ⟨Finset.sup_le fun x hx => (strip_memLin.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memLin.mp (h x hx)).2.1,?_⟩
    rw [widthLin,weightedTotalDegree,hg]
    exact (strip_memLin.mp (h x hx)).2.2
  rintro ⟨ha,hw,hr⟩ x hx
  exact strip_memLin.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (highest scaleLin F _ hx).trans_lt hr⟩

instance tail_finite_spaceLin : Module.Finite E (tailBoxLin E a w r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeLin (E : Type) [Field E] (a w r : ℕ) :
    finrank E (tailBoxLin E a w r)=(stripLin a w r).card := by
  rw [tailBoxLin,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.Banner
end
end

/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailLin (H : MvPolynomial Coord E) (a w r : ℕ) :=
  tailBoxLin E (a-H.totalDegree) (w-idx H) (r-widthLin H)

def tailViewLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w r : ℕ) :=
  (tailBoxLin E a w r).map φ.toLinearMap

instance view_finiteLin : Module.Finite E (tailViewLin φ a w r) := by
  unfold tailViewLin
  infer_instance

theorem tail_productLin (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) :
    H*F ∈ tailBoxLin E a w r ↔ F ∈ residualTailLin H a w r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffLin (mul_ne_zero hh he),residualTailLin,tail_iffLin he,totalDegree_mul_of_isDomain hh he,
    idx,widthLin,weight_mul _ hh he,weight_mul _ hh he]
  unfold idx widthLin at *
  omega

theorem tail_kernelLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : tailBoxLin E a w r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailLin H a w r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxLin E a w r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productLin hh hb hu).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productLin hh hb hu).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : finrank E (tailViewLin φ a w r)+(stripLin (a-H.totalDegree) (w-idx H) (r-widthLin H)).card =
      (stripLin a w r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxLin E a w r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelLin hp hh hb hu,inj_map_dim _ hx,
    residualTailLin,tail_sizeLin,tail_sizeLin] at hg
  exact hg

end Aster71.Banner
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowLin (a w q t : ℕ) := (Contact.entries a w w).filter (fun x => tailLin x+q=t)

theorem row_splitLin (a w q t : ℕ) :
    (stripLin a w (t+1-q)).card=(stripLin a w (t-q)).card+(rowLin a w q t).card := by
  have he : stripLin a w (t+1-q)=stripLin a w (t-q) ∪ rowLin a w q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w w <;> simp [rowLin,stripLin,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    Monotone (tailViewLin φ a w) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoLin a w hrs)

theorem view_startLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    tailViewLin φ a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffLin he).mp hF).2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementLin (a w b u q t : ℕ) := (rowLin a w 0 t).card-(rowLin (a-b) (w-u) q t).card

theorem view_incrementLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (t : ℕ) :
    finrank E (tailViewLin φ a w (t+1)) = finrank E (tailViewLin φ a w t)+
      incrementLin a w H.totalDegree (idx H) (widthLin H) t ∧
    (rowLin (a-H.totalDegree) (w-idx H) (widthLin H) t).card≤(rowLin a w 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoLin φ a w (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumLin hp hh hb hu t
  have h₂ := tail_rank_sumLin hp hh hb hu (t+1)
  have he := row_splitLin a w 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitLin,he] at h₂
  unfold incrementLin
  omega

def roofLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w t : ℕ) :=
  palette l (tailViewLin φ a w t)

theorem roof_monoLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) :
    Monotone (roofLin φ l a w) := fun _ _ ht => palette_mono le_rfl (view_monoLin φ a w ht)

theorem roof_startLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) : roofLin φ l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofLin,view_startLin] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteLin : Module.Finite E (roofLin φ l a w t) := palette_finite

theorem roof_incrementLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (l t : ℕ) :
    finrank E (roofLin φ l a w (t+1)) = finrank E (roofLin φ l a w t)+
      (l+1)*incrementLin a w H.totalDegree (idx H) (widthLin H) t := by
  rw [roofLin,roofLin,palette_dim,palette_dim,(view_incrementLin hp hh hb hu t).1,mul_add]

end Aster71.Banner
end
end

/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

theorem project_capLin (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rack k l a w) :
    project k φ P ∈ roofLin φ l a w (w+1) := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memLin.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_memLin.mpr ⟨ha,hw,by rw [tail_eqLin];rw [ord_eq] at hw;omega⟩

end Aster71.Banner
end
end
end UnitBendStrip

section UnitBendRows
set_option autoImplicit false
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.LinearRows
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Contact Biv Koala73.Geometry.Halyard71

def tails (w t : ℕ) := (sheets w).filter (fun x => x.2.1+2*x.2.2.1=t)

theorem slices (a w q t : ℕ) :
    (Banner.rowLin a w q t).card =
      if q≤t then ∑ x ∈ tails w (t-q),(a+1-prefixDegree x) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if Banner.tailLin x+q=t then 1 else 0
    have he : (Banner.rowLin a w q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      simp [f,Banner.rowLin]
    rw [he,tails,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eqLin]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if c+2*d+q=t then 1 else 0) =
      (if c+2*d=t-q then a+1-(b+c+d) else 0)
    simp [show (c+2*d+q=t)=(c+2*d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

theorem descending {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he


def length (w t : ℕ) := min (t/2+1) (w+t/2+1-2*t)
def rem (w t : ℕ) := w+t/2-2*t
def cut (t : ℕ) := t-t/2
def plot (w t : ℕ) (x : Σ _ : ℕ, ℕ) : Cell :=
  (x.2,t-2*(t/2-x.1),t/2-x.1,rem w t-x.1-x.2)
theorem tails_mem : (b,c,d,s) ∈ tails w t ↔ b+2*c+3*d+s=w ∧ c+2*d=t := by
  rw [tails,mem_filter,sheet_mem]
theorem slices_sum (a w t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x) =
      ∑ i ∈ range (length w t), ∑ j ∈ range (rem w t-i+1),(a+1-(j+cut t+i)) := by
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => plot w t x) (fun y _ => ⟨t/2-y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length,rem] at hij
    rw [plot,tails_mem]
    simp only [rem];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [mem_sigma,mem_range,length,rem];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change (⟨t/2-(t/2-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show t/2-(t/2-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [plot,rem,Prod.mk.injEq,true_and];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change a+1-(j+cut t+i)=a+1-(j+(t-2*(t/2-i))+(t/2-i))
    unfold cut;omega

def integrated (z h n : ℤ) :=
  6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol (a w t : ℕ) :=
  (integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) (length w t)/12).toNat
theorem families (ha : w≤a) (hn : n≤length w t) :
    12*((∑ i ∈ range n,∑ j ∈ range (rem w t-i+1),(a+1-(j+cut t+i)):ℕ):ℤ) =
      integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) n := by
  induction n with
  | zero => simp [integrated]
  | succ n ih =>
    have hn' := hn
    unfold length at hn'
    have hm : rem w t + cut t ≤ a := by unfold rem cut;omega
    have hr : n≤rem w t := by unfold rem;omega
    have hf : 2*∑ j ∈ range (rem w t-n+1),(a+1-(j+cut t+n)) =
        (rem w t-n+1)*(2*(a-cut t)+2-rem w t-n) := by
      refine descending fun j hj => ?_
      omega
    have hg := congrArg (fun y : ℕ => (y:ℤ)) hf
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hr,Nat.cast_sub (by omega : n≤2*(a-cut t)+2-rem w t),
      Nat.cast_sub (by omega : rem w t≤2*(a-cut t)+2)] at hg
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
    unfold integrated
    linear_combination 6*hg

theorem volume (ha : w≤a) (t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x)=vol a w t := by
  rw [slices_sum,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]

def count (a w b u q t : ℕ) :=
  vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)

theorem count_eq (ha : w≤a) (ht : w-u≤a-b) (q t : ℕ) :
    Banner.incrementLin a w b u q t=count a w b u q t := by
  rw [Banner.incrementLin,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
    volume ht,count]
end Aster71.LinearRows
end
end
end UnitBendRows
