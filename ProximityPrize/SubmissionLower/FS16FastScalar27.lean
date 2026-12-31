import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ProximityPrize.SubmissionLower.FS16FastScalar26
set_option Elab.async false

/- Arc026 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.


set_option linter.all false
set_option Elab.async false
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
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigOrder71 -/
section
/-! Vanishing on the corrected chart becomes intrinsic order on the hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigAt71 -/
section
/-! Weighted contact in the label chart and the jet chart at a regular sample. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigTouch71 -/
section
/-! Subspace of label polynomials with one specified Taylor coefficient vanishing. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigFleet71 -/
section
/-! Pass the local contact triangle to the full rational span used for dimension comparison. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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
end FS16Aster71.Sprig
end
end

/- AsterPoolSmall71 -/
section
/-! Reduction of a product of coefficient spaces to coefficients of the product. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolReduce71 -/
section
/-! Elementary rules for replacing coefficient spaces up to one fixed denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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
end FS16Aster71.Pool
end
end

/- AsterPoolCloud71 -/
section
/-! The subspace of coefficient products below a chosen total index. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolStep71 -/
section
/-! Squaring any coefficient pair lowers one of the total indices modulo a product coefficient. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolParts71 -/
section
/-! Distinct monic factors and multiplicity budgets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolSpread71 -/
section
/-! A single reduced subspace contains the simultaneous choices of factor coefficients. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolDet71 -/
section
/-! The Sylvester determinant uses exactly the indicated numbers of columns from each space. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolTranslate71 -/
section
/-! Translation of both label forms preserves the resultant, including redundant degrees on the right. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolPulse71 -/
section
/-! A square array of pair resultants with padded derivative resultants on its diagonal. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolBundle71 -/
section
/-! Both copies of the coefficient degree budget suffice for every pair resultant. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolPeel71 -/
section
/-! Repeated differentiation detects exactly the multiplicity of a moving factor. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolMoving71 -/
section
/-! Moving factors are coprime to the first derivative of the product that can detect them. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolIdentity71 -/
section
/-! The derivative resultant decomposes into a power and a complementary resultant over the field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterPoolTrail71 -/
section
/-! One product of derivative resultants for all moving factors of large multiplicity. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Pool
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

end FS16Aster71.Pool
end
end

/- AsterGaugeScale71 -/
section
/-! Discrete orders on rational sections. An inequality at zero is automatic. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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
end FS16Aster71.Gauge
end
end

/- AsterGaugeSum71 -/
section
/-! Finite sums and products for ordinary and strict valuation inequalities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeScore71 -/
section
/-! Weighted Gauss order and its first minimizing coefficient. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeGauss71 -/
section
/-! Multiplicativity of the weighted Gauss order, breaking ties by the smallest label index. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

end
end

/- Arc027 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.



set_option linter.all false
set_option Elab.async false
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
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeLog71 -/
section
/-! The ordinary and weighted Gauss orders decompose over the monic factors. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeRamp71 -/
section
/-! The discrete clipped ramp after a fractional displacement dominates its telescoping interpolation. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeRows71 -/
section
/-! Fractional ramp inequality and a valuation bound using a row and column potential. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeSylvester71 -/
section
/-! Weighted resultant estimates follow directly from shifted columns for fractional label costs. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugePrices71 -/
section
/-! Prices after translation and after the derivative in the label variable. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugePulse71 -/
section
/-! Gain on the pair and derivative resultants after translating the label. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugePairSum71 -/
section
/-! The double sum is a square with just one diagonal correction at each factor. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeRetain71 -/
section
/-! At a point free of high multiplicities the aggregate collision has the full target order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeSteady71 -/
section
/-! A derivation preserving the point and its order detects every positive label gain. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeTrial71 -/
section
/-! A positive moving occurrence gains at least its multiplicity beyond the baseline resultant order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeMoving71 -/
section
/-! A large moving factor contributes the square of the multiplicity threshold. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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
      rw [quota,ite_eq_left he,min_eq_left hb,ite_eq_left rfl]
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeDepth71 -/
section
/-! The least degree of a normal representative computes the intrinsic point order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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
end FS16Aster71.Gauge
end
end

/- AsterGaugeFraction71 -/
section
/-! Extend intrinsic order to rational functions by clearing a common denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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
end FS16Aster71.Gauge
end
end

/- AsterGaugeLocal71 -/
section
/-! Intrinsic order at a smooth sample is a discrete valuation on the coordinate field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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
end FS16Aster71.Gauge
end
end

/- AsterGaugePreserve71 -/
section
/-! A tangent polynomial derivation preserves the discrete order even on fractions. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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
end FS16Aster71.Gauge
end
end

/- AsterGaugeTriangle71 -/
section
/-! Transfer the integer contact triangle on a rational label polynomial to a weighted Gauss order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterGaugeAlgebraic71 -/
section
/-! The sample valuation is trivial on every nonzero element algebraic over the base. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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
end FS16Aster71.Gauge
end
end

/- AsterGaugeChoice71 -/
section
/-! Outside the label roots one of the two aggregate resultants carries the assigned charge. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- AsterDeckBase71 -/
section
/-! Two simultaneous degree caps on representatives in the coordinate field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Deck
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

end FS16Aster71.Deck
end
end

/- AsterDeckClear71 -/
section
/-! A single polynomial denominator clears any finite family with a fixed loss in both weights. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Deck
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

end FS16Aster71.Deck
end
end

end
end
