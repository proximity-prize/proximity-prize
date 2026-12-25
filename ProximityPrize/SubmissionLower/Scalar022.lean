-- Adapted from the Koala 71.01 proof for the scalar case of 71.05. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Scalar021
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

open Aster71

set_option Elab.async true
section
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false

/- AsterDilation71 -/
section
/-! Diagonal dilations reveal the exact powers of the local variable carried by each jet monomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def dilation (α : k) (r : ℕ) : Form k →ₐ[Polynomial k] Form k :=
  aeval fun i : Coord => lineX α^(i.val+r)*xx i

theorem dilated (α : k) (r : ℕ) (i : Coord) :
    dilation α r (xx i) = lineX α^(i.val+r)*xx i := aeval_X _ _

theorem dilation_stable (α : k) (r : ℕ) : Stable (dilation α r) := by
  intro i
  rw [dilated,lineX,←map_pow]
  exact coeff_box _ (var_box i)

theorem ord_sum (x : Shape) (r : ℕ) :
    ∑ i : Coord,(i.val+r)*x i = ord x + r*x.degree := by
  rw [ord_eq,deg_eq]
  simp [Fin.sum_univ_succ]
  ring

theorem dilation_mono (α : k) (r : ℕ) (x : Shape) (P : Polynomial k) :
    dilation α r (monomial x P) = monomial x (localX α^(ord x+r*x.degree)*P) := by
  rw [←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
    algHom_C,algebraMap_eq,map_prod]
  simp_rw [map_pow (dilation α r),dilated,mul_pow,←pow_mul]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,ord_sum,lineX,map_pow]
  ring

theorem dilation_coeff (α : k) (r : ℕ) (F : Form k) (x : Shape) :
    (dilation α r F).coeff x = localX α^(ord x+r*x.degree)*F.coeff x := by
  conv => lhs;rw [F.as_sum,map_sum,MvPolynomial.coeff_sum]
  simp_rw [dilation_mono,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

end Scalar7105.Contact
end
end

/- AsterRowChange71 -/
section
/-! Successive differences convert ordinary jet coordinates to a triangular basis over the coefficient ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {A B : Polynomial k}

def delta (β : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0+cc (Polynomial.C β),xx 0-xx 1,cc 2*(xx 2-xx 1),cc 6*(xx 2-xx 3)]

def recover (β : k) (A B : Polynomial k) : Form k →ₐ[Polynomial k] Form k :=
  let T := xx 0-cc (Polynomial.C β)
  aeval ![T,T-xx 1,T-xx 1+cc A*xx 2,T-xx 1+cc A*xx 2-cc B*xx 3]

theorem var_down (i : Coord) (h : i.val ≤ w) : (xx i : Form k) ∈ box k 1 w w :=
  box_mono le_rfl h h (var_box i)

theorem delta_stable (β : k) : Stable (delta β) := by
  intro i
  rw [delta,aeval_X]
  fin_cases i
  · exact Submodule.add_mem _ (var_box 0) (const_box _)
  · exact Submodule.sub_mem _ (var_down 0 (by decide)) (var_box 1)
  · exact coeff_box 2 (Submodule.sub_mem _ (var_box 2) (var_down 1 (by decide)))
  exact coeff_box 6 (Submodule.sub_mem _ (var_down 2 (by decide)) (var_box 3))

theorem recover_stable (β : k) (A B : Polynomial k) : Stable (recover β A B) := by
  have ht (w : ℕ) : xx 0-cc (Polynomial.C β) ∈ box k 1 w w :=
    Submodule.sub_mem _ (var_down 0 (Nat.zero_le _)) (const_box _)
  have h₁ (w : ℕ) (h : 1 ≤ w) : xx 0-cc (Polynomial.C β)-xx 1 ∈ box k 1 w w :=
    Submodule.sub_mem _ (ht w) (var_down 1 h)
  have h₂ (w : ℕ) (h : 2 ≤ w) :
      xx 0-cc (Polynomial.C β)-xx 1+cc A*xx 2 ∈ box k 1 w w :=
    Submodule.add_mem _ (h₁ w (by omega)) (coeff_box _ (var_down 2 h))
  intro i
  unfold recover
  rw [aeval_X]
  fin_cases i
  · exact ht 0
  · exact h₁ 1 le_rfl
  · exact h₂ 2 le_rfl
  exact Submodule.sub_mem _ (h₂ 3 (by decide)) (coeff_box _ (var_box 3))

end Scalar7105.Contact
end
end

/- AsterPerturb71 -/
section
/-! The diagonal perturbation is obtained by shifting the locator jets. Clearing the factorials gives integral identities. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M N : Type} [CommRing M] [CommRing N] {T B C₀ : M} {v₁ v₂ : Coord → M}

def defect (T B : M) (v : Coord → M) : M :=
  6*(v 0-B-T*v 1)+3*T^2*v 2-T^3*v 3

def moves (T B : M) (v : Coord → M) := T^4 ∣ defect T B v

def tick (v : Coord → M) : Coord → M := ![0,v 0,2*v 1,3*v 2]

theorem moves.add (h₁ : moves T B v₁) (h₂ : moves T C₀ v₂) :
    moves T (B+C₀) (v₁+v₂) := by
  have he : defect T (B+C₀) (v₁+v₂) = defect T B v₁ + defect T C₀ v₂ := by
    simp only [defect,Pi.add_apply]
    ring
  rw [moves,he]
  exact dvd_add h₁ h₂

theorem moves.scale (h₁ : moves T B v₁) (a : M) :
    moves T (a*B) (fun i => a*v₁ i) := by
  have he : defect T (a*B) (fun i => a*v₁ i) = a*defect T B v₁ := by
    unfold defect;ring
  rw [moves,he]
  exact dvd_mul_of_dvd_right h₁ a

theorem moves.map (h₁ : moves T B v₁) (φ : M →+* N) :
    moves (φ T) (φ B) (fun i => φ (v₁ i)) := by
  simpa only [moves,defect,map_mul,map_pow,map_sub,map_add,map_ofNat] using
    (map_dvd φ (show T^4 ∣ defect T B v₁ from h₁))

theorem moves.shift (h : moves T 0 v₁) : moves T 0 (tick v₁) := by
  have he : defect T 0 (tick v₁) = -T*defect T 0 v₁-T^4*v₁ 3 := by
    simp only [defect,tick,Matrix.cons_val]
    ring
  rw [moves,he]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)

def state (P : Polynomial k) : Coord → Polynomial k :=
  ![P,Polynomial.derivative P,Polynomial.derivative (Polynomial.derivative P),
      Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))]

theorem state_add (P Q : Polynomial k) : state (P+Q) = state P + state Q := by
  ext i : 1
  fin_cases i <;> simp [state]

theorem state_mul (P : Polynomial k) : state (P*Polynomial.X) =
    (fun i => Polynomial.X*state P i) + tick (state P) := by
  ext i : 1
  fin_cases i <;> simp [state,tick,Polynomial.derivative_mul] <;> ring

theorem state_moves (α : k) (P : Polynomial k) :
    moves (localX α) (Polynomial.C (P.eval α)) (state P) := by
  induction P using Polynomial.induction_on with
  | C x => simp [moves,defect,state]
  | add P Q hp hq =>
    rw [Polynomial.eval_add,state_add,map_add]
    exact hp.add hq
  | monomial n x hp =>
    generalize he : Polynomial.C x*Polynomial.X^n = P at hp
    rw [pow_succ,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X,state_mul]
    have h : defect (localX α) (Polynomial.C (P.eval α * α)) ((fun i => Polynomial.X*state P i) + tick (state P)) =
        Polynomial.C α*defect (localX α) (Polynomial.C (P.eval α)) (state P) - localX α^4*state P 3 := by
      simp only [defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul]
      ring
    rw [moves,h]
    exact dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

end Scalar7105.Contact
end
end

/- AsterFollow71 -/
section
/-! Every trajectory satisfying the fourth-order identity factors through the local substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M : Type} [CommRing M] {T B : M} {v₁ : Coord → M}

theorem moves.output (h : moves T B v₁) (hu : IsUnit (6:M)) :
    ∃ y : Coord → M,v₁ 0 = B+(T*y 0 + T^2*y 1 + T^3*y 2 + T^4*y 3) ∧
      v₁ 1=y 0 ∧ v₁ 2= -2*y 1 ∧ v₁ 3 = 6*y 2 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨u,he⟩ := isUnit_iff_exists_inv.mp hu
  unfold defect at hq
  refine ⟨![v₁ 1,-3*u*v₁ 2,u*v₁ 3,u*q],?_,rfl,?_,?_⟩
  · simp only [Matrix.cons_val]
    linear_combination u*hq - (v₁ 0-B-T*v₁ 1)*he
  · simp only [Matrix.cons_val]
    linear_combination -(v₁ 2)*he
  simp only [Matrix.cons_val]
  linear_combination -(v₁ 3)*he

theorem six_unit [CharP k 2130706433] (φ : Polynomial k →+* M) : IsUnit (6:M) := by
  have hh : (6:k) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 6).not.mpr (by decide)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)

theorem moves.follow [CharP k 2130706433] (φ : Polynomial k →+* M)
    (h : moves (φ (localX α)) (φ (Polynomial.C β)) v₁) :
    ∃ y : Coord → M,∀ F : Form k,eval₂Hom φ v₁ F = eval₂Hom φ y (tube α β F) := by
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ := h.output (six_unit φ)
  refine ⟨y,fun F => ?_⟩
  induction F using MvPolynomial.induction_on with
  | C p => rw [tube_C,eval₂Hom_C,eval₂Hom_C]
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X P i ih =>
    rw [map_mul,map_mul,map_mul,ih,tube_X,eval₂Hom_X']
    congr 1
    fin_cases i <;> simp [lead,lineX,eval₂Hom_C,eval₂Hom_X',h₁,h₂,h₃,h₄]

theorem moves.passes [CharP k 2130706433] (φ : Polynomial k →+* M)
    (h : moves (φ (localX α)) (φ (Polynomial.C β)) v₁)
    (he : lineX α^m ∣ tube α β F) :
    φ (localX α)^m ∣ eval₂Hom φ v₁ F := by
  obtain ⟨y,hy⟩ := h.follow φ
  rw [hy]
  simpa only [lineX,map_pow,eval₂Hom_C] using map_dvd (eval₂Hom φ y) he

end Scalar7105.Contact
end
end

/- AsterRowInverse71 -/
section
/-! The change of basis is invertible whenever 6 is invertible. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

structure Scales (k : Type) [Field k] where
  A : Polynomial k
  B : Polynomial k
  left : 2*A=1
  right : 6*B=1

theorem scales_exist (k : Type) [Field k] [CharP k 2130706433] : Nonempty (Scales k) := by
  obtain ⟨B,hB⟩ := (six_unit (RingHom.id (Polynomial k))).exists_right_inv
  refine ⟨⟨3*B,B,?_,hB⟩⟩
  linear_combination hB

variable (s₀ : Scales k)

theorem Scales.two : 2*cc s₀.A=1 := by
  simpa only [map_mul,map_one,map_ofNat] using congrArg cc s₀.left
theorem Scales.six : 6*cc s₀.B=1 := by
  simpa only [map_mul,map_one,map_ofNat] using congrArg cc s₀.right

theorem delta_recover (β : k) (F : Form k) :
    delta β (recover β s₀.A s₀.B F) = F := by
  have he : (delta β).comp (recover β s₀.A s₀.B) = AlgHom.id _ _ := by
    ext i : 1
    fin_cases i <;> simp [delta,recover,map_ofNat]
    all_goals first | ring1 | linear_combination (xx 2-xx 1)*s₀.two | linear_combination (xx 2-xx 1)*s₀.two-(xx 2-xx 3)*s₀.six
  exact DFunLike.congr_fun he F

theorem recover_delta (β : k) (F : Form k) :
    recover β s₀.A s₀.B (delta β F) = F := by
  have he : (recover β s₀.A s₀.B).comp (delta β) = AlgHom.id _ _ := by
    ext i : 1
    fin_cases i <;> simp [delta,recover,map_ofNat]
    all_goals first | linear_combination xx 2*s₀.two | linear_combination xx 3*s₀.six
  exact DFunLike.congr_fun he F

end Scalar7105.Contact
end
end

/- AsterShear71 -/
section
/-! Output shearing turns contact of a scaled input into coefficientwise divisibility. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shear (α : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0-lineX α*xx 1,xx 1-lineX α*xx 2,xx 2-lineX α*xx 3,xx 3]

theorem carries (f : Form k →ₐ[Polynomial k] Form k) (h : lineX α^m ∣ F) :
    lineX α^m ∣ f F := by
  obtain ⟨G,rfl⟩ := h
  refine ⟨f G,?_⟩
  rw [map_mul,map_pow,lineX,algHom_C,algebraMap_eq]

theorem shear_dilation (α β : k) (F : Form k) :
    shear α (tube α β (dilation α 0 F)) = dilation α 1 (delta β F) := by
  have he : (shear α).comp ((tube α β).comp (dilation α 0)) =
      (dilation α 1).comp (delta β) := by
    ext i : 1
    fin_cases i <;> simp [shear,dilation,tube,delta,lead,lineX,map_ofNat] <;> ring
  exact DFunLike.congr_fun he F

theorem scaled_dvd (h : lineX α^m ∣ tube α β (dilation α 0 F)) :
    lineX α^m ∣ dilation α 1 (delta β F) := by
  rw [←shear_dilation]
  exact carries _ h

theorem line_coeff : lineX α^m ∣ F ↔ ∀ x,localX α^m ∣ F.coeff x := by
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff]

theorem scaled_coeff (h : lineX α^m ∣ dilation α 1 F) (x : Shape) :
    localX α^(m-x.degree-ord x) ∣ F.coeff x := by
  have hh := line_coeff.mp h x
  rw [dilation_coeff,one_mul] at hh
  by_cases h₁ : m ≤ ord x+x.degree
  · rw [show m-x.degree-ord x=0 by omega,pow_zero]
    exact one_dvd _
  have he : m=(ord x+x.degree)+(m-x.degree-ord x) := by omega
  rw [he,pow_add] at hh
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh

end Scalar7105.Contact
end
end

/- AsterScaleClear71 -/
section
/-! Clear the negative index powers in a general input. The resulting scaled input remains inside both caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem clear_index (α : k) (hF : F ∈ box k a w w) :
    ∃ G ∈ box k a w w,dilation α 0 G = lineX α^w*F := by
  let g (x : Shape) := localX α^(w-ord x)*F.coeff x
  let G := ∑ x ∈ F.support,monomial x (g x)
  have he (x : Shape) : G.coeff x = g x := by
    simp only [G,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split
    · rfl
    next h => dsimp only [g];rw [notMem_support_iff.mp h,mul_zero]
  have hz (x : Shape) (hx : x ∉ F.support) : G.coeff x = 0 := by
    rw [he];dsimp only [g];rw [notMem_support_iff.mp hx,mul_zero]
  refine ⟨G,mem_box.mpr (fun x hx => mem_box.mp hF x (by
    by_contra hh;exact mem_support_iff.mp hx (hz _ hh))),?_⟩
  ext x : 1
  rw [dilation_coeff,zero_mul,add_zero,lineX,←map_pow,MvPolynomial.coeff_C_mul]
  by_cases hx : x ∈ F.support
  · have hi := (entry.mp (mem_box.mp hF x hx)).2.1
    rw [he];dsimp only [g];rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
  rw [hz _ hx,notMem_support_iff.mp hx,mul_zero,mul_zero]

theorem drop_scaled (hF : F ∈ box k a w w) (h : lineX α^(m+w) ∣ dilation α 1 F) :
    lineX α^(m-a) ∣ F := by
  rw [line_coeff]
  intro x
  by_cases hx : x ∈ F.support
  · obtain ⟨hd,hi,_⟩ := entry.mp (mem_box.mp hF x hx)
    exact (pow_dvd_pow _ (by omega)).trans (scaled_coeff h x)
  rw [notMem_support_iff.mp hx]
  exact dvd_zero _

theorem cancel_line (h : lineX α^m ∣ lineX α^w*F) : lineX α^(m-w) ∣ F := by
  by_cases hw : w ≤ m
  · have hh : lineX α^w*lineX α^(m-w) ∣ lineX α^w*F := by
      rw [←pow_add,Nat.add_sub_of_le hw]
      exact h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))).mp hh
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hw),pow_zero]
  exact one_dvd _

end Scalar7105.Contact
end
end

/- AsterContactCeiling71 -/
section
/-! No primitive polynomial can have local contact exceeding the sum of its two jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem line_prime (α : k) : Prime (lineX α) :=
  (MvPolynomial.prime_C_iff Coord).mpr (Polynomial.prime_X_sub_C _)

theorem misses_line (hH : Atom R H) (α : k) : ¬lineX α ∣ H := by
  intro he
  have hh := ((line_prime α).associated_of_dvd hH.prime he).symm.dvd
  have hd := degree_factor (lineX_ne _) hh
  rw [lineX,totalDegree_C] at hd
  exact hH.degree_pos.not_ge hd

variable [CharP k 2130706433]

theorem contact_clear (hF : F ∈ box k a w w) (hf : lineX α^m ∣ tube α β F) :
    lineX α^(m-a-w) ∣ F := by
  obtain ⟨s₀⟩ := scales_exist k
  obtain ⟨G,hG,he⟩ := clear_index α hF
  have hh : lineX α^(m+w) ∣ tube α β (dilation α 0 G) := by
    rw [he,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
    exact mul_dvd_mul dvd_rfl hf
  have hd := drop_scaled ((delta_stable β).in_box hG) (scaled_dvd hh)
  have hx := carries (recover β s₀.A s₀.B) hd
  rw [recover_delta] at hx
  have hg := carries (dilation α 0) hx
  rw [he] at hg
  exact cancel_line hg

theorem contact_bound (hH : Atom R H) (hh : lineX α^m ∣ tube α β H) :
    m ≤ H.totalDegree+Raw.index H := by
  have hb := contact_clear (full_box.mpr ⟨le_rfl,le_rfl⟩) hh
  by_contra hn
  exact misses_line hH α ((dvd_pow_self _ (by omega)).trans hb)

end Scalar7105.Contact
end
end

/- AsterInputPair71 -/
section
/-! At large precision a short coefficient vector and a second scaled vector give independent columns. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def rest (m : ℕ) (x : Shape) := m-x.degree-ord x

theorem series_box {g : Shape → ℕ} (hf : F ∈ seriesSpace k (entries a w w) g) :
    F ∈ box k a w w :=
  mem_box.mpr fun x hx => (series_mem.mp hf x hx).1

theorem series_zero {g : Shape → ℕ} (hf : F ∈ seriesSpace k (entries a w w) g)
    (hh : ∀ x ∈ F.support,localX α^(g x) ∣ F.coeff x) : F = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hd := Polynomial.natDegree_le_of_dvd (hh x hx) (mem_support_iff.mp hx)
  rw [Polynomial.natDegree_pow,localX,Polynomial.natDegree_X_sub_C,mul_one] at hd
  exact (series_mem.mp hf x hx).2.not_ge hd

def normalized (α β : k) (s₀ : Scales k) : Form k →ₐ[Polynomial k] Form k :=
  (dilation α 0).comp (recover β s₀.A s₀.B)

theorem normal_box (α β : k) (s₀ : Scales k) (hF : F ∈ box k a w w) :
    normalized α β s₀ F ∈ box k a w w :=
  (dilation_stable α 0).in_box ((recover_stable β s₀.A s₀.B).in_box hF)

theorem normal_dvd (α β : k) (s₀ : Scales k) (F : Form k) (x : Shape) :
    localX α^(ord x) ∣ (normalized α β s₀ F).coeff x := by
  rw [normalized,AlgHom.comp_apply,dilation_coeff,zero_mul,add_zero]
  exact dvd_mul_right ..

variable [CharP k 2130706433]

theorem pair_unique (s₀ : Scales k) (hm : a+2*w ≤ m)
    (hf : F ∈ seriesSpace k (entries a w w) ord)
    (hg : G ∈ seriesSpace k (entries a w w) (rest m))
    (hh : lineX α^m ∣ tube α β (F+normalized α β s₀ G)) : F=0 ∧ G=0 := by
  have hb := contact_clear (Submodule.add_mem _ (series_box hf)
    (normal_box α β s₀ (series_box hg))) hh
  have he : F=0 := by
    refine series_zero (α:=α) hf fun x hx => ?_
    have hw := (entry.mp (series_mem.mp hf _ hx).1).2.1
    have hd : localX α^(ord x) ∣ (F+normalized α β s₀ G).coeff x :=
      (pow_dvd_pow _ (by omega)).trans (line_coeff.mp hb x)
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at hd
    exact (dvd_add_left (normal_dvd _ _ _ _ _)).mp hd
  rw [he,zero_add,normalized,AlgHom.comp_apply] at hh
  have hx := scaled_dvd hh
  rw [delta_recover] at hx
  exact ⟨he,series_zero hg (fun x _ => scaled_coeff hx x)⟩

end Scalar7105.Contact
end
end

/- AsterHighPrecision71 -/
section
/-! An injective linear map at high precision gives the required lower bound with one unit of loss per ordinary jet degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

abbrev Paired (k : Type) [Field k] (a w m : ℕ) :=
  seriesSpace k (entries a w w) ord × seriesSpace k (entries a w w) (rest m)

def register (α β : k) (s₀ : Scales k) (a w m : ℕ) :
    Paired k a w m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_apply (α β : k) (s₀ : Scales k) (v : Paired k a w m) :
    register α β s₀ a w m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dim (k : Type) [Field k] (hm : a+2*w ≤ m) :
    finrank k (Paired k a w m) = columns a w w 1 m := by
  letI : Module.Free k (seriesSpace k (entries a w w) ord) := Module.Free.of_divisionRing k (seriesSpace k (entries a w w) ord)
  letI : Module.Free k (seriesSpace k (entries a w w) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (entries a w w) (rest m))
  unfold Paired
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := entry.mp hx
  rw [rest,one_mul]
  omega

theorem high_lower [CharP k 2130706433] (α β : k) (hm : a+2*w ≤ m) :
    columns a w w 1 m ≤ finrank k (rangeAt α β a w w m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (register α β s₀ a w m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : register α β s₀ a w m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm v.1.property v.2.property (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ rangeAt α β a w w m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨register α β s₀ a w m v,Submodule.add_mem _ (series_box v.1.property)
      (normal_box _ _ _ (series_box v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dim k hm] at h
  exact h

end Scalar7105.Contact
end
end

/- AsterHighColumns71 -/
section
/-! A numerical first moment certificate at high precision makes the selected columns a basis. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def Balanced (a w n : ℕ) :=
  a+2*w ≤ n ∧ cost a w w n ≤ columns a w w 1 n

def columnList (α : k) (a w m : ℕ) (j : ↥(shifted a w w m)) :=
  col α m j.val.1 j.val.2

theorem project_smaller (hm : m ≤ n) (h : project α n F = project α n G) :
    project α m F = project α m G := by
  rw [←sub_eq_zero,←map_sub,project_zero] at h ⊢
  exact (pow_dvd_pow _ hm).trans h

theorem loss_inc (hm : m ≤ n) (w : ℕ) (x : Shape) : loss w w m x ≤ loss w w n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem Balanced.full (h : Balanced a w n) (α β : k) :
    rangeAt α β a w w n = selected α a w w n :=
  Submodule.eq_of_le_of_finrank_le (upper ..)
    ((selected_bound ..).trans (h.2.trans (high_lower α β h.1)))

theorem Balanced.free (h : Balanced a w n) (α : k) :
    LinearIndependent k (columnList α a w n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(shifted a w w n) ≤ finrank k (selected α a w w n)
  rw [Fintype.card_coe,card_shifted,←h.full α α]
  exact h.2.trans (high_lower α α h.1)

theorem Balanced.smaller (h : Balanced a w n) (hm : m ≤ n) (α β : k) :
    rangeAt α β a w w m = selected α a w w m := by
  apply le_antisymm (upper ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := col_mem hx ((mem_range.mp hi).trans_le (loss_inc hm _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

end Scalar7105.Contact
end
end

/- AsterCarryColumns71 -/
section
/-! Lift a relation at small precision by multiplying every term by the identical local power. -/
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def liftColumn (a w : ℕ) (hm : m ≤ n) (j : ↥(shifted a w w m)) :
    ↥(shifted a w w n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < loss w w n j.val.1
    unfold loss Tickets.fee at hh ⊢
    omega⟩

theorem column_inj (a w : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumn a w hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

def colForm (α : k) (x : Shape) (i : ℕ) :=
  (unitJet α).raw i (x 0) (x 1) (x 2) (x 3)

theorem colForm_add (α : k) (x : Shape) (i j : ℕ) :
    colForm α x (i+j) = lineX α^i*colForm α x j := by
  simp only [colForm,unitJet,Jet.raw,pow_add,mul_assoc]

theorem project_rows {ι : Type} [Fintype ι] (α : k) (n : ℕ) (c : ι → k) (u : ι → Form k) :
    (∑ i,c i • project α n (u i)) = 0 ↔ lineX α^n ∣ ∑ i,c i • u i := by
  rw [←project_zero,map_sum]
  simp only [map_smul]

theorem carry_eq (α : k) (hm : m ≤ n) (j : ↥(shifted a w w m)) :
    columnList α a w n (liftColumn a w hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relation (hm : m ≤ n) (c : ↥(shifted a w w m) → k)
    (hc : ∑ j, c j • columnList α a w m j = 0) :
    ∑ j, c j • columnList α a w n (liftColumn a w hm j) = 0 := by
  let u (j : ↥(shifted a w w m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eq]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

end Scalar7105.Contact
end
end

/- AsterBalancedRank71 -/
section
/-! Exact local rank at every precision below the balancing certificate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable [CharP k 2130706433]

theorem Balanced.independent (h : Balanced a w n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnList α a w m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_inj a w hm)) c (lift_relation hm c hc)

theorem Balanced.rank (h : Balanced a w n) (hm : m ≤ n) (α β : k) :
    finrank k (rangeAt α β a w w m) = cost a w w m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,card_shifted] at he
  exact he

end Scalar7105.Contact
end
end

/- AsterPrecision71 -/
section
/-! Exact local contact orders of a primitive equation and cancellation in products. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

structure Precision (α β : k) (H : Form k) (j : ℕ) : Prop where
  divides : lineX α^j ∣ tube α β H
  next : ¬lineX α^(j+1) ∣ tube α β H

theorem precision_exists [CharP k 2130706433] (hH : Atom R H) (α β : k) :
    ∃ j,Precision α β H j := by
  have h : ∃ j : ℕ,¬lineX α^(j+1) ∣ tube α β H :=
    ⟨H.totalDegree+Raw.index H,fun hh => (Nat.lt_succ_self _).not_ge (contact_bound hH hh)⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  generalize he : Nat.find h = j
  cases j with
  | zero => rw [pow_zero];exact one_dvd _
  | succ j =>
    by_contra hn
    have ht := Nat.find_min' h hn
    omega

theorem Precision.cancel (h : Precision α β H j) :
    lineX α^m ∣ tube α β (H*G) ↔ lineX α^(m-j) ∣ tube α β G := by
  rw [map_mul]
  constructor
  · intro hx
    obtain ⟨Q,hQ⟩ := h.divides
    have hn : ¬lineX α ∣ Q := by
      intro hv
      exact h.next (by rw [hQ,pow_succ];exact mul_dvd_mul dvd_rfl hv)
    rw [hQ,mul_assoc] at hx
    exact (line_prime α).pow_dvd_of_dvd_mul_left _ hn (cancel_line hx)
  intro hx
  have hh : m ≤ j+(m-j) := by omega
  exact (pow_dvd_pow _ hh).trans (by rw [pow_add];exact mul_dvd_mul h.divides hx)

theorem Precision.cancel_power (h : Precision α β H j) (e : ℕ) :
    lineX α^m ∣ tube α β (H^e*G) ↔ lineX α^(m-e*j) ∣ tube α β G := by
  induction e generalizing m with
  | zero => rw [pow_zero,one_mul,zero_mul,Nat.sub_zero]
  | succ e ih =>
    rw [pow_succ',mul_assoc,h.cancel,ih,Nat.succ_mul,add_comm (e*j),Nat.sub_sub]

end Scalar7105.Contact
end
end

/- AsterQuotientRank71 -/
section
/-! Elementary dimension identities for local subquotients, allowing an infinite-dimensional polynomial domain. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M N L : Type} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup L] [Module k L]

theorem same_rank (V : Submodule k M) (f : M →ₗ[k] N) (g : M →ₗ[k] L)
    (h : ∀ x,f x = 0 ↔ g x = 0) :
    finrank k (V.map f) = finrank k (V.map g) := by
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact h x
  rw [←LinearMap.range_domRestrict,←LinearMap.range_domRestrict,
    ←(f.domRestrict V).quotKerEquivRange.finrank_eq,
    ←(g.domRestrict V).quotKerEquivRange.finrank_eq,LinearMap.ker_domRestrict,
    LinearMap.ker_domRestrict,he]

theorem cut_by {V W : Submodule k M} [Module.Finite k V] (h : W ≤ V) :
    finrank k (V.map W.mkQ)+finrank k W = finrank k V := by
  have ht := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype,
    inf_eq_right.mpr h] at ht
  exact ht

theorem cut_domain (V : Submodule k M) (f : M →ₗ[k] N) (W : Submodule k N)
    [Module.Finite k (V.map f)] (h : W ≤ V.map f) :
    finrank k (V.map (W.mkQ.comp f))+finrank k W = finrank k (V.map f) := by
  rw [Submodule.map_comp]
  exact cut_by h

end Scalar7105.Contact
end
end

/- AsterLocalQuotient71 -/
section
/-! Factor the local contact test by all multiples of the fixed equation with the residual jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7105.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shadow (H : Form k) (α β : k) (a w m : ℕ) : Submodule k (Image α m) :=
  (box k a w w).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTest (H : Form k) (α β : k) (a w m : ℕ) :=
  (shadow H α β a w m).mkQ.comp (channel α β m)

theorem shadow_le (hb : H ∈ box k b u u) (ha : b ≤ a) (hw : u ≤ w) :
    shadow H α β (a-b) (w-u) m ≤ rangeAt α β a w w m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := mul_box hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hg

theorem channel_zero : channel α β m F = 0 ↔ lineX α^m ∣ tube α β F := by
  rw [←channel_ker,LinearMap.mem_ker]

theorem modTest_zero : modTest H α β a w m F = 0 ↔
    ∃ G ∈ box k a w w,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTest,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dim (hp : Precision α β H j) (a w m : ℕ) :
    finrank k (shadow H α β a w m) = finrank k (rangeAt α β a w w (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_bound [CharP k 2130706433] (hb : H ∈ box k b u u) (ha : b ≤ a)
    (hw : u ≤ w) (hp : Precision α β H j) (hB : Balanced (a-b) (w-u) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ box k a w w) :
    finrank k (P.map (modTest H α β (a-b) (w-u) m)) + cost (a-b) (w-u) (w-u) (m-j)
      ≤ cost a w w m := by
  let f := channel α β m
  let V := shadow H α β (a-b) (w-u) m
  have hl : V ≤ (box k a w w).map f := shadow_le hb ha hw
  have h₁ : Module.Finite k ((box k a w w).map f) := finite_rangeAt
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = cost (a-b) (w-u) (w-u) (m-j) from
    (shadow_dim hp _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((box k a w w).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (upper_dim ..)

end Scalar7105.Contact
end
end

end
