import ProximityPrize.SubmissionLower.Arc021
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

set_option linter.all false
set_option Elab.async false

section UnitArc022
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterDilation71 -/
section
/-! Diagonal dilations reveal the exact powers of the local variable carried by each jet monomial. -/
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

end Aster71.Contact
end
end

/- AsterRowChange71 -/
section
/-! Successive differences convert ordinary jet coordinates to a triangular basis over the coefficient ring. -/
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

end Aster71.Contact
end
end

/- AsterPerturb71 -/
section
/-! The diagonal perturbation is obtained by shifting the locator jets. Clearing the factorials gives integral identities. -/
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

end Aster71.Contact
end
end

/- AsterFollow71 -/
section
/-! Every trajectory satisfying the fourth-order identity factors through the local substitution. -/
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

end Aster71.Contact
end
end

/- AsterRowInverse71 -/
section
/-! The change of basis is invertible whenever 6 is invertible. -/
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

end Aster71.Contact
end
end

/- AsterShear71 -/
section
/-! Output shearing turns contact of a scaled input into coefficientwise divisibility. -/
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

end Aster71.Contact
end
end

/- AsterScaleClear71 -/
section
/-! Clear the negative index powers in a general input. The resulting scaled input remains inside both caps. -/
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

end Aster71.Contact
end
end

/- AsterContactCeiling71 -/
section
/-! No primitive polynomial can have local contact exceeding the sum of its two jet caps. -/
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

end Aster71.Contact
end
end

/- AsterInputPair71 -/
section
/-! At large precision a short coefficient vector and a second scaled vector give independent columns. -/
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

end Aster71.Contact
end
end

/- AsterHighPrecision71 -/
section
/-! An injective linear map at high precision gives the required lower bound with one unit of loss per ordinary jet degree. -/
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

end Aster71.Contact
end
end

/- AsterHighColumns71 -/
section
/-! A numerical first moment certificate at high precision makes the selected columns a basis. -/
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

end Aster71.Contact
end
end

/- AsterCarryColumns71 -/
section
/-! Lift a relation at small precision by multiplying every term by the identical local power. -/
set_option maxHeartbeats 350000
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

end Aster71.Contact
end
end

/- AsterBalancedRank71 -/
section
/-! Exact local rank at every precision below the balancing certificate. -/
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

end Aster71.Contact
end
end

/- AsterPrecision71 -/
section
/-! Exact local contact orders of a primitive equation and cancellation in products. -/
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

end Aster71.Contact
end
end

/- AsterQuotientRank71 -/
section
/-! Elementary dimension identities for local subquotients, allowing an infinite-dimensional polynomial domain. -/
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

end Aster71.Contact
end
end

/- AsterLocalQuotient71 -/
section
/-! Factor the local contact test by all multiples of the fixed equation with the residual jet caps. -/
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

end Aster71.Contact
end
end

/- AsterBannerSplit71 -/
section
/-! Take the residue and quotient of each scalar coefficient without changing either jet cap. -/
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

open MvPolynomial
def repaint (f : Polynomial k → Polynomial k) (F : Form k) :=
  ∑ x ∈ F.support,monomial x (f (F.coeff x))

theorem repaint_coeff (f : Polynomial k → Polynomial k) (hf : f 0=0) (F : Form k) (x : Shape) :
    (repaint f F).coeff x=f (F.coeff x) := by
  rw [repaint,coeff_sum]
  by_cases hx : x ∈ F.support
  · simp [coeff_monomial,hx]
  rw [notMem_support_iff.mp hx,hf]
  refine sum_eq_zero fun y hy => ?_
  rw [coeff_monomial,ite_eq_right (by intro h;subst y;contradiction)]

theorem repaint_box (f : Polynomial k → Polynomial k) (hf : f 0=0)
    (hF : F ∈ box k a w w) : repaint f F ∈ box k a w w := by
  refine mem_box.mpr fun x hx => mem_box.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_form (hD : 0<D.natDegree) (hF : F ∈ box k a w w) :
    ∃ G ∈ physical k a w w 0 D.natDegree,∃ R ∈ box k a w w,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin_column hD).mpr ⟨repaint_box _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,repaint_box _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

end Aster71.Banner
end
end

/- AsterBannerDivide71 -/
section
/-! Split every allowed label polynomial into a low residue and a multiple with the same caps. -/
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

theorem collect_low {R : Type} [CommRing R] [Algebra k R] {V : Submodule k R}
    (v : Fin (l+1) → V) (hi : i < l+1) :
    (collect l V v).coeff i=(v ⟨i,hi⟩).val :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ hi

theorem collect_high {R : Type} [CommRing R] [Algebra k R] {V : Submodule k R}
    (v : Fin (l+1) → V) (hi : l+1 ≤ i) :
    (collect l V v).coeff i=0 := Polynomial.ofFn_coeff_eq_zero_of_ge _ hi

theorem divide_labels (hD : 0<D.natDegree) (hP : P ∈ rack k l a w) :
    ∃ Q ∈ slab k l a w D.natDegree,∃ S ∈ rack k l a w,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_rack.mp hP
  have hp (i : Fin (l+1)) := divide_form hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : physical k a w w 0 D.natDegree := ⟨G i,hG i⟩
  let z (i : Fin (l+1)) : box k a w w := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ z,⟨z,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low z hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high z hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem rack_product (hF : F ∈ box k b u u) (hP : P ∈ rack k l a w) :
    LC F * P ∈ rack k l (b+a) (u+w) := by
  obtain ⟨hd,h⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact mul_box hF (h i)

theorem rack_const (D : Polynomial k) (hP : P ∈ rack k l a w) :
    LC (cc D) * P ∈ rack k l a w := by
  have hc : cc D ∈ box k 0 0 0 := by
    rw [full_box,Raw.index]
    simp
  simpa only [zero_add] using rack_product hc hP

end Aster71.Banner
end
end

/- AsterBannerLines71 -/
section
/-! The homogeneous fractional-linear transformation preserves each rack. -/
set_option maxHeartbeats 150000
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

variable {A B : Polynomial k}

def line (A B : Polynomial k) := LC (cc A)*LV+LC (cc B)

theorem line_deg (A B : Polynomial k) : (line A B).natDegree≤1 :=
  Polynomial.natDegree_add_le_of_degree_le
    ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le) (by simp)

theorem rack_c (hF : F ∈ box k a w w) : LC F ∈ rack k 0 a w := by
  refine in_rack.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_x (hP : P ∈ rack k l a w) : P*LV ∈ rack k (l+1) a w := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_line (hP : P ∈ rack k l a w) (A B : Polynomial k) :
    P*line A B ∈ rack k (l+1) a w := by
  have h₁ := rack_const A (rack_x hP)
  have h₂ := rack_const B hP
  rw [line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : rack k l a w ≤ rack k (l+1) a w := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_pow (hP : P ∈ rack k l a w) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ rack k (l+i) a w := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_line ih A B

theorem polar_rack (hP : P ∈ rack k l a w) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ rack k l a w := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_pow (rack_line_pow (rack_c (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem polar_line (x y : Labels k) (A B : Polynomial k) :
    polar 1 x y (line A B)=LC (cc A)*x+LC (cc B)*y := by
  rw [line,map_add,polar_C_mul,polar_X,polar_C,pow_one]

end Aster71.Banner
end
end

/- AsterBannerAxis71 -/
section
/-! The inverse pole transformation and its homogeneous determinant identity. -/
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

structure Axis (k : Type) [Field k] where
  base : Polynomial k
  grad : Polynomial k
  unit : Polynomial k
  anchor : k

namespace Axis
variable (A : Axis k)

def numerator := line (-A.unit) (Polynomial.C A.anchor*A.unit)
def denominator := line A.grad A.base
def inverseNum := line (-A.base) (Polynomial.C A.anchor*A.unit)
def inverseDen := line A.grad A.unit

def determinant := A.unit*(A.base+Polynomial.C A.anchor*A.grad)

def swap (l : ℕ) : Labels k →ₗ[k] Labels k :=
  (polar l A.inverseNum A.inverseDen).restrictScalars k

theorem stable (P : Labels k) (hp : P∈rack k l a w) : A.swap l P ∈ rack k l a w :=
  polar_rack hp _ _ _ _

theorem back_num :
    polar 1 A.numerator A.denominator A.inverseNum = LC (cc A.determinant)*LV := by
  rw [inverseNum,polar_line,numerator,denominator,line,line,determinant]
  simp only [map_mul,map_neg,map_add]
  ring

theorem back_den :
    polar 1 A.numerator A.denominator A.inverseDen = LC (cc A.determinant) := by
  rw [inverseDen,polar_line,numerator,denominator,line,line,determinant]
  simp only [map_mul,map_neg,map_add]
  ring

theorem back (hp : P.natDegree≤l) :
    polar l A.numerator A.denominator (A.swap l P) = LC (cc A.determinant)^l*P := by
  change polar l A.numerator A.denominator (polar l A.inverseNum A.inverseDen P)=_
  have hu : A.inverseNum.natDegree≤1 := line_deg ..
  have hv : A.inverseDen.natDegree≤1 := line_deg ..
  rw [polar_comp hp hu hv,A.back_num,A.back_den,polar_scaled hp]

theorem back_sub (hp : P.natDegree≤l) (Q : Labels k) (H : Form k) :
    polar l A.numerator A.denominator (A.swap l P-LC H*Q) =
      LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q := by
  rw [map_sub,A.back hp,polar_C_mul]

end Axis
end Aster71.Banner
end
end

/- AsterBannerBadge71 -/
section
/-! Coefficient orders in one label parameter over an arbitrary commutative ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {R : Type} [CommRing R] {P Q x y u v : Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)

variable {D : R}

def Badge (D : R) (n : ℕ) (P : Polynomial R) :=
  ∀ i,D^(n-i) ∣ P.coeff i

namespace Badge

theorem zero (P : Polynomial R) : Badge D 0 P := by
  intro i
  rw [Nat.zero_sub,pow_zero]
  exact one_dvd _

theorem weaken (h : Badge D m P) (hn : n≤m) : Badge D n P :=
  fun i => (pow_dvd_pow D (Nat.sub_le_sub_right hn i)).trans (h i)

theorem one (h : D ∣ P.coeff 0) : Badge D 1 P := by
  intro i
  cases i with
  | zero => rwa [Nat.sub_zero,pow_one]
  | succ i => rw [show 1-(i+1)=0 by omega,pow_zero];exact one_dvd _

theorem mul (h : Badge D m P) (g : Badge D n Q) : Badge D (m+n) (P*Q) := by
  intro i
  rw [Polynomial.coeff_mul]
  refine Finset.dvd_sum fun x hx => ?_
  have he := mem_antidiagonal.mp hx
  have hh := mul_dvd_mul (h x.1) (g x.2)
  rw [←pow_add] at hh
  exact (pow_dvd_pow D (by omega)).trans hh

theorem pow (h : Badge D 1 P) (i : ℕ) : Badge D i (P^i) := by
  induction i with
  | zero => exact zero _
  | succ i ih => rw [pow_succ];exact ih.mul h

theorem right (h : Badge D n P) (Q : Polynomial R) : Badge D n (P*Q) :=
  h.mul (zero Q)

theorem of_dvd (h : CV D^n ∣ P) : Badge D n P := by
  intro i
  rw [←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at h
  exact (pow_dvd_pow D (Nat.sub_le n i)).trans (h i)

theorem sum {ι : Type} {s : Finset ι} {p : ι → Polynomial R}
    (h : ∀ i∈s,Badge D n (p i)) : Badge D n (∑ i∈s,p i) := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact Finset.dvd_sum fun i hi => h i hi j

end Badge
end Aster71.Banner
end
end

/- AsterBannerContact71 -/
section
/-! Contact in the translated label, with powers of one common pole polynomial. -/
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

def conditions (D : Polynomial k) (b : ℕ) (P : Labels k) :=
  ∀ i < b,cc D^(b-i) ∣ (Polynomial.taylor (xx 0) P).coeff i

def atPole (D : Polynomial k) (b : ℕ) : Submodule k (Labels k) where
  carrier := {P | conditions D b P}
  zero_mem' := by
    intro i hi
    rw [map_zero,Polynomial.coeff_zero]
    exact dvd_zero _
  add_mem' := by
    intro P Q hP hQ i hi
    rw [map_add,Polynomial.coeff_add]
    exact dvd_add (hP i hi) (hQ i hi)
  smul_mem' := by
    intro c P hP i hi
    rw [LinearMap.map_smul_of_tower,Polynomial.coeff_smul,Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hP i hi) _

theorem at_iff : P ∈ atPole D b ↔
    ∀ i < b,cc D^(b-i) ∣ (Polynomial.taylor (xx 0) P).coeff i := Iff.rfl

theorem pole_zero (D : Polynomial k) : atPole D 0=⊤ := by
  apply top_unique
  exact fun _ _ i hi => (Nat.not_lt_zero _ hi).elim

theorem pole_mul (hP : P ∈ atPole D b) (F : Form k) : LC F*P ∈ atPole D b := by
  intro i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
  exact dvd_mul_of_dvd_right (hP i hi) _

theorem pole_shift (hD : D≠0) :
    LC (cc D)*P ∈ atPole D (b+1) ↔ P ∈ atPole D b := by
  have hd : cc D ≠ 0 := MvPolynomial.C_ne_zero.mpr hD
  constructor
  · intro h i hi
    have he := h i (by omega)
    rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
      show b+1-i=b-i+1 by omega,pow_succ'] at he
    exact (mul_dvd_mul_iff_left hd).mp he
  intro h i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · rw [show i+1-i=1 by omega,pow_one]
    exact dvd_mul_right _ _
  rw [show b+1-i=b-i+1 by omega,pow_succ']
  exact mul_dvd_mul_left _ (h i he)

def tangent (k : Type) [Field k] : Labels k :=
  Polynomial.X - Polynomial.C (MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k) 0)

theorem tangent_mem (D : Polynomial k) (b : ℕ) (P : Labels k) :
    tangent k ^ b * P ∈ atPole D b := by
  intro i hi
  rw [tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi]
  exact dvd_zero _

end Aster71.Banner
end
end

/- AsterBannerBadgeLift71 -/
section
/-! Pulling the translated contact back through any trial substitution. -/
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

variable {T : Type} [CommRing T] {f₀ : Labels k →+* Polynomial T} {δ : T}

theorem pole_badge (hD : f₀ (LC (cc D))=Polynomial.C δ)
    (hp : P ∈ atPole D a) (hl : P.natDegree≤l) (x y : Labels k)
    (hx : δ ∣ (f₀ (x-LC (xx 0)*y)).coeff 0) :
    Badge δ a (f₀ (polar l x y P)) := by
  have ht : (Polynomial.taylor (xx 0) P).natDegree≤l := by
    rw [Polynomial.natDegree_taylor]
    exact hl
  rw [←translated hl (xx 0),polar_sum ht,map_sum]
  refine Badge.sum fun i hi => ?_
  rw [map_mul,map_mul,map_pow,map_pow]
  have hu := (Badge.one hx).pow i
  have hc : Badge δ (a-i) (f₀ (LC ((Polynomial.taylor (xx 0) P).coeff i))) := by
    by_cases he : i<a
    · have hg := map_dvd f₀ (map_dvd LC (hp i he))
      rw [map_pow,map_pow,hD] at hg
      exact Badge.of_dvd hg
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt he)]
    exact Badge.zero _
  exact ((hc.mul hu).weaken (by omega)).right _

namespace Axis
variable (A : Axis k)

def gapLine := A.numerator-LC (xx 0)*A.denominator

theorem lift (hD : f₀ (LC (cc D))=Polynomial.C δ)
    (hp : P ∈ rack k l a w) (hq : Q.natDegree≤l)
    (hc : A.swap l P-LC H*Q ∈ atPole D a) (hx : δ ∣ (f₀ A.gapLine).coeff 0) :
    Badge δ a (f₀ (LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q)) := by
  have hl : (A.swap l P-LC H*Q).natDegree≤l :=
    (Polynomial.natDegree_sub_le ..).trans
      (max_le (in_rack.mp (A.stable P hp)).1 ((Polynomial.natDegree_C_mul_le ..).trans hq))
  have he := pole_badge hD hc hl A.numerator A.denominator hx
  rw [A.back_sub (in_rack.mp hp).1 Q H] at he
  exact he

end Axis
end Aster71.Banner
end
end

/- AsterBannerLabel71 -/
section
/-! The Taylor coefficient at a physical label and its substitution law. -/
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

variable {T : Type} [CommRing T]

def atLabel (z : k) (i : ℕ) : Labels k →ₗ[Form k] Form k :=
  (Polynomial.lcoeff _ i).comp (Polynomial.taylor (cc (Polynomial.C z)))

theorem label_eq (z : k) (i : ℕ) (P : Labels k) :
    atLabel z i P=(Polynomial.taylor (cc (Polynomial.C z)) P).coeff i := rfl

theorem label_mul (z : k) (i : ℕ) (F : Form k) (P : Labels k) :
    atLabel z i (LC F*P)=F*atLabel z i P := by
  rw [label_eq,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,label_eq]

theorem label_line (z : k) (A B : Polynomial k) :
    atLabel z 0 (line A B)=cc (A*Polynomial.C z+B) := by
  rw [label_eq,Polynomial.taylor_coeff_zero,line,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,map_add,map_mul]

def labelRead (z : k) (φ : Form k →+* T) : Labels k →+* Polynomial T :=
  (Polynomial.mapRingHom φ).comp (Polynomial.taylorAlgHom (cc (Polynomial.C z))).toRingHom

theorem read_at (z : k) (φ : Form k →+* T) (P : Labels k) (i : ℕ) :
    (labelRead z φ P).coeff i=φ (atLabel z i P) :=
  Polynomial.coeff_map (p:=Polynomial.taylor (cc (Polynomial.C z)) P) φ i

theorem read_const (z : k) (φ : Form k →+* T) (F : Form k) :
    labelRead z φ (LC F)=Polynomial.C (φ F) := by
  change (Polynomial.taylor _ (LC F)).map φ=_
  rw [Polynomial.taylor_C,Polynomial.map_C]

namespace Axis
variable (A : Axis k)

def factorAt (z : k) := A.grad*Polynomial.C z + A.base

theorem label_gap (z : k) :
    atLabel z 0 A.gapLine=cc ((Polynomial.C A.anchor-Polynomial.C z)*A.unit)-xx 0*cc (A.factorAt z) := by
  rw [gapLine,map_sub,label_mul,numerator,denominator,label_line,label_line,factorAt]
  congr 2
  ring

end Axis
end Aster71.Banner
end
end

end
end UnitArc022

section UnitArc023
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterBannerPull71 -/
section
/-! After a label derivative of order i, the common pole still counts with exponent a minus i. -/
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

namespace Axis
variable {A : Axis k} {z : k} {g₀ : Polynomial k}

def residue (A : Axis k) (D : Polynomial k) (z : k) (g₀ : Polynomial k) :=
  D ∣ (Polynomial.C A.anchor-Polynomial.C z)*A.unit-g₀*A.factorAt z

variable {T : Type} [CommRing T] {φ : Form k →+* T}

theorem gap_trace (hr : A.residue D z g₀)
    (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀)) :
    φ (cc D) ∣ (labelRead z φ A.gapLine).coeff 0 := by
  have hx := map_dvd φ (map_dvd cc hr)
  rw [map_sub,map_sub,map_mul cc g₀,map_mul φ (cc g₀)] at hx
  have hy := dvd_mul_of_dvd_left ht (φ (cc (A.factorAt z)))
  rw [sub_mul] at hy
  rw [read_at,A.label_gap,map_sub,map_mul φ (xx 0)]
  have hh := dvd_sub hx hy
  rwa [sub_sub_sub_cancel_right] at hh

theorem pull (hr : A.residue D z g₀)
    (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀))
    (hp : P ∈ rack k l a w) (hq : Q.natDegree≤l)
    (hc : A.swap l P-LC H*Q ∈ atPole D a) (i : ℕ) :
    ∃ G,φ (cc D)^(a-i) ∣ φ (cc (A.determinant^l)*atLabel z i P-H*G) := by
  have he := A.lift (read_const z φ (cc D)) hp hq hc (gap_trace hr ht) i
  rw [read_at,map_sub (atLabel z i),←map_pow LC,label_mul,label_mul,←map_pow cc] at he
  exact ⟨_,he⟩

end Axis
end Aster71.Banner
end
end

/- AsterBannerLight71 -/
section
/-! Translation by the zeroth jet preserves the scalar residue space. -/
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

def Light (h : ℕ) (F : Form k) := ∀ x,(F.coeff x).natDegree<h

theorem Light.zero (hh : 0<h) : Light h (0 : Form k) := by
  intro x
  simp [hh]

theorem Light.add (hF : Light h F) (hG : Light h G) : Light h (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact lt_of_le_of_lt (Polynomial.natDegree_add_le ..) (max_lt (hF _) (hG _))

theorem Light.sum {ι : Type} (hh : 0<h) (T : Finset ι) (f : ι → Form k)
    (hf : ∀ i ∈ T,Light h (f i)) : Light h (∑ i ∈ T,f i) := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty];exact zero hh
  | @insert a T ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self ..)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

theorem Light.nat_mul (hh : 0<h) (hF : Light h F) (n : ℕ) : Light h ((n:Form k)*F) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul];exact zero hh
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul];exact ih.add hF

theorem Light.mul_var (hh : 0<h) (hF : Light h F) (i : Coord) : Light h (F*xx i) := by
  intro x
  rw [MvPolynomial.coeff_mul_X']
  split
  · exact hF _
  rw [Polynomial.natDegree_zero]
  exact hh

theorem Light.mul_pow (hh : 0<h) (hF : Light h F) (n : ℕ) : Light h (F*xx 0^n) := by
  induction n with
  | zero => rw [pow_zero,mul_one];exact hF
  | succ n ih => rw [pow_succ,←mul_assoc];exact ih.mul_var hh _

theorem slab_light (hh : 0<h) (hP : P ∈ slab k l a w h) (i : ℕ) : Light h (P.coeff i) :=
  ((thin_column hh).mp ((in_slab.mp hP).2 i)).2

theorem taylor_light (hh : 0<h) (hP : P ∈ slab k l a w h) (i : ℕ) :
    Light h ((Polynomial.taylor (xx 0) P).coeff i) := by
  rw [Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
  apply Light.sum hh
  intro j _
  rw [Polynomial.hasseDeriv_coeff]
  exact ((slab_light hh hP _).nat_mul hh _).mul_pow hh _

end Aster71.Banner
end
end

/- AsterBannerResidue71 -/
section
/-! In one residue layer, a contact is precisely divisibility by the translated label. -/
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

theorem Light.cancel (hF : Light D.natDegree F) (h : cc D ∣ F) : F=0 := by
  obtain ⟨G,rfl⟩ := h
  by_contra he
  obtain ⟨x,hx⟩ := MvPolynomial.support_nonempty.mpr he
  have hm : (cc D*G).coeff x ≠ 0 := MvPolynomial.mem_support_iff.mp hx
  have hd := hF x
  rw [MvPolynomial.coeff_C_mul] at hm hd
  exact (Polynomial.natDegree_le_of_dvd (dvd_mul_right _ _) hm).not_gt hd

theorem residue_dvd (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree)
    (he : P-LC (cc D)*Q ∈ atPole D b) : tangent k ^ b ∣ P := by
  have hz : LV^b ∣ Polynomial.taylor (xx 0) P := by
    refine Polynomial.X_pow_dvd_iff.mpr fun i hi => ?_
    have hh := (dvd_pow_self (cc D) (show b-i ≠ 0 by omega)).trans (he i hi)
    rw [map_sub,Polynomial.coeff_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
      Polynomial.coeff_C_mul] at hh
    exact (taylor_light hD hP i).cancel ((dvd_sub_left (dvd_mul_right _ _)).mp hh)
  obtain ⟨S,hs⟩ := hz
  refine ⟨Polynomial.taylor (-(xx 0)) S,?_⟩
  apply Polynomial.taylor_injective (xx 0)
  rw [tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero,hs]

theorem residue_pole (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree) :
    P ∈ atPole D b ↔ tangent k ^ b ∣ P := by
  constructor
  · intro h
    apply residue_dvd (Q:=(0:Labels k)) hD hP
    have hh : P-LC (cc D)*(0:Labels k)=P := by simp
    rw [hh]
    exact h
  rintro ⟨Q,rfl⟩
  exact tangent_mem D b Q

theorem pole_separate (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree)
    (he : P-LC (cc D)*Q ∈ atPole D b) : P ∈ atPole D b :=
  (residue_pole hD hP).mpr (residue_dvd hD hP he)

end Aster71.Banner
end
end

/- AsterBannerColumn71 -/
section
/-! The zeroth jet raises exactly the total cap and preserves the other two bounds. -/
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

theorem box_zero_var : xx 0 ∈ box k 1 0 0 := by
  refine mem_box.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [entry,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_column (hh : 0<h) (hF : F ∈ physical k a w w 0 h) :
    xx 0 * F ∈ physical k (a+1) w w 0 h := by
  obtain ⟨hb,hf⟩ := (thin_column hh).mp hF
  refine (thin_column hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using mul_box box_zero_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _

theorem drop_column (hh : 0<h) (hF : xx 0 * F ∈ physical k a w w 0 h) :
    F ∈ physical k (a-1) w w 0 h ∧ (a=0 → F=0) := by
  by_cases he : F=0
  · exact ⟨by rw [he];exact Submodule.zero_mem _,fun _ => he⟩
  obtain ⟨hb,hf⟩ := (thin_column hh).mp hF
  have hx : xx 0 ≠ 0 := MvPolynomial.X_ne_zero _
  rw [full_box,MvPolynomial.totalDegree_mul_of_isDomain hx he,MvPolynomial.totalDegree_X,
    Raw.index_mul hx he] at hb
  refine ⟨(thin_column hh).mpr ⟨full_box.mpr ⟨by omega,by omega⟩,fun x => ?_⟩,by omega⟩
  rw [←MvPolynomial.coeff_X_mul x 0 F]
  exact hf _

theorem column_mono (ha : a≤b) : physical k a w w 0 h ≤ physical k b w w 0 h := by
  intro F hF
  refine phys_mem.mpr fun x hx => ⟨?_,(phys_mem.mp hF x hx).2⟩
  exact mem_box.mp (box_mono ha le_rfl le_rfl (phys_le hF)) x hx

end Aster71.Banner
end
end

/- AsterBannerTangent71 -/
section
/-! Multiplication by the translated label consumes one unit of each ordinary degree. -/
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

theorem tangent_ne (k : Type) [Field k] : tangent k ≠ 0 := Polynomial.X_sub_C_ne_zero _

theorem tangent_degree (k : Type) [Field k] : (tangent k).natDegree=1 :=
  Polynomial.natDegree_X_sub_C _

theorem tangent_coeff (Q : Labels k) (i : ℕ) :
    (tangent k*Q).coeff i=(LV*Q).coeff i - xx 0 * Q.coeff i := by
  have he : tangent k * Q = LV*Q-LC (xx 0)*Q := _root_.sub_mul LV (LC (xx 0)) Q
  rw [he,Polynomial.coeff_sub,Polynomial.coeff_C_mul]

theorem raise_tangent (hh : 0<h) (hP : P ∈ slab k l a w h) :
    tangent k*P ∈ slab k (l+1) (a+1) w h := by
  obtain ⟨hd,hc⟩ := in_slab.mp hP
  refine in_slab.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_column hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact column_mono (by omega) (hc i)

theorem drop_rows (hh : 0<h) (hP : tangent k*P ∈ slab k l a w h) (i : ℕ) :
    P.coeff i ∈ physical k (a-1) w w 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_column hh
    have he := (in_slab.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_column hh
    have he := (in_slab.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (column_mono (Nat.sub_le _ _) ih.1)).mp he

theorem drop_tangent (hh : 0<h) (hP : tangent k*P ∈ slab k l a w h) :
    P ∈ slab k (l-1) (a-1) w h ∧ (a=0 → P=0) := by
  refine ⟨in_slab.mpr ⟨?_,fun i => (drop_rows hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_slab.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_rows hh hP i).2 ha

end Aster71.Banner
end
end

/- AsterBannerKernel71 -/
section
/-! An exact description of the kernel in one residue layer. -/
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

theorem raise_iterate (hh : 0<h) (hP : P ∈ slab k l a w h) (b : ℕ) :
    tangent k ^ b * P ∈ slab k (l+b) (a+b) w h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_tangent hh ih

theorem drop_iterate (hh : 0<h) (hP : tangent k ^ b * P ∈ slab k l a w h) :
    P ∈ slab k (l-b) (a-b) w h ∧ (a < b → P=0) := by
  induction b generalizing l a with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_tangent hh hP
    obtain ⟨hs,hz⟩ := ih hq
    rw [Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderBox (k : Type) [Field k] (l a w h b : ℕ) :=
  if b≤a then slab k (l-b) (a-b) w h else ⊥

theorem residue_kernel (hD : 0<D.natDegree) (hl : b≤l) (a w : ℕ) :
    slab k l a w D.natDegree ⊓ atPole D b =
      (remainderBox k l a w D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD hp).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_iterate hD hp
    rw [remainderBox]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderBox] at hP
  split at hP
  · rename_i ha
    have hh := raise_iterate hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _

end Aster71.Banner
end
end

/- AsterBannerLinear71 -/
section
/-! Linear identities for one low residue and the shifted quotient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M N L : Type} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup L] [Module k L]

theorem same_finite (V : Submodule k M) (f : M →ₗ[k] N) (g : M →ₗ[k] L)
    (h : ∀ x,f x = 0 ↔ g x = 0) [Module.Finite k (V.map g)] :
    Module.Finite k (V.map f) := by
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact h x
  have hg : Module.Finite k (LinearMap.range (g.domRestrict V)) := by
    rw [LinearMap.range_domRestrict]
    infer_instance
  rw [←LinearMap.range_domRestrict]
  have hh := Module.Finite.equiv (g.domRestrict V).quotKerEquivRange.symm
  have hg' : Module.Finite k (V ⧸ LinearMap.ker (f.domRestrict V)) := by
    rw [LinearMap.ker_domRestrict,he,←LinearMap.ker_domRestrict]
    exact hh
  exact Module.Finite.equiv (f.domRestrict V).quotKerEquivRange

theorem image_kernel (V W : Submodule k M) [Module.Finite k V] :
    finrank k (V.map W.mkQ)+finrank k (V ⊓ W : Submodule k M)=finrank k V := by
  have hg := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype] at hg
  exact hg

theorem inj_map_dim (V : Submodule k M) {f : M →ₗ[k] N} (hf : Function.Injective f) :
    finrank k (V.map f) = finrank k V := by
  rw [←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj]
  exact fun _ _ he => Subtype.ext (hf he)

theorem add_dim (V W : Submodule k M) [Module.Finite k V] [Module.Finite k W]
    (h : Disjoint V W) :
    finrank k (V ⊔ W : Submodule k M)=finrank k V+finrank k W := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [disjoint_iff.mp h,finrank_bot,add_zero] at he
  exact he

end Aster71.Banner
end
end

/- AsterBannerImage71 -/
section
/-! Direct sum of the leading residue image and the image of all later layers. -/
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

def testPole (D : Polynomial k) (b : ℕ) :=
  Submodule.mkQ (R:=k) (M:=Labels k) (atPole D b)

def poleImage (D : Polynomial k) (l a w b : ℕ) :=
  (rack k l a w).map (testPole D b)

def poleHead (D : Polynomial k) (l a w b : ℕ) :=
  (slab k l a w D.natDegree).map (testPole D b)

def liftPole (D : Polynomial k) (b : ℕ) :=
  (testPole D b).comp (LinearMap.mulLeft k (LC (cc D)))

def poleTail (D : Polynomial k) (l a w b : ℕ) :=
  (rack k l a w).map (liftPole D b)

theorem pole_eq_zero : (testPole D b) P=0 ↔ P ∈ atPole D b := by
  unfold testPole
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ (R:=k) (M:=Labels k) (atPole D b)]

theorem lift_apply (D : Polynomial k) (b : ℕ) (P : Labels k) :
    liftPole D b P=(testPole D b) (LC (cc D)*P) := rfl

theorem lift_zero (hD : D≠0) (b : ℕ) (P : Labels k) :
    liftPole D (b+1) P=0 ↔ (testPole D b) P=0 := by
  rw [lift_apply,pole_eq_zero,pole_eq_zero,pole_shift hD]

theorem pole_sum (hD : 0 < D.natDegree) (l a w b : ℕ) :
    poleImage D l a w b=poleHead D l a w b ⊔ poleTail D l a w b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_labels hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono slab_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,rack_const D hP,rfl⟩

theorem pole_split (hD : 0 < D.natDegree) (l a w b : ℕ) :
    Disjoint (poleHead D l a w b) (poleTail D l a w b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD hP
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance head_finite : Module.Finite k (poleHead D l a w b) := by
  unfold poleHead
  infer_instance

end Aster71.Banner
end
end

/- AsterBannerShift71 -/
section
/-! Transfer a finite rank to another kernel presentation before specializing the polynomial module. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

theorem shift_finite (V U W : Submodule k M) (f : M →ₗ[k] M)
    (h : ∀ x,f x ∈ U ↔ x ∈ W) (hg : Module.Finite k (V.map W.mkQ)) :
    Module.Finite k (V.map (U.mkQ.comp f)) := by
  refine same_finite V _ W.mkQ fun x => ?_
  rw [LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
    Submodule.ker_mkQ,Submodule.ker_mkQ]
  exact h x

theorem shift_rank (V U W : Submodule k M) (f : M →ₗ[k] M)
    (h : ∀ x,f x ∈ U ↔ x ∈ W) :
    finrank k (V.map (U.mkQ.comp f))=finrank k (V.map W.mkQ) := by
  apply Contact.same_rank
  intro x
  rw [LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
    Submodule.ker_mkQ,Submodule.ker_mkQ]
  exact h x

theorem finite_sup (V W : Submodule k M) (hV : Module.Finite k V) (hW : Module.Finite k W) :
    Module.Finite k (V ⊔ W : Submodule k M) := by infer_instance

end Aster71.Banner
end
end

/- AsterBannerContract71 -/
section
/-! Pull a quotient constraint back through a linear substitution with a fixed subspace of multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

def contraction (U W : Submodule k M) (g : M →ₗ[k] M) := (U ⊔ W.map g).mkQ

theorem contract_zero (U W : Submodule k M) (g : M →ₗ[k] M) (x : M) :
    contraction U W g x=0 ↔ ∃ y ∈ W,x-g y ∈ U := by
  rw [contraction,←LinearMap.mem_ker,Submodule.ker_mkQ,Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,by rw [add_sub_cancel_right];exact hu⟩
  rintro ⟨y,hy,h⟩
  exact ⟨_,h,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩

theorem contract_rank (V U W S : Submodule k M) (g f : M →ₗ[k] M)
    (hv : Module.Finite k (V.map U.mkQ))
    (hS : ∀ x ∈ S,f x ∈ V) (hw : ∀ x ∈ W,g x ∈ V) (hg : ∀ x,g x ∈ U ↔ x ∈ U) :
    finrank k (S.map ((contraction U W g).comp f))+finrank k (W.map U.mkQ)
      ≤ finrank k (V.map U.mkQ) := by
  let T := W.map (U.mkQ.comp g)
  let z := T.mkQ.comp U.mkQ
  have ht : T ≤ V.map U.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hw x hx,rfl⟩
  have he : ∀ x,contraction U W g x=0 ↔ z x=0 := by
    intro x
    change _ ↔ T.mkQ (U.mkQ x)=0
    rw [contract_zero,←LinearMap.mem_ker,Submodule.ker_mkQ]
    constructor
    · rintro ⟨y,hy,hh⟩
      rw [←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero] at hh
      exact ⟨y,hy,hh.symm⟩
    rintro ⟨y,hy,hh⟩
    refine ⟨y,hy,?_⟩
    rw [←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hh.symm
  have hf : Module.Finite k (V.map z) := by
    unfold z
    rw [Submodule.map_comp]
    infer_instance
  have hs : S.map f ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hS x hx
  rw [Contact.same_rank _ _ (z.comp f) (fun x => he (f x)),Submodule.map_comp,
    ←shift_rank W U U g hg]
  exact (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hs)) _).trans
    (Contact.cut_domain V _ T ht).le

end Aster71.Banner
end
end

/- AsterBannerCancel71 -/
section
/-! Removing a primitive jet equation does not change translated contact. -/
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

theorem pole_factor (hH : Raw.Atom R H) (hD : D≠0) (n : ℕ) :
    ¬ H ∣ cc D ^ n := by
  intro hd
  have hg := Raw.degree_factor (pow_ne_zero n (MvPolynomial.C_ne_zero.mpr hD)) hd
  rw [←map_pow,MvPolynomial.totalDegree_C] at hg
  exact hH.degree_pos.not_ge hg

theorem pole_cancel (hH : Raw.Atom R H) (hD : D≠0) :
    LC H*P ∈ atPole D b ↔ P ∈ atPole D b := by
  refine ⟨fun hh i hi => ?_,fun h => pole_mul h _⟩
  have h₁ := hh i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul] at h₁
  obtain ⟨F,hF⟩ := h₁
  have hg : H ∣ cc D ^ (b-i)*F := hF ▸ dvd_mul_right _ _
  obtain ⟨G,rfl⟩ := (hH.prime.dvd_or_dvd hg).resolve_left (pole_factor hH hD _)
  refine ⟨G,mul_left_cancel₀ hH.prime.ne_zero ?_⟩
  rw [hF,mul_left_comm]

theorem stretch (hh : H ∈ box k c u u) (hc : c≤a) (hu : u≤w)
    (hP : P ∈ rack k l (a-c) (w-u)) : LC H*P ∈ rack k l a w := by
  obtain ⟨hd,hp⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨Polynomial.natDegree_C_mul_le _ _ |>.trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  have he := mul_box hh (hp i)
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu] at he

end Aster71.Banner
end
end

/- AsterBannerLoss71 -/
section
/-! A closed sum for the dimensions removed by the translated-label powers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Biv

def lost (l a w b : ℕ) :=
  if b≤a then (l-b+1)*sizeBox (a-b) w else 0

theorem lost_eq (hj : j < l) (a w : ℕ) :
    lost l a w (j+1) =
      ∑ x ∈ sheets w,(l-j)*(a-prefixDegree x-j) := by
  unfold lost
  split
  · rename_i ha
    rw [size_sheet,mul_sum]
    refine sum_congr rfl fun x _ => congrArg₂ Nat.mul (by omega) (by omega)
  symm
  refine sum_eq_zero fun x _ => ?_
  rw [show a-prefixDegree x-j=0 by omega,mul_zero]

theorem sum_choose2 (n : ℕ) : ∑ i ∈ range (n+1),i=(n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right,add_comm]

theorem row_weight (hn : n≤l) (hb : n≤b) :
    (∑ j ∈ range b,(l-j)*(n-j))+(n+2).choose 3 =
      (l+1)*∑ i ∈ range (n+1),i := by
  induction n generalizing b l with
  | zero => simp
  | succ n ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases l with
      | zero => omega
      | succ l =>
        have hh := ih (l:=l) (b:=b) (by omega) (by omega)
        rw [sum_range_succ',Nat.sub_zero,Nat.sub_zero]
        simp only [Nat.succ_sub_succ_eq_sub]
        rw [show n+1+2=n+2+1 by omega,Nat.choose_succ_succ',
          show (n+2).choose 2 = ∑ i ∈ range (n+2),i from (sum_choose2 _).symm,
          sum_range_succ (n:=n+1)]
        calc
          _ = ((∑ j ∈ range b,(l-j)*(n-j))+(n+2).choose 3)+
            ((l+1)*(n+1)+(∑ i ∈ range (n+1),i)+(n+1)) := by ring
          _ = _ := by rw [hh];ring

end Aster71.Banner
end
end

/- AsterBannerTail71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 1190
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

theorem tail_finite (hn : D≠0) (ih : Module.Finite k (poleImage D l a w b)) :
    Module.Finite k (poleTail D l a w (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem tail_rank (hn : D≠0) (l a w b : ℕ) :
    finrank k (poleTail D l a w (b+1))=finrank k (poleImage D l a w b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

end Aster71.Banner
end
end

/- AsterBannerRank71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 1190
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

theorem pole_initial (D : Polynomial k) (l a w : ℕ) : poleImage D l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem pole_finite (hD : 0<D.natDegree) (l a w b : ℕ) :
    Module.Finite k (poleImage D l a w b) := by
  induction b with
  | zero => rw [pole_initial];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (poleTail D l a w (b+1)) :=
      tail_finite hn ih
    rw [pole_sum hD]
    exact finite_sup (poleHead D l a w (b+1)) (poleTail D l a w (b+1)) head_finite ht

theorem step_rank (hD : 0<D.natDegree) (l a w b : ℕ) :
    finrank k (poleImage D l a w (b+1))=
      finrank k (poleHead D l a w (b+1))+finrank k (poleImage D l a w b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := pole_finite hD l a w b
  have ht : Module.Finite k (poleTail D l a w (b+1)) :=
    tail_finite hn hi
  rw [pole_sum hD]
  have he := @add_dim k _ _ _ _ (poleHead D l a w (b+1)) (poleTail D l a w (b+1))
    head_finite ht (pole_split hD l a w (b+1))
  rw [he]
  exact congrArg (finrank k (poleHead D l a w (b+1)) + ·) (tail_rank hn l a w b)

theorem head_rank (hD : 0<D.natDegree) (hl : b≤l) (a w : ℕ) :
    finrank k (poleHead D l a w b)+D.natDegree*lost l a w b =
      D.natDegree*((l+1)*sizeBox a w) := by
  have hr := image_kernel (M:=Labels k) (slab k l a w D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [residue_kernel hD hl,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderBox k l a w D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,slab_dim] at hr
  change finrank k (poleHead D l a w b)+finrank k (remainderBox k l a w D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [lost,remainderBox]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,slab_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

end Aster71.Banner
end
end

/- AsterBannerSeries71 -/
section
/-! The local deficit sums to a linear term in the two jet weights and a fixed correction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Biv

theorem loss_total (hw : w≤a) (ha : a≤b) (hb : b≤l) :
    (∑ j ∈ range b,lost l a w (j+1))+poleBox a w+(l+1)*derBox a w =
      (l+1)*degBox a w := by
  have hq : ∑ j ∈ range b,lost l a w (j+1) =
      ∑ x ∈ sheets w,∑ j ∈ range b,(l-j)*(a-prefixDegree x-j) := by
    rw [sum_comm (s:=sheets w)]
    exact sum_congr rfl fun j hj => lost_eq ((mem_range.mp hj).trans_le hb) a w
  rw [hq,poleBox,der_sheet,deg_sheet,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hp := (prefix_le hx).trans hw
  have hn : a-prefixDegree x≤b := by omega
  rw [row_weight (hn.trans hb) hn,show a+1-prefixDegree x=a-prefixDegree x+1 by omega,
    sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_add]

end Aster71.Banner
end
end

/- AsterBannerTally71 -/
section
/-! Exact pole rank with the cubic deficit separated. -/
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

theorem depth_rank (hD : 0<D.natDegree) (hb : b≤l) (a w : ℕ) :
    finrank k (poleImage D l a w b)+D.natDegree*(∑ j ∈ range b,lost l a w (j+1))=
      D.natDegree*(b*((l+1)*sizeBox a w)) := by
  induction b with
  | zero => rw [pole_initial,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [step_rank hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      head_rank hD hb,ih (by omega)]
    ring

theorem full_rank (hD : 0<D.natDegree) (hw : w≤a) (ha : a≤b) (hb : b≤l) :
    finrank k (poleImage D l a w b)+D.natDegree*((l+1)*degBox a w)=
      D.natDegree*((l+1)*(b*sizeBox a w+derBox a w)+poleBox a w) := by
  rw [←loss_total hw ha hb,mul_add,mul_add,←add_assoc,←add_assoc,depth_rank hD hb]
  ring

end Aster71.Banner
end
end

/- AsterContactDerivative71 -/
section
/-! Contact loss under differentiation in the top jet is at most one, even at singular points. -/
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

theorem partial_tube_var (α β : k) (i : Coord) :
    6*lineX α*tube α β (pderiv 3 (xx i)) =
      lineX α*pderiv 2 (tube α β (xx i)) - pderiv 3 (tube α β (xx i)) := by
  have h₂ (j : Coord) : pderiv j (2:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  have h₆ (j : Coord) : pderiv j (6:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,h₂,h₆] <;> ring

theorem partial_tube (α β : k) (F : Form k) :
    6*lineX α*tube α β (pderiv 3 F) =
      lineX α*pderiv 2 (tube α β F) - pderiv 3 (tube α β F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    linear_combination hf + hg
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    linear_combination tube α β (xx i)*hf + tube α β F*partial_tube_var α β i

theorem partial_local (i : Coord) (hh : lineX α^m ∣ F) :
    lineX α^m ∣ pderiv i F := by
  obtain ⟨G,rfl⟩ := hh
  rw [lineX,←map_pow,pderiv_C_mul]
  exact dvd_mul_right ..

theorem partial_drop [CharP k 2130706433] (hh : lineX α^m ∣ tube α β F) :
    lineX α^(m-1) ∣ tube α β (pderiv 3 F) := by
  have h : lineX α^m ∣ 6*lineX α*tube α β (pderiv 3 F) := by
    rw [partial_tube]
    exact dvd_sub (dvd_mul_of_dvd_right (partial_local 2 hh) _) (partial_local 3 hh)
  have h₆ := six_unit (cc)
  rw [mul_assoc] at h
  apply cancel_line
  rw [pow_one]
  obtain ⟨q,hq⟩ := h₆.exists_left_inv
  have ht := dvd_mul_of_dvd_right h q
  rwa [←mul_assoc,hq,one_mul] at ht

end Aster71.Contact
end
end

/- AsterOrbitLine71 -/
section
/-! A four-parameter perturbation using the chosen hit locator and its first three derivatives. -/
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

variable {M : Type} [CommRing M] {T : M} {v₁ : Coord → M}

def arc (v₁ x : Coord → M) : Coord → M :=
  (fun i => x 0*v₁ i)+(fun i => x 1*tick v₁ i)+
    (fun i => x 2*tick (tick v₁) i)+(fun i => x 3*tick (tick (tick v₁)) i)

theorem moves.arc (h : moves T 0 v₁) (x : Coord → M) : moves T 0 (arc v₁ x) := by
  simpa only [mul_zero,zero_add,Contact.arc] using (((h.scale (x 0)).add (h.shift.scale (x 1))).add
    (h.shift.shift.scale (x 2))).add (h.shift.shift.shift.scale (x 3))

theorem arc_eq (v₁ x : Coord → M) : arc v₁ x =
    ![x 0*v₁ 0,x 0*v₁ 1+x 1*v₁ 0,x 0*v₁ 2+2*x 1*v₁ 1+2*x 2*v₁ 0,
      x 0*v₁ 3+3*x 1*v₁ 2+6*x 2*v₁ 1+6*x 3*v₁ 0] := by
  ext i : 1
  fin_cases i <;> simp [arc,tick] <;> ring

def perturb (P Z₀ : Polynomial k) : Coord → Form k :=
  (fun i => cc (state P i)) + arc (fun i => cc (state Z₀ i)) xx

theorem perturb_moves {P Z₀ : Polynomial k} (hp : P.eval α = β) (hz : Z₀.eval α = 0) :
    moves (lineX α) (cc (Polynomial.C β)) (perturb P Z₀) := by
  have hh := (state_moves α P).map cc
  have he := (state_moves α Z₀).map cc
  rw [hp] at hh
  rw [hz,map_zero,map_zero] at he
  simpa only [add_zero,lineX,perturb] using hh.add (he.arc xx)

theorem perturb_pass [CharP k 2130706433] {P Z₀ : Polynomial k}
    (hp : P.eval α = β) (hz : Z₀.eval α = 0)
    (he : lineX α^m ∣ tube α β F) :
    lineX α^m ∣ aeval (perturb P Z₀) F :=
  (perturb_moves hp hz).passes cc he

end Aster71.Contact
end
end

/- AsterUndoArc71 -/
section
/-! The triangular parametrization covers every tuple in an ideal once the zeroth locator component is a unit. -/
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

variable {M : Type} [CommRing M] {v₀ v₁ : Coord → M} {J : Ideal M}

theorem solve_step {u b r : M} (hu : IsUnit u) (hb : b ∈ J) (hr : r ∈ J) :
    ∃ x ∈ J,b+u*x=r := by
  obtain ⟨t,he⟩ := hu.exists_right_inv
  refine ⟨t*(r-b),Ideal.mul_mem_left _ _ (Ideal.sub_mem J hr hb),?_⟩
  rw [←mul_assoc,he,one_mul]
  ring

theorem undo_arc (h₀ : IsUnit (v₀ 0)) (h₂ : IsUnit (2:M)) (h₆ : IsUnit (6:M))
    (hv : ∀ i,v₁ i ∈ J) : ∃ x : Coord → M,(∀ i,x i ∈ J) ∧ arc v₀ x = v₁ := by
  obtain ⟨x,hx,ex⟩ := solve_step h₀ (J.zero_mem) (hv 0)
  have hxi (i) := Ideal.mul_mem_right (v₀ i) J hx
  obtain ⟨y,hy,ey⟩ := solve_step h₀ (hxi 1) (hv 1)
  have hyi (n : M) (i) := Ideal.mul_mem_right (v₀ i) J (Ideal.mul_mem_left J n hy)
  obtain ⟨z,hz,ez⟩ := solve_step (h₂.mul h₀) (J.add_mem (hxi 2) (hyi 2 1)) (hv 2)
  have hzi := Ideal.mul_mem_right (v₀ 1) J (Ideal.mul_mem_left J 6 hz)
  obtain ⟨w,hw,ew⟩ := solve_step (h₆.mul h₀)
    (J.add_mem (J.add_mem (hxi 3) (hyi 3 2)) hzi) (hv 3)
  refine ⟨![x,y,z,w],?_,?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    exact hw
  rw [arc_eq]
  ext i : 1
  fin_cases i <;> simp
  · linear_combination ex
  · linear_combination ey
  · linear_combination ez
  linear_combination ew

end Aster71.Contact
end
end

/- AsterAroundArc71 -/
section
/-! Recover ordinary Taylor coefficients over the rational function field by a linear reparametrization. -/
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

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

def point (E : Type) [Field E] [Algebra (Polynomial k) E] (P : Polynomial k) : Coord → E :=
  fun i => algebraMap (Polynomial k) E (state P i)

theorem arc_map {U V : Type} [CommRing U] [CommRing V]
    (φ : U →+* V) (f g : Coord → U) (i : Coord) :
    φ (arc f g i) = arc (φ ∘ f) (φ ∘ g) i := by
  rw [arc_eq,arc_eq]
  fin_cases i <;> simp [map_ofNat]

theorem arrange {P Z₀ : Polynomial k} (y : Coord → MvPolynomial Coord E)
    (hy : arc (fun i => CE (point E Z₀ i)) y = XE) (F : Form k) :
    aeval y (toE (aeval (perturb P Z₀) F)) = around (point E P) (toE F) := by
  induction F using MvPolynomial.induction_on with
  | C p => simp [around]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X Q i hq =>
    simp only [map_mul,hq,map_X,aeval_X]
    congr 1
    rw [perturb,Pi.add_apply,map_add,map_add,map_C,aeval_C,algebraMap_eq,
      arc_map,←AlgHom.coe_toRingHom,arc_map]
    have hC : ((aeval y : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E) : MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ fun i => cc (state Z₀ i)) =
        (fun i => CE (point E Z₀ i)) := by
      ext i : 1
      simp [point]
    have hX : ((aeval y : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E) : MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ xx) = y := by
      ext i : 1
      simp
    rw [hC,hX,hy,around,aeval_X]
    rfl

theorem inverse [CharP k 2130706433] {Z₀ : Polynomial k} (hz : Z₀ ≠ 0) :
    ∃ y : Coord → MvPolynomial Coord E, (∀ i,y i ∈ idealOfVars Coord E) ∧
      arc (fun i => CE (point E Z₀ i)) y = XE := by
  refine undo_arc ?_ ?_ (six_unit ((CE).comp ν)) ?_
  · exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr hz)).map CE
  · have hh : (2:k) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (((CE).comp ν).comp Polynomial.C)
  exact fun i => Ideal.subset_span ⟨i,rfl⟩

end Aster71.Contact
end
end

/- AsterTiltBound71 -/
section
/-! Signed coefficient heights after introducing the four locator parameters. -/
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

def TiltBound (g h : ℕ) (F : Form k) :=
  ∀ x : Shape, (F.coeff x).natDegree ≤ h + g*x.degree

variable {g : ℕ}

theorem TiltBound.mono (hf : TiltBound g h F) (hh : h ≤ m) :
    TiltBound g m F := fun x => (hf x).trans (Nat.add_le_add_right hh _)

theorem TiltBound.add (hf : TiltBound g h F) (ht : TiltBound g h G) :
    TiltBound g h (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact Polynomial.natDegree_add_le_of_degree_le (hf x) (ht x)

theorem TiltBound.mul (hf : TiltBound g h F) (ht : TiltBound g m G) :
    TiltBound g (h+m) (F*G) := by
  intro x
  rw [MvPolynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  rintro ⟨i,j⟩ hij
  have he : i+j=x := mem_antidiagonal.mp hij
  subst x
  rw [map_add,mul_add]
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hf i) (ht j)).trans (by omega))

theorem TiltBound.const {P : Polynomial k} (hp : P.natDegree ≤ h) (g : ℕ) :
    TiltBound g h (cc P) := by
  intro x
  rw [MvPolynomial.coeff_C]
  split
  · exact hp.trans (Nat.le_add_right ..)
  simp

theorem TiltBound.num (g r : ℕ) : TiltBound g 0 (r : Form k) := by
  simpa only [map_natCast] using TiltBound.const
    (P:=Polynomial.C (r:k)) (show (Polynomial.C (r:k)).natDegree ≤ 0 by simp) g

theorem TiltBound.pow (hf : TiltBound g h F) (n : ℕ) :
    TiltBound g (h*n) (F^n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_zero,Nat.cast_one] using TiltBound.num (k:=k) g 1
  | succ n ih =>
    rw [pow_succ,mul_add,mul_one]
    exact ih.mul hf

theorem TiltBound.sum {ι : Type} {s : Finset ι} {f : ι → Form k}
    (hf : ∀ i ∈ s, TiltBound g h (f i)) :
    TiltBound g h (∑ i ∈ s,f i) := by
  intro x
  rw [MvPolynomial.coeff_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun i hi => hf i hi x

theorem TiltBound.coord {P : Polynomial k} (hp : P.natDegree ≤ h+g) (i : Coord) :
    TiltBound g h (xx i*cc P) := by
  intro x
  rw [mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
  split
  · rename_i he
    rw [←he,mul_one,Finsupp.degree_single,mul_one]
    exact hp
  simp

end Aster71.Contact
end
end

/- AsterArcHeight71 -/
section
/-! Control the extra height from the locator independently on each homogeneous part. -/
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

variable {g : ℕ} {P Z₀ : Polynomial k}

theorem state_deg (hp : P.natDegree ≤ d) (i : Coord) : (state P i).natDegree ≤ d := by
  have ht {Q : Polynomial k} (hq : Q.natDegree ≤ d) :
      (Polynomial.derivative Q).natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le ..).trans hq)
  fin_cases i
  · exact hp
  · exact ht hp
  · exact ht (ht hp)
  · exact ht (ht (ht hp))

theorem TiltBound.scale (hf : TiltBound g h F) (m : ℕ) :
    TiltBound g h ((m:Form k)*F) := by
  simpa only [zero_add] using (TiltBound.num g m).mul hf

theorem perturb_height (hp : P.natDegree ≤ d) (hz : Z₀.natDegree ≤ d+g) (i : Coord) :
    TiltBound g d (perturb P Z₀ i) := by
  have hl (i j : Coord) := TiltBound.coord (state_deg hz j) i
  rw [perturb,Pi.add_apply,arc_eq]
  apply (TiltBound.const (state_deg hp i) _).add
  fin_cases i
  · exact hl 0 0
  · exact (hl 0 1).add (hl 1 0)
  · simp only [mul_assoc]
    exact_mod_cast
      ((hl 0 2).add ((hl 1 1).scale 2)).add ((hl 2 0).scale 2)
  · simp only [mul_assoc]
    exact_mod_cast
      (((hl 0 3).add ((hl 1 2).scale 3)).add ((hl 2 1).scale 6)).add ((hl 3 0).scale 6)

theorem perturb_total (hp : P.natDegree ≤ d) (hz : Z₀.natDegree ≤ d+g)
    (hf : altitude d F ≤ h) : TiltBound g h (aeval (perturb P Z₀) F) := by
  have ht := perturb_height hp hz
  rw [F.as_sum,map_sum]
  refine TiltBound.sum fun x hx => ?_
  have he := altitude_iff.mp hf x hx
  rw [deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
  rw [mono_eq]
  simp only [map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
  exact (((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
    ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he

end Aster71.Contact
end
end

/- AsterArcZero71 -/
section
/-! Divisibility at distinct pins forces the low homogeneous coefficients to vanish. -/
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

variable {ι : Type} {pin msg : ι → k}

variable {g : ℕ} {P : Polynomial k} {J : Finset ι}

theorem packet_dvd (hi : Function.Injective pin)
    (hF : ∀ i ∈ J, lineX (pin i)^m ∣ F) (x : Shape) :
    (locator pin J)^m ∣ F.coeff x := by
  rw [locator,←Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (Polynomial.pairwise_coprime_X_sub_C hi hij).pow_left.pow_right
  intro i hi
  have he := hF i hi
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
  exact he x

theorem packet_zero (hi : Function.Injective pin)
    (hF : ∀ i ∈ J, lineX (pin i)^m ∣ F) (ht : TiltBound g h F)
    (hx : h+g*x.degree < J.card*m) : F.coeff x = 0 := by
  by_contra he
  have hh := Polynomial.natDegree_le_of_dvd (packet_dvd hi hF x) he
  rw [Polynomial.natDegree_pow,locator_degree,mul_comm] at hh
  exact hx.not_ge (hh.trans (ht x))

theorem perturb_zero [CharP k 2130706433] (hi : Function.Injective pin)
    (hp : P.natDegree ≤ d) (hz : J.card = d+g) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hf : altitude d F ≤ h) (ha : accepts pin msg m F)
    (hx : h+g*x.degree < J.card*m) :
    (aeval (perturb P (locator pin J)) F).coeff x = 0 := by
  refine packet_zero hi (fun i hj => perturb_pass (hits i hj)
    ((locator_eval pin J hi i).mpr hj) (ha i)) ?_ hx
  exact perturb_total hp (by rw [locator_degree,hz]) hf

end Aster71.Contact
end
end

/- AsterContactOrder71 -/
section
/-! A polynomial with sufficient physical contact vanishes to the required order at every designated state. -/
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

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {ι : Type} {pin msg : ι → k}

variable [CharP k 2130706433] {g : ℕ} {P Z₀ : Polynomial k} {J : Finset ι}

theorem order_of_perturb (hz : Z₀ ≠ 0)
    (hf : ∀ x : Shape,x.degree < n → (aeval (perturb P Z₀) F).coeff x = 0) :
    toE F ∈ thick (point E P) n := by
  obtain ⟨y,hy,he⟩ := inverse (E:=E) hz
  change around (point E P) (toE F) ∈ idealOfVars Coord E ^ n
  rw [←arrange y he]
  refine map_origin (F:=aeval y) (fun i => by rw [aeval_X];exact hy i) ?_
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [coeff_map,hf x hx,map_zero]

theorem order_at (hi : Function.Injective pin)
    (hp : P.natDegree ≤ d) (hz : J.card = d+g) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hf : altitude d F + g*j < m*J.card) (ha : accepts pin msg m F) :
    toE F ∈ thick (point E P) (j+1) := by
  refine order_of_perturb (locator_ne pin J) fun x hx =>
    perturb_zero hi hp hz hits le_rfl ha ?_
  rw [mul_comm J.card]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left g (Nat.le_of_lt_succ hx)) _).trans_lt hf

end Aster71.Contact
end
end

end
end UnitArc023

section UnitCroppedRank
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def tag (i : Coord) := if i = 3 then 1 else 0

theorem tag_eq (x : Shape) : Finsupp.weight tag x = x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [smul_eq_mul,tag]

theorem caps : F ∈ box k a w l ↔ F ∈ box k a w w ∧ WeightCap tag l F := by
  constructor
  · intro hF
    constructor
    · refine mem_box.mpr fun x hx => ?_
      obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp hF x hx)
      exact entry.mpr ⟨hd,hw,by rw [ord_eq] at hw;omega⟩
    · intro x hx
      rw [tag_eq]
      exact (entry.mp (mem_box.mp hF x hx)).2.2
  · rintro ⟨hf,hg⟩
    refine mem_box.mpr fun x hx => ?_
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp hf x hx)
    exact entry.mpr ⟨hd,hw,by rw [← tag_eq];exact hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ box k a w l) : g F ∈ box k a w l := by
  rw [caps] at hF ⊢
  refine ⟨hg.in_box hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [tag_eq]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    by_cases hi : i = 3
    · rw [tag, if_pos hi]; omega
    have hi' : i.val ≤ 2 := (by decide : ∀ j : Fin 4, j ≠ 3 → j.val ≤ 2) i hi
    rw [tag, if_neg hi]
    omega

theorem product (hF : F ∈ box k a w l) (hG : G ∈ box k b u z) :
    F*G ∈ box k (a+b) (w+u) (l+z) := by
  rw [caps] at hF hG ⊢
  exact ⟨mul_box hF.1 hG.1,hF.2.mul hG.2⟩

theorem series_cap {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Contact.entries a w l) g) :
    F ∈ box k a w l :=
  mem_box.mpr fun x hx => (series_mem.mp hf x hx).1

theorem relax {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Contact.entries a w l) g) :
    F ∈ seriesSpace k (Contact.entries a w w) g :=
  series_mem.mpr fun x hx => ⟨mem_box.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩

theorem normal_cap (α β : k) (s₀ : Scales k) (hF : F ∈ box k a w l) :
    normalized α β s₀ F ∈ box k a w l :=
  stable_cap (g:=dilation α 0) (dilation_stable α 0)
    (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

abbrev PairedC (k : Type) [Field k] (a w z m : ℕ) :=
  seriesSpace k (Contact.entries a w z) ord × seriesSpace k (Contact.entries a w z) (rest m)

def registerC (α β : k) (s₀ : Scales k) (a w z m : ℕ) :
    PairedC k a w z m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_applyC (α β : k) (s₀ : Scales k) (v : PairedC k a w z m) :
    registerC α β s₀ a w z m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dimC (k : Type) [Field k] (z : ℕ) (hm : a+2*w ≤ m) :
    finrank k (PairedC k a w z m) = columns a w z 1 m := by
  letI : Module.Free k (seriesSpace k (Contact.entries a w z) ord) := Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) ord)
  letI : Module.Free k (seriesSpace k (Contact.entries a w z) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) (rest m))
  unfold PairedC
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := entry.mp hx
  rw [rest,one_mul]
  omega

theorem high_lowerC [CharP k 2130706433] (α β : k) (z : ℕ) (hm : a+2*w ≤ m) :
    columns a w z 1 m ≤ finrank k (rangeAt α β a w z m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (registerC α β s₀ a w z m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : registerC α β s₀ a w z m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ rangeAt α β a w z m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨registerC α β s₀ a w z m v,Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dimC k z hm] at h
  exact h

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def BalancedC (a w z n : ℕ) :=
  a+2*w ≤ n ∧ cost a w z n ≤ columns a w z 1 n

def columnListC (α : k) (a w z m : ℕ) (j : ↥(shifted a w z m)) :=
  col α m j.val.1 j.val.2

theorem loss_incC (hm : m ≤ n) (w z : ℕ) (x : Shape) : loss w z m x ≤ loss w z n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem BalancedC.full (h : BalancedC a w z n) (α β : k) :
    rangeAt α β a w z n = Contact.selected α a w z n :=
  Submodule.eq_of_le_of_finrank_le (Contact.upper ..)
    ((Contact.selected_bound ..).trans (h.2.trans (high_lowerC α β z h.1)))

theorem BalancedC.free (h : BalancedC a w z n) (α : k) :
    LinearIndependent k (columnListC α a w z n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(shifted a w z n) ≤ finrank k (Contact.selected α a w z n)
  rw [Fintype.card_coe,card_shifted,←h.full α α]
  exact h.2.trans (high_lowerC α α z h.1)

theorem BalancedC.smaller (h : BalancedC a w z n) (hm : m ≤ n) (α β : k) :
    rangeAt α β a w z m = Contact.selected α a w z m := by
  apply le_antisymm (Contact.upper ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := col_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

def liftColumnC (a w z : ℕ) (hm : m ≤ n) (j : ↥(shifted a w z m)) :
    ↥(shifted a w z n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < loss w z n j.val.1
    unfold loss Tickets.fee at hh ⊢
    omega⟩

theorem column_injC (a w z : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumnC a w z hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

theorem carry_eqC (α : k) (hm : m ≤ n) (j : ↥(shifted a w z m)) :
    columnListC α a w z n (liftColumnC a w z hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relationC (hm : m ≤ n) (c : ↥(shifted a w z m) → k)
    (hc : ∑ j, c j • columnListC α a w z m j = 0) :
    ∑ j, c j • columnListC α a w z n (liftColumnC a w z hm j) = 0 := by
  let u (j : ↥(shifted a w z m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eqC]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

theorem BalancedC.independent (h : BalancedC a w z n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnListC α a w z m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_injC a w z hm)) c (lift_relationC hm c hc)

theorem BalancedC.rank (h : BalancedC a w z n) (hm : m ≤ n) (α β : k) :
    finrank k (rangeAt α β a w z m) = cost a w z m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,card_shifted] at he
  exact he

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shadowC (H : Form k) (α β : k) (a w z m : ℕ) : Submodule k (Image α m) :=
  (box k a w z).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z m : ℕ) :=
  (shadowC H α β a w z m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ box k b u 2) (ha : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z) :
    shadowC H α β (a-b) (w-u) (z-2) m ≤ rangeAt α β a w z m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz] at hg

theorem modTest_zeroC : modTestC H α β a w z m F = 0 ↔
    ∃ G ∈ box k a w z,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z m : ℕ) :
    finrank k (shadowC H α β a w z m) = finrank k (rangeAt α β a w z (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ box k b u 2) (ha : b ≤ a)
    (hw : u ≤ w) (hz : 2 ≤ z) (hp : Precision α β H j) (hB : BalancedC (a-b) (w-u) (z-2) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ box k a w z) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) m)) + cost (a-b) (w-u) (z-2) (m-j)
      ≤ cost a w z m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-2) m
  have hl : V ≤ (box k a w z).map f := shadow_leC hb ha hw hz
  have h₁ : Module.Finite k ((box k a w z).map f) := finite_rangeAt
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = cost (a-b) (w-u) (z-2) (m-j) from
    (shadow_dimC hp _ _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((box k a w z).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (upper_dim ..)

end Aster71.Clipped
end
end
end UnitCroppedRank

section UnitSliceSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 23000) (hj : j < y) :
    (∑ s ∈ range (30000-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((30000-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 23000) (hr : 26030 ≤ r) (hr' : r ≤ 41000) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) := if i < 4085 then 22368 else if i < 8823 then 17886 else 12415

theorem notch_hi (i : ℕ) : notch i ≤ 23000 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((26030+i:ℕ):ℤ) j

theorem credit : 16*28345171074405416078 ≤ ∑ i ∈ range 14833,gainRow i := by
  rw [show 14833=4085+(4738+6010) by decide,sum_range_add,sum_range_add]
  have h₀ := total_sum 26030 22368 4085
  have h₁ := total_sum 30115 17886 4738
  have h₂ := total_sum 34853 12415 6010
  have g₀ : ∑ i ∈ range 4085, gainRow i =
      ∑ i ∈ range 4085, ∑ j ∈ range 22368, income 22368 ((26030+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch i = 22368 := ite_eq_left (mem_range.mp hi)
    rw [gainRow,hh]
    rfl
  have g₁ : ∑ i ∈ range 4738, gainRow (4085+i) =
      ∑ i ∈ range 4738, ∑ j ∈ range 17886, income 17886 ((30115+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch (4085+i) = 17886 := by
      rw [mem_range] at hi
      unfold notch
      split_ifs <;> omega
    rw [gainRow,hh,show 26030+(4085+i)=30115+i by omega]
    rfl
  have g₂ : ∑ i ∈ range 6010, gainRow (4085+(4738+i)) =
      ∑ i ∈ range 6010, ∑ j ∈ range 12415, income 12415 ((34853+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch (4085+(4738+i)) = 12415 := by unfold notch;split_ifs <;> omega
    rw [gainRow,hh,show 26030+(4085+(4738+i))=34853+i by omega]
    rfl
  rw [g₀,g₁,g₂]
  have ht : 72*(16*28345171074405416078:ℤ) ≤
      allIncome 22368 26030 4085 + allIncome 17886 30115 4738 + allIncome 12415 34853 6010 := by
    decide +kernel
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  norm_num only [Nat.cast_ofNat] at h₀ h₁ h₂
  rw [mul_add,mul_add,h₀,h₁,h₂,← add_assoc]
  exact ht

theorem total_bound :
    (28345171074405416078:ℤ) ≤
      ∑ i ∈ range 14833, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
        ((release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 14833) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=26030+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Aster71.Contact.UpperCut
end
end UnitSliceSum

section UnitSliceCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

@[irreducible] def allBox := entries 144500 63000 63000
def headroom (n g : ℕ) := n ≤ 129667 ∨ g ≤ 63000-notch (144500-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 63000 63000 107530 x
def newFee (x : Shape) :=
  if x.degree ≤ 129667 then old x else
  max (old x) (107530-(x 0+3*(63000-notch (144500-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)

theorem full_cost (x : Shape) : 107530-(x 0+3*(63000-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _

abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 14833).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (30000-j)

def point (i j d s : ℕ) : Shape :=
  vec (81500-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨144500-x.degree,x 2+2*x 3,x 3,63000-ord x⟩

theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 14833 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (30000-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]

theorem point_props (hi : i < 14833) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (point i j d s).degree = 144500-i ∧ ord (point i j d s)=63000-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j := by
  have hn := notch_hi i
  rw [deg_eq,ord_eq]
  change 81500-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=144500-i ∧
    63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
    63000-s-2*j+d+(j-2*d)+d=63000-s-j
  omega

theorem grid_inverse {z : Tag} (hz : z ∈ gridSet) : fromPoint (toPoint z) = z := by
  rcases z with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  change fromPoint (point i j d s) = _
  have hn := notch_hi i
  rw [fromPoint,ha,hw]
  change (⟨144500-(144500-i),j-2*d+2*d,d,63000-(63000-s)⟩ : Tag) = _
  rw [show 144500-(144500-i)=i by omega,show j-2*d+2*d=j by omega,
    show 63000-(63000-s)=s by omega]

theorem mapped : gridSet.image toPoint ⊆ allBox := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  have hn := notch_hi i
  change d ≤ 63000
  omega

theorem covered (hx : x ∈ allBox) (ht : 129667 < x.degree)
    (hj : x 2+2*x 3 < notch (144500-x.degree)) (hs : 63000-ord x < 30000-(x 2+2*x 3)) :
    x ∈ gridSet.image toPoint := by
  have hn := notch_hi (144500-x.degree)
  rw [allBox] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp hx
  refine mem_image.mpr ⟨fromPoint x,box_iff.mpr (by omega),?_⟩
  simp only [fromPoint,toPoint,point]
  rw [deg_eq,ord_eq]
  rw [deg_eq] at ht ha
  rw [ord_eq] at hs hw

  have he : vec (x 0) (x 1) (x 2) (x 3) = x := by
    ext j
    fin_cases j <;> rfl
  refine Eq.trans ?_ he
  congr 1 <;> omega

theorem off_grid (hx : x ∈ allBox) (hz : x ∉ gridSet.image toPoint) :
    0 ≤ diff x := by
  have ho := full_cost x
  have hw := (entry.mp (show x ∈ entries 144500 63000 63000 by rwa [allBox] at hx)).2.1
  rw [diff,paid]
  split
  · rename_i hk
    rw [kept] at hk
    obtain ⟨_,hg⟩ := mem_filter.mp hk
    rw [newFee]
    split
    · omega
    rename_i ht
    have h := fun h₁ h₂ => hz (covered hx (by omega) h₁ h₂)
    have hn := notch_hi (144500-x.degree)
    unfold headroom at hg
    have he := deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < notch (144500-x.degree)
    · have hs : 30000-(x 2+2*x 3) ≤ 63000-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega

theorem on_grid (hi : i < 14833) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=81500-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn := notch_hi i
  have hi₀ : 144500-(144500-i) = i := by omega
  have hk : point i j d s ∈ kept ↔ (notch i) ≤ s+j := by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬144500-i ≤ 129667)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega

theorem cost_drop :
    (28345171074405416078:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 14833, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (30000-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)

theorem charge_drop :
    28345171074405416078 + ∑ x ∈ kept, newFee x ≤ cost 144500 63000 63000 107530 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 144500 63000 63000 107530 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Aster71.Contact.UpperCut
end
end UnitSliceCost
