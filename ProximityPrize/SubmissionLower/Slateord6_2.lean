-- SlopeEuler
import ProximityPrize.SubmissionLower.Slateord9_16
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section SlopeEuler
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel

def residual (P : Polynomial k) (F : Form k) : Form k :=
  cc 12 * F - (xx 0 * pd 0 F + xx 1 * pd 1 F + xx 2 * pd 2 F + xx 3 * pd 3 F)
    + cc P * pd 0 F

theorem residual_order (h : lineX α^m ∣ tube α β H) :
    lineX α^m ∣ tube α β (residual (Polynomial.C β) H) := by
  have he : tube α β (residual (Polynomial.C β) H) =
      cc 12 * tube α β H - (xx 0 * pd 0 (tube α β H) + xx 1 * pd 1 (tube α β H) +
        xx 2 * pd 2 (tube α β H) + xx 3 * pd 3 (tube α β H)) := by
    simp [residual,tube_X,jet0,jet1,jet2,jet3,lead]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h _)
    (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 h) _)
    (dvd_mul_of_dvd_right (partial_local 1 h) _)) (dvd_mul_of_dvd_right (partial_local 2 h) _))
    (dvd_mul_of_dvd_right (partial_local 3 h) _))

theorem scale_coeff (i : Coord) (F : Form k) (x : Shape) :
    (xx i * pd i F).coeff x = (x i : Polynomial k)*F.coeff x := by
  simp only [coeff_X_mul',Finsupp.mem_support_iff]
  by_cases hx : x i = 0
  · simp [hx]
  have hv : Finsupp.single i 1 ≤ x := Finsupp.single_le_iff.mpr (by omega)
  rw [if_pos hx,coeff_pderiv,tsub_add_cancel_of_le hv,Finsupp.tsub_apply,
    Finsupp.single_eq_same,←Nat.cast_add_one,show x i-1+1=x i by omega,mul_comm]

theorem residual_coeff (P : Polynomial k) (F : Form k) (x : Shape) :
    (residual P F).coeff x =
      (12-(x.degree:Polynomial k))*F.coeff x+P*(pd 0 F).coeff x := by
  simp only [residual,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,scale_coeff,deg_eq,Nat.cast_add]
  ring

theorem residual_lower (hs : topSlope H=15)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=15 → x.degree=12)
    (P : Polynomial k) : topSlope (residual P H) ≤ 14 := by
  apply Finset.sup_le
  intro x hx
  have hm := mem_support_iff.mp hx
  rw [residual_coeff] at hm
  by_contra! he
  have hd := (weightedTotalDegree_pderiv_le_sub slope 0 H).trans (Nat.sub_le_sub_right hs.le _)
  rw [show slope 0=1 by decide] at hd
  have hz : (pd 0 H).coeff x = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hh
    exact he.not_ge ((Finset.le_sup (f:=Finsupp.weight Bevel.slope) hh).trans hd)
  rw [hz,mul_zero,add_zero] at hm
  have hv := mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have hw : Finsupp.weight Bevel.slope x ≤ 15 :=
    (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hv).trans hs.le
  rw [ht x hv (by omega),Nat.cast_ofNat,sub_self,zero_mul] at hm
  exact hm rfl

theorem residual_root {P : Polynomial k} (hs : topSlope H=15)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=15 → x.degree=12)
    (hy : y.degree=11) (hw : Finsupp.weight Bevel.slope y=14)
    (hp : P.eval α=β) (hm : 9≤m) (h : lineX α^m ∣ tube α β H) :
    localX α ∣ H.coeff y+P*(pd 0 H).coeff y := by
  have hv : localX α ∣ (residual (Polynomial.C β) H).coeff y := by
    by_cases hx : y∈(residual (Polynomial.C β) H).support
    · apply peak_zero (residual_order h) hx
      · exact le_antisymm (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx)
          ((residual_lower hs ht _).trans hw.ge)
      rw [slope_eq,deg_eq] at hw
      rw [deg_eq] at hy
      omega
    rw [MvPolynomial.notMem_support_iff.mp hx]
    exact dvd_zero _
  rw [residual_coeff,hy,Nat.cast_ofNat,show (12:Polynomial k)-11=1 by ring,one_mul] at hv
  rw [localX,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at hv ⊢
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hp] using hv

end Triple
end Aster71.Contact
end
end SlopeEuler

section ElevenEuler
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

namespace Triple.Eleven
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel

def residual (P : Polynomial k) (F : Form k) : Form k :=
  cc 11 * F - (xx 0 * pd 0 F + xx 1 * pd 1 F + xx 2 * pd 2 F + xx 3 * pd 3 F)
    + cc P * pd 0 F

theorem residual_order (h : lineX α^m ∣ tube α β H) :
    lineX α^m ∣ tube α β (residual (Polynomial.C β) H) := by
  have he : tube α β (residual (Polynomial.C β) H) =
      cc 11 * tube α β H - (xx 0 * pd 0 (tube α β H) + xx 1 * pd 1 (tube α β H) +
        xx 2 * pd 2 (tube α β H) + xx 3 * pd 3 (tube α β H)) := by
    simp [residual,tube_X,jet0,jet1,jet2,jet3,lead]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h _)
    (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 h) _)
    (dvd_mul_of_dvd_right (partial_local 1 h) _)) (dvd_mul_of_dvd_right (partial_local 2 h) _))
    (dvd_mul_of_dvd_right (partial_local 3 h) _))

theorem residual_coeff (P : Polynomial k) (F : Form k) (x : Shape) :
    (residual P F).coeff x =
      (11-(x.degree:Polynomial k))*F.coeff x+P*(pd 0 F).coeff x := by
  simp only [residual,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,scale_coeff,deg_eq,Nat.cast_add]
  ring

theorem residual_lower (hs : topSlope H=14)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=14 → x.degree=11)
    (P : Polynomial k) : topSlope (residual P H) ≤ 13 := by
  apply Finset.sup_le
  intro x hx
  have hm := mem_support_iff.mp hx
  rw [residual_coeff] at hm
  by_contra! he
  have hd := (weightedTotalDegree_pderiv_le_sub slope 0 H).trans (Nat.sub_le_sub_right hs.le _)
  rw [show slope 0=1 by decide] at hd
  have hz : (pd 0 H).coeff x = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hh
    exact he.not_ge ((Finset.le_sup (f:=Finsupp.weight Bevel.slope) hh).trans hd)
  rw [hz,mul_zero,add_zero] at hm
  have hv := mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have hw : Finsupp.weight Bevel.slope x ≤ 14 :=
    (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hv).trans hs.le
  rw [ht x hv (by omega),Nat.cast_ofNat,sub_self,zero_mul] at hm
  exact hm rfl

theorem residual_root {P : Polynomial k} (hs : topSlope H=14)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=14 → x.degree=11)
    (hy : y.degree=10) (hw : Finsupp.weight Bevel.slope y=13)
    (hp : P.eval α=β) (hm : 8≤m) (h : lineX α^m ∣ tube α β H) :
    localX α ∣ H.coeff y+P*(pd 0 H).coeff y := by
  have hv : localX α ∣ (residual (Polynomial.C β) H).coeff y := by
    by_cases hx : y∈(residual (Polynomial.C β) H).support
    · apply peak_zero (residual_order h) hx
      · exact le_antisymm (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx)
          ((residual_lower hs ht _).trans hw.ge)
      rw [slope_eq,deg_eq] at hw
      rw [deg_eq] at hy
      omega
    rw [MvPolynomial.notMem_support_iff.mp hx]
    exact dvd_zero _
  rw [residual_coeff,hy,Nat.cast_ofNat,show (11:Polynomial k)-10=1 by ring,one_mul] at hv
  rw [localX,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at hv ⊢
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hp] using hv

end Triple.Eleven
end Aster71.Contact
end
end ElevenEuler
