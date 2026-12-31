import ProximityPrize.SubmissionLower.QuadArrowDPair
import ProximityPrize.SubmissionLower.QuadFirstCount
import ProximityPrize.SubmissionLower.QuadArrowRow
import ProximityPrize.SubmissionLower.QuadArrowGather
import ProximityPrize.SubmissionLower.QuadFineFace
import Mathlib.Algebra.TrivSqZeroExt.Basic
import ProximityPrize.SubmissionLower.QuadThinTags
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import ProximityPrize.SubmissionLower.QuadEulerGrid
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadScalarSame
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Choose
import ProximityPrize.SubmissionLower.QuadAngleTerms
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MvPolynomial.Funext
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.LocalRow
set_option Elab.async false
set_option linter.all false
open Polynomial
open MvPolynomial (pderiv pderiv_mul degreeOf)
local notation "x₄" => MvPolynomial.X
local notation "c₄" => MvPolynomial.C
variable {k : Type} [Field k] {i j : Fin 4} {D : Form k} {f : Fin 4 → k}
set_option maxHeartbeats 1500000
theorem pin_width (i j : Fin 4) (z : k) (D : Form k) :
    (pin i z D).degreeOf j ≤ if j=i then 0 else D.degreeOf j := by
  conv_lhs => rw [D.as_sum,map_sum]
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun e he => ?_)
  rw [pin,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow]
  apply (MvPolynomial.degreeOf_C_mul_le ..).trans
  apply (MvPolynomial.degreeOf_prod_le ..).trans
  refine le_trans (Finset.sum_le_sum (fun l _ => MvPolynomial.degreeOf_pow_le ..)) ?_
  rw [Finset.sum_eq_single j]
  · by_cases h : j=i
    · simp [h]
    simpa [MvPolynomial.degreeOf_X,h] using MvPolynomial.monomial_le_degreeOf j he
  · intro l _ hl
    by_cases h : l=i <;> simp [h,MvPolynomial.degreeOf_X,Ne.symm hl,
      show l=i → j≠i from fun e => e ▸ Ne.symm hl]
  · simp

theorem at_pin (i : Fin 4) (f : Fin 4 → k) (z : k) (D : Form k) :
    MvPolynomial.eval f (pin i z D) = MvPolynomial.eval (Function.update f i z) D := by
  suffices (MvPolynomial.eval f).comp (pin i z) = MvPolynomial.eval (Function.update f i z) from
    DFunLike.congr_fun this D
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [pin]
  · intro l
    by_cases hl : l=i <;> simp [pin,hl]

private theorem row_diff (i : Fin 4) (f : Fin 4 → k) (P : Form k) :
    (row (MvPolynomial.eval f) i P).derivative =
      row (MvPolynomial.eval f) i (pderiv i P) := by
  have hx (l : Fin 4) : (row (MvPolynomial.eval f) i (x₄ l)).derivative =
      row (MvPolynomial.eval f) i (pderiv i (x₄ l)) := by
    by_cases h : l=i <;> simp [row,h]
  induction P using MvPolynomial.induction_on with
  | C c => simp [row]
  | add _ _ ha hb => rw [map_add,derivative_add,ha,hb,map_add,map_add]
  | mul_X _ l ha => rw [map_mul,derivative_mul,ha,hx,pderiv_mul,map_add,map_mul,map_mul]

private theorem path_diff (s t : k) («Y» : k[X]) (P : Form k) :
    (First.sample s t «Y» P).derivative = First.sample s t «Y» (pderiv 0 P) +
      «Y».derivative * First.sample s t «Y» (pderiv 1 P) := by
  have hx (l : Fin 4) : (First.sample s t «Y» (x₄ l)).derivative =
      First.sample s t «Y» (pderiv 0 (x₄ l)) +
      «Y».derivative * First.sample s t «Y» (pderiv 1 (x₄ l)) := by
    fin_cases l <;> simp [First.sample]
  induction P using MvPolynomial.induction_on with
  | C c => simp [First.sample]
  | add _ _ ha hb => simp only [map_add,derivative_add,ha,hb]; ring
  | mul_X _ l ha =>
    simp only [map_mul,derivative_mul,ha,hx,pderiv_mul,map_add]
    ring

variable [CharP k 2130706433] {T : Set (Form k)}

private theorem integrate {P : k[X]} {ξ : k} {n : ℕ} (hn : n+1 ≤ 2130706433)
    (he : P.eval ξ = 0) (hd : («X»-C ξ)^n ∣ P.derivative) :
    («X»-C ξ)^(n+1) ∣ P := by
  obtain ⟨Q,hQ⟩ := hd
  have hh : «X»^n ∣ (taylor ξ P).derivative :=
    ⟨taylor ξ Q, by rw [←taylor_derivative,hQ,taylor_mul,taylor_pow,taylor_X_sub_C]⟩
  have hP : «X»^(n+1) ∣ taylor ξ P := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    cases d with
    | zero => rwa [taylor_coeff_zero]
    | succ d =>
      have hnz : ((d+1 : ℕ) : k) ≠ 0 :=
        fun h => (Nat.not_le_of_lt (show d+1 < 2130706433 by omega))
          (Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff k 2130706433 _).mp h))
      have ht := X_pow_dvd_iff.mp hh d (by omega)
      rw [coeff_derivative] at ht
      exact (mul_eq_zero.mp ht).resolve_right (by simpa using hnz)
  obtain ⟨R,hr⟩ := hP
  exact ⟨taylor (-ξ) R,by simpa only [taylor_taylor,neg_add_cancel,taylor_zero,
    taylor_mul,taylor_X_pow,map_neg,sub_eq_add_neg] using congrArg (taylor (-ξ)) hr⟩

theorem propagate (j : Fin 4) (hd : ∀ E ∈ T, pderiv j E ∈ T)
    (hw : ∀ E ∈ T, degreeOf j E ≤ 359)
    (he : ∀ E ∈ T, MvPolynomial.eval f E = 0) (u : k) :
    ∀ E ∈ T, MvPolynomial.eval (Function.update f j u) E = 0 := by
  let g := row (MvPolynomial.eval f) j
  have hg (E : Form k) (x : k) : (g E).eval x =
      MvPolynomial.eval (Function.update f j x) E := by
    simpa only [g,MvPolynomial.eval_C,at_pin] using pin_row (MvPolynomial.eval f) j x E
  have hp (n : ℕ) (hn : n ≤ 360) (E : Form k) (hE : E ∈ T) :
      («X»-C (f j))^n ∣ g E := by
    induction n generalizing E with
    | zero => simp
    | succ n ih =>
      apply integrate (by omega)
      · simpa only [hg,Function.update_eq_self] using he E hE
      rw [show (g E).derivative = g (pderiv j E) from row_diff ..]
      exact ih (by omega) _ (hd E hE)
  intro E hE
  have hz : g E = 0 := by
    by_contra hn
    have h₁ := natDegree_le_of_dvd (hp 360 le_rfl E hE) hn
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at h₁
    exact (by decide : ¬360 ≤ 359) (h₁.trans ((row_width ..).trans (hw E hE)))
  rw [←hg,hz,eval_zero]

theorem path (s t ξ : k) («Y» : k[X]) (hd₀ : ∀ E ∈ T, pderiv 0 E ∈ T)
    (hd₁ : ∀ E ∈ T, pderiv 1 E ∈ T)
    (he : ∀ E ∈ T, MvPolynomial.eval ![ξ,«Y».eval ξ,s,t] E = 0) :
    ∀ E ∈ T, («X»-C ξ)^2130706433 ∣ First.sample s t «Y» E := by
  have hv (E : Form k) :
      (First.sample s t «Y» E).eval ξ = MvPolynomial.eval ![ξ,«Y».eval ξ,s,t] E := by
    suffices (evalRingHom ξ).comp (First.sample s t «Y») = MvPolynomial.eval ![ξ,«Y».eval ξ,s,t] from
      DFunLike.congr_fun this E
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [First.sample]
    · intro l
      fin_cases l <;> simp [First.sample]
  suffices ∀ n : ℕ, n ≤ 2130706433 → ∀ E ∈ T, («X»-C ξ)^n ∣ First.sample s t «Y» E from
    this 2130706433 le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn E hE
    apply integrate (by omega) ((hv E).trans (he E hE))
    rw [path_diff]
    exact dvd_add (ih (by omega) _ (hd₀ E hE))
      (dvd_mul_of_dvd_right (ih (by omega) _ (hd₁ E hE)) _)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.LocalRow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option Elab.async false
section
set_option linter.all false
section
open Polynomial
section
open MvPolynomial (pderiv degreeOf)
local notation "c₄" => MvPolynomial.C
variable {k K : Type} [Field k] [Field K] {i j : Fin 4}
variable {A B D : Form k} {m : Form k →+* K}
set_option maxHeartbeats 1500000
namespace LocalRow

def error (i : Fin 4) (z c d u v : k) (D : Form k) : Form k :=
  pin i z D - (c₄ u * pin i c D + c₄ v * pin i d D)

theorem error_width (i j : Fin 4) (z c d u v : k) (D : Form k) :
    degreeOf j (error i z c d u v D) ≤ if j=i then 0 else degreeOf j D :=
  (MvPolynomial.degreeOf_sub_le ..).trans (max_le (pin_width ..)
    ((MvPolynomial.degreeOf_add_le ..).trans (max_le
      ((MvPolynomial.degreeOf_C_mul_le ..).trans (pin_width ..))
      ((MvPolynomial.degreeOf_C_mul_le ..).trans (pin_width ..)))))

theorem sample_pin (hi : i=2 ∨ i=3) (z w : k) («Y» : k[X]) (a : k) (D : Form k) :
    First.sample z w «Y» (pin i a D) =
      First.sample (if i=2 then a else z) (if i=3 then a else w) «Y» D := by
  suffices (First.sample z w «Y»).comp (pin i a) =
      First.sample (if i=2 then a else z) (if i=3 then a else w) «Y» from
    DFunLike.congr_fun this D
  apply MvPolynomial.ringHom_ext
  · intro b
    simp [First.sample,pin]
  · intro l
    rcases hi with rfl|rfl <;> fin_cases l <;> simp [First.sample,pin]

theorem sized_width (h : First.Sized 170 359 359 D) :
    ∀ j : Fin 4, j≠0 → degreeOf j D ≤ 359 := by
  rintro j hj
  fin_cases j
  · exact (hj rfl).elim
  · exact h.1.trans Dp
  · exact h.2.1
  · exact h.2.2

theorem all_paths [CharP k 2130706433] (T : Set (Form k))
    (hp : ∀ j E, E ∈ T → pderiv j E ∈ T)
    (hw : ∀ j : Fin 4, j ≠ 0 → ∀ E ∈ T, degreeOf j E ≤ 359)
    (ξ : k) (he : ∀ E ∈ T, MvPolynomial.eval ![ξ,0,0,0] E = 0)
    (z w : k) («Y» : k[X]) :
    ∀ E ∈ T, («X»-C ξ)^2130706433 ∣ First.sample z w «Y» E := by
  have h₁ := propagate 1 (hp 1) (hw 1 Dp) he («Y».eval ξ)
  have h₂ := propagate 2 (hp 2) (hw 2 Dp) h₁ z
  have h₃ := propagate 3 (hp 3) (hw 3 Dp) h₂ w
  apply path z w ξ «Y» (hp 0) (hp 1)
  have h : Function.update (Function.update (Function.update ![ξ,0,0,0] (1:Fin 4)
      («Y».eval ξ)) 2 z) 3 w = ![ξ,«Y».eval ξ,z,w] := by
    funext l
    fin_cases l <;> rfl
  rwa [h] at h₃

end LocalRow

open LocalRow

theorem axis_pair [CharP k 2130706433] (hm : Function.Injective m) (hi : i=2 ∨ i=3)
    (hA : First.Sized 170 359 359 A) (hB : First.Sized 170 359 359 B)
    (hs : RowStable m i A B) (ξ : k) :
    ∃ (U V : k[X]) (c d : k), BasisPair U V ∧
      ∀ D : Form k, D=A ∨ D=B → ∀ (z w : k) («Y» : k[X]),
        («X»-C ξ)^2130706433 ∣ First.sample z w «Y» D -
          (C (U.eval (if i=2 then z else w)) *
            First.sample (if i=2 then c else z) (if i=3 then c else w) «Y» D +
           C (V.eval (if i=2 then z else w)) *
            First.sample (if i=2 then d else z) (if i=3 then d else w) «Y» D) := by
  have hi₀ : i ≠ 0 := by rcases hi with rfl|rfl <;> decide
  obtain ⟨U,V,c,d,hUV,he⟩ := choose_pair m hm i A B ![ξ,0,0,0]
  refine ⟨U,V,c,d,hUV,fun D hD z w «Y» => ?_⟩
  let a := if i=2 then z else w
  let φ := error i a c d (U.eval a) (V.eval a)
  let T : Set (Form k) := {E | E=0 ∨ ∃ F : Form k, InPlane m i A B F ∧
    (∀ j : Fin 4, j ≠ 0 → degreeOf j F ≤ 359) ∧ E=φ F}
  have hp (j : Fin 4) (E : Form k) (hE : E ∈ T) : pderiv j E ∈ T := by
    rcases hE with rfl|⟨F,hF,hb,rfl⟩
    · exact Or.inl (map_zero _)
    by_cases hj : j=i
    · have hz : degreeOf j (φ F) ≤ 0 := by
        simpa only [φ,hj,if_true] using error_width i j a c d (U.eval a) (V.eval a) F
      exact Or.inl (MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hx =>
        MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hx (Nat.eq_zero_of_le_zero hz))
    refine Or.inr ⟨pderiv j F,InPlane.pd hm hj (inPlane_of_span (hs j hj).1)
      (inPlane_of_span (hs j hj).2) hF,fun l hl => (pd_width ..).trans (hb l hl),?_⟩
    simp only [φ,error,map_sub,map_add,MvPolynomial.pderiv_C_mul,dpin hj]
  have hw (j : Fin 4) (hj : j ≠ 0) (E : Form k) (hE : E ∈ T) : degreeOf j E ≤ 359 := by
    rcases hE with rfl|⟨F,hF,hb,rfl⟩
    · simp
    apply (error_width ..).trans
    split
    · exact Nat.zero_le _
    exact hb j hj
  have hz (E : Form k) (hE : E ∈ T) : MvPolynomial.eval ![ξ,0,0,0] E = 0 := by
    rcases hE with rfl|⟨F,hF,hb,rfl⟩
    · exact map_zero _
    simp only [φ,error,map_sub,map_add,map_mul,MvPolynomial.eval_C,he F hF (hb i hi₀) a,
      sub_self]
  have hφ : φ D ∈ T := by
    refine Or.inr ⟨D,?_,?_,rfl⟩
    · rcases hD with rfl|rfl
      · exact ⟨1,0,fun b => by simp⟩
      · exact ⟨0,1,fun b => by simp⟩
    · rcases hD with rfl|rfl
      · exact sized_width hA
      · exact sized_width hB
  have hh := all_paths T hp hw ξ hz z w «Y» _ hφ
  have ha : (if i=2 then a else z) = z ∧ (if i=3 then a else w) = w := by
    rcases hi with rfl|rfl <;> simp [a]
  have hc (u : k) : First.sample z w «Y» (c₄ u) = C u := by simp [First.sample]
  simpa only [φ,error,map_sub,map_add,map_mul,hc,sample_pin hi,ha.1,ha.2] using hh

end
section
open MvPolynomial (degreeOf)
local notation "x₄" => MvPolynomial.X
variable {k K : Type} [Field k] [Field K]
variable {A B D : Form k} {m : Form k →+* K}
set_option maxHeartbeats 1800000
namespace LocalRow

def cell (a b : k) (D : Form k) := pin 3 b (pin 2 a D)

def patch (a b c d : k) (D : Form k) :=
  cell a c D + x₄ 3 * cell a d D + x₄ 2 * (cell b c D + x₄ 3 * cell b d D)

theorem patch_width (a b c d : k) (hD : First.Sized 170 359 359 D) :
    First.Sized 170 1 1 (patch a b c d D) := by
  have hc (a c : k) (i : Fin 4) :
      degreeOf i (cell a c D) ≤ if i=3 then 0 else if i=2 then 0 else degreeOf i D := by
    apply (pin_width ..).trans
    split
    · exact le_rfl
    exact pin_width ..
  have hb (i : Fin 4) (hi : i≠0) :
      degreeOf i (patch a b c d D) ≤ if i=1 then 170 else 1 := by
    have hh (a : k) := (MvPolynomial.degreeOf_add_le i (cell a c D) (x₄ 3 * cell a d D)).trans
      (max_le_max (hc a c i) ((MvPolynomial.degreeOf_mul_le ..).trans
        (Nat.add_le_add le_rfl (hc a d i))))
    apply (MvPolynomial.degreeOf_add_le ..).trans
    apply (max_le_max (hh a) ((MvPolynomial.degreeOf_mul_le ..).trans
      (Nat.add_le_add le_rfl (hh b)))).trans
    have hy := hD.1
    fin_cases i <;> simp [MvPolynomial.degreeOf_X] at * <;> omega
  exact ⟨hb 1 Dp,hb 2 Dp,hb 3 Dp⟩

theorem patch_sample (a b c d z w : k) («Y» : k[X]) (D : Form k) :
    First.sample z w «Y» (patch a b c d D) =
      First.sample a c «Y» D + C w * First.sample a d «Y» D +
      C z * (First.sample b c «Y» D + C w * First.sample b d «Y» D) := by
  have hc (a c : k) : First.sample z w «Y» (cell a c D) = First.sample a c «Y» D := by
    rw [cell,sample_pin (Or.inr rfl),sample_pin (Or.inl rfl)]
    rfl
  simp only [patch,map_add,map_mul,hc]
  simp [First.sample]

private theorem scaleProd17 (u v r s : k) (hu : u ≠ 0) (hr : r ≠ 0) (P Q F G : k[X]) :
    C (u*r) * (P + C (s/r) * Q + C (v/u) * (F + C (s/r) * G)) =
      C u * (C r * P + C s * Q) + C v * (C r * F + C s * G) := by
  have hu' : C u * C (v/u) = C v := by rw [←map_mul,mul_div_cancel₀ _ hu]
  have hr' : C r * C (s/r) = C s := by rw [←map_mul,mul_div_cancel₀ _ hr]
  rw [map_mul C,←hu',←hr']
  ring

end LocalRow

open LocalRow

def BilinearFull (ξ : k) (U V R S : k[X]) (F H : Form k) : Prop :=
  ∀ (z w : k) («Y» : k[X]), U.eval z ≠ 0 → R.eval w ≠ 0 →
    («X»-C ξ)^2130706433 ∣ First.sample z w «Y» F - C (U.eval z * R.eval w) *
      First.sample (V.eval z / U.eval z) (S.eval w / R.eval w) «Y» H

theorem two_axes_full [CharP k 2130706433] (hm : Function.Injective m)
    (hA : First.Sized 170 359 359 A) (hB : First.Sized 170 359 359 B)
    (h₂ : RowStable m 2 A B) (h₃ : RowStable m 3 A B) (ξ : k) :
    ∃ U V R S : k[X], BasisPair U V ∧ BasisPair R S ∧
      (∃ A₀ : Form k, First.Sized 170 1 1 A₀ ∧ BilinearFull ξ U V R S A A₀) ∧
      (∃ B₀ : Form k, First.Sized 170 1 1 B₀ ∧ BilinearFull ξ U V R S B B₀) := by
  obtain ⟨U,V,a,b,hUV,he⟩ := axis_pair hm (Or.inl rfl) hA hB h₂ ξ
  obtain ⟨R,S,c,d,hRS,hf⟩ := axis_pair hm (Or.inr rfl) hA hB h₃ ξ
  have hp (D : Form k) (hD : D=A ∨ D=B) : BilinearFull ξ U V R S D (patch a b c d D) := by
    intro z w «Y» hu hr
    rw [patch_sample,scaleProd17 _ _ _ _ hu hr]
    have h₁ := he D hD z w «Y»
    have h₂ := hf D hD a w «Y»
    have h₃ := hf D hD b w «Y»
    simp only [show (2 : Fin 4) ≠ 3 by decide,show (3 : Fin 4) ≠ 2 by decide,
      if_true,if_false] at h₁ h₂ h₃
    convert dvd_add h₁ (dvd_add (dvd_mul_of_dvd_right h₂ (C (U.eval z)))
      (dvd_mul_of_dvd_right h₃ (C (V.eval z)))) using 1
    ring
  exact ⟨U,V,R,S,hUV,hRS,⟨_,patch_width a b c d hA,hp A (Or.inl rfl)⟩,
    ⟨_,patch_width a b c d hB,hp B (Or.inr rfl)⟩⟩

theorem BilinearFull.short {ξ : k} {U V R S : k[X]} {H : Form k} (h : BilinearFull ξ U V R S D H) :
    BilinearAt ξ U V R S D H := fun z w «Y» hu hr =>
  (pow_dvd_pow _ (by decide : 132400 ≤ 2130706433)).trans (h z w «Y» hu hr)


end
end
section
open Polynomial LocalRow
open MvPolynomial (degreeOf)
variable {k K : Type} [Field k] [Field K]
variable {A B H : Form k} {m : Form k →+* K} {U V R S : k[X]} {ξ : k}
set_option maxHeartbeats 1300000
private theorem prune (hd : First.Sized 170 1 1 H) (he : BilinearAt ξ U V R S A H) :
    ∃ A₀ : Form k, First.Sized 170 1 1 A₀ ∧ BilinearAt ξ U V R S A A₀ ∧
      (V=0 → A₀.degreeOf 2=0) ∧ (S=0 → A₀.degreeOf 3=0) := by
  classical
  let F := if V=0 then pin 2 0 H else H
  let G := if S=0 then pin 3 0 F else F
  have hF (j : Fin 4) : degreeOf j F ≤ if V=0 ∧ j=2 then 0 else degreeOf j H := by
    by_cases h : V=0
    · simpa only [F,h,if_true,true_and] using pin_width 2 j 0 H
    simp [F,h]
  have hG (j : Fin 4) :
      degreeOf j G ≤ if S=0 ∧ j=3 then 0 else if V=0 ∧ j=2 then 0 else degreeOf j H := by
    by_cases h : S=0
    · simp only [G,h,if_true,true_and]
      apply (pin_width ..).trans
      split
      · exact le_rfl
      exact hF _
    simpa [G,h] using hF j
  refine ⟨G,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact (hG 1).trans (by simpa using hd.1)
  · exact (hG 2).trans (by simp; split; exact Nat.zero_le _; exact hd.2.1)
  · exact (hG 3).trans (by simp; split; exact Nat.zero_le _; exact hd.2.2)
  · intro z w «Y» hu hr
    have eG (a : k) : First.sample a (S.eval w / R.eval w) «Y» G =
        First.sample a (S.eval w / R.eval w) «Y» F := by
      by_cases h : S=0
      · simp [G,h,sample_pin (Or.inr rfl : (3:Fin 4)=2 ∨ (3:Fin 4)=3)]
      simp [G,h]
    have eF (b : k) : First.sample (V.eval z / U.eval z) b «Y» F =
        First.sample (V.eval z / U.eval z) b «Y» H := by
      by_cases h : V=0
      · simp [F,h,sample_pin (Or.inl rfl : (2:Fin 4)=2 ∨ (2:Fin 4)=3)]
      simp [F,h]
    rw [eG,eF]
    exact he z w «Y» hu hr
  · intro h
    exact Nat.eq_zero_of_le_zero (by simpa [h] using hG 2)
  · intro h
    exact Nat.eq_zero_of_le_zero (by simpa [h] using hG 3)


end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
section
local notation "R₁" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* R₁)
local notation "ip" => (algebraMap K[X] R₁)
variable {m : Form k →+* K} {i j : Fin 4} {L : (Form k)[X]} {R S : Form k}
local notation "ι₁" => (m.comp c₀)
local notation "ξ₁" => (m (y₀ 0))
local notation "γ₁" => (m (y₀ 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem balanced [Infinite k] [CharP k 2130706433] [Infinite K] [CharP K 2130706433]
    (hw : Quad.Compressed P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (hm : Function.Injective m) {τ : K →+* K} (ht : τ (m (y₀ 2))=m (y₀ 3))
    {x : K} (c : Contest ι₁ ξ₁ γ₁ (m (y₀ 2)) x σ τ P Q H)
    (hs : eval₂Hom ι₁ ![ξ₁,γ₁,c.v,m (y₀ 2)] (sensor P)≠0)
    (hL : Carrier (physicalF σ P Q) (physicalG σ P Q H) L)
    (hn : m (pair L).2≠0) (ha : m (pair L).1=m (pair L).2*x) :
    RowStable m 2 (pair L).1 (pair L).2 ∧ RowStable m 3 (pair L).1 (pair L).2 := by
  obtain ⟨U,V,hu,hv,hx,hx₀,-,h₁,h₂⟩ := c.ratio hs
  refine ⟨?_,?_⟩
  · exact flight hm (i:=2) (j:=3) (.inl rfl) Dp hL.prime hL.linear
      (loom_space hw m 2 (.inl rfl)) rfl ht c.p c.q c.hq c.hz c.he c.hv c.r
      c.rep c.f.right.2.1 c.f.distinct hn ha hL.sliced hu hv h₁ h₂ hx hx₀ c.f.simple
  have hQ : degreeOf 2 (MvPolynomial.map σ Q)=0 := by rw [mapped_width,c.hq]
  have hz : degreeOf 3 (MvPolynomial.map σ Q)≤359 := by rw [mapped_width];exact c.hz
  have he := signal c
  obtain ⟨l,hl⟩ := alternate c hQ hz
  have hd : L ∣ pack 3 (MvPolynomial.map σ P) * pack 2 Q -
      pack 2 P * pack 3 (MvPolynomial.map σ Q) := by
    rw [←neg_sub]
    exact dvd_neg.mpr hL.sliced
  exact flight hm (i:=3) (j:=2) (.inr rfl) Dp hL.prime hL.linear
    (loom_space_map hw σ hσ m 3 (.inr rfl)) ht rfl c.q c.p hQ hz he.1 he.2 c.r
    hl c.f.left.2.1 (opposite c) hn ha hd hv hu h₁.symm h₂.symm hx.symm
    (hx ▸ hx₀) (by rw [←c.f.meetA,←c.f.meetB];exact c.f.simple)

def StablePair (A B : Form k) :=
  ∀ ξ : k, ∃ U V R W : k[X], BasisPair U V ∧ BasisPair R W ∧
    (∃ A₀ : Form k, First.Sized 170 1 1 A₀ ∧ BilinearFull ξ U V R W A A₀) ∧
    (∃ B₀ : Form k, First.Sized 170 1 1 B₀ ∧ BilinearFull ξ U V R W B B₀)

theorem balance [Infinite k] [CharP k 2130706433]
    (h : Setup P Q H) (hw : Quad.Compressed P Q) (σ : k →+* k)
    (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    {T : Type} [CommRing T] [IsDomain T] {φ : Form k →+* T} {u : T}
    (hn : (physicalF σ P Q).map φ≠0) (hf : ((physicalF σ P Q).map φ).eval u=0)
    (hg : ((physicalG σ P Q H).map φ).eval u≠0) :
    ∃ L, Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧ StablePair (pair L).1 (pair L).2 := by
  obtain ⟨L,E,hE,hI,hC,m,τ,x,-,-,-,hi,hτ,hξ,hy,ht,hm,hf',hg',-,hL⟩ := testimony σ hn hf hg
  have hc := hL (full_cut h σ hσ ha E m hi τ hτ hξ hy ht x hm hf' hg')
  obtain ⟨c,hs⟩ := gather h σ hσ ha m hi τ hτ hξ hy ht hm hf' hg'
  obtain ⟨hd,he⟩ := hc.screen m x hm hf' hg'
  obtain ⟨hr,ht'⟩ := balanced hw σ hσ hi ht c hs hc hd he
  obtain ⟨hu,hv⟩ := dimensions h σ hc (by intro e;rw [e,Polynomial.map_zero] at hn;contradiction)
  exact ⟨L,hc,two_axes_full hi hu hv hr ht'⟩

end
section
open TrivSqZeroExt
local notation "TK" => TrivSqZeroExt K K
variable {m : Form k →+* K} {x v : K} {i : Fin 4}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
def port (m : Form k →+* K) (x : K) (i : Fin 4) :=
  (evalRingHom x).comp ((mapRingHom m).comp (pack i))

theorem port_val (m : Form k →+* K) (x : K) (i : Fin 4) (P : Form k) :
    port m x i P = ((pack i P).map m).eval x := rfl

theorem port_part (m : Form k →+* K) (x : K) (i j : Fin 4)
    (H : MvPolynomial (Fin 4) k[X]) (a b : ℕ) :
    port m x i (part H a b)=port m x j (part H a b) := by
  rw [port_val,port_val,generic_curve,generic_curve,curve_part _ _ _ _ _ (m (y₀ j))]

theorem port_free (m : Form k →+* K) (x : K) (i : Fin 4) (hQ : degreeOf 2 Q=0) :
    port m x i Q=m (loom i 0 Q) := by
  have h : port m 0 i=m.comp (loom i 0) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [port,pack,loom]
    intro j;fin_cases j <;> simp [port,pack,loom]
  have he : port m x i Q = port m 0 i Q := by
    rw [port_val,port_val,generic_curve,single_const _ _ _ _ hQ,eval_C,eval_C]
  rw [he,h];rfl

def move (m : Form k →+* K) (x : K) : Form k →+* TK where
  toFun p := ⟨m p,m (pderiv 0 p)+x*m (pderiv 1 p)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by
    intro p q
    refine TrivSqZeroExt.ext (map_add m p q) ?_
    change m (pderiv 0 (p+q))+x*m (pderiv 1 (p+q)) = _ + _
    simp only [map_add]
    change _ = (m (pderiv 0 p)+x*m (pderiv 1 p))+(m (pderiv 0 q)+x*m (pderiv 1 q))
    ring
  map_mul' := by
    intro p q
    refine TrivSqZeroExt.ext (map_mul m p q) ?_
    change m (pderiv 0 (p*q))+x*m (pderiv 1 (p*q)) =
      m p * (m (pderiv 0 q)+x*m (pderiv 1 q))+(m (pderiv 0 p)+x*m (pderiv 1 p))*m q
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul]
    ring

def probe (m : Form k →+* K) (x v : K) :=
  (evalRingHom (R:=TK) (⟨x,v⟩:TK)).comp (mapRingHom (move m x))

theorem normal (m : Form k →+* K) (x v : K) (F : (Form k)[X]) :
    (probe m x v F).fst=(F.map m).eval x := by
  suffices (fstHom K K K).toRingHom.comp (probe m x v) =
      (evalRingHom x).comp (mapRingHom m) from DFunLike.congr_fun this F
  apply Polynomial.ringHom_ext
  · intro a; simp [probe,move]
  simp [probe]

theorem jet_pack (m : Form k →+* K) (x v : K) (i : Fin 4) (hi : i=2 ∨ i=3) (P : Form k) :
    (probe m x v (pack i P)).snd =
       port m x i (pderiv 0 P) + x*port m x i (pderiv 1 P) + v*port m x i (pderiv 2 P) := by
  have mul (A B : TK) : (A*B).snd = A.fst*B.snd+A.snd*B.fst := rfl
  have step (P : Form k) (j : Fin 4)
      (h : (probe m x v (pack i P)).snd =
       port m x i (pderiv 0 P) + x*port m x i (pderiv 1 P) + v*port m x i (pderiv 2 P))
      (g : (probe m x v (pack i (y₀ j))).snd =
       port m x i (pderiv 0 (y₀ j)) + x*port m x i (pderiv 1 (y₀ j)) + v*port m x i (pderiv 2 (y₀ j))) :
      (probe m x v (pack i (P*y₀ j))).snd =
       port m x i (pderiv 0 (P*y₀ j)) + x*port m x i (pderiv 1 (P*y₀ j)) + v*port m x i (pderiv 2 (P*y₀ j)) := by
    rw [map_mul,map_mul,mul,h,g,normal,normal]
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul,port_val]
    ring
  induction P using MvPolynomial.induction_on with
  | C a => simp [probe,move,pack]
  | add p q hp hq => simp only [map_add,snd_add,hp,hq];ring
  | mul_X p j h =>
    refine step p j h ?_
    rcases hi with rfl|rfl <;> fin_cases j <;>
      simp [probe,move,pack,MvPolynomial.pderiv_X,Pi.single_apply]

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cubic.Fuss
set_option Elab.async false
set_option linter.all false
open Polynomial Finset
open QuadTaylor.Euler QuadTaylor.Euler.Simple
open scoped Classical
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {D N : Four k} {f δ : k[X]} {s t : k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
private def summand (D N : Four k) (s t : k) (f : k[X]) (u : Idx) :=
  C (ev ![s,t] (coeffR D N u)) *
    («X» ^ (ar u + br u) * (f ^ br u * (slope f) ^ cr u))

private theorem collect_all (D N : Four k) (s t : k) (f : k[X]) :
    ∑ u∈allSet D N, summand D N s t f u =
      applyTo («X»*f) s t N - applyTo («X»*f) s t D * («X»*f).derivative := by
  change ∑ u∈plane D N ×ˢ ({0,1}:Finset ℕ),summand D N s t f u = _
  rw [sum_product,collect N s t («X»*f)
    (show bounds N ⊆ plane D N from fun x hx => by simp [plane,hx]),
    collect D s t («X»*f) (show bounds D ⊆ plane D N from fun x hx => by simp [plane,hx]),
    sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp [summand,coeffR,ar,br,cr,derivative_mul,slope,pow_add,mul_pow]
  ring

private def low : Finset Idx :=
  {((0,0),0),((0,0),1),((1,0),0),((1,0),1),((0,1),0),((0,1),1)}

private theorem low_eq (D N : Four k) :
    (allSet D N).filter (fun u => ¬2≤ar u+br u) = low := by
  ext ⟨⟨a,b⟩,c⟩
  by_cases h : 2≤a+b
  · simp [low,ar,br,h]
    omega
  rcases (show a=0 ∧ b=0 ∨ a=0 ∧ b=1 ∨ a=1 ∧ b=0 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [allSet,ar,br,plane,low]

private theorem collect_high (D N : Four k) (s t : k) (f : k[X]) :
    ∑ u∈(allSet D N).filter (fun u => 2≤ar u+br u), summand D N s t f u =
      «X» * ∑ u∈Fuss.support D N,
        C (ev ![s,t] (coeffR D N u)) * term (ar u) (br u) (cr u) f := by
  have hb : Fuss.support D N ⊆ (allSet D N).filter (fun u => 2≤ar u+br u) := by
    intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1⟩
  rw [←sum_subset hb (f:=summand D N s t f) (by
    intro u hu h
    have hx : coeffR D N u = 0 := not_not.mp fun e => h
      (mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2,e⟩)
    simp [summand,hx]),mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have h₀ := (source _ hu).1
  rw [summand,term,←mul_assoc «X»,mul_comm «X», mul_assoc,←mul_assoc «X»,←pow_succ',
    Nat.sub_add_cancel (by omega)]

theorem law (hD : pick D 0 0 = 0) (hY : pick D 0 1 = 0)
    (hN : pick N 0 0 = 0) (hX : pick N 1 0 = 0)
    (hL : pick N 0 1 = pick D 1 0)
    (hs : ev ![s,t] (pick D 1 0) ≠ 0) (hz : δ.coeff 0=0)
    (he : «X»^132400 ∣ applyTo δ s t D * δ.derivative - applyTo δ s t N) :
    Law (Fuss.support D N) ar br cr
      (fun i => ev ![s,t] (coeffR D N i) / ev ![s,t] (pick D 1 0)) δ.divX := by
  let f := δ.divX
  have hδ : «X»*f = δ := by simpa [hz,f] using X_mul_divX_add δ
  have hl : (∑ u∈low,summand D N s t f u) =
      -(«X» * (C (ev ![s,t] (pick D 1 0)) * theta f)) := by
    simp [low,summand,coeffR,ar,br,cr,hD,hY,hN,hX,hL,slope,theta]
    ring
  have ht := collect_all D N s t f
  rw [←sum_filter_add_sum_filter_not _ (fun u => 2≤ar u+br u),low_eq,
    hl,collect_high,hδ] at ht
  intro n _ hn
  have hc := congrArg (fun P : k[X] => P.coeff (n+1)) ht
  have hc' := X_pow_dvd_iff.mp (show «X»^132400 ∣ applyTo δ s t N -
    applyTo δ s t D * δ.derivative by rw [←dvd_neg,neg_sub];exact he) (n+1) (by omega)
  rw [hc',coeff_add,coeff_neg,coeff_X_mul,coeff_X_mul,coeff_C_mul,theta_coeff,
    finsetSum_coeff] at hc
  simp only [coeff_C_mul] at hc
  simp only [div_mul_eq_mul_div,←Finset.sum_div]
  apply (eq_div_iff hs).mpr
  change (n:k)*f.coeff n * _ = _
  rw [←sub_eq_zero]
  linear_combination -hc

theorem fits {ι R : Type} [CommRing R] [Algebra k R]
    {Γ : Finset ι} {φ : ι → R →ₐ[k] k} {δ : ι → k[X]} {Q : Idx → R} {v : R}
    {S T : ι → k} (hD : pick D 0 0 = 0) (hY : pick D 0 1 = 0)
    (hN : pick N 0 0 = 0) (hX : pick N 1 0 = 0)
    (hL : pick N 0 1 = pick D 1 0)
    (hs : ∀ z∈Γ,ev ![S z,T z] (pick D 1 0) ≠ 0)
    (hz : ∀ z∈Γ,(δ z).coeff 0=0)
    (he : ∀ z∈Γ, «X»^132400 ∣ applyTo (δ z) (S z) (T z) D * (δ z).derivative -
      applyTo (δ z) (S z) (T z) N)
    (hv : ∀ z∈Γ,φ z v=(δ z).coeff 1)
    (hq : ∀ z∈Γ,∀ i∈Fuss.support D N,
      φ z (Q i)=ev ![S z,T z] (coeffR D N i) / ev ![S z,T z] (pick D 1 0)) :
    Fits Γ φ δ (Fuss.support D N) ar br cr Q v := by
  intro z hΓ
  refine ⟨hv z hΓ,?_⟩
  intro n hl hn
  rw [law hD hY hN hX hL (hs z hΓ) (hz z hΓ) (he z hΓ) n hl hn]
  exact sum_congr rfl fun i hi => congrArg (fun a => a * (term (ar i) (br i) (cr i) (δ z).divX).coeff n) (hq z hΓ i hi).symm

end Aster71.Plane.Cubic.Fuss
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option Elab.async false
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial FormalFlow Vertical
open MvPolynomial (degreeOf weightedTotalDegree eval₂Hom)
variable {L K k : Type} [Field L] [Field K] [Field k]
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000
private theorem at_infinity {U V «Z» : L[X]} {a b c : L}
    (h : «Z»^2=C a*U^2+C b*U*V+C c*V^2)
    (hU : U.natDegree≠0) (hV : V.natDegree=0) (ha : a≠0) :
    ∃ d : L, d^2=a := by
  have hn : U≠0 := fun e => hU (by rw [e,natDegree_zero])
  have h₁ : (C a*U^2).natDegree=2*U.natDegree := by
    rw [natDegree_C_mul ha,natDegree_pow]
  have h₂ : (C b*U*V+C c*V^2).natDegree < (C a*U^2).natDegree := by
    rw [h₁]
    apply lt_of_le_of_lt (natDegree_add_le ..)
    refine max_lt ((natDegree_mul_le ..).trans_lt ?_) ((natDegree_C_mul_le ..).trans_lt ?_)
    · have := natDegree_C_mul_le b U;omega
    · rw [natDegree_pow,hV];omega
  rw [add_assoc] at h
  have hc := congrArg leadingCoeff h
  rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree h₂),leadingCoeff_pow,
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow] at hc
  exact ⟨«Z».leadingCoeff/U.leadingCoeff,by
    rw [div_pow,div_eq_iff (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hn))]
    exact hc⟩

theorem split_square {P Q J : L[X]} {a b c u v : L} (ha : a≠0)
    (h : J^2=C a*(P^2*Q^2)+C b*(P*Q^3)+C c*Q^4) (hs : Q.Splits)
    (hv : P.eval u*Q.eval v-P.eval v*Q.eval u≠0) :
    ∃ d : L,d^2=a := by
  have hq : Q≠0 := fun e => hv (by simp [e])
  classical
  obtain ⟨U,V,hP,hQ,hrel⟩ := extract_gcd P Q
  let G := gcd P Q
  change P=G*U at hP
  change Q=G*V at hQ
  have hg : G≠0 := left_ne_zero_of_mul (hQ ▸ hq)
  have hJ : J^2=(Q*G)^2*(C a*U^2+C b*U*V+C c*V^2) := by
    rw [h,hP,hQ];ring
  obtain ⟨«Z»,hz⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2≠0)).mp (Dvd.intro _ hJ.symm)
  rw [hz,mul_pow] at hJ
  have h₀ := mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hq hg)) hJ
  by_cases he : V.natDegree=0
  · apply at_infinity h₀ _ he ha
    intro hu
    apply hv
    rw [hP,hQ,eq_C_of_natDegree_eq_zero hu,eq_C_of_natDegree_eq_zero he]
    simp only [eval_mul,eval_C];ring
  have hs' := hs.of_dvd hq (show V∣Q by rw [hQ];exact dvd_mul_left ..)
  obtain ⟨t,ht⟩ := hs'.exists_eval_eq_zero (degree_ne_of_natDegree_ne he)
  have ht' : U.eval t≠0 := by
    intro hh
    have hu := (gcd_isUnit_iff_isRelPrime.mp hrel)
      (dvd_iff_isRoot.mpr (show IsRoot U t from hh))
      (dvd_iff_isRoot.mpr (show IsRoot V t from ht))
    exact not_isUnit_X_sub_C _ hu
  have h₁ := congrArg (eval t) h₀
  simp only [eval_pow,eval_add,eval_mul,eval_C,ht,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at h₁
  exact ⟨«Z».eval t/U.eval t,by rw [div_pow,div_eq_iff (pow_ne_zero 2 ht')];exact h₁⟩

variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "ip" => (algebraMap K[X] (RatFunc K))

theorem strand_horizontal (ι : k →+* K) (ξ y : K) (hq : degreeOf 2 Q=0) :
    strand ι ξ y 0 Q=(Label.strand ι ξ y 0 Q).map cc := by
  change strand ι ξ y 0 Q=((mapRingHom cc).comp (Label.strand ι ξ y 0)) Q
  refine MvPolynomial.hom_congr_vars ?_ (fun i hi _ => ?_) rfl
  · ext x;simp [strand,Label.strand]
  fin_cases i
  · simp [strand,Label.strand]
  · simp [strand,Label.strand]
  · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi hq).elim
  · simp [strand,Label.strand]

theorem velocity_square [IsAlgClosed K] (ι : k →+* K) (ξ y v s : K) (u w : k)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hc : part H 3 0=0) (hQ : Q≠0) (hq : degreeOf 2 Q=0)
    (hvar : eval₂Hom ι ![ξ,y,v,s]
      (Label.fixed u P*Label.fixed w Q-Label.fixed w P*Label.fixed u Q)≠0) :
    ∃ l₀ : K[X], l₀^2=curve ι ξ y 0 s (discQuad H) := by
  let f := strand ι ξ y 0
  let g := curve ι ξ y 0 s
  by_cases ha : g (discQuad H)=0
  · exact ⟨0,by rw [ha,zero_pow (by decide : 2≠0)]⟩
  have hd (i j : ℕ) : f (part H i j) = C (ip (g (part H i j))) := by
    have hn := Nat.eq_zero_of_le_zero ((strand_degree ι ξ y 0 _).trans_eq (part_free H i j))
    unfold f g
    rw [←strand_eval,eq_C_of_natDegree_eq_zero hn,eval_C]
  have hp (F : Form k) (hf : F=discQuad H ∨ F=discLin H ∨ F=discConst H) :
      f F=C (ip (g F)) := by
    rcases hf with rfl|rfl|rfl <;> simp only [discQuad,discLin,discConst,map_ofNat,map_mul,map_sub,map_pow,hd]
  have hs : (f Q).Splits := by
    rw [show f Q=_ from strand_horizontal ι ξ y hq]
    exact (IsAlgClosed.splits _).map _
  have hz := cleared_cubic_disc h hw he hq hQ
  rw [discLead,hc,mul_zero,zero_mul,zero_add] at hz
  have h₁ := congrArg f hz
  simp only [map_add,map_mul,map_pow,hp _ (.inl rfl),hp _ (.inr (.inl rfl)),hp _ (.inr (.inr rfl))] at h₁
  obtain ⟨d,hd'⟩ := split_square (RatFunc.algebraMap_ne_zero ha) h₁ hs
    (strand_var (P:=P) (Q:=Q) ι ξ y 0 v s u w hvar)
  obtain ⟨l₀,hl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=K[X])
    (x:=d) (by decide : 0<2) (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_,hd'.symm⟩)
  exact ⟨l₀,RatFunc.algebraMap_injective K (by rw [map_pow,hl,hd'])⟩

end
section
set_option linter.all false
open Polynomial
variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
set_option maxHeartbeats 1000000
def Linked (A B : R[X]) : Prop :=
  ∀ i j : ℕ, A.coeff i*B.coeff j=A.coeff j*B.coeff i

theorem linked_map {A B : R[X]} (ι : R →+* S) (hi : Function.Injective ι) :
    Linked (A.map ι) (B.map ι) ↔ Linked A B := by
  unfold Linked
  simp only [coeff_map,←map_mul,hi.eq_iff]

theorem linked_scale [IsDomain R] {A B : R[X]} {c : R} (hc : c≠0) :
    Linked (C c*A) B ↔ Linked A B := by
  unfold Linked
  simp only [coeff_C_mul,mul_assoc,mul_right_inj' hc]

theorem linked_flip {A B : R[X]} : Linked A B ↔ Linked B A := by
  unfold Linked
  constructor <;> intro h i j <;> rw [mul_comm,h j i,mul_comm]

theorem linked_const (A : R[X]) (r : R) : Linked (C r*A) A := by
  intro i j
  rw [coeff_C_mul,coeff_C_mul];ring

theorem Linked.scale {A B : K[X]} (h : Linked A B) (hb : B≠0) :
    ∃ r : K, A=C r*B := by
  have hn := leadingCoeff_ne_zero.mpr hb
  rw [leadingCoeff] at hn
  refine ⟨A.coeff B.natDegree/B.coeff B.natDegree,?_⟩
  ext n
  rw [coeff_C_mul,div_mul_eq_mul_div,eq_div_iff hn]
  exact h n _

theorem linked_square {A B : K[X]} (h : Linked A B) (ha : A≠0) (hb : B≠0)
    (ι : K →+* S) (l t : S) :
    Linked ((A.map ι*C l+B.map ι*C t)^2) ((A*B).map ι) := by
  obtain ⟨r,hr⟩ := (linked_flip.mp h).scale ha
  have hn : r≠0 := by
    intro e;rw [e,map_zero,zero_mul] at hr;exact hb hr
  rw [hr,Polynomial.map_mul,Polynomial.map_mul,map_C]
  have he : (A.map ι*C l+C (ι r)*A.map ι*C t)^2 =
      C ((l+ι r*t)^2 * ι r⁻¹)*(A.map ι*(C (ι r)*A.map ι)) := by
    have ht : C (ι r⁻¹)*C (ι r)=1 := by rw [←map_mul,←map_mul,inv_mul_cancel₀ hn,map_one,map_one]
    rw [map_mul,map_pow,map_add,map_mul]
    calc
      _ = (A.map ι*C l+C (ι r)*A.map ι*C t)^2 * (C (ι r⁻¹)*C (ι r)) := by rw [ht,mul_one]
      _ = _ := by ring
  rw [he,Polynomial.map_mul,map_C];apply linked_const

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial FormalFlow
open MvPolynomial (degreeOf)
variable {K k : Type} [Field K] [Field k]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "Y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1350000
set_option maxRecDepth 15000
def det (H : MvPolynomial (Fin 4) (Polynomial k)) :=
  (discLin H)^2-4*discQuad H*discConst H

def kernel (H : MvPolynomial (Fin 4) (Polynomial k)) (P Q : Form k) :=
  2*discQuad H*P+discLin H*Q

def parallel (i : Fin 4) (P Q : Form k) (H : MvPolynomial (Fin 4) (Polynomial k)) :=
  Linked ((pack i (kernel H P Q))^2) (pack i (det H))

theorem parallel_column {i : Fin 4} {m : Form k →+* K}
    (hi : Function.Injective m) (hq : degreeOf 2 Q=0) (hn : column i m Q≠0)
    {V : K[X]} (hp : column i m P=column i m Q*V) :
    parallel i P Q H ↔ Linked ((2*column 3 m (discQuad H)*V+column 3 m (discLin H))^2)
      (column 3 m (det H)) := by
  let f := column i m
  have hparts (r s : ℕ) : f (part H r s)=column 3 m (part H r s) :=
    column_free i m (part_free ..)
  have hA : f (discQuad H)=column 3 m (discQuad H) := by
    simp only [discQuad,map_sub,map_pow,map_mul,map_ofNat,hparts]
  have hB : f (discLin H)=column 3 m (discLin H) := by
    simp only [discLin,map_sub,map_mul,map_ofNat,hparts]
  have hC : f (discConst H)=column 3 m (discConst H) := by
    simp only [discConst,map_sub,map_pow,map_mul,map_ofNat,hparts]
  have hD : f (det H)=column 3 m (det H) := by
    simp only [det,map_sub,map_pow,map_mul,map_ofNat,hA,hB,hC]
  have hq' : f Q=C ((f Q).coeff 0) := eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero ((column_bound m i Q).trans_eq hq))
  have hq₀ : (f Q).coeff 0 ≠ 0 := C_ne_zero.mp (hq' ▸ hn)
  have hP : f (kernel H P Q) =
      C ((f Q).coeff 0)*(2*column 3 m (discQuad H)*V+column 3 m (discLin H)) := by
    change f P=f Q*V at hp
    rw [kernel,map_add,map_mul,map_mul,map_mul,map_ofNat,hp,hA,hB,←hq'];ring
  rw [parallel,←linked_map m hi,Polynomial.map_pow]
  change Linked ((f (kernel H P Q))^2) (f (det H)) ↔ _
  rw [hP,hD,mul_pow,←map_pow,linked_scale (pow_ne_zero 2 hq₀)]

theorem parallel_conjugate (σ : k →+* k)
    (ha : Associated H (MvPolynomial.map (mapRingHom σ) H)) :
    parallel 2 P Q H ↔ parallel 3 (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H := by
  let p := Equiv.swap (2:Fin 4) 3
  let g : Form k →+* Form k := (MvPolynomial.map σ).comp (MvPolynomial.rename p).toRingHom
  have hi : Function.Injective g := (MvPolynomial.map_injective σ σ.injective).comp
    (MvPolynomial.rename_injective _ p.injective)
  have h (F : Form k) : (pack 2 F).map g=pack 3 (MvPolynomial.map σ F) := by
    suffices (mapRingHom g).comp (pack 2)=(pack 3).comp (MvPolynomial.map σ) from
      DFunLike.congr_fun this F
    apply MvPolynomial.ringHom_ext
    · intro a;simp [g,pack]
    intro i;fin_cases i <;> simp [g,p,pack,Equiv.swap_apply_def]
  obtain ⟨δ,hδ,hh⟩ := associated_parts σ ha
  let f := MvPolynomial.map σ (σ:=Fin 4)
  have hh' (i j : ℕ) : f (part H i j)=c₀ δ * part H i j := hh i j
  have hA : f (discQuad H)=c₀ δ^2*discQuad H := by
    simp only [discQuad,map_sub,map_pow,map_mul,map_ofNat,hh'];ring
  have hB : f (discLin H)=c₀ δ^2*discLin H := by
    simp only [discLin,map_sub,map_mul,map_ofNat,hh'];ring
  have hC : f (discConst H)=c₀ δ^2*discConst H := by
    simp only [discConst,map_sub,map_pow,map_mul,map_ofNat,hh'];ring
  have hD : f (det H)=c₀ δ^4*det H := by
    simp only [det,map_sub,map_pow,map_mul,map_ofNat,hA,hB,hC];ring
  have hP : f (kernel H P Q)=c₀ δ^2*kernel H (f P) (f Q) := by
    simp only [kernel,map_add,map_mul,map_ofNat,hA,hB];ring
  have hδ' : (c₀ δ)^4≠0 := pow_ne_zero 4 ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr hδ)
  have hk : pack 3 (c₀ δ)=C (c₀ δ) := by simp [pack]
  rw [parallel,←linked_map g hi,Polynomial.map_pow,h,h]
  change Linked ((pack 3 (f (kernel H P Q)))^2) (pack 3 (f (det H))) ↔ _
  rw [hP,hD,map_mul,map_pow,hk,map_mul,map_pow,hk,mul_pow,←pow_mul,
    show 2*2=4 from rfl,←map_pow,linked_scale hδ',linked_flip,linked_scale hδ',linked_flip]
  rfl

end
section
set_option linter.all false
open Polynomial
variable {L K : Type} [Field L] [Field K]
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000
theorem divide_constant [IsAlgClosed K] (ι : K →+* L) {d : K[X]}
    (hd : d≠0) {U T : L[X]} (h : U*T=d.map ι) :
    ∃ (A : K[X]) (l : L), A≠0 ∧ l≠0 ∧ U=A.map ι*C l := by
  induction hn' : d.natDegree using Nat.strong_induction_on generalizing d U T with
  | ind n ih =>
    have hm : d.map ι≠0 := (map_ne_zero_iff (mapRingHom ι) (map_injective ι ι.injective)).mpr hd
    have hn : U*T ≠ 0 := h ▸ hm
    have hu := left_ne_zero_of_mul hn
    have ht := right_ne_zero_of_mul hn
    by_cases hz : d.natDegree=0
    · have hd' : U.natDegree=0 := Nat.eq_zero_of_le_zero
        ((natDegree_le_of_dvd (show U∣d.map ι by rw [←h];exact dvd_mul_right ..) hm).trans
          ((natDegree_map_le).trans_eq hz))
      refine ⟨1,U.coeff 0,one_ne_zero,?_,by rw [Polynomial.map_one,one_mul];exact eq_C_of_natDegree_eq_zero hd'⟩
      exact C_ne_zero.mp (by rw [←eq_C_of_natDegree_eq_zero hd'];exact hu)
    obtain ⟨t,ht'⟩ := IsAlgClosed.exists_root d (degree_ne_of_natDegree_ne hz)
    obtain ⟨E,hE⟩ := dvd_iff_isRoot.mpr ht'
    have he := right_ne_zero_of_mul (show («X»-C t)*E≠0 by rw [←hE];exact hd)
    have hlt : E.natDegree<n := by
      rw [hE,natDegree_mul (X_sub_C_ne_zero _) he,natDegree_X_sub_C] at hn'
      omega
    rw [hE,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C] at h
    have hev := congrArg (eval (ι t)) h
    simp only [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] at hev
    rcases mul_eq_zero.mp hev with hz|hz
    · obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr hz
      rw [hB,mul_assoc] at h
      obtain ⟨A,l,ha,hl,h₁⟩ := ih _ hlt he (mul_left_cancel₀ (X_sub_C_ne_zero _) h) rfl
      refine ⟨(«X»-C t)*A,l,mul_ne_zero (X_sub_C_ne_zero _) ha,hl,?_⟩
      rw [hB,h₁,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,mul_assoc]
    obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr hz
    rw [hB,mul_left_comm] at h
    exact ih _ hlt he (mul_left_cancel₀ (X_sub_C_ne_zero _) h) rfl

theorem fixed_factors [IsAlgClosed K] (ι : K →+* L) {d : K[X]}
    (hd : d≠0) {U T : L[X]} (h : U*T=d.map ι) :
    ∃ (A B : K[X]) (l : L), A≠0 ∧ B≠0 ∧ l≠0 ∧ A*B=d ∧
      U=A.map ι*C l ∧ T=B.map ι*C l⁻¹ := by
  obtain ⟨A,l,ha,hl,hu⟩ := divide_constant ι hd h
  have hA : A.map ι≠0 := (map_ne_zero_iff (mapRingHom ι) (map_injective ι ι.injective)).mpr ha
  obtain ⟨B,hB⟩ := (map_dvd_map' ι).mp (show A.map ι∣d.map ι by
    rw [←h,hu,mul_assoc];exact dvd_mul_right ..)
  refine ⟨A,B,l,ha,right_ne_zero_of_mul (hB ▸ hd),hl,hB.symm,hu,?_⟩
  apply mul_left_cancel₀ (show U≠0 from hu ▸ mul_ne_zero hA (C_ne_zero.mpr hl))
  rw [h,hB,Polynomial.map_mul,hu,mul_mul_mul_comm,←map_mul,mul_inv_cancel₀ hl,map_one,mul_one]

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.Cubic.Angle
set_option Elab.async false
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Module MvPolynomial
open Grid (Tri Bi RingAt inv ρ incl)
open QuadTaylor.Euler.Simple
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {u : Mode} {l : Lead} {D N : Four k} {m : ℕ} {L : Bi k} {«Z» : Coords (RingAt (incl L))}
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
theorem axes_full (hg : Good u l) (hv : «Z».v=ρ (incl L) («X» 2))
    (h : ∀ P:Bi k, (∀i,degreeOf i P≤1) → ratio L P ∈ Submodule.span k {(1:RingAt (incl L)),«Z».x,«Z».y,«Z».z})
    (hf : u≠.flat) : Axes u «Z» := by
  refine ⟨hv, fun P hP => ?_⟩
  have hh : Submodule.span k {(1:RingAt (incl L)),«Z».x,«Z».y,«Z».z} ≤ box k u «Z» 2 0 := by
    refine Submodule.span_le.mpr ?_
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact mono (by decide : 0≤2) le_rfl one
    · have h₁ : Layer u 2 0 1 0 0 0 := by cases u <;> simp [Layer,Good] at * <;> omega
      simpa [Coords.term] using (place (k:=k) (C:=«Z») h₁)
    · have h₂ : Layer u 2 0 0 1 0 0 := by cases u <;> simp [Layer,Good] at * <;> omega
      simpa [Coords.term] using (place (k:=k) (C:=«Z») h₂)
    · have h₃ : Layer u 2 0 0 0 1 0 := by cases u <;> simp [Layer,Good] at * <;> omega
      simpa [Coords.term] using (place (k:=k) (C:=«Z») h₃)
  exact hh (h P hP)

theorem pure_degree {i : Idx} (hi : i∈Fuss.support D N)
    (hl : ∀ b<m,pick D 0 b=0) (ha : ar i=0) (hc : cr i=1) : m≤br i := by
  have h := (Fuss.source _ hi).2.1
  by_contra! h'
  simp [coeffR,hc,ha,hl _ h'] at h

theorem ratio_scalar {P : Bi k} (h : ∃ a:k,P=C a*L) :
    ∃r:k, ratio L (-P) = r • (1:RingAt (incl L)) := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨-a,?_⟩
  rw [←smul_eq_C_mul,map_neg,map_smul,ratio_self,neg_smul]

theorem cert_sep (hd : narrow D) (hn : narrow N) (hm : 2≤m)
    (hl : ∀ b<m,pick D 0 b=0)
    (he : ∀ j,∃r:k, pick D 0 j=C r*pick D 1 0)
    (he' : ∀ j,pick D 0 j=0 → ∃r:k,pick D 1 j=C r*pick D 1 0) :
    Certificate (pick D 1 0) (Fuss.support D N) ar br cr (coeffR D N) := by
  let L := pick D 1 0
  obtain ⟨«Z»,l,hv,hg,hr,hfull,hx⟩ := separated (ratio L) (ratio_mul L)
    (ρ (incl L) («X» 2)) (pick_bound hd 1 0) (pick_bound hn 0 2) (ratio_self L) hm
  refine ⟨.sep m,l,«Z»,hg,hr,axes_full hg hv hfull (by simp),?_⟩
  intro i hi
  obtain ⟨hab,_,hcase⟩ := Fuss.source i hi
  apply pay_sep hm hab (hcase.elim (fun e => by omega) (fun e => by omega))
    (hfull _ (Fuss.support_bound hd hn i hi)) (pure_degree hi hl)
  · intro ha hc
    have h := hcase.resolve_left (fun e => by omega)
    rw [h.2,ha]
    exact ratio_scalar (he _)
  · intro ha hc hbm
    have h := hcase.resolve_left (fun e => by omega)
    rw [h.2,ha]
    exact ratio_scalar (he' _ (hl _ hbm))
  · intro ha hb hc
    have h := hcase.resolve_right (fun e => by omega)
    rw [h.2,ha,hb]
    exact hx

end
section
set_option linter.all false
open MvPolynomial
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
set_option maxHeartbeats 1200000
namespace Pencil
variable (σ : MvPolynomial (Fin 2) k →ₗ[k] R)
    (hσ : ∀ p q, σ p*σ q=σ (p*q)*σ 1)
    (h : σ («X» 0-«X» 1)=1)

include hσ h in
theorem prod (t:k) :
    σ 1*σ ((«X» 0+C t)*(«X» 1+C t))=σ («X» 0+C t)^2 - σ («X» 0+C t) := by
  have ht : σ («X» 1+C t)=σ («X» 0+C t)-1 := by
    rw [eq_sub_iff_add_eq]
    conv_lhs => right;rw [←h]
    rw [←map_add]
    congr 1
    ring
  rw [mul_comm,←hσ,ht]
  ring

include h in
theorem shifted (t:k) :
    Axes σ (σ («X» 0+C t)) (σ 1) (σ ((«X» 0+C t)*(«X» 1+C t))) := by
  apply axes σ h
  · intro W _ hx hy
    rw [map_add,constant] at hx
    exact ⟨hy,(W.add_mem_iff_left (W.smul_mem t hy)).mp hx⟩
  intro W ho hx hy hz
  rw [show ((«X» 0+C t):MvPolynomial (Fin 2) k)*(«X» 1+C t) = «X» 0*«X» 1 + C t*«X» 0 + C t*«X» 1 + C (t^2)
    by rw [map_pow];ring] at hz
  rw [map_add,map_add,map_add,constant,C_mul',C_mul',map_smul,map_smul] at hz
  exact (W.add_mem_iff_left (W.smul_mem t hx)).mp
    ((W.add_mem_iff_left (W.smul_mem t hy)).mp
      ((W.add_mem_iff_left (W.smul_mem (t^2) ho)).mp hz))

include h in
theorem special (a b c t:k) (ht : (b+c)*t=a) :
    σ (C a+C b*«X» 0+C c*«X» 1) =
    (b+c) • σ («X» 0+C t) - c • (1:R) := by
  conv_rhs => right;right; rw [←h]
  rw [←map_smul,←map_smul,←map_sub,smul_eq_C_mul,smul_eq_C_mul]
  congr 1
  rw [←ht,map_mul,map_add]
  ring

include hσ h in
theorem standard (v:R) {u:Mode} (hu:u=.one ∨ u=.three) :
    ∃ («Z»:Coords R) (l:Lead), «Z».v=v ∧ Good u l ∧ Relation k u l «Z» ∧
      Axes σ «Z».x «Z».y «Z».z ∧ (∀ p:MvPolynomial (Fin 2) k,
        (∃ a b:k,p=C a+C b*(«X» 0-«X» 1)) → σ p∈Submodule.span k {(1:R),«Z».y}) := by
  refine ⟨⟨σ («X» 0),σ 1,σ («X» 0*«X» 1),v⟩,.mn,rfl,
    by rcases hu with rfl|rfl <;> rfl,
    mn (by rcases hu with rfl|rfl <;> simp) ?_,?_,?_⟩
  · simpa using prod σ hσ h 0
  · simpa using shifted σ h 0
  rintro p ⟨a,b,rfl⟩
  let W := Submodule.span k {(1:R),σ 1}
  rw [map_add,constant,C_mul',map_smul,h]
  exact W.add_mem (W.smul_mem a (Submodule.subset_span (by simp)))
    (W.smul_mem b (Submodule.subset_span (by simp)))
end Pencil

theorem pencil (σ : MvPolynomial (Fin 2) k →ₗ[k] R)
    (hσ : ∀ p q, σ p*σ q=σ (p*q)*σ 1) (v : R)
    {K : MvPolynomial (Fin 2) k} (hK : ∃ a b c:k,K=C a+C b*«X» 0+C c*«X» 1)
    (h : σ («X» 0-«X» 1)=1) {m:ℕ} (hm:3≤m) :
    ∃ («Z»:Coords R) (l:Lead), «Z».v=v ∧ Good (.two m) l ∧ Relation k (.two m) l «Z» ∧
      (∀ p:MvPolynomial (Fin 2) k, (∀i,degreeOf i p≤1) →
        σ p∈Submodule.span k {(1:R),«Z».x,«Z».y,«Z».z}) ∧
      (∀ p:MvPolynomial (Fin 2) k, (∃ a b c:k,p=C a+C b*«X» 0+C c*«X» 1) →
        σ p∈Submodule.span k {(1:R),«Z».x,«Z».y}) ∧
      σ K∈Submodule.span k {(1:R),«Z».x} := by
  obtain ⟨a,b,c,rfl⟩ := hK
  by_cases hh : b+c=0
  · have hw : Pencil.Axes σ (σ 1) (σ («X» 0)) (σ («X» 0*«X» 1)) :=
      Pencil.axes σ h (fun W _ e f => ⟨e,f⟩) (fun W _ _ _ he => he)
    refine ⟨⟨σ 1,σ («X» 0),σ («X» 0*«X» 1),v⟩,.kn,rfl,⟨hm,.inr rfl⟩,
      Pencil.kn (by simpa using Pencil.prod σ hσ h 0),hw.1,hw.2,?_⟩
    have he : σ (C a+C b*«X» 0+C c*«X» 1)=a • σ 1 - c • (1:R) := by
      conv_rhs => right;right;rw [←h]
      rw [←map_smul,←map_smul,←map_sub,smul_eq_C_mul,smul_eq_C_mul,eq_neg_of_add_eq_zero_left hh,
        map_neg]
      congr 1
      ring
    rw [he]
    let W := Submodule.span k {(1:R),σ 1}
    exact W.sub_mem (W.smul_mem a (Submodule.subset_span (by simp)))
      (W.smul_mem c (Submodule.subset_span (by simp)))
  let t := a/(b+c)
  have hw := Pencil.shifted σ h t
  refine ⟨⟨σ («X» 0+C t),σ 1,σ ((«X» 0+C t)*(«X» 1+C t)),v⟩,.mn,rfl,
    ⟨hm,.inl rfl⟩,Pencil.mn (.inr (.inr ⟨m,rfl⟩)) (Pencil.prod σ hσ h t),hw.1,hw.2,?_⟩
  rw [Pencil.special σ h a b c t (mul_div_cancel₀ a hh)]
  let W := Submodule.span k {(1:R),σ («X» 0+C t)}
  exact W.sub_mem (W.smul_mem (b+c) (Submodule.subset_span (by simp)))
    (W.smul_mem c (Submodule.subset_span (by simp)))

theorem pencil_one (σ : MvPolynomial (Fin 2) k →ₗ[k] R)
    (hσ : ∀ p q, σ p*σ q=σ (p*q)*σ 1) (v:R) (h : σ («X» 0-«X» 1)=1) :
    ∃ («Z»:Coords R) (l:Lead), «Z».v=v ∧ Good .one l ∧ Relation k .one l «Z» ∧
      (∀ p:MvPolynomial (Fin 2) k, (∀i,degreeOf i p≤1) →
        σ p∈Submodule.span k {(1:R),«Z».x,«Z».y,«Z».z}) ∧
      (∀ p:MvPolynomial (Fin 2) k, (∃ a b c:k,p=C a+C b*«X» 0+C c*«X» 1) →
        σ p∈Submodule.span k {(1:R),«Z».x,«Z».y}) ∧
      (∀ p:MvPolynomial (Fin 2) k, (∃ a b:k,p=C a+C b*(«X» 0-«X» 1)) →
        σ p∈Submodule.span k {(1:R),«Z».y}) := by
  obtain ⟨«Z»,l,hv,hg,hr,ha,he⟩ :=
    Pencil.standard σ hσ h v (u:=.one) (Or.inl rfl)
  exact ⟨«Z»,l,hv,hg,hr,ha.1,ha.2,he⟩

theorem pencil_three (σ : MvPolynomial (Fin 2) k →ₗ[k] R)
    (hσ : ∀ p q, σ p*σ q=σ (p*q)*σ 1) (v:R) (h : σ («X» 0-«X» 1)=1) :
    ∃ («Z»:Coords R) (l:Lead), «Z».v=v ∧ Good .three l ∧ Relation k .three l «Z» ∧
      (∀ p:MvPolynomial (Fin 2) k, (∀i,degreeOf i p≤1) →
        σ p∈Submodule.span k {(1:R),«Z».x,«Z».y,«Z».z}) ∧
      (∀ p:MvPolynomial (Fin 2) k, (∃ a b c:k,p=C a+C b*«X» 0+C c*«X» 1) →
        σ p∈Submodule.span k {(1:R),«Z».x,«Z».y}) ∧
      (∀ p:MvPolynomial (Fin 2) k, (∃ a b:k,p=C a+C b*(«X» 0-«X» 1)) →
        σ p∈Submodule.span k {(1:R),«Z».y}) := by
  obtain ⟨«Z»,l,hv,hg,hr,ha,he⟩ :=
    Pencil.standard σ hσ h v (u:=.three) (Or.inr rfl)
  exact ⟨«Z»,l,hv,hg,hr,ha.1,ha.2,he⟩
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Module MvPolynomial
open Grid (Tri Bi RingAt inv ρ incl)
open QuadTaylor.Euler.Simple
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {u : Mode} {l : Lead} {D N : Four k} {m : ℕ} {L : Bi k}
set_option maxHeartbeats 420000
set_option maxRecDepth 7000
def LinearPair (p : Bi k) : Prop := ∃a b c:k, p=C a+C b*«X» 0+C c*«X» 1
def Diagonal (p : Bi k) : Prop := ∃a b:k,p=C a+C b*(«X» 0-«X» 1)

inductive Conditions (D N : Four k) : Prop
  | sep (he : ∀ j,∃r:k, pick D 0 j=C r*pick D 1 0)
        (he' : ∀ j,pick D 0 j=0 → ∃r:k,pick D 1 j=C r*pick D 1 0)
  | flat (hL : ∃ r:k, pick D 1 0=C r)
         (hs : ∀a b:ℕ,a+b=2 → LinearPair (pick D a b) ∧ LinearPair (pick N a b))
  | pencil (hL : pick D 1 0=«X» 0-«X» 1)
         (hs : ∀a b:ℕ,a+b=2 → LinearPair (pick D a b) ∧ LinearPair (pick N a b))
         (hp : ∀b:ℕ,2≤b → b≤170 → LinearPair (pick D 0 b))
         (he : (∃r:k,pick D 0 2=C r*pick D 1 0) ∨
            LinearPair (pick D 1 2) ∧ LinearPair (pick N 0 3) ∧
            Diagonal (pick D 0 2) ∧ Diagonal (pick D 1 1) ∧ Diagonal (pick N 0 2))

theorem LinearPair.neg {P : Bi k} (h : LinearPair P) : LinearPair (-P) := by
  obtain ⟨a,b,c,rfl⟩ := h
  exact ⟨-a,-b,-c,by simp only [map_neg]; ring⟩

theorem Diagonal.neg {P : Bi k} (h : Diagonal P) : Diagonal (-P) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨-a,-b,by simp only [map_neg]; ring⟩

theorem step_pair (hs : ∀a b:ℕ,a+b=2 → LinearPair (pick D a b) ∧ LinearPair (pick N a b))
    {i : Idx} (hi : i∈Fuss.support D N) (h : ar i+br i=2) :
    LinearPair (coeffR D N i) := by
  rcases (Fuss.source i hi).2.2 with ⟨_,he⟩ | ⟨_,he⟩
  · rw [he];exact (hs _ _ h).2
  · rw [he];exact (hs _ _ h).1.neg

theorem cert_pencil (hd : narrow D) (hn : narrow N) (hw : degreeOf 1 D≤170)
    (hm : 2≤m) (hhi : m≤170) (hl : ∀ b<m,pick D 0 b=0)
    (hL : pick D 1 0=«X» 0-«X» 1)
    (hs : ∀a b:ℕ,a+b=2 → LinearPair (pick D a b) ∧ LinearPair (pick N a b))
    (hp : ∀b:ℕ,2≤b → b≤170 → LinearPair (pick D 0 b))
    (he : (∃r:k,pick D 0 2=C r*pick D 1 0) ∨
        LinearPair (pick D 1 2) ∧ LinearPair (pick N 0 3) ∧
        Diagonal (pick D 0 2) ∧ Diagonal (pick D 1 1) ∧ Diagonal (pick N 0 2)) :
    Certificate (pick D 1 0) (Fuss.support D N) ar br cr (coeffR D N) := by
  let L := pick D 1 0
  have h : ratio L («X» 0-«X» 1) = 1 := by rw [←hL]; exact ratio_self L
  have hor (i : Idx) (hi : i∈Fuss.support D N)
      (ha : ar i + br i=2 ∨ ar i=0 ∧ cr i=1) : LinearPair (coeffR D N i) := by
    rcases ha with ha|⟨ha,hc⟩
    · exact step_pair hs hi ha
    obtain ⟨h₂,h₃,h₄⟩ := Fuss.source i hi
    have e := h₄.resolve_left (fun e => by omega)
    rw [e.2,ha] at h₃ ⊢
    exact (hp _ (by omega) ((Fuss.le_width (neg_ne_zero.mp h₃)).trans hw)).neg
  have h' := Fuss.support_bound hd hn
  by_cases hm' : 3≤m
  · obtain ⟨«Z»,l,hv,hg,hr,hfull,ha,hx⟩ :=
      pencil (ratio L) (ratio_mul L) (ρ (incl L) («X» 2)) (hp m hm hhi) h hm'
    refine ⟨.two m,l,«Z»,hg,hr,axes_full hg hv hfull (by simp),?_⟩
    intro i hi
    obtain ⟨hab,_,hcase⟩ := Fuss.source i hi
    apply pay_two hm' hab (hcase.elim (fun e => by omega) (fun e => by omega))
      (hfull _ (h' i hi)) (pure_degree hi hl)
    · intro ea eb ec
      have e := hcase.resolve_left (fun e => by omega)
      rw [e.2,ea,eb,map_neg]
      exact Submodule.neg_mem _ hx
    · exact fun hh => ha _ (hor _ hi hh)
  rcases he with h₀|⟨h₁,h₂,h₃,h₄,h₅⟩
  · obtain ⟨«Z»,l,hv,hg,hr,hfull,ha,_⟩ :=
      pencil_one (ratio L) (ratio_mul L) (ρ (incl L) («X» 2)) h
    refine ⟨.one,l,«Z»,hg,hr,axes_full hg hv hfull (by simp),?_⟩
    intro i hi
    obtain ⟨hab,_,hcase⟩ := Fuss.source i hi
    apply pay_one hab (hcase.elim (fun e => by omega) (fun e => by omega))
      (hfull _ (h' i hi))
    · intro ea eb ec
      have e := hcase.resolve_left (fun e => by omega)
      rw [e.2,ea,eb]
      exact ratio_scalar h₀
    · exact fun hh => ha _ (hor _ hi hh)
  · obtain ⟨«Z»,l,hv,hg,hr,hfull,ha,hy⟩ :=
      pencil_three (ratio L) (ratio_mul L) (ρ (incl L) («X» 2)) h
    refine ⟨.three,l,«Z»,hg,hr,axes_full hg hv hfull (by simp),?_⟩
    intro i hi
    obtain ⟨hab,_,hcase⟩ := Fuss.source i hi
    apply pay_three hab (hcase.elim (fun e => by omega) (fun e => by omega))
      (hfull _ (h' i hi))
    · intro ea eb
      apply hy
      rcases hcase with ⟨ec,eq⟩ | ⟨ec,eq⟩
      · rw [eq, show ar i=0 by omega, show br i=2 by omega]
        exact h₅
      · rcases (show ar i=0 ∨ ar i=1 by omega) with h₀|h₀
        · rw [eq,h₀,show br i=2 by omega];exact h₃.neg
        · rw [eq,h₀,show br i=1 by omega];exact h₄.neg
    · intro hh
      apply ha
      rcases hh with hh|hh|⟨ea,eb⟩
      · exact hor i hi (Or.inl hh)
      · exact hor i hi (Or.inr hh)
      rcases hcase with ⟨ec,eq⟩ | ⟨ec,eq⟩
      · rw [eq,show ar i=0 by omega,show br i=3 by omega]
        exact h₂
      · by_cases hi₀ : ar i=0
        · exact hor i hi (Or.inr ⟨hi₀,ec⟩)
        rw [eq,show ar i=1 by omega,show br i=2 by omega];exact h₁.neg

private theorem constant_unit (σ : Bi k →ₗ[k] R) {r : k} (hr : r≠0)
    (h : σ (C r)=1) : σ 1 = r⁻¹ • (1:R) := by
  conv_rhs => rw [←h]
  rw [←map_smul,smul_eq_C_mul,←map_mul,inv_mul_cancel₀ hr,map_one C]

private theorem linear_piece (σ : Bi k →ₗ[k] R) (W : Submodule k R)
    (h₀ : σ 1∈W) (h₁ : σ («X» 0)∈W) (h₂ : σ («X» 1)∈W)
    {p : Bi k} (h : LinearPair p) : σ p∈W := by
  obtain ⟨a,b,c,rfl⟩ := h
  rw [show C a = a • (1:Bi k) by rw [smul_eq_C_mul,mul_one],
    ←smul_eq_C_mul,←smul_eq_C_mul,map_add,map_add,map_smul,map_smul,map_smul]
  exact W.add_mem (W.add_mem (W.smul_mem _ h₀) (W.smul_mem _ h₁)) (W.smul_mem _ h₂)

private theorem full_piece (σ : Bi k →ₗ[k] R) (W : Submodule k R)
    (h₀ : σ 1∈W) (h₁ : σ («X» 0)∈W) (h₂ : σ («X» 1)∈W)
    (h₃ : σ («X» 0*«X» 1)∈W) {p : Bi k} (h : ∀i,degreeOf i p≤1) : σ p∈W := by
  obtain ⟨a,b,c,d,rfl⟩ := bi_form h
  rw [map_add,show C d*(«X» 0*«X» 1:Bi k) = d • («X» 0*«X» 1:Bi k) from (smul_eq_C_mul _ _).symm,map_smul]
  exact W.add_mem (linear_piece σ W h₀ h₁ h₂ ⟨a,b,c,rfl⟩) (W.smul_mem _ h₃)

private theorem mixed (σ : Bi k →ₗ[k] R)
    (hσ : ∀ p q, σ p * σ q = σ (p*q) * σ 1)
    {r : k} (h : σ (C r)=1) :
    σ («X» 0*«X» 1) = r • (σ («X» 0)*σ («X» 1)) := by
  have h₀ : r • σ 1 = 1 := by rw [←map_smul,smul_eq_C_mul,mul_one,h]
  rw [hσ,←mul_smul_comm,h₀,mul_one]

private theorem flat_layer {a b c i j : ℕ} (h : 2≤a+b) (hc : c≤1)
    (hij : i+j+1 ≤ a+b) : Layer .flat (a+b) 1 i j 0 (b+c) :=
  ⟨rfl,hij,by omega⟩

theorem cert_flat (hd : narrow D) (hn : narrow N)
    (hne : pick D 1 0≠0) (hL : ∃r:k,pick D 1 0=C r)
    (hs : ∀a b:ℕ,a+b=2 → LinearPair (pick D a b) ∧ LinearPair (pick N a b)) :
    Certificate (pick D 1 0) (Fuss.support D N) ar br cr (coeffR D N) := by
  let L := pick D 1 0
  obtain ⟨r,hr⟩ := hL
  have hu : r≠0 := fun e => hne (by rw [hr,e,map_zero])
  have he : ratio L (C r)=1 := by rw [←hr];exact ratio_self L
  have h₀ := constant_unit (ratio L) hu he
  have h₁ := mixed (ratio L) (ratio_mul L) he
  let «Z» : Coords (RingAt (incl L)) := ⟨ratio L («X» 0),ratio L («X» 1),0,ρ (incl L) («X» 2)⟩
  have hx : «Z».x∈box k .flat «Z» 2 0 := by
    simpa [Coords.term] using (place (k:=k) (C:=«Z») (show Layer .flat 2 0 1 0 0 0 by simp [Layer]))
  have hy : «Z».y∈box k .flat «Z» 2 0 := by
    simpa [Coords.term] using (place (k:=k) (C:=«Z») (show Layer .flat 2 0 0 1 0 0 by simp [Layer]))
  have hz : «Z».x*«Z».y∈box k .flat «Z» 2 0 := by
    simpa [Coords.term] using (place (k:=k) (C:=«Z») (show Layer .flat 2 0 1 1 0 0 by simp [Layer]))
  refine ⟨.flat,.none,«Z»,rfl,Or.inl rfl,⟨rfl,?_⟩,?_⟩
  · intro P hP
    refine full_piece (ratio L) _ ?_ hx hy ?_ hP
    · rw [h₀];exact Submodule.smul_mem _ _ (mono (by decide : 0≤2) le_rfl one)
    · rw [h₁];exact Submodule.smul_mem _ _ hz
  intro i hi
  obtain ⟨hab,_,hcase⟩ := Fuss.source i hi
  have hc : cr i≤1 := hcase.elim (fun e => by omega) (fun e => by omega)
  let W := charge k .flat «Z» (ar i) (br i) (cr i)
  have hz₀ : ratio L 1∈W := by
    rw [h₀]
    apply Submodule.smul_mem
    simpa [Coords.term] using (pay (k:=k) (C:=«Z») (d:=ar i) (e:=br i) (i:=cr i)
      (show Layer .flat (ar i+br i) 1 0 0 0 (br i+cr i) from flat_layer hab hc (by omega)))
  have hx₀ : «Z».x∈W := by
    simpa [Coords.term] using (pay (k:=k) (C:=«Z») (d:=ar i) (e:=br i) (i:=cr i)
      (show Layer .flat (ar i+br i) 1 1 0 0 (br i+cr i) from flat_layer hab hc (by omega)))
  have hy₀ : «Z».y∈W := by
    simpa [Coords.term] using (pay (k:=k) (C:=«Z») (d:=ar i) (e:=br i) (i:=cr i)
      (show Layer .flat (ar i+br i) 1 0 1 0 (br i+cr i) from flat_layer hab hc (by omega)))
  by_cases h₂ : ar i+br i=2
  · exact linear_piece _ W hz₀ hx₀ hy₀ (step_pair hs hi h₂)
  refine full_piece (ratio L) W hz₀ hx₀ hy₀ ?_ (Fuss.support_bound hd hn i hi)
  rw [h₁]
  apply Submodule.smul_mem
  change «Z».x*«Z».y∈W
  simpa [Coords.term] using (pay (k:=k) (C:=«Z») (d:=ar i) (e:=br i) (i:=cr i)
    (show Layer .flat (ar i+br i) 1 1 1 0 (br i+cr i) from flat_layer hab hc (by omega)))

theorem Conditions.cert (hc : Conditions D N) (hd : narrow D) (hn : narrow N)
    (hw : degreeOf 1 D≤170) (hm : 2≤m) (hhi : m≤170)
    (hl : ∀ b<m,pick D 0 b=0) (hne : pick D 1 0≠0) :
    Certificate (pick D 1 0) (Fuss.support D N) ar br cr (coeffR D N) := by
  cases hc with
  | sep he he' => exact cert_sep hd hn hm hl he he'
  | flat hL hs => exact cert_flat hd hn hne hL hs
  | pencil hL hs hp he => exact cert_pencil hd hn hw hm hhi hl hL hs hp he

end
end Aster71.Plane.Cubic.Angle
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial
section
variable {K : Type} [Field K] [CharP K 2130706433]
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
private theorem cast_close {m n : ℕ} (hmn : m≤n) (hn : n<2130706433)
    (h : (m:K)=(n:K)) : m=n := by
  have he : ((n-m:ℕ):K)=0 := by rw [Nat.cast_sub hmn,h,sub_self]
  by_contra h'
  have hpos : 0<n-m := Nat.sub_pos_of_lt (lt_of_le_of_ne hmn h')
  exact hn.not_ge ((Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff K 2130706433 _).mp he)).trans
    (Nat.sub_le _ _))

private theorem leadingCoeff_derivative_small (P : K[X]) (hp : P.natDegree<2130706433) :
    P.derivative.leadingCoeff=P.leadingCoeff*(P.natDegree:K) := by
  by_cases h0 : P.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero h0]
    simp
  let n := P.natDegree-1
  have hn : n+1=P.natDegree := by omega
  have hc : P.derivative.coeff n=P.leadingCoeff*(P.natDegree:K) := by
    rw [coeff_derivative,hn,coeff_natDegree,←hn,Nat.cast_add,Nat.cast_one]
  have hn₀ : (P.natDegree:K)≠0 := by
    intro e
    have hh := (CharP.cast_eq_zero_iff K 2130706433 _).mp e
    exact hp.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hh)
  have hP : P≠0 := fun e => h0 (by rw [e,natDegree_zero])
  have hcn : P.derivative.coeff n≠0 := hc ▸ mul_ne_zero (leadingCoeff_ne_zero.mpr hP) hn₀
  have hD : P.derivative.natDegree=n :=
    (show P.derivative.natDegree≤n by have hh := natDegree_derivative_lt h0; omega).antisymm
      (le_natDegree_of_ne_zero hcn)
  rw [←coeff_natDegree,hD,hc]

private theorem wronskian_degree {A B : K[X]} (ha : A≠0) (hb : B≠0)
    (hA : A.natDegree<2130706433) (hB : B.natDegree<2130706433)
    (h : A.derivative*B=A*B.derivative) : A.natDegree=B.natDegree := by
  have he := congrArg leadingCoeff h
  simp only [leadingCoeff_mul,leadingCoeff_derivative_small A hA,
    leadingCoeff_derivative_small B hB] at he
  have hc : (A.natDegree:K)=(B.natDegree:K) := by
    apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr ha)
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hb)
    linear_combination he
  rcases le_total A.natDegree B.natDegree with h|h
  · exact cast_close h hB hc
  · exact (cast_close h hA hc.symm).symm

/-- Low-degree velocity polynomials with vanishing Wronskian are proportional. -/
theorem proportional_of_wronskian {A B : K[X]} (hb : B≠0)
    (hA : A.natDegree<2130706433) (hB : B.natDegree<2130706433)
    (h : A.derivative*B=A*B.derivative) :
    ∃ c : K, A=C c*B := by
  by_cases h0 : A=0
  · exact ⟨0,by rw [h0,map_zero,zero_mul]⟩
  let c := A.leadingCoeff/B.leadingCoeff
  let T := A-C c*B
  have hdeg := wronskian_degree h0 hb hA hB h
  have hT : T.natDegree≤B.natDegree :=
    (natDegree_sub_le ..).trans (max_le hdeg.le (natDegree_C_mul_le ..))
  have hc : T.coeff B.natDegree=0 := by
    dsimp only [T]
    rw [coeff_sub,coeff_C_mul,←hdeg,coeff_natDegree,hdeg,coeff_natDegree]
    dsimp only [c]
    rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hb),sub_self]
  have hD : T.derivative*B=T*B.derivative := by
    simp only [T,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add]
    linear_combination h
  have ht : T=0 := by
    by_contra ht
    have h' := wronskian_degree ht hb (hT.trans_lt hB) hB hD
    rw [←h',coeff_natDegree] at hc
    exact (leadingCoeff_ne_zero.mpr ht) hc
  exact ⟨c,sub_eq_zero.mp ht⟩

theorem same_velocity_line {d A B : K[X]} (hd : d≠0) (hb : B≠0)
    (hA : A.natDegree<2130706433) (hB : B.natDegree<2130706433)
    (ha : 2*d*A.derivative=d.derivative*A)
    (hb' : 2*d*B.derivative=d.derivative*B) : ∃ c : K, A=C c*B := by
  have hTwo : (2:K[X])≠0 := by
    simpa using (mt (CharP.cast_eq_zero_iff (K[X]) 2130706433 2).mp Dp)
  apply proportional_of_wronskian hb hA hB
  apply mul_left_cancel₀ (mul_ne_zero hTwo hd)
  linear_combination B*ha-A*hb'

theorem square_velocity_scale {d D : K[X]} (hd : d≠0) (hD : D≠0)
    (hd' : d.natDegree≤2) (hD' : D.natDegree≤2)
    (he : 2*d*D.derivative=d.derivative*D) :
    ∃ c : K, c≠0 ∧ d=C c*D^2 := by
  have ht : d.derivative*(D^2)=d*(D^2).derivative := by
    have hC : C (2:K)=(2:K[X]) := map_ofNat C 2
    simp only [derivative_pow,show 2-1=1 by decide,pow_one,Nat.cast_ofNat,hC]
    linear_combination -D*he
  have hf : (D^2).natDegree<2130706433 := by rw [natDegree_pow]; omega
  obtain ⟨c,hc⟩ := proportional_of_wronskian (pow_ne_zero 2 hD) (hd'.trans_lt Dp) hf ht
  exact ⟨c,fun e => hd (by rw [hc,e,map_zero,zero_mul]),hc⟩

end
section
variable {K L : Type} [Field K] [Field L]
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
def logVelocity {R : Type} [CommRing R] (d U : R[X]) : R[X] := 2*d*U.derivative-d.derivative*U

def normalizeRow (κ : K[X] →+* L) (q : K[X]) («Z» : (K[X])[X]) : L[X] :=
  C (κ q)⁻¹ * «Z».map κ

theorem logVelocity_map {R S : Type} [CommRing R] [CommRing S] (κ : R →+* S) (d U : R[X]) :
    (logVelocity d U).map κ=logVelocity (d.map κ) (U.map κ) := by
  simp only [logVelocity,←coe_mapRingHom,map_sub,map_mul,map_ofNat]
  simp only [coe_mapRingHom,derivative_map]

theorem log_normalize (κ : K[X] →+* L) {q d B : K[X]} {«Z» : (K[X])[X]}
    (hq : κ q≠0) (h : logVelocity (d.map C) «Z»=B.map C*C q) :
    logVelocity (d.map (κ.comp C)) (normalizeRow κ q «Z»)=B.map (κ.comp C) := by
  have hmap := congrArg (mapRingHom κ) h
  change (logVelocity (d.map C) «Z»).map κ=(B.map C*C q).map κ at hmap
  rw [logVelocity_map,Polynomial.map_mul,map_C,map_map,map_map] at hmap
  calc
    logVelocity (d.map (κ.comp C)) (normalizeRow κ q «Z») =
        C (κ q)⁻¹ * logVelocity (d.map (κ.comp C)) («Z».map κ) := by
      simp only [logVelocity,normalizeRow,derivative_mul,derivative_C,zero_mul,zero_add]
      ring
    _ = B.map (κ.comp C) := by
      rw [hmap,mul_comm (B.map _),←mul_assoc,←map_mul,inv_mul_cancel₀ hq,map_one,one_mul]

theorem normalizeRow_width (κ : K[X] →+* L) (q : K[X]) («Z» : (K[X])[X]) :
    (normalizeRow κ q «Z»).natDegree≤«Z».natDegree :=
  (natDegree_C_mul_le ..).trans natDegree_map_le

variable [CharP K 2130706433]

private theorem low_of_zero_log {d «Z» : K[X]} (h : logVelocity d «Z»=0) :
    2*d*«Z».derivative=d.derivative*«Z» := sub_eq_zero.mp h

/-- A label-independent logarithmic derivative leaves one velocity direction
for all differences of normalized square roots. -/
theorem cubic_affine_root {q d B : K[X]} {«Z» : (K[X])[X]} {u w : K}
    (hq : q≠0) (hd : d≠0) (hd₂ : d.natDegree≤2) (hz : «Z».natDegree≤2)
    (hu : q.eval u≠0) (hw : q.eval w≠0)
    (hZ : logVelocity (d.map C) «Z»=B.map C*C q)
    (hne : normalizeRow (evalRingHom w) q «Z» ≠ normalizeRow (evalRingHom u) q «Z») :
    let U := normalizeRow (evalRingHom u) q «Z»
    let W := normalizeRow (evalRingHom w) q «Z»
    let D := W-U
    ∃ (c : K) (l : RatFunc K), c≠0 ∧ d=C c*D^2 ∧
      normalizeRow (algebraMap K[X] (RatFunc K)) q «Z» =
        U.map RatFunc.C + C l * D.map RatFunc.C := by
  let U := normalizeRow (evalRingHom u) q «Z»
  let W := normalizeRow (evalRingHom w) q «Z»
  let D := W-U
  let R := RatFunc K
  let φ := algebraMap K[X] R
  let ι : K →+* R := RatFunc.C
  letI : CharP R 2130706433 := charP_of_injective_ringHom ι.injective _
  let V := normalizeRow φ q «Z»
  have he (s : K) : (evalRingHom s).comp (C : K →+* K[X])=RingHom.id K := by
    ext x
    simp
  have hφ : φ.comp C=ι := by
    ext x
    exact RatFunc.algebraMap_C _
  have hu' : logVelocity d U=B := by simpa only [he,map_id] using log_normalize (evalRingHom u) hu hZ
  have hw' : logVelocity d W=B := by simpa only [he,map_id] using log_normalize (evalRingHom w) hw hZ
  have hv' : logVelocity (d.map ι) V=B.map ι := by
    simpa only [hφ] using log_normalize φ (RatFunc.algebraMap_ne_zero hq) hZ
  have hd' : logVelocity d D=0 := by
    have hchange : logVelocity d D=logVelocity d W-logVelocity d U := by
      simp only [D,logVelocity,derivative_sub]
      ring
    rw [hchange,hu',hw',sub_self]
  have hDU : logVelocity (d.map ι) (D.map ι)=0 := by rw [←logVelocity_map,hd',Polynomial.map_zero]
  have hV : logVelocity (d.map ι) (V-U.map ι)=0 := by
    have hchange : logVelocity (d.map ι) (V-U.map ι)=
        logVelocity (d.map ι) V-logVelocity (d.map ι) (U.map ι) := by
      simp only [logVelocity,derivative_sub]
      ring
    rw [hchange,hv',←logVelocity_map,hu',sub_self]
  have hU₂ : U.natDegree≤2 := (normalizeRow_width ..).trans hz
  have hW₂ : W.natDegree≤2 := (normalizeRow_width ..).trans hz
  have hV₂ : V.natDegree≤2 := (normalizeRow_width ..).trans hz
  have hD₂ : D.natDegree≤2 := (natDegree_sub_le ..).trans (max_le hW₂ hU₂)
  have hf₂ : (V-U.map ι).natDegree≤2 := (natDegree_sub_le ..).trans
    (max_le hV₂ (natDegree_map_le.trans hU₂))
  have hD : D≠0 := sub_ne_zero.mpr hne
  obtain ⟨c,hc,hs⟩ := square_velocity_scale hd hD hd₂ hD₂ (low_of_zero_log hd')
  have hdi : d.map ι≠0 := (map_ne_zero_iff (mapRingHom ι) (map_injective _ ι.injective)).mpr hd
  have hDi : D.map ι≠0 := (map_ne_zero_iff (mapRingHom ι) (map_injective _ ι.injective)).mpr hD
  obtain ⟨l,hl⟩ := same_velocity_line hdi hDi (hf₂.trans_lt Dp)
    ((natDegree_map_le.trans hD₂).trans_lt Dp) (low_of_zero_log hV) (low_of_zero_log hDU)
  exact ⟨c,l,hc,hs,by linear_combination hl⟩

end
section
variable {K L : Type} [Field K] [Field L] [CharP K 2130706433]
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
/-- Two fixed samples show that removing the common velocity factor
leaves a polynomial on each label. -/
theorem affine_acceleration (ι : K →+* L) {N₀ N₁ U D a : K[X]} {N «Z» : L[X]}
    {c : K} {l : L} (hc : c≠0) (hD : D≠0)
    (hu : U^2=C c*D^2*N₀+a) (hw : (U+D)^2=C c*D^2*N₁+a)
    (hz : «Z»=U.map ι+C l*D.map ι)
    (hN : «Z»^2=(C c*D^2).map ι*N+a.map ι) :
    ∃ S : K[X], U=D*S ∧
      N=N₀.map ι+C l*(C (2/c)*S).map ι+C (l^2/ι c) := by
  let S := C ((2:K)⁻¹)*(C c*(N₁-N₀)-1)
  have ht : (2:K)≠0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
  have hC : C (2:K)=(2:K[X]) := map_ofNat C 2
  have h₂ : (2:K[X])≠0 := hC ▸ C_ne_zero.mpr ht
  have hS : C (2:K)*S=C c*(N₁-N₀)-1 := by
    dsimp only [S]
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ ht,map_one,one_mul]
  have he : 2*U=D*(C c*(N₁-N₀)-1) := by
    apply mul_left_cancel₀ hD
    linear_combination hw-hu
  have hU : U=D*S := by
    apply mul_left_cancel₀ h₂
    calc
      2*U=D*(C c*(N₁-N₀)-1) := he
      _=2*(D*S) := by rw [←hS,hC]; ring
  refine ⟨S,hU,?_⟩
  let B := D.map ι
  let A := S.map ι
  let d := C (ι c)*B^2
  have hιc := (map_ne_zero_iff ι ι.injective).mpr hc
  have hd : d≠0 := mul_ne_zero (C_ne_zero.mpr hιc)
    (pow_ne_zero _ ((map_ne_zero_iff (mapRingHom ι) (map_injective _ ι.injective)).mpr hD))
  have ho : U.map ι=B*A := by rw [hU,Polynomial.map_mul]
  have hN₀ := congrArg (mapRingHom ι) hu
  simp only [coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,map_C,ho] at hN₀
  change (B*A)^2=d*N₀.map ι+a.map ι at hN₀
  rw [hz,ho,Polynomial.map_mul,Polynomial.map_pow,map_C] at hN
  change (B*A+C l*B)^2=d*N+a.map ι at hN
  have h₁ : C (ι (2/c))*C (ι c)=2 := by
    rw [←map_mul,←map_mul,div_mul_cancel₀ _ hc,map_ofNat,map_ofNat]
  have h₂' : C (l^2/ι c)*C (ι c)=(C l)^2 := by
    rw [←map_mul,div_mul_cancel₀ _ hιc,map_pow]
  apply mul_left_cancel₀ hd
  rw [Polynomial.map_mul,map_C]
  dsimp only [d] at hN₀ hN ⊢
  linear_combination hN₀-hN - (C l*A*B^2)*h₁ - B^2*h₂'

end
end Aster71.Plane.QuadTaylor.Singular.Fine
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
open TrivSqZeroExt
local notation "TK" => TrivSqZeroExt K K
variable {m : Form k →+* K} {x v : K} {i : Fin 4}
variable {A B R S : Form k}
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem port_ne (m : Form k →+* K) (hi : Function.Injective m)
    (x : K) (i : Fin 4) (hh : i=2 ∨ i=3) (hq : Q ≠ 0) (hQ : degreeOf 2 Q=0) :
    port m x i Q ≠ 0 := by
  have he (z : K) : port m x i Q = port m z i Q := by rw [port_free m x i hQ,port_free m z i hQ]
  rcases hh with rfl|rfl
  · rw [he (m (y₀ 3)),port_val,generic_curve,curve_eval,add_zero]
    exact independent m hi hq
  rw [he (m (y₀ 2)),port_val,generic_curve,curve_eval,add_zero]
  have e : eval₂Hom (m.comp c₀) ![m (y₀ 0),m (y₀ 1),m (y₀ 2),m (y₀ 3)]=m := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp
    intro j;fin_cases j <;> simp
  rw [e]
  exact (map_ne_zero_iff _ hi).mpr hq

theorem port_step (m : Form k →+* K) (x v : K) (i : Fin 4) (hi : i=2 ∨ i=3)
    (hQ : degreeOf 2 Q=0) (hp : port m x i P = port m x i Q * v) :
    port m x i (pulse P Q) = port m x i Q *
      ((probe m x v (pack i P)).snd - v * (probe m x v (pack i Q)).snd) := by
  have hn : pderiv 2 Q=0 :=
    MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hv => (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hv) hQ
  have hx : port m x i (y₀ 2) = x := by simp [port,pack]
  rw [jet_pack _ _ _ i hi,jet_pack _ _ _ i hi]
  simp only [pulse, Rank.side,map_add,map_mul,map_sub,hp,hx,hn,map_zero]
  ring

theorem port_law (m : Form k →+* K) (x v w : K) (i : Fin 4)
    (h : FormalFlow P Q H) (hw : MvPolynomial.weightedTotalDegree Fin.val H ≤ 7)
    (hQ : degreeOf 2 Q=0) (hn : port m x i Q ≠ 0)
    (hp : port m x i P = port m x i Q * v)
    (ht : port m x i (pulse P Q) = port m x i Q ^ 2 * w) :
    let a := fun u z => port m x 2 (part H u z)
    a 0 2*w^2 + (a 2 1*v^2+a 1 1*v+a 0 1)*w +
        (a 3 0*v^3+a 2 0*v^2+a 1 0*v+a 0 0) = 0 ∧
    port m x i (echo H P Q) =
      port m x i Q ^ 2 * (2*a 0 2*w+a 2 1*v^2+a 1 1*v+a 0 1) := by
  have hq : Q≠0 := fun e => hn (by rw [e,map_zero])
  have hr := congrArg (port m x i) (divided h hw hQ hq)
  dsimp only
  simp only [map_add,map_pow,map_mul,map_zero,hp,ht,port_part m x i 2 H] at hr
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 4 hn)
    rw [mul_zero]
    linear_combination hr
  simp only [echo,map_add,map_pow,map_mul,map_ofNat,hp,ht,port_part m x i 2 H]
  ring

theorem port_equal [CharP K 2130706433]
    (m : Form k →+* K) (x v : K)
    (h : FormalFlow P Q H) (h' : FormalFlow R S H)
    (hw : MvPolynomial.weightedTotalDegree Fin.val H ≤ 7)
    (hQ : degreeOf 2 Q=0) (hS : degreeOf 2 S=0)
    (hn : port m x 2 Q ≠ 0) (hn' : port m x 3 S≠0)
    (hp : port m x 2 P = port m x 2 Q * v)
    (hp' : port m x 3 R = port m x 3 S * v)
    (hg : ((twin (echo H P Q) Q (echo H R S) S).map m).eval x≠0) :
    probe m x v (offset P Q R S)=0 := by
  let a := fun u z => port m x 2 (part H u z)
  let w := port m x 2 (pulse P Q) / port m x 2 Q ^ 2
  let t := port m x 3 (pulse R S) / port m x 3 S ^ 2
  have hw₁ : port m x 2 (pulse P Q) = port m x 2 Q ^ 2 * w :=
    (mul_div_cancel₀ _ (pow_ne_zero 2 hn)).symm
  have hw₂ : port m x 3 (pulse R S) = port m x 3 S ^ 2 * t :=
    (mul_div_cancel₀ _ (pow_ne_zero 2 hn')).symm
  obtain ⟨he,hy⟩ := port_law m x v w 2 h hw hQ hn hp hw₁
  obtain ⟨he',hy'⟩ := port_law m x v t 3 h' hw hS hn' hp' hw₂
  have hg' : port m x 2 (echo H P Q)*port m x 3 S^2 +
      port m x 3 (echo H R S)*port m x 2 Q^2 ≠ 0 := by
    simpa only [twin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      eval_add,eval_mul,eval_pow,port_val] using hg
  rw [hy,hy'] at hg'
  have hwt : w=t := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hg'
    rw [mul_zero]
    linear_combination (2 * port m x 2 Q^2 * port m x 3 S^2) * he -
        (2 * port m x 2 Q^2 * port m x 3 S^2) * he'
  rw [← hwt] at hw₂
  rw [port_step _ _ _ 2 (.inl rfl) hQ hp] at hw₁
  rw [port_step _ _ _ 3 (.inr rfl) hS hp'] at hw₂
  rw [sq,mul_assoc] at hw₁ hw₂
  have g₁ := mul_left_cancel₀ hn hw₁
  have g₂ := mul_left_cancel₀ hn' hw₂
  have mul (a b : TK) : (a*b).snd = a.fst*b.snd+a.snd*b.fst := rfl
  unfold offset
  rw [map_sub,map_mul,map_mul,sub_eq_zero]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul,fst_mul,normal,normal,normal,normal]
    simp only [←port_val,hp,hp'];ring
  rw [mul,mul,normal,normal,normal,normal]
  simp only [←port_val,hp,hp']
  linear_combination (port m x 3 S)*g₁ - (port m x 2 Q)*g₂

end
section
variable {F G L : (Form k)[X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
section
theorem probe_leaf (m : Form k →+* K) (x v : K)
    (hL : L ∣ F) (hr : (L.map m).eval x=0) (hs : (F.map m).derivative.eval x ≠ 0)
    (hp : probe m x v F=0) : probe m x v L = 0 := by
  obtain ⟨U,rfl⟩ := hL
  have hU : (U.map m).eval x≠0 := by
    intro hu;apply hs
    rw [Polynomial.map_mul,derivative_mul,eval_add,eval_mul,eval_mul,hr,hu,mul_zero,zero_mul,zero_add]
  have h₀ : (probe m x v L).fst=0 := by rw [normal,hr]
  have mul (a b : TK) : (a*b).snd = a.fst*b.snd+a.snd*b.fst := rfl
  rw [map_mul] at hp
  have hh := congrArg TrivSqZeroExt.snd hp
  rw [mul,h₀,zero_mul,zero_add,normal,snd_zero] at hh
  exact TrivSqZeroExt.ext h₀ ((mul_eq_zero.mp hh).resolve_right hU)

theorem wind_linear (m : Form k →+* K) (x v : K)
    (ha : m A = m B * x) (hp : probe m x v (C B*«X»-C A) = 0) :
    m (wind A B) = (m B)^3*v := by
  have hC (a : Form k) : probe m x v (C a)=move m x a := by simp [probe]
  have hX : probe m x v «X» = ⟨x,v⟩ := by simp [probe]
  rw [map_sub,map_mul,hC,hX,hC,sub_eq_zero] at hp
  have ht : m B*v+(m (pderiv 0 B)+x*m (pderiv 1 B))*x =
      m (pderiv 0 A)+x*m (pderiv 1 A) := congrArg TrivSqZeroExt.snd hp
  simp only [wind,map_add,map_mul,map_sub,ha]
  linear_combination -(m B)^2 * ht

theorem wind_port (m : Form k →+* K) (hi : Function.Injective m) (x v : K) (i : Fin 4)
    (hP : degreeOf 2 P≤3) (hQ : degreeOf 2 Q=0)
    (hp : port m x i P = port m x i Q * v)
    (ha : m A = m B * x) (hw : m (wind A B) = (m B)^3*v) :
    wind A B * loom i 0 Q =
       ∑ j ∈ Finset.range 4, (pack i P).coeff j * A^j * B^(3-j) := by
  have hd : ((pack i P).map m).natDegree < 4 := by
    rw [generic_curve]
    exact lt_of_le_of_lt ((curve_width ..).trans hP) Dp
  rw [port_val,port_free _ _ _ hQ] at hp
  conv_lhs at hp => rw [Polynomial.as_sum_range_C_mul_X_pow' _ hd]
  change (evalRingHom x) _ = _ at hp
  rw [map_sum] at hp
  have hé (W : K[X]) : evalRingHom x W = W.eval x := rfl
  simp only [hé] at hp
  simp only [eval_mul,eval_C,eval_pow,eval_X,coeff_map] at hp
  apply hi
  simp only [map_mul,hw,map_sum,map_pow,ha]
  rw [show m B ^ 3 * v * m (loom i 0 Q) = m B ^ 3 * (m (loom i 0 Q)*v) by ring,
    ← hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he : j+(3-j)=3 := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [mul_pow,show m ( (pack i P).coeff j) * (m B ^ j * x ^ j) * m B ^ (3-j) =
    m B ^ j*m B ^ (3-j)*(m ((pack i P).coeff j)*x ^ j) by ring,←pow_add,he]

end
section
theorem divide_simple {f g : K[X]} (hf : f.eval x=0) (hg : g.eval x ≠ 0)
    (hd : f ∣ («X» - C x)*g) : f.derivative.eval x ≠ 0 := by
  intro hn
  obtain ⟨T,he⟩ := hd
  have hu := congrArg (fun W : K[X] => W.derivative.eval x) he
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,eval_add,eval_sub,
    eval_mul,eval_X,eval_C,eval_zero,eval_one,hf,hn,sub_self,zero_mul,add_zero,
    sub_zero,one_mul] at hu
  exact hg hu

theorem wind_both [CharP K 2130706433]
    (h : FormalFlow P Q H) (h' : FormalFlow R S H)
    (hw : MvPolynomial.weightedTotalDegree Fin.val H ≤ 7)
    (hP : degreeOf 2 P≤3) (hR : degreeOf 2 R≤3)
    (hQ : degreeOf 2 Q=0) (hS : degreeOf 2 S=0) (hq : Q≠0) (hs : S≠0)
    (m : Form k →+* K) (hi : Function.Injective m)
    (hc : Carrier (offset P Q R S) (twin (echo H P Q) Q (echo H R S) S) L)
    (hn : (offset P Q R S).map m ≠ 0)
    (hf : ((offset P Q R S).map m).eval x=0)
    (hg : ((twin (echo H P Q) Q (echo H R S) S).map m).eval x≠0)
    (hd : ((offset P Q R S).map m).derivative.eval x≠0) :
    let A := (pair L).1
    let B := (pair L).2
    wind A B * loom 2 0 Q =
       (∑ j ∈ Finset.range 4, (pack 2 P).coeff j * A^j * B^(3-j)) ∧
    wind A B * loom 3 0 S =
       ∑ j ∈ Finset.range 4, (pack 3 R).coeff j * A^j * B^(3-j) := by
  have h₂ := port_ne m hi x 2 (.inl rfl) hq hQ
  have h₃ := port_ne m hi x 3 (.inr rfl) hs hS
  let v := port m x 2 P / port m x 2 Q
  have hp : port m x 2 P=port m x 2 Q * v := (mul_div_cancel₀ _ h₂).symm
  have hr : port m x 3 R=port m x 3 S * v := by
    have hh : port m x 2 P * port m x 3 S=port m x 3 R * port m x 2 Q := by
      simpa only [offset, Polynomial.map_sub, Polynomial.map_mul, eval_sub, eval_mul,sub_eq_zero,port_val] using hf
    rw [hp] at hh
    apply mul_left_cancel₀ h₂
    linear_combination -hh
  have hp₀ := port_equal m x v h h' hw hQ hS h₂ h₃ hp hr hg
  have hL := probe_leaf m x v hc.sliced (hc.test m x hn hf hg) hd hp₀
  have hl : L = C (pair L).2*«X»-C (pair L).1 := by
    simp only [pair,map_neg,sub_neg_eq_add]
    exact eq_X_add_C_of_natDegree_le_one hc.linear.le
  rw [hl] at hL
  have ha := (hc.screen m x hn hf hg).2
  have hh := wind_linear m x v ha hL
  exact ⟨wind_port m hi x v 2 hP hQ hp ha hh,wind_port m hi x v 3 hR hS hr ha hh⟩

theorem loom_avoid (D : Form k) (i j : Fin 4) (h₁ : j≠0) (h₂ : j≠1) (h₃ : j≠i) :
    degreeOf j (loom i 0 D)=0 := by
  have he : (evalRingHom 0).comp (pack i)=loom i 0 (k:=k) := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [pack,loom]
    intro a;fin_cases a <;> simp [pack,loom]
  have e : loom i 0 D=(pack i D).coeff 0 := by
    rw [←he]
    change (pack i D).eval 0=_
    exact (coeff_zero_eq_eval_zero _).symm
  rw [e]
  apply Nat.eq_zero_of_le_zero
  simpa [h₂,h₃] using (Across.packaged i j h₁ (F:=D) le_rfl le_rfl 0)

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option Elab.async false
set_option linter.all false
open Polynomial
section
variable {K : Type} [Field K]
local notation "R₁" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
variable {x : RatFunc K} {A B H : K[X]}
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000
theorem away (hx : ¬IsAlgebraic K x) (hn : A≠0) :
    (A.map cc).eval x≠0 := by
  rw [eval_map,←RatFunc.algebraMap_eq_C,←aeval_def]
  exact fun he => hx ⟨A,hn,he⟩

theorem separate {l : RatFunc K} (hl : ¬IsAlgebraic K l) {a b : K} (h : cc a*l=cc b) :
    a=0 ∧ b=0 := by
  by_cases ha : a=0
  · rw [ha,map_zero,zero_mul] at h
    exact ⟨ha,(cc).injective (h.symm.trans (map_zero _).symm)⟩
  have he : l = cc (b/a) := by
    rw [map_div₀,eq_div_iff ((map_ne_zero_iff _ (cc).injective).mpr ha),mul_comm,h]
  exact (hl (by rw [he,←RatFunc.algebraMap_eq_C]; exact isAlgebraic_algebraMap _)).elim

theorem moving_prime [IsAlgClosed K] {l : RatFunc K} (hl : ¬IsAlgebraic K l)
    (hab : IsRelPrime A B) (hh : H≠0) :
    IsCoprime (A.map cc*C l-B.map cc) (H.map cc) := by
  apply IsRelPrime.isCoprime
  intro U hu hv
  obtain ⟨T,hT⟩ := hv
  obtain ⟨D,z,hd,hz,he⟩ := divide_constant cc hh hT.symm
  by_cases hn : D.natDegree=0
  · rw [he,eq_C_of_natDegree_eq_zero hn,map_C,←map_mul]
    apply isUnit_C.mpr
    have hdn := C_ne_zero.mp (show C (D.coeff 0)≠0 by rw [←eq_C_of_natDegree_eq_zero hn];exact hd)
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero ((map_ne_zero_iff _ (cc).injective).mpr hdn) hz)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root D (degree_ne_of_natDegree_ne hn)
  obtain ⟨Q,hQ⟩ := hu
  have hv' := congrArg (eval (cc t)) hQ
  rw [he,eval_sub,eval_mul,eval_map_apply,eval_C,eval_map_apply,
    eval_mul,eval_mul,eval_map_apply,ht.eq_zero,map_zero,zero_mul,zero_mul] at hv'
  obtain ⟨ha,hb⟩ := separate hl (sub_eq_zero.mp hv')
  exact (not_isUnit_X_sub_C t (hab (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr hb))).elim

theorem moving_line [IsAlgClosed K] {l : RatFunc K} (hl : ¬IsAlgebraic K l) (hx : ¬IsAlgebraic K x)
    (ha : A≠0) (hh : H≠0)
    (hd : A.map cc*C l-B.map cc ∣ («X»-C x)*H.map cc)
    (he : (A.map cc*C l-B.map cc).eval x=0) :
    ∃ U V : K[X], U.natDegree≤1 ∧ V.natDegree≤1 ∧
      (U.map cc).eval x≠0 ∧ l*(U.map cc).eval x=(V.map cc).eval x := by
  classical
  obtain ⟨U,V,hU,hV,hr⟩ := extract_gcd A B
  let D := gcd A B
  change A=D*U at hU
  change B=D*V at hV
  have hne : D*U≠0 := hU ▸ ha
  have hz : A.map cc*C l-B.map cc=D.map cc*(U.map cc*C l-V.map cc) := by
    rw [hU,hV,Polynomial.map_mul,Polynomial.map_mul];ring
  rw [hz] at hd he
  rw [eval_mul] at he
  have h₁ := (mul_eq_zero.mp he).resolve_left (away hx (left_ne_zero_of_mul hne))
  rw [eval_sub,eval_mul,eval_C,mul_comm] at h₁
  have h₂ := (moving_prime hl (gcd_isUnit_iff_isRelPrime.mp hr) hh).dvd_of_dvd_mul_right
    (dvd_trans (dvd_mul_left ..) hd)
  have hw := natDegree_le_of_dvd h₂ (X_sub_C_ne_zero _)
  rw [natDegree_X_sub_C] at hw
  have hzero (n : ℕ) (hn : 1<n) : U.coeff n=0 ∧ V.coeff n=0 := by
    have hv := coeff_eq_zero_of_natDegree_lt (hw.trans_lt hn)
    rw [coeff_sub,coeff_mul_C,coeff_map,coeff_map] at hv
    exact separate hl (sub_eq_zero.mp hv)
  exact ⟨U,V,natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => (hzero n hn).1),
    natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => (hzero n hn).2),
    away hx (right_ne_zero_of_mul hne),sub_eq_zero.mp h₁⟩

end
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 13000
theorem crossing_dvd {R : Type} [CommRing R] {a b c r V W U T x : R}
    (h₁ : U^2=a*V^2+b*V+c) (h₂ : T^2=a*W^2+b*W+c) (hr : r^2=a)
    (hf : V-W ∣ x*(U+T)) :
    (2*a*V+b+2*r*U)-(2*a*W+b+2*r*T) ∣ x*(8*a*(2*a*W+b+2*r*T)*T) := by
  let P := 2*a*V+b+2*r*U
  let Q := 2*a*V+b-2*r*U
  let S := 2*a*W+b+2*r*T
  have hd : (P-S)*(S-Q)=4*a*S*(V-W) := by
    unfold P S Q
    linear_combination 4*a*h₁-4*a*h₂+4*(U^2-T^2)*hr
  have he : (P-S)*(S+Q)=4*r*S*(U-T) := by
    unfold P S Q
    linear_combination -4*a*h₁+4*a*h₂-4*(U^2-T^2)*hr
  obtain ⟨q,hq⟩ := hf
  change P-S∣x*(8*a*S*T)
  refine ⟨(S-Q)*q-x*r*(S+Q),?_⟩
  linear_combination -q*hd+x*r*he+4*a*S*hq+4*x*S*(U-T)*hr

theorem norm_identity {R : Type} [CommRing R] {a b c r V U : R}
    (h : U^2=a*V^2+b*V+c) (hr : r^2=a) :
    (2*a*V+b+2*r*U)*(2*a*V+b-2*r*U)=b^2-4*a*c := by
  linear_combination -4*a*h-4*U^2*hr

variable {K : Type} [Field K] [CharP K 2130706433] [IsAlgClosed K]
local notation "R₁" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "ι" => (mapRingHom cc)
variable {V U : Polynomial (RatFunc K)} {W T a b c r : K[X]} {x : RatFunc K}

theorem cross_line (ha : a≠0) (hd : b^2-4*a*c≠0) (hr : r^2=a)
    (h₁ : U^2=ι a*V^2+ι b*V+ι c) (h₂ : T^2=a*W^2+b*W+c)
    (hf : V-ι W∣(«X»-C x)*(U+ι T)) (he : (V-ι W).eval x=0)
    (hg : (U+ι T).eval x≠0) (hx : ¬IsAlgebraic K x)
    {l : R₁} {A : K[X]} (hl : ¬IsAlgebraic K l) (hA : A≠0)
    (hP : 2*ι a*V+ι b+2*ι r*U=ι A*C l) :
    ∃ E F : K[X], E.natDegree≤1 ∧ F.natDegree≤1 ∧
      (ι E).eval x≠0 ∧ l*(ι E).eval x=(ι F).eval x := by
  have hr' : ι r^2=ι a := by rw [←map_pow,hr]
  have h₂' : (ι T)^2=ι a*(ι W)^2+ι b*ι W+ι c := by
    simpa only [map_add,map_mul,map_pow] using congrArg ι h₂
  have he' := sub_eq_zero.mp (by rw [←eval_sub,he] : V.eval x-(ι W).eval x=0)
  have hu : U.eval x=(ι T).eval x := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hg
    rw [eval_add,mul_zero,add_mul,sub_eq_add_neg]
    have h₃ := congrArg (eval x) h₁
    have h₄ := congrArg (eval x) h₂'
    simp only [eval_mul,eval_add,eval_pow,he'] at h₃ h₄
    linear_combination h₃-h₄
  have ht : T≠0 := by
    intro hz;apply hg
    rw [eval_add,hu,hz,map_zero,eval_zero,add_zero]
  have hn := left_ne_zero_of_mul (show (2*a*W+b+2*r*T)*(2*a*W+b-2*r*T)≠0 by
    rw [norm_identity h₂ hr];exact hd)
  have h8 : (8:K[X])≠0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K[X] 2130706433 8).mp Dp)
  apply moving_line (B:=2*a*W+b+2*r*T) hl hx hA
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h8 ha) hn) ht)
  · change ι A*C l-ι _∣_ * ι _
    rw [←hP]
    simp only [map_add,map_mul,map_ofNat]
    exact crossing_dvd h₁ h₂' hr' hf
  · change (ι A*C l-ι _).eval x=0
    rw [←hP]
    simp only [map_mul,map_add,map_ofNat,eval_sub,eval_add,eval_mul,hu,he',sub_self]

end
section
variable {K : Type} [Field K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "ι" => (mapRingHom cc)
variable {V U : Polynomial (RatFunc K)} {W T a b c r : K[X]} {x : RatFunc K}
set_option maxHeartbeats 1350000
set_option maxRecDepth 13000
theorem fixed_at (hx : ¬IsAlgebraic K x) (hz : V.eval x=(ι W).eval x)
    (hc : ∃ D : K[X], V=ι D) : V=ι W := by
  obtain ⟨D,rfl⟩ := hc
  by_contra he
  apply away hx (show D-W≠0 from sub_ne_zero.mpr (fun h => he (congrArg ι h)))
  change (ι (D-W)).eval x=0
  rw [map_sub,eval_sub,hz,sub_self]

theorem no_parallel {d : K[X]} (hd : d≠0) (hx : ¬IsAlgebraic K x)
    (he : V.eval x=(ι W).eval x) (hn : V≠ι W)
    (h : Linked (V^2) (ι d) → Linked (W^2) d) : ¬Linked (V^2) (ι d) := by
  intro hp
  obtain ⟨α,hα⟩ := hp.scale ((map_ne_zero_iff ι (map_injective cc (cc).injective)).mpr hd)
  obtain ⟨β,hβ⟩ := (h hp).scale hd
  have hw : (ι W)^2=C (cc β)*ι d := by rw [←map_pow,hβ,map_mul,show ι (C β)=C (cc β) from map_C ..]
  have h₁ : α=cc β := by
    apply mul_right_cancel₀ (away hx hd)
    have hα' := congrArg (eval x) hα
    have hβ' := congrArg (eval x) hw
    simp only [eval_pow,he,eval_mul,eval_C] at hα' hβ'
    exact hα'.symm.trans hβ'
  rw [h₁,←hw] at hα
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hα with hz|hz
  · exact hn hz
  exact hn (fixed_at hx he ⟨-W,by rw [map_neg,hz]⟩)

variable [CharP K 2130706433] [IsAlgClosed K]

theorem hyperbola (ha : a≠0) (hd : b^2-4*a*c≠0) (hr : r^2=a)
    (h₁ : U^2=ι a*V^2+ι b*V+ι c) (h₂ : T^2=a*W^2+b*W+c)
    (hf : V-ι W∣(«X»-C x)*(U+ι T)) (he : (V-ι W).eval x=0)
    (hg : (U+ι T).eval x≠0) (hx : ¬IsAlgebraic K x) (hn : V≠ι W)
    (hpar : Linked ((2*ι a*V+ι b)^2) (ι (b^2-4*a*c)) →
            Linked ((2*a*W+b)^2) (b^2-4*a*c)) :
    ∃ (A B E F : K[X]) (l : RatFunc K),
      ¬Linked A B ∧ ¬IsAlgebraic K l ∧
      4*ι a*V+2*ι b=ι A*C l+ι B*C l⁻¹ ∧ E.natDegree≤1 ∧ F.natDegree≤1 ∧
      (ι E).eval x≠0 ∧ l*(ι E).eval x=(ι F).eval x := by
  letI : CharP (RatFunc K) 2130706433 := charP_of_injective_ringHom (cc).injective _
  have hnorm := norm_identity h₁ (show (ι r)^2=ι a by rw [←map_pow,hr])
  have hnorm' : (2*ι a*V+ι b+2*ι r*U)*(2*ι a*V+ι b-2*ι r*U) =
      ι (b^2-4*a*c) := by
    rw [hnorm,map_sub,map_mul,map_mul,map_pow,map_ofNat]
  obtain ⟨A,B,l,hA,hB,hl,hAB,hP,hQ⟩ := fixed_factors cc hd hnorm'
  have hsum : 4*ι a*V+2*ι b=ι A*C l+ι B*C l⁻¹ := by
    change _=A.map cc*C l+B.map cc*C l⁻¹
    rw [←hP,←hQ];ring
  have ha' : ι a≠0 := (map_ne_zero_iff ι (map_injective cc (cc).injective)).mpr ha
  have ne (P : Polynomial (RatFunc K)) (hh : P=ι (2*a*W+b)) (hh' : P=2*ι a*V+ι b) : False := by
    apply hn
    apply mul_left_cancel₀ (mul_ne_zero two_poly ha')
    apply add_right_cancel (b:=ι b)
    rw [←hh',hh,map_add,map_mul,map_mul,map_ofNat]
  have hev := sub_eq_zero.mp (show V.eval x-(ι W).eval x=0 by rw [←eval_sub,he])
  have ht : (2*ι a*V+ι b).eval x=(ι (2*a*W+b)).eval x := by
    simp only [map_add,map_mul,map_ofNat,eval_add,eval_mul,hev]
  have hne : 2*ι a*V+ι b≠ι (2*a*W+b) := fun e => ne _ e rfl
  have hl' : ¬IsAlgebraic K l := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨u,hu⟩
    apply hne
    apply fixed_at hx ht
    refine ⟨C (2:K)⁻¹*(A*C u+B*C u⁻¹),?_⟩
    change l=cc u at hu
    rw [hu,←map_inv₀] at hsum
    apply mul_left_cancel₀ (two_poly (K:=RatFunc K))
    rw [map_mul,map_add,map_mul,map_mul]
    have hm (z : K) : ι (C z)=C (cc z) := map_C ..
    have hz : 2*C (cc (2:K)⁻¹)=1 := by
      rw [map_inv₀,map_ofNat,←map_ofNat (C : RatFunc K →+* _) 2,←map_mul,
        mul_inv_cancel₀ two_ne,map_one]
    rw [hm,hm,hm,←mul_assoc,hz,one_mul]
    linear_combination hsum
  obtain ⟨E,F,hE,hF,hE',he'⟩ := cross_line ha hd hr h₁ h₂ hf he hg hx hl' hA hP
  refine ⟨A,B,E,F,l,?_,hl',hsum,hE,hF,hE',he'⟩
  intro hp
  apply no_parallel hd hx ht hne hpar
  have hs := linked_square hp hA hB cc l l⁻¹
  rw [hAB,←show 4*ι a*V+2*ι b=A.map cc*C l+B.map cc*C l⁻¹ from hsum,
    show 4*ι a*V+2*ι b=2*(2*ι a*V+ι b) by ring,mul_pow,←map_ofNat (C : RatFunc K →+* _) 2,←map_pow] at hs
  exact (linked_scale (pow_ne_zero 2 two_ne)).mp hs

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
section
open MvPolynomial
variable {k : Type} [Field k]
def Vanish (a b c d : k) (P : MvPolynomial (Fin 2) k) : Prop :=
  ∃ u v w r : k, P = C u + C v*«X» 0 + C w*«X» 1 + C r*(«X» 0*«X» 1) ∧
    u*a*c + v*b*c + w*a*d + r*b*d = 0

def polarEval (a b c d : k) (P : MvPolynomial (Fin 2) k) :=
  (a-b)*(c-d)*eval ![0,0] P + b*(c-d)*eval ![1,0] P +
    (a-b)*d*eval ![0,1] P + b*d*eval ![1,1] P

end
section
set_option Elab.async false
section
open Polynomial LocalRow
open MvPolynomial (pderiv degreeOf)
variable {k K : Type} [Field k] [Field K]
variable {m : Form k →+* K} {j : Fin 4} {d : K →+ K}
local notation "src" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "con" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
theorem eval_row (m : Form k →+* K) (j : Fin 4) (F : Form k) :
    (row m j F).eval (m (src j)) = m F := by
  suffices (evalRingHom (m (src j))).comp (row m j) = m from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a; simp [row]
  · intro i; by_cases h : i=j <;> simp [row,h]

theorem act_at (h : Sense m j d) (P : K[X]) (z : K) :
    d (P.eval z) = (act d P).eval z + d z * P.derivative.eval z := by
  have ax : act d «X» = 0 := by
    ext n
    by_cases hn : 1=n <;> simp [act_coeff,coeff_X,hn,h.one]
  induction P using Polynomial.induction_on with
  | C a => simp [act_C]
  | add p q hp hq =>
    simp only [map_add,eval_add,hp,hq]
    ring
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,eval_mul,eval_X,h.prod,h.act_mul (C a * «X» ^ n) «X»,ax,
      derivative_mul,derivative_X,ih]
    simp only [mul_zero,add_zero,eval_add,eval_mul,eval_X,eval_one]
    ring

private theorem act_deriv (P : K[X]) (hp : act d P=0) : act d P.derivative=0 := by
  ext n
  have he := congrArg (fun Q:K[X] => Q.coeff (n+1)) hp
  rw [act_coeff, coeff_derivative, ← Nat.cast_add_one]
  change d (P.coeff (n+1) * ((n+1:ℕ):K)) = _
  rw [← nsmul_eq_mul',map_nsmul]
  change d (P.coeff (n+1)) = (0:K[X]).coeff (n+1) at he
  rw [he,coeff_zero,smul_zero,coeff_zero]

/-- A constant-coefficient polynomial of degree below the characteristic
cannot vanish at a coordinate with derivative one. -/
theorem constant_test [CharP K 2130706433] (h : Sense m j d) (P : K[X])
    (hp : act d P = 0) (hw : P.natDegree ≤ 359)
    (hx : P.eval (m (src j)) = 0) : P = 0 := by
  suffices ∀ n : ℕ, ∀ Q : K[X], Q.natDegree ≤ n → n ≤ 359 → act d Q=0 →
      Q.eval (m (src j))=0 → Q=0 from this _ P le_rfl hw hp hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hq hn hd h₀
    by_cases ht : Q.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero ht] at h₀ ⊢
      rw [eval_C] at h₀
      rw [h₀,map_zero]
    have hz := act_at h Q (m (src j))
    rw [h₀,map_zero,hd,eval_zero,zero_add,h.apply,MvPolynomial.pderiv_X_self,map_one,one_mul] at hz
    have hl := (natDegree_derivative_lt ht).trans_le hq
    have he := ih _ hl Q.derivative le_rfl (hl.le.trans hn) (act_deriv Q hd) hz.symm
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero ht
    have ha : ((i+1:ℕ):K) ≠ 0 := by
      intro ha
      have hle := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K 2130706433 _).mp ha)
      omega
    have hv := congrArg (fun R : K[X] => R.coeff i) he
    simp only [coeff_derivative,coeff_zero] at hv
    have hlead : Q.leadingCoeff=0 := by
      rw [leadingCoeff,hi]
      exact (mul_eq_zero.mp hv).resolve_right (by simpa using ha)
    exact leadingCoeff_eq_zero.mp hlead

/-- Propagate a four-term identity along a coordinate at which all
multipliers are constant. -/
theorem pin_four [CharP K 2130706433] (h : Sense m j d)
    {a b c e : K} (ha : d a=0) (hb : d b=0) (hc : d c=0) (he : d e=0)
    {A B C₁ D : Form k} (hA : degreeOf j A ≤ 359) (hB : degreeOf j B ≤ 359)
    (hC : degreeOf j C₁ ≤ 359) (hD : degreeOf j D ≤ 359)
    (hz : a*m A+b*m B=c*m C₁+e*m D) (s : k) :
    a*m (pin j s A)+b*m (pin j s B)=c*m (pin j s C₁)+e*m (pin j s D) := by
  let q (r : K) (P : Form k) := C r * row m j P
  have qd (r : K) (P : Form k) (hr : d r=0) : act d (q r P)=0 := by
    change act d (C r * row m j P) = 0
    rw [h.act_mul,act_C,hr,h.act_self]
    simp
  have qw (r : K) (P : Form k) (hp : degreeOf j P ≤ 359) : (q r P).natDegree ≤ 359 :=
    (natDegree_C_mul_le ..).trans ((row_width m j P).trans hp)
  have hv := constant_test h (q a A + q b B - (q c C₁ + q e D))
    (by rw [map_sub,map_add,map_add,qd _ _ ha,qd _ _ hb,qd _ _ hc,qd _ _ he];simp)
    ((natDegree_sub_le ..).trans (max_le
      ((natDegree_add_le ..).trans (max_le (qw _ _ hA) (qw _ _ hB)))
      ((natDegree_add_le ..).trans (max_le (qw _ _ hC) (qw _ _ hD)))))
    (by simp only [q,eval_sub,eval_add,eval_mul,eval_C,eval_row,hz,sub_self])
  have hw := congrArg (fun f : K[X] => f.eval (m (con s))) (sub_eq_zero.mp hv)
  simpa only [q,eval_add,eval_mul,eval_C,pin_row] using hw

end
section
set_option autoImplicit false
section
open Polynomial LocalRow
section
open MvPolynomial (pderiv degreeOf)
variable {k K : Type} [Field k] [Field K]
variable {m : Form k →+* K} {j i : Fin 4} {d : K →+ K}
local notation "con" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
theorem avoid [Infinite k] (ρ : k →+* K) (P : K[X]) (hne : P ≠ 0) :
    ∃ z : k, P.eval (ρ z) ≠ 0 := by
  by_contra! h
  apply hne
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective ρ.injective).mono ?_
  rintro _ ⟨x,rfl⟩
  exact (h x).trans eval_zero.symm

structure Spots (P Q : k[X]) (s t : k) : Prop where
  left : P.eval s ≠ 0
  right : P.eval t ≠ 0
  det : P.eval s * Q.eval t ≠ Q.eval s * P.eval t

private theorem spots [Infinite k] {P Q : k[X]} (hp : BasisPair P Q) (hq : Q≠0)
    (ρ : k →+* K) {R : K[X]} (hne : R ≠ 0) :
    ∃ s t : k, Spots P Q s t ∧ R.eval (ρ s) ≠ 0 := by
  have hmap : P.map ρ ≠ 0 :=
    fun h => hp.1 (Polynomial.map_injective ρ ρ.injective (h.trans (Polynomial.map_zero ρ).symm))
  obtain ⟨s,hs⟩ := avoid ρ _ (mul_ne_zero hmap hne)
  rw [eval_mul,eval_map,eval₂_at_apply] at hs
  obtain ⟨hs',hr⟩ := mul_ne_zero_iff.mp hs
  have hs₀ : P.eval s ≠ 0 := fun h => hs' (by rw [h,map_zero])
  obtain ⟨_,w,_,_,hw,hv⟩ := hp.2.2.2.resolve_left hq
  have hd : C (P.eval s)*Q-C (Q.eval s)*P ≠ 0 := by
    intro h
    have hh := congrArg (fun R : k[X] => R.eval w) h
    simp only [eval_sub,eval_mul,eval_C,hw,hv,mul_one,mul_zero,sub_zero,eval_zero] at hh
    exact hs₀ hh
  obtain ⟨t,ht⟩ := avoid (RingHom.id k) _ (mul_ne_zero hp.1 hd)
  simp only [RingHom.id_apply,eval_mul,eval_sub,eval_C,mul_ne_zero_iff,sub_ne_zero] at ht
  exact ⟨s,t,⟨hs₀,ht.1,ht.2⟩,hr⟩

private theorem rate_const (h : Sense m j d) {a b c : K} (hb : b≠0)
    (ha : d a = c*a) (hc : d b = c*b) : d (a/b) = 0 := by
  have hz := h.prod (a/b) b
  rw [div_mul_cancel₀ a hb,ha,hc,mul_left_comm _ c,div_mul_cancel₀ a hb] at hz
  have he : d (a/b) * b = 0 := by linear_combination -hz
  exact (mul_eq_zero.mp he).resolve_right hb

private theorem rate_at (h : Sense m j d) {R : K[X]} {c : K}
    (hr : act d R = C c * R) (x : k) : d (R.eval (m (con x))) = c * R.eval (m (con x)) := by
  rw [act_at h,hr,eval_mul,eval_C,h.apply,MvPolynomial.pderiv_C,map_zero,zero_mul,add_zero]

theorem one_ne {U : K[X]} (hu : U.natDegree=1) : U.coeff 1 ≠ 0 := by
  have hn : U≠0 := by intro e;rw [e,natDegree_zero] at hu;omega
  rw [←hu]
  exact leadingCoeff_ne_zero.mpr hn

def ratio (U : K[X]) : K := U.coeff 0 / U.coeff 1

def Still (m : Form k →+* K) (v : K) : Prop :=
  ∀ j : Fin 4, j≠0 → ∀ d : K →+ K, Sense m j d → d v = 0

theorem axis [Infinite k] [CharP K 2130706433]
    {A B : Form k} {U : K[X]} (hu : U.natDegree=1)
    (pos : Positive m i A B U) (j₀ : j≠0) (j₁ : j≠1) (ji : j≠i) (hd : Sense m j d)
    (ha : degreeOf j A ≤ 359) (hb : degreeOf j B ≤ 359)
    {P Q : k[X]} (hp : BasisPair P Q) (hq : Q≠0) :
    ∃ (s t : k) (v : K), Spots P Q s t ∧ Still m v ∧
      ∀ x : k,
        m (pin j x (pin i t A)) + ratio U * m (pin j x (pin i t B)) =
        v * (m (pin j x (pin i s A)) + ratio U * m (pin j x (pin i s B))) := by
  let R := lift_line U (row m i A) (row m i B)
  let ρ : k →+* K := m.comp con
  obtain ⟨s,t,hst,hs⟩ := spots hp hq ρ (show R ≠ 0 from pos.1)
  let v := R.eval (ρ t) / R.eval (ρ s)
  have hv : Still m v := by
    intro l hl d' hd'
    obtain ⟨c,hc⟩ := (pos.2 l hl d' hd').1
    exact rate_const hd' hs (rate_at hd' hc t) (rate_at hd' hc s)
  have hr : d (ratio U) = 0 := by
    obtain ⟨c,hc⟩ := (pos.2 j j₀ d hd).2 j₁
    have h (n : ℕ) : d (U.coeff n)=c*U.coeff n := by rw [←act_coeff,hc,coeff_C_mul]
    exact rate_const hd (one_ne hu) (h 0) (h 1)
  have he (x : k) : R.eval (ρ x) =
      U.coeff 1 * (m (pin i x A) + ratio U * m (pin i x B)) := by
    simp only [R,lift_line,ρ,RingHom.comp_apply,eval_add,eval_mul,eval_C,pin_row,ratio]
    rw [mul_add,←mul_assoc,mul_div_cancel₀ _ (one_ne hu)]
  have hbase : 1*m (pin i t A) + ratio U * m (pin i t B) =
      v*m (pin i s A) + (v*ratio U)*m (pin i s B) := by
    have h₀ : R.eval (ρ t) = v * R.eval (ρ s) := (div_mul_cancel₀ _ hs).symm
    rw [he,he] at h₀
    apply mul_left_cancel₀ (one_ne hu)
    linear_combination h₀
  have hx (x : k) (F : Form k) : degreeOf j (pin i x F) ≤ degreeOf j F := by
    simpa only [ite_eq_right ji] using pin_width i j x F
  refine ⟨s,t,v,hst,hv,fun x => ?_⟩
  have hdv := hv _ j₀ _ hd
  have heq := pin_four hd hd.one hr hdv (by rw [hd.prod,hdv,hr];ring : d (v * ratio U) = 0)
    ((hx t A).trans ha) ((hx t B).trans hb) ((hx s A).trans ha) ((hx s B).trans hb) hbase x
  simpa only [one_mul,mul_add,mul_assoc] using heq

end
section
open MvPolynomial (degreeOf)
variable {k K : Type} [Field k] [Field K]
variable {m : Form k →+* K}
local notation "con" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
private theorem swap_cell (x y : k) (F : Form k) :
    pin 2 x (pin 3 y F) = cell x y F := by
  suffices (pin 2 x).comp (pin 3 y) = (pin 3 y).comp (pin 2 x) from
    DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a; simp [pin]
  · intro i; fin_cases i <;> simp [pin]

def mix (m : Form k →+* K) (s t p q : k) (v w : K) (F : Form k) :=
  m (cell t q F) + (v * w) * m (cell s p F) -
    (v * m (cell s q F) + w * m (cell t p F))

def Shifted (m : Form k →+* K) (s t p q : k) (v w : K) (F : Form k) : Prop :=
  ∀ y : k, m (pin 1 y (cell t q F)) + (v*w)*m (pin 1 y (cell s p F)) =
    v*m (pin 1 y (cell s q F)) + w*m (pin 1 y (cell t p F))

private theorem shifted [CharP K 2130706433] {d : K →+ K} (hd : Sense m 1 d)
    {s t p q : k} {v w : K} (hv : Still m v) (hw : Still m w)
    {F : Form k} (hF : First.Sized 170 359 359 F)
    (he : mix m s t p q v w F = 0) : Shifted m s t p q v w F := by
  have heq := sub_eq_zero.mp he
  have hv₁ := hv 1 Dp d hd
  have hw₁ := hw 1 Dp d hd
  have hb (a b : k) : degreeOf 1 (cell a b F) ≤ 359 := by
    exact (pin_width 3 1 b (pin 2 a F)).trans
      ((pin_width 2 1 a F).trans (hF.1.trans Dp))
  have hw' := pin_four hd hd.one (show d (v*w)=0 by rw [hd.prod,hv₁,hw₁];ring)
    hv₁ hw₁ (hb t q) (hb s p) (hb s q) (hb t p) (by rw [one_mul];exact heq)
  intro y
  simpa only [one_mul] using hw' y

theorem cross [Infinite k] [CharP K 2130706433] (hm : Function.Injective m)
    (hfrac : ∀ b : K, ∃ p q : Form k, m q ≠ 0 ∧ b=m p/m q)
    {F D : Form k} (hF : First.Sized 170 359 359 F) (hD : First.Sized 170 359 359 D)
    {U V : K[X]} (hu : U.natDegree=1) (hv : V.natDegree=1) (hne : ratio U ≠ ratio V)
    (h₂ : Positive m 2 F D U) (h₃ : Positive m 3 F D V)
    {P Q R S : k[X]} (hp : BasisPair P Q) (hq : Q≠0) (hr : BasisPair R S) (hs : S≠0) :
    ∃ (s t p q : k) (v w : K), Spots P Q s t ∧ Spots R S p q ∧
      Shifted m s t p q v w F ∧ Shifted m s t p q v w D := by
  obtain ⟨d₁,h₁⟩ := sense_exists hm hfrac 1
  obtain ⟨d₂,hd₂⟩ := sense_exists hm hfrac 2
  obtain ⟨d₃,hd₃⟩ := sense_exists hm hfrac 3
  obtain ⟨s,t,v,hst,cv,hv'⟩ := axis hu h₂ (j:=3) Dp Dp
    Dp hd₃ hF.2.2 hD.2.2 hp hq
  obtain ⟨p,q,w,hpq,cw,hw'⟩ := axis hv h₃ (j:=2) Dp Dp
    Dp hd₂ hF.2.1 hD.2.1 hr hs
  have hA : mix m s t p q v w F + ratio U * mix m s t p q v w D = 0 := by
    unfold mix cell
    linear_combination hv' q - w * hv' p
  have hB : mix m s t p q v w F + ratio V * mix m s t p q v w D = 0 := by
    simp only [swap_cell] at hw'
    unfold mix
    linear_combination hw' t - v * hw' s
  have hd : mix m s t p q v w D = 0 := by
    apply (mul_eq_zero.mp (show (ratio U - ratio V) * mix m s t p q v w D = 0 by
      linear_combination hA - hB)).resolve_left (sub_ne_zero.mpr hne)
  rw [hd,mul_zero,add_zero] at hA
  exact ⟨s,t,p,q,v,w,hst,hpq,shifted h₁ cv cw hF hA,shifted h₁ cv cw hD hd⟩

end
section
variable {k K : Type} [Field k] [Field K]
variable {m : Form k →+* K} {v w : K} {s t p q : k}
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
def Square (s t p q : k) (a b c d : k[X]) (F : Form k) : Prop :=
  ∀ «Y» : k[X], a*c*First.sample t q «Y» F + b*d*First.sample s p «Y» F =
    b*c*First.sample s q «Y» F + a*d*First.sample t p «Y» F

private def liftXY (s t : k) : Form k →+* k[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![C «X»,«X»,C (C s), C (C t)]

private theorem liftXY_eval (s t : k) («Y» : k[X]) (F : Form k) :
    (liftXY s t F).eval «Y» = First.sample s t «Y» F := by
  suffices (evalRingHom «Y»).comp (liftXY s t) = First.sample s t «Y» from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a; simp [liftXY,First.sample]
  · intro j; fin_cases j <;> simp [liftXY,First.sample]

private theorem through_constants [Infinite k] {a b c d : k[X]} {F : Form k}
    (h : ∀ y : k, a*c*First.sample t q (C y) F + b*d*First.sample s p (C y) F =
      b*c*First.sample s q (C y) F + a*d*First.sample t p (C y) F) :
    Square s t p q a b c d F := by
  have hl : C (a*c)*liftXY t q F + C (b*d)*liftXY s p F =
      C (b*c)*liftXY s q F + C (a*d)*liftXY t p F := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (C_injective (R:=k))).mono ?_
    rintro _ ⟨z,rfl⟩
    simpa only [Set.mem_ofPred_eq,eval_add,eval_mul,eval_C,liftXY_eval] using h z
  intro «Y»
  simpa only [eval_add,eval_mul,eval_C,liftXY_eval] using
    congrArg (fun P : k[X][X] => P.eval «Y») hl

private theorem fixed (x : Fin 4 → k) (s t y : k) (F : Form k) :
    First.sample (x 2) (x 3) (C (x 1)) (pin 1 y (cell s t F)) = First.sample s t (C y) F := by
  suffices ((First.sample (x 2) (x 3) (C (x 1))).comp
      ((pin 1 y).comp ((pin 3 t).comp (pin 2 s)))) = First.sample s t (C y) from
    DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a; simp [pin,First.sample]
  · intro i; fin_cases i <;> simp [pin,First.sample]

theorem select [Infinite k] {a c : Form k} (ha : a≠0) (hc : c≠0) :
    ∃ x : Fin 4 → k, First.sample (x 2) (x 3) (C (x 1)) a ≠ 0 ∧
      First.sample (x 2) (x 3) (C (x 1)) c ≠ 0 := by
  have ex : ∃ x : Fin 4 → k, MvPolynomial.eval x (a*c) ≠ 0 := by
    by_contra! ht
    apply mul_ne_zero ha hc
    exact MvPolynomial.funext fun x => (ht x).trans (map_zero _).symm
  obtain ⟨x,hx⟩ := ex
  have hσ : (evalRingHom (x 0)).comp (First.sample (x 2) (x 3) (C (x 1))) =
      MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [First.sample]
    · intro i;fin_cases i <;> simp [First.sample]
  rw [←hσ,RingHom.comp_apply,map_mul] at hx
  refine ⟨x,mul_ne_zero_iff.mp ?_⟩
  exact fun h => hx (by rw [h,map_zero])

theorem clear_one [Infinite k] (hm : Function.Injective m)
    {a b c d : Form k} (ha : m a ≠ 0) (hc : m c ≠ 0)
    (hv : v=m b/m a) (hw : w=m d/m c)
    {F : Form k} (h : Shifted m s t p q v w F) (x : Fin 4 → k) :
    let σ := First.sample (x 2) (x 3) (C (x 1))
    Square s t p q (σ a) (σ b) (σ c) (σ d) F := by
  apply through_constants
  intro y
  have hh : a*c*pin 1 y (cell t q F) + b*d*pin 1 y (cell s p F) =
      b*c*pin 1 y (cell s q F) + a*d*pin 1 y (cell t p F) := by
    apply hm
    have he := h y
    rw [hv,hw] at he
    field_simp [ha,hc] at he
    simp only [map_add,map_mul]
    linear_combination he
  simpa only [map_add,map_mul,fixed] using
    congrArg (First.sample (x 2) (x 3) (C (x 1))) hh


end
end
section
open Polynomial
section
variable {k : Type} [Field k]
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
def Live (ξ : k) (a b : k[X]) := a.eval ξ ≠ 0 ∨ b.eval ξ ≠ 0

theorem strip_aux (ξ : k) (n : ℕ) (a b : k[X]) (ha : a≠0)
    (hd : a.natDegree≤n) :
    ∃ g x y : k[X], g≠0 ∧ a=g*x ∧ b=g*y ∧ Live ξ x y := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h : Live ξ a b
    · exact ⟨1,a,b,one_ne_zero,(one_mul _).symm,(one_mul _).symm,h⟩
    have ha₀ : a.eval ξ=0 := not_not.mp fun h₀ => h (Or.inl h₀)
    have hb₀ : b.eval ξ=0 := not_not.mp fun h₀ => h (Or.inr h₀)
    obtain ⟨p,rfl⟩ := (show «X»-C ξ ∣ a from dvd_iff_isRoot.mpr ha₀)
    obtain ⟨q,rfl⟩ := (show «X»-C ξ ∣ b from dvd_iff_isRoot.mpr hb₀)
    have hp := (mul_ne_zero_iff.mp ha).2
    rw [natDegree_mul (X_sub_C_ne_zero ξ) hp,natDegree_X_sub_C] at hd
    obtain ⟨g,x,y,hg,hx,hy,hl⟩ := ih p.natDegree (by omega) p q hp le_rfl
    exact ⟨(«X»-C ξ)*g,x,y,mul_ne_zero (X_sub_C_ne_zero _) hg,
      by rw [hx,mul_assoc],by rw [hy,mul_assoc],hl⟩

theorem cancel {s t p q : k} {F : Form k} {g h a b c d : k[X]}
    (hg : g≠0) (hh : h≠0) (he : Square s t p q (g*a) (g*b) (h*c) (h*d) F) :
    Square s t p q a b c d F := by
  intro «Y»
  apply mul_left_cancel₀ (mul_ne_zero hg hh)
  linear_combination he «Y»

/-- Remove both common factors in the exact equation before using any
finite-order congruence at the center. -/
theorem center (ξ : k) {s t p q : k} {a b c d : k[X]} (ha : a≠0) (hc : c≠0)
    {F D : Form k} (hf : Square s t p q a b c d F) (hd : Square s t p q a b c d D) :
    ∃ a b c d : k[X], Live ξ a b ∧ Live ξ c d ∧
      Square s t p q a b c d F ∧ Square s t p q a b c d D := by
  obtain ⟨g,a',b',hg,rfl,rfl,hl⟩ := strip_aux ξ _ a b ha le_rfl
  obtain ⟨h,c',d',hh,rfl,rfl,hl'⟩ := strip_aux ξ _ c d hc le_rfl
  exact ⟨a',b',c',d',hl,hl',cancel hg hh hf,cancel hg hh hd⟩

def resp (P : k[X]) (s t : k) (a b : k[X]) := a*C (P.eval t)-b*C (P.eval s)

theorem resp_live {s t ξ : k} {a b P Q : k[X]} (h : Spots P Q s t) (hl : Live ξ a b) :
    Live ξ (resp P s t a b) (resp Q s t a b) := by
  unfold Live resp
  simp only [eval_sub,eval_mul,eval_C]
  by_contra! hh
  have hdet := sub_ne_zero.mpr h.det
  rcases hl with ha|hb
  · exact mul_ne_zero ha hdet (by
      linear_combination P.eval s * hh.2 - Q.eval s * hh.1)
  · exact mul_ne_zero hb hdet (by
      linear_combination P.eval t * hh.2 - Q.eval t * hh.1)
end
section
variable {k : Type} [Field k] {P Q R S : k[X]} {F H : Form k} {ξ : k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
def polar (a b c d : k[X]) (H : Form k) («Y» : k[X]) :=
  (a-b)*(c-d)*First.sample 0 0 «Y» H + b*(c-d)*First.sample 1 0 «Y» H +
    (a-b)*d*First.sample 0 1 «Y» H + b*d*First.sample 1 1 «Y» H

def Meets (ξ : k) (a b c d : k[X]) (H : Form k) : Prop :=
  ∀ «Y» : k[X], («X»-C ξ)^132400 ∣ polar a b c d H «Y»

private theorem affine_eval (h : First.Sized 170 1 1 H) (z w : k) («Y» : k[X]) :
    First.sample z w «Y» H = polar 1 (C z) 1 (C w) H «Y» := by
  unfold polar
  rw [H.as_sum]
  simp only [map_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have h₁ := (MvPolynomial.monomial_le_degreeOf 2 he).trans h.2.1
  have h₂ := (MvPolynomial.monomial_le_degreeOf 3 he).trans h.2.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₁ with h₁|h₁ <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₂ with h₂|h₂ <;>
    simp [First.sample,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,h₁,h₂] <;>
    ring

private theorem polar_scale (a b c d : k[X]) (H : Form k) («Y» : k[X]) :
    a*c*polar 1 b 1 d H «Y» = polar a (a*b) c (c*d) H «Y» := by
  unfold polar
  ring

theorem tested (h : First.Sized 170 1 1 H)
    (hfi : BilinearAt ξ P Q R S F H)
    {z w : k} (hz : P.eval z≠0) (hw : R.eval w≠0) («Y» : k[X]) :
    («X»-C ξ)^132400 ∣ First.sample z w «Y» F -
      polar (C (P.eval z)) (C (Q.eval z)) (C (R.eval w)) (C (S.eval w)) H «Y» := by
  have hx := hfi z w «Y» hz hw
  rw [affine_eval h,map_mul,polar_scale,←map_mul,←map_mul,
    mul_div_cancel₀ _ hz,mul_div_cancel₀ _ hw] at hx
  exact hx

theorem polar_mix (a b c d x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : k[X]) (H : Form k) («Y» : k[X]) :
    polar (a*x₁-b*x₂) (a*y₁-b*y₂) (c*z₁-d*z₂) (c*w₁-d*w₂) H «Y» =
      a*c*polar x₁ y₁ z₁ w₁ H «Y» + b*d*polar x₂ y₂ z₂ w₂ H «Y» -
       (b*c*polar x₂ y₂ z₁ w₁ H «Y» + a*d*polar x₁ y₁ z₂ w₂ H «Y») := by
  unfold polar
  ring

theorem transfer {s t p q : k} {a b c d : k[X]}
    (h₁ : Spots P Q s t) (h₂ : Spots R S p q)
    (h : First.Sized 170 1 1 H) (hfi : BilinearAt ξ P Q R S F H)
    (he : Square s t p q a b c d F) :
    Meets ξ (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d) H := by
  intro «Y»
  have ha := dvd_mul_of_dvd_right (tested h hfi h₁.right h₂.right «Y») (a*c)
  have hb := dvd_mul_of_dvd_right (tested h hfi h₁.left h₂.left «Y») (b*d)
  have hc := dvd_mul_of_dvd_right (tested h hfi h₁.left h₂.right «Y») (b*c)
  have hd := dvd_mul_of_dvd_right (tested h hfi h₁.right h₂.left «Y») (a*d)
  have hw := dvd_sub (dvd_add hc hd) (dvd_add ha hb)
  unfold resp
  rw [polar_mix]
  convert hw using 1
  linear_combination he «Y»

end
section
variable {k K : Type} [Field k] [Field K]
set_option maxHeartbeats 640000
set_option maxRecDepth 9000
theorem ratio_ne {U V : K[X]} (hu : U.natDegree = 1) (hv : V.natDegree = 1)
    (hne : ¬ ∃ c : K, V = C c * U) : ratio U ≠ ratio V := by
  intro h
  have he := (div_eq_div_iff (one_ne hu) (one_ne hv)).mp h
  apply hne
  refine ⟨V.coeff 1 / U.coeff 1,?_⟩
  ext n
  rw [coeff_C_mul]
  rcases n with _|(_|n)
  · rw [div_mul_eq_mul_div,eq_div_iff (one_ne hu)]
    linear_combination -he
  · rw [div_mul_cancel₀ _ (one_ne hu)]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree < n+2),
      coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < n+2),mul_zero]

end
end
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Euler.Simple
variable {k : Type} [Field k] {A B G D : k[X]} {H : Form k} {ξ : k}
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
private def slice (N : Form k) (s t : k) (i : ℕ) : k[X] :=
  ∑ m ∈ N.support, if m 0 = i then
    C (N.coeff m * s ^ m 2 * t ^ m 3) * «X» ^ m 1 else 0

private theorem slice_coeff (N : Form k) (s t : k) (i j : ℕ) :
    (slice N s t i).coeff j = MvPolynomial.eval ![s,t] (Euler.Simple.pick N i j) := by
  rw [slice, finsetSum_coeff, Euler.Simple.pick, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : m 0 = i
  · rw [ite_eq_left h,coeff_C_mul_X_pow]
    by_cases g : m 1 = j
    · simp [h,g]
    · simp [h,g,Ne.symm g]
  · simp [h]

private theorem slice_eval (N : Form k) (s t y : k) (i : ℕ) :
    (slice N s t i).eval y = (applyTo (C y) s t N).coeff i := by
  rw [slice,eval_finsetSum]
  conv_rhs => rw [N.as_sum,map_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : applyTo (C y) s t (MvPolynomial.monomial m (N.coeff m)) =
      C (N.coeff m * s ^ m 2 * t ^ m 3 * y ^ m 1) * «X» ^ m 0 := by
    simp [applyTo,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
    ring
  rw [e, coeff_C_mul_X_pow]
  by_cases h : m 0 = i
  · simp [h]
  · simp [h,Ne.symm h]

private def weighted (ξ r : k) (H : Form k) (n : ℕ) (a : k[X]) (s t : k) : k[X] :=
  ∑ z ∈ Finset.antidiagonal n, C ((taylor ξ a).coeff z.1) * slice (drift ξ r H) s t z.2

private theorem weighted_eval (ξ r y : k) (H : Form k) (n : ℕ) (a : k[X]) (s t : k) :
    (weighted ξ r H n a s t).eval y =
      (taylor ξ (a * First.sample s t (C (y+r)) H)).coeff n := by
  have e := drift_sample ξ r s t (C (y+r)) H
  rw [taylor_C,map_add,add_sub_cancel_right] at e
  rw [weighted,eval_finsetSum,taylor_mul,map_add C,←e,coeff_mul]
  simp only [eval_mul,eval_C,slice_eval]

private def jet (ξ : k) (A B G D : k[X]) (n : ℕ) (P : MvPolynomial (Fin 2) k) :=
  (taylor ξ ((A-B)*(G-D))).coeff n * MvPolynomial.eval ![0,0] P +
  (taylor ξ (B*(G-D))).coeff n * MvPolynomial.eval ![1,0] P +
  (taylor ξ ((A-B)*D)).coeff n * MvPolynomial.eval ![0,1] P +
  (taylor ξ (B*D)).coeff n * MvPolynomial.eval ![1,1] P

private theorem jet_sum [Infinite k] (h : Meets ξ A B G D H) (r : k) (j n : ℕ) (hn : n<132400) :
    ∑ z ∈ Finset.antidiagonal n, jet ξ A B G D z.1 (Euler.Simple.pick (drift ξ r H) z.2 j) = 0 := by
  let W := weighted ξ r H n
  have hz : W ((A-B)*(G-D)) 0 0 + W (B*(G-D)) 1 0 +
      W ((A-B)*D) 0 1 + W (B*D) 1 1 = 0 := by
    apply Polynomial.funext
    intro y
    unfold W
    simp only [eval_add,weighted_eval,eval_zero,←coeff_add,←map_add]
    apply X_pow_dvd_iff.mp _ n hn
    obtain ⟨p,hp⟩ := h (C (y+r))
    refine ⟨taylor ξ p,?_⟩
    unfold polar at hp
    rw [hp,taylor_mul,taylor_pow,
      map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  have hc := congrArg (fun p : k[X] => p.coeff j) hz
  simpa only [W,weighted,coeff_add,coeff_zero,finsetSum_coeff,coeff_C_mul,slice_coeff,
    ←Finset.sum_add_distrib,jet] using hc


private theorem jet_zero (ξ : k) (A B G D : k[X]) (P : MvPolynomial (Fin 2) k) :
    jet ξ A B G D 0 P = polarEval (A.eval ξ) (B.eval ξ) (G.eval ξ) (D.eval ξ) P := by
  simp only [jet,polarEval,taylor_coeff_zero,eval_mul,eval_sub]

private theorem jet_one (ξ : k) (A B G D : k[X]) (P : MvPolynomial (Fin 2) k) :
    jet ξ A B G D 1 P =
      polarEval (A.derivative.eval ξ) (B.derivative.eval ξ) (G.eval ξ) (D.eval ξ) P +
      polarEval (A.eval ξ) (B.eval ξ) (G.derivative.eval ξ) (D.derivative.eval ξ) P := by
  simp only [jet,polarEval,taylor_coeff_one,derivative_mul,derivative_sub,eval_add,eval_mul,eval_sub]
  ring

private theorem jet_null (ξ : k) (A B G D : k[X]) (n : ℕ) :
    jet ξ A B G D n 0 = 0 := by simp [jet]

theorem vanish_iff (a b c d : k) {P : MvPolynomial (Fin 2) k}
    (hp : ∀ i, MvPolynomial.degreeOf i P ≤ 1) :
    Vanish a b c d P ↔ polarEval a b c d P = 0 := by
  have he (u v w r : k) :
      polarEval a b c d (MvPolynomial.C u + MvPolynomial.C v*MvPolynomial.X 0 +
        MvPolynomial.C w*MvPolynomial.X 1 + MvPolynomial.C r*(MvPolynomial.X 0*MvPolynomial.X 1)) =
        u*a*c + v*b*c + w*a*d + r*b*d := by
    simp [polarEval]
    ring
  constructor
  · rintro ⟨u,v,w,r,rfl,h⟩
    exact (he u v w r).trans h
  · obtain ⟨u,v,w,r,rfl⟩ := Cubic.Angle.bi_form hp
    exact fun h => ⟨u,v,w,r,rfl,(he u v w r).symm.trans h⟩

variable [Infinite k]

theorem Meets.pure (h : Meets ξ A B G D H) (hs : First.Sized 170 1 1 H) (r : k) (j : ℕ) :
    Vanish (A.eval ξ) (B.eval ξ) (G.eval ξ) (D.eval ξ) (Euler.Simple.pick (drift ξ r H) 0 j) := by
  apply (vanish_iff _ _ _ _ (pick_bound (drift_sized ξ r hs).2 _ _)).mpr
  simpa [jet_zero] using jet_sum h r j 0 Dp

theorem Meets.first (h : Meets ξ A B G D H) (r : k) (j : ℕ) :
    polarEval (A.eval ξ) (B.eval ξ) (G.eval ξ) (D.eval ξ) (Euler.Simple.pick (drift ξ r H) 1 j) +
    (polarEval (A.derivative.eval ξ) (B.derivative.eval ξ) (G.eval ξ) (D.eval ξ)
        (Euler.Simple.pick (drift ξ r H) 0 j) +
     polarEval (A.eval ξ) (B.eval ξ) (G.derivative.eval ξ) (D.derivative.eval ξ)
        (Euler.Simple.pick (drift ξ r H) 0 j)) = 0 := by
  simpa [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    jet_zero,jet_one] using jet_sum h r j 1 Dp

theorem Meets.second (h : Meets ξ A B G D H) (r : k) (j : ℕ) (hz : Euler.Simple.pick (drift ξ r H) 0 j = 0) :
    polarEval (A.eval ξ) (B.eval ξ) (G.eval ξ) (D.eval ξ) (Euler.Simple.pick (drift ξ r H) 2 j) +
    (polarEval (A.derivative.eval ξ) (B.derivative.eval ξ) (G.eval ξ) (D.eval ξ)
        (Euler.Simple.pick (drift ξ r H) 1 j) +
     polarEval (A.eval ξ) (B.eval ξ) (G.derivative.eval ξ) (D.derivative.eval ξ)
        (Euler.Simple.pick (drift ξ r H) 1 j)) = 0 := by
  simpa [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    jet_zero,jet_one,hz,jet_null] using jet_sum h r j 2 Dp

theorem Meets.leading (h : Meets ξ A B G D H) (hs : First.Sized 170 1 1 H) (r : k) (j : ℕ)
    (hz : Euler.Simple.pick (drift ξ r H) 0 j = 0) :
    Vanish (A.eval ξ) (B.eval ξ) (G.eval ξ) (D.eval ξ) (Euler.Simple.pick (drift ξ r H) 1 j) := by
  apply (vanish_iff _ _ _ _ (pick_bound (drift_sized ξ r hs).2 _ _)).mpr
  have hn (a b c d : k) : polarEval a b c d 0 = 0 := by simp [polarEval]
  simpa only [hz,hn,add_zero] using h.first r j


def Transverse (ξ : k) (a b c d e f g h : k[X]) (H : Form k) : Prop :=
  ∀ y : k, («X»-C ξ)^132400 ∣ polar e f c d H (C y) + polar a b g h H (C y)

variable {a b c d e f g h : k[X]}

private theorem sum_pair (hp : Transverse ξ a b c d e f g h H)
    (r : k) (j n : ℕ) (hn : n<132400) :
    ∑ z ∈ Finset.antidiagonal n, (jet ξ e f c d z.1 (Euler.Simple.pick (drift ξ r H) z.2 j) +
      jet ξ a b g h z.1 (Euler.Simple.pick (drift ξ r H) z.2 j)) = 0 := by
  let W := weighted ξ r H n
  let V (A B G D : k[X]) := W ((A-B)*(G-D)) 0 0 + W (B*(G-D)) 1 0 +
      W ((A-B)*D) 0 1 + W (B*D) 1 1
  have hz : V e f c d + V a b g h = 0 := by
    apply Polynomial.funext
    intro y
    unfold V W
    simp only [eval_add,weighted_eval,eval_zero,←coeff_add,←map_add]
    apply X_pow_dvd_iff.mp _ n hn
    obtain ⟨p,he⟩ := hp (y+r)
    refine ⟨taylor ξ p,?_⟩
    unfold polar at he
    rw [he,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  have hc := congrArg (fun p : k[X] => p.coeff j) hz
  simpa only [V,W,weighted,coeff_add,coeff_zero,finsetSum_coeff,coeff_C_mul,slice_coeff,
    ←Finset.sum_add_distrib,jet] using hc

theorem Transverse.pure (hp : Transverse ξ a b c d e f g h H) (r : k) (j : ℕ) :
    polarEval (e.eval ξ) (f.eval ξ) (c.eval ξ) (d.eval ξ) (Euler.Simple.pick (drift ξ r H) 0 j) +
    polarEval (a.eval ξ) (b.eval ξ) (g.eval ξ) (h.eval ξ) (Euler.Simple.pick (drift ξ r H) 0 j) = 0 := by
  simpa only [Finset.Nat.antidiagonal_zero,Finset.sum_singleton,jet_zero] using
    sum_pair hp r j 0 Dp

theorem Transverse.leading (hp : Transverse ξ a b c d e f g h H) (r : k) (j : ℕ)
    (hz : Euler.Simple.pick (drift ξ r H) 0 j = 0) :
    polarEval (e.eval ξ) (f.eval ξ) (c.eval ξ) (d.eval ξ) (Euler.Simple.pick (drift ξ r H) 1 j) +
    polarEval (a.eval ξ) (b.eval ξ) (g.eval ξ) (h.eval ξ) (Euler.Simple.pick (drift ξ r H) 1 j) = 0 := by
  simpa [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    jet_zero,hz,jet_null] using sum_pair hp r j 1 Dp

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "Fr4" => MvPolynomial (Fin 4) k
local notation "xc" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ip" => (algebraMap K[X] L)
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {i j : Fin 4} {d : K→+K}
variable {a b U V : K[X]} {z : RatFunc K}

private theorem det_ne (hu : U.natDegree=1) (hv : V.natDegree=1)
    (h : ¬∃ v:K,V=C v*U) :
    U.coeff 1*V.coeff 0-U.coeff 0*V.coeff 1 ≠ 0 := by
  have u : U.coeff 1 ≠ 0 := by
    rw [←hu]
    exact leadingCoeff_ne_zero.mpr (show U≠0 from by intro he;rw [he,natDegree_zero] at hu;contradiction)
  intro e
  apply h
  refine ⟨V.coeff 1/U.coeff 1,?_⟩
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hv.le]
  conv_rhs => arg 2; rw [eq_X_add_C_of_natDegree_le_one hu.le]
  rw [mul_add,←mul_assoc,←map_mul,←map_mul,div_mul_cancel₀ _ u]
  rw [show V.coeff 1 / U.coeff 1 * U.coeff 0 = V.coeff 0 from by
    rw [div_mul_eq_mul_div,div_eq_iff u]
    linear_combination -e]

private theorem span_lift (hu : U.natDegree=1) (hv : V.natDegree=1)
    (h : ¬∃ v:K,V=C v*U) (hd : Sense m j d)
    (ha : act d a ∈ Submodule.span K {a,b}) (hb : act d b ∈ Submodule.span K {a,b})
    (W : K[X]) : ∃ u v : K,
    act d (lift_line W a b) = C u * lift_line U a b + C v * lift_line V a b := by
  have ha' : a ∈ Submodule.span K ({a,b} : Set K[X]) :=
    Submodule.subset_span (by simp)
  have hb' : b ∈ Submodule.span K ({a,b} : Set K[X]) :=
    Submodule.subset_span (by simp)
  have hg : act d (lift_line W a b) ∈ Submodule.span K {a,b} := by
    simp only [lift_line,map_add,hd.act_mul,act_C]
    simp only [C_mul']
    exact add_mem (add_mem (Submodule.smul_mem _ _ ha') (Submodule.smul_mem _ _ ha))
      (add_mem (Submodule.smul_mem _ _ hb') (Submodule.smul_mem _ _ hb))
  obtain ⟨x,y,hxy⟩ := Submodule.mem_span_pair.mp hg
  let D := U.coeff 1*V.coeff 0-U.coeff 0*V.coeff 1
  have hD : D≠0 := det_ne hu hv h
  let u := (x*V.coeff 0-y*V.coeff 1)/D
  let v := (y*U.coeff 1-x*U.coeff 0)/D
  have ex : u*U.coeff 1+v*V.coeff 1=x := by
    dsimp [u,v]
    field_simp
    dsimp [D];ring
  have ey : u*U.coeff 0+v*V.coeff 0=y := by
    dsimp [u,v]
    field_simp
    dsimp [D];ring
  refine ⟨u,v,?_⟩
  rw [←hxy,smul_eq_C_mul,smul_eq_C_mul,←ex,←ey]
  simp only [map_add,map_mul,lift_line]
  ring

theorem speed_full {f : RatFunc K →+ RatFunc K}
    (hu : U.natDegree=1) (hv : V.natDegree=1)
    (h : ¬∃ v:K,V=C v*U) (hd : Sense m j d) (hf : Shift d f)
    (ha : act d a ∈ Submodule.span K {a,b}) (hb : act d b ∈ Submodule.span K {a,b})
    (hr : ip (lift_line U a b)≠0)
    (hz : z * ip (lift_line U a b) = ip (lift_line V a b)) :
    ∃ e g h:K, Speed z (f z) e g h ∧ (∃w:K,act d (lift_line U a b)=C w*lift_line U a b-C e*lift_line V a b) := by
  obtain ⟨p,q,hp⟩ := span_lift hu hv h hd ha hb U
  obtain ⟨x,y,hx⟩ := span_lift hu hv h hd ha hb V
  refine ⟨-q,y-p,x,?_,⟨p,by rw [hp,map_neg,neg_mul,sub_neg_eq_add]⟩⟩
  have he := congrArg f hz
  rw [hf.prod,hf.poly,hf.poly,hp,hx] at he
  simp only [map_mul,map_add,RatFunc.algebraMap_C,←hz] at he
  unfold Speed
  rw [map_neg,map_sub]
  apply mul_right_cancel₀ hr
  linear_combination he

theorem speed {f : RatFunc K →+ RatFunc K}
    (hu : U.natDegree=1) (hv : V.natDegree=1)
    (h : ¬∃ v:K,V=C v*U) (hd : Sense m j d) (hf : Shift d f)
    (ha : act d a ∈ Submodule.span K {a,b}) (hb : act d b ∈ Submodule.span K {a,b})
    (hr : ip (lift_line U a b)≠0)
    (hz : z * ip (lift_line U a b) = ip (lift_line V a b)) :
    ∃ e g h:K, Speed z (f z) e g h ∧ (e=0→∃w:K,act d (lift_line U a b)=C w*lift_line U a b) := by
  obtain ⟨r,s,t,hg,w,hw⟩ := speed_full hu hv h hd hf ha hb hr hz
  exact ⟨r,s,t,hg,fun e => ⟨w,by rw [hw,e,map_zero,zero_mul,sub_zero]⟩⟩

end Positive


end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "Fr4" => MvPolynomial (Fin 4) k
local notation "xc" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ip" => (algebraMap K[X] L)
namespace Positive

variable {z v w : RatFunc K} {e E p q α β γ a b c d : K}

theorem Line.div (he : e≠0) (u : cc e^2 * v = cc b + cc a*z + cc c*z⁻¹) :
    Line z v (a/e^2) (b/e^2) (c/e^2) := by
  unfold Line
  rw [map_div₀,map_div₀,map_div₀,map_pow]
  have h : cc e ≠ 0 := (map_ne_zero_iff cc (cc).injective).mpr he
  field_simp
  linear_combination u

theorem cost [CharP K 2130706433] (hz : ¬IsAlgebraic K z)
    (he : e≠0) (hw : Top z w α β)
    (hN : cc e^2*v=cc b+cc a*z+cc c*z⁻¹)
    (hY : cc e^3*(2*cc E*w+(cc e*v^2+cc p*v+cc q)) =
       (cc e^2*v-cc d)*(cc a*z-cc c*z⁻¹)) : E*α=0 := by
  have nz : z≠0 := fun h => hz (by rw [h];exact isAlgebraic_zero)
  have hv := Line.div he hN
  have hl := ((hw.scale (2*E)).add ((((hv.prod hv nz).scale e).add
    ((hv.top nz).scale p)).add (const z q))).scale (e^3)
  have hu : Line z (cc e^2*v-cc d) a (b-d) c := by
    unfold Line
    rw [hN,map_sub];ring
  have ht : Line z (cc a*z-cc c*z⁻¹) a 0 (-c) := by
    unfold Line
    rw [map_zero,map_neg];ring
  have h := hl.sub (hu.prod ht nz)
  rw [map_pow,map_mul,map_ofNat,←pow_two,hY,sub_self] at h
  have hs := (h.zero hz).1
  have heq : e^3 * (2*E*α + (e*(a/e^2*(a/e^2))+p*0+0)) - a*a =
      (e^3*2)*(E*α) := by field_simp;ring
  rw [heq] at hs
  have h2 : (2:K) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
  exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (pow_ne_zero _ he) h2)

theorem jet_lead {d₀ d₁:K→+K} {f₀ f₁:RatFunc K→+RatFunc K}
    {u : RatFunc K} {r s t r' s' t' x : K}
    (hz : z≠0) (hv : Line z v a b c) (hu : Line z u α β γ)
    (hf₀ : Shift d₀ f₀) (hf₁ : Shift d₁ f₁)
    (h₀ : Speed z (f₀ z) r s t) (h₁ : Speed z (f₁ z) r' s' t')
    (hw : w = f₀ v + cc x * f₁ v + v*u) :
    ∃ y:K, Top z w (a*(r+x*r'+α)) y := by
  have h := ((hv.shift hf₀ h₀ hz).add ((hv.shift hf₁ h₁ hz).scale x)).add (hv.prod hu hz)
  rw [show a*r+x*(a*r')+a*α=a*(r+x*r'+α) by ring] at h
  rw [hw]; exact ⟨_,h⟩

end Positive


end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
