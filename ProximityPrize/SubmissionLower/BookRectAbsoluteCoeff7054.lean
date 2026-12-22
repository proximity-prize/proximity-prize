import ProximityPrize.SubmissionLower.BookRectQuadFirst7054

set_option autoImplicit false
set_option Elab.async false

section RectAbsoluteCoeff7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Absolute
open K1_14 (L)
open Koala7000.StaticDiff (dX dX_add dX_algebraMap dX_zero dX_mul dX_one dX_sub dX_neg dX_C)

def pderivX (f : Jets5) : Jets5 :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (dX (f.coeff m))

lemma coeff_pderivX (f : Jets5) (m : Fin 5 →₀ ℕ) :
    (pderivX f).coeff m = dX (f.coeff m) := by
  classical
  unfold pderivX
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, dX_zero]
    · intro b hb; simp [show b ≠ m from fun h => hm (h ▸ hb)]

lemma support_pderivX_subset (f : Jets5) : (pderivX f).support ⊆ f.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderivX] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h0; exact hm (by rw [h0, dX_zero])

lemma pderivX_zero : pderivX 0 = 0 := by ext m; simp [coeff_pderivX, dX_zero]
lemma pderivX_C (c : BaseField) : pderivX (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp [dX_zero]
lemma pderivX_X (i : Fin 5) : pderivX (MvPolynomial.X i) = 0 := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero]
  split_ifs <;> simp [dX_one, dX_zero]
lemma pderivX_add (f g : Jets5) : pderivX (f + g) = pderivX f + pderivX g := by
  ext m; simp [coeff_pderivX, dX_add]
lemma pderivX_neg (f : Jets5) : pderivX (-f) = -pderivX f := by
  ext m; simp [coeff_pderivX, dX_neg]
lemma pderivX_sub (f g : Jets5) : pderivX (f - g) = pderivX f - pderivX g := by
  ext m; simp [coeff_pderivX, dX_sub]
lemma pderivX_mul (f g : Jets5) : pderivX (f * g) = pderivX f * g + f * pderivX g := by
  ext m
  rw [coeff_pderivX]
  change dX ((f * g).coeff m) = (pderivX f * g).coeff m + (f * pderivX g).coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hdSum : ∀ (s : Finset ((Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ))) (h : (Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ) → BaseField),
      dX (∑ x ∈ s, h x) = ∑ x ∈ s, dX (h x) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp [dX_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, dX_add, ih, Finset.sum_insert ha]
  rw [hdSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dX_mul, coeff_pderivX, coeff_pderivX]


lemma dX_eval (x : Fin 5 → BaseField) (f : Jets5) :
    dX (MvPolynomial.eval x f) =
      MvPolynomial.eval x (pderivX f) +
        ∑ i : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv i f) * dX (x i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pderivX_C]
  | add p q hp hq =>
    rw [map_add, dX_add, hp, hq, pderivX_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X, dX_mul, hp, pderivX_mul, pderivX_X, mul_zero, add_zero,
      map_mul, MvPolynomial.eval_X]
    have hpi : ∑ j : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
        MvPolynomial.eval x p * dX (x i) +
        (∑ j : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j)) * x i := by
      rw [Finset.sum_mul]
      have hsplit : ∀ j : Fin 5,
          MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
          MvPolynomial.eval x p * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) * dX (x j) +
            MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j) * x i := fun j => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.pderiv_X]
      · intro j _ hji
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, zero_mul]
      · simp
    rw [hpi]; ring


end Absolute
end Rect

end
end Koala7054

end RectAbsoluteCoeff7054

section RectAbsoluteMove7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Absolute
open K1_14 (L)
open Koala7000.StaticDiff (dX dX_add dX_algebraMap dX_zero dX_mul dX_one dX_sub dX_neg dX_C)

abbrev Op := Derivation ℤ Jets5 Jets5

def xAdd : Jets5 →+ Jets5 := ⟨⟨pderivX,pderivX_zero⟩,pderivX_add⟩

def derive (D : Jets5 →+ Jets5) (hd : ∀ f g, D (f*g) = f * D g + g * D f) : Op where
  toFun := D
  map_add' := D.map_add
  map_smul' := by intro r f; simpa only [RingHom.id_apply,Algebra.smul_def,eq_intCast (algebraMap ℤ Jets5),zsmul_eq_mul] using D.map_zsmul r f
  leibniz' := hd
  map_one_eq_zero' := by simpa using (hd 1 1).symm

def changeX : Op :=
  derive xAdd (by
    intro f g
    change pderivX (f*g) = f * pderivX g + g * pderivX f
    rw [pderivX_mul,add_comm,mul_comm g])

lemma changeX_apply (f : Jets5) : changeX f = pderivX f := rfl

lemma commuteX (t : Fin 5) : Function.Commute (pderiv t : Jets5 → Jets5) (changeX : Jets5 → Jets5) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => simp only [changeX_apply,pderivX_C,pderiv_C,pderivX_zero]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add]
    rw [hf,changeX_apply (MvPolynomial.X i),pderivX_X,pderiv_X]
    by_cases h : i = t <;> simp [h]
    exact add_comm _ _

def good (D : Op) := ∀ t : Fin 5, Function.Commute (pderiv t : Jets5 → Jets5) (D : Jets5 → Jets5)

def basic (t : Fin 5) : Op := derive (pderiv t : Derivation BaseField Jets5 Jets5).toLinearMap.toAddMonoidHom
  (fun f g => (pderiv t).leibniz f g)
lemma basic_apply (t : Fin 5) (f : Jets5) : basic t f = pderiv t f := rfl
lemma basic_good (t : Fin 5) : good (basic t) := fun i => commute5 i t

def allowed (D : Op) := D = changeX ∨ ∃ i, D = basic i
lemma allowed.goodOp {D : Op} (ha : allowed D) : good D := by
  rcases ha with rfl | ⟨i,rfl⟩
  · exact commuteX
  exact basic_good _


end Absolute
end Rect

end
end Koala7054

end RectAbsoluteMove7054

section RectAbsoluteLength7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Absolute
open K1_14 (L)
open Koala7000.StaticDiff (dX dX_add dX_algebraMap dX_zero dX_mul dX_one dX_sub dX_neg dX_C)


variable {s : Op} {u v : ℕ}

section
variable (D : Op) {P : Ideal Jets5} {u v : Jets5}

lemma absIterAdd (n : ℕ) (u v : Jets5) : (D^[n]) (u+v) = (D^[n]) u + (D^[n]) v := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',ih,map_add,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma absFirst (n : ℕ) (hu : ∀ k < n, (D^[k]) u ∈ P) (v : Jets5) :
    (D^[n]) (u*v) - (D^[n]) u * v ∈ P := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,D.leibniz,
      smul_eq_mul,smul_eq_mul,mul_comm v,absIterAdd,add_sub_assoc]
    have h1 := ih (fun k hk => hu k (by omega)) (D v)
    have h2 := ih (u:=D u) (fun k hk => by rw [←Function.iterate_succ_apply];exact hu _ (by omega)) v
    exact P.add_mem ((P.sub_mem_iff_left (P.mul_mem_right _ (hu _ (by omega)))).mp h1) h2

lemma absTerm (n : ℕ) (hu : ∀ k < n, (D^[k]) u ∈ P) (hv : v ∈ P) :
    (D^[n+1]) (u*v) - ((n:Jets5)+1) * (D^[n]) u * D v ∈ P := by
  induction n generalizing u with
  | zero =>
    simp only [Function.iterate_one,Function.iterate_zero_apply,D.leibniz,smul_eq_mul,
      Nat.cast_zero,zero_add,one_mul,add_sub_cancel_left]
    exact P.mul_mem_right _ hv
  | succ n ih =>
    rw [Function.iterate_succ_apply _ (n+1),D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm v,
      absIterAdd,Nat.cast_succ]
    have h1 := absFirst D (n+1) hu (D v)
    have h2 := ih (u:=D u) (fun k hk => by rw [←Function.iterate_succ_apply]; exact hu _ (by omega))
    rw [←Function.iterate_succ_apply] at h2
    convert P.add_mem h1 h2 using 1
    ring

end

def test (t : Fin 5) (s : Op) (W : Ideal Jets5) (a c n : ℕ) (f : Jets5) : Prop :=
  ∀ u : ℕ, van t W a a c (n-c*u) ((s)^[u] f)

lemma test.down (h : test t s W a c n f) : test t s W a c (n-c) (s f) := by
  intro u
  have h' := h (u+1)
  rw [Function.iterate_succ_apply,Nat.mul_succ,add_comm (c*u),←Nat.sub_sub] at h'
  exact h'

lemma test.mono (hf : test t s W a c n f) (h : l ≤ n) : test t s W a c l f :=
  fun u => (hf u).mono (Nat.sub_le_sub_right h _)

lemma test.start : test t s W a c 0 f := fun u => by rw [Nat.zero_sub];exact van.start

lemma test.add (hf : test t s W a c n f) (hq : test t s W a c n q) : test t s W a c n (f+q) := by
  intro u
  rw [absIterAdd s]
  exact (hf u).add (hq u)

lemma test.mul (hf : test t s W a c n f) (hq : test t s W a c m q) :
    test t s W a c (n+m) (f*q) := by
  intro u
  induction u generalizing n m f q with
  | zero =>
    simpa only [Function.iterate_zero_apply,mul_zero,Nat.sub_zero] using (hf 0).mul (hq 0)
  | succ u ih =>
    rw [Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,absIterAdd s,
        Nat.mul_succ]
    exact van.add ((ih hf hq.down).mono (by omega)) ((ih hq hf.down).mono (by omega))

def shell (t : Fin 5) (s : Op) (W : Ideal Jets5) (a c n : ℕ) : Ideal Jets5 where
  carrier := {f | test t s W a c n f}
  add_mem' := fun {_ _} hf hq => test.add hf hq
  zero_mem' := by
    intro u
    rw [Function.iterate_fixed (map_zero (s : Op))]
    exact (thick t W a a c _).zero_mem
  smul_mem' := by
    intro q f hf
    rw [smul_eq_mul]
    exact (test.mul (f:=q) test.start hf).mono (by omega)

lemma mem_shell : f ∈ shell t s W a c n ↔ test t s W a c n f := Iff.rfl

lemma shell_zero : shell t s W a c 0 = ⊤ := top_unique (fun _ _ => test.start)





lemma test.colon (hf : test t s W a c l f) :
    shell t s W a c (n-l) ≤ (shell t s W a c n).colon {f} := by
  intro q hq
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  exact (test.mul hq hf).mono (by omega)

variable {I : Ideal Jets5}

def measure (hp : W.IsPrime) (t : Fin 5) (s : Op) (a c : ℕ) (I : Ideal Jets5) (n : ℕ) : ℕ∞ :=
  localLength ((shell t s W a c n) ⊔ I) W hp

lemma measure.zero (hp : W.IsPrime) : measure hp t s a c I 0 = 0 := by
  have := hp
  rw [measure,shell_zero,top_sup_eq]
  unfold localLength
  rw [Module.length_quotient,Ideal.map_top]
  simp

lemma measure.step (hp : W.IsPrime) (hf : test t s W a c l f) (I : Ideal Jets5) (n : ℕ) :
    measure hp t s a c I n ≤ measure hp t s a c I (n-l) +
      measure hp t s a c (I ⊔ Ideal.span {f}) n := by
  unfold measure
  rw [length_cyclic _ _ hp f,sup_assoc]
  apply add_le_add_left
  apply length_mono
  refine sup_le ?_ ?_
  · intro q hq
    exact Submodule.mem_colon_singleton.mpr (Ideal.mem_sup_left
      (Submodule.mem_colon_singleton.mp (hf.colon hq)))
  · exact le_sup_right.trans Ideal.le_colon

lemma one_upper (hp : W.IsPrime) (I : Ideal Jets5)
    (hf : test t s W a c l f) (hl : 0 < l) (n : ℕ) :
    ↑l * measure hp t s a c I n ≤
      ↑(n+l) * localLength (I ⊔ Ideal.span {f}) W hp := by
  have hb (x : ℕ) : 1 * measure hp t s a c (I ⊔ Ideal.span {f}) x ≤
      ↑((x+0)^0 : ℕ) * localLength (I ⊔ Ideal.span {f}) W hp := by
    simp only [pow_zero,Nat.cast_one,one_mul,measure]
    exact length_mono hp le_sup_right
  simpa using integrate (measure.zero _) hl (measure.step hp hf I)
    (p:=0) _ _ (fun x => leap₁ x _) hb n

lemma two_upper (hp : W.IsPrime) (I : Ideal Jets5)
    (hf : test t s W a c l f) (hl : 0 < l)
    (hq : test t s W a c m q) (hm : 0 < m) (n : ℕ) :
    ↑(2*l*m) * measure hp t s a c I n ≤
      ↑((n+m+l)^2) * localLength (I ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
  have hb (x : ℕ) : ↑m * measure hp t s a c (I ⊔ Ideal.span {f}) x ≤
      ↑((x+m)^1) * localLength (I ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
    rw [pow_one]
    exact one_upper hp _ hq hm _
  simpa only [Nat.cast_mul] using integrate (measure.zero _) hl (measure.step hp hf I)
    (p:=1) _ _ (fun x => leap₂ x _) hb n

lemma three_upper (hp : W.IsPrime) (I : Ideal Jets5) {r : Jets5} {d : ℕ}
    (hf : test t s W a c l f) (hl : 0 < l)
    (hq : test t s W a c m q) (hm : 0 < m)
    (hr : test t s W a c d r) (hd : 0 < d) (n : ℕ) :
    ↑(6*l*m*d) * measure hp t s a c I n ≤
      ↑((n+d+m+l)^3) * localLength (I ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r}) W hp := by
  have hb := two_upper hp (I ⊔ Ideal.span {f}) hq hm hr hd
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure.zero _) hl (measure.step hp hf I)
    (p:=2) _ _ (fun x => leap₃ x _) hb n
  rw [←Nat.cast_mul,show (2+1)*l*(2*m*d)=6*l*m*d by ring,←Nat.add_assoc n d m] at h
  exact h





lemma leap₄ (x y : ℕ) : x^(3+1) + (3+1)*y*x^3 ≤ (x+y)^(3+1) := by
  rw [show (x+y)^(3+1) = x^(3+1) + (3+1)*y*x^3 + (6*x^2*y^2+4*x*y^3+y^4) by ring]
  exact Nat.le_add_right _ _

lemma four_upper (hp : W.IsPrime) {r g : Jets5} {d e : ℕ}
    (hf : test t s W a c l f) (hl : 0 < l)
    (hq : test t s W a c m q) (hm : 0 < m)
    (hr : test t s W a c d r) (hd : 0 < d)
    (hg : test t s W a c e g) (he : 0 < e) (n : ℕ) :
    ↑(24*l*m*d*e) * localLength (shell t s W a c n) W hp ≤
      ↑((n+e+d+m+l)^4) * localLength (Ideal.span {f,q,r,g}) W hp := by
  have hb := three_upper hp (⊥ ⊔ Ideal.span {f}) hq hm hr hd hg he
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure.zero _) hl (measure.step hp hf ⊥)
    (p:=3) _ _ (fun x => leap₄ x _) hb n
  have heq : Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g} =
      Ideal.span {f,q,r,g} := by
    rw [←Ideal.span_union,←Ideal.span_union,←Ideal.span_union]
    congr 1
    ext x;simp;tauto
  rw [←Nat.cast_mul,show (3+1)*l*(6*m*d*e)=24*l*m*d*e by ring,
    measure,sup_bot_eq,bot_sup_eq,heq] at h
  simpa only [Nat.add_assoc] using h

lemma commute_test (hs : good s) (t : Fin 5) (i j k u : ℕ) (f : Jets5) :
    diff t i j k ((s)^[u] f) = (s)^[u] (diff t i j k f) := by
  rw [diff,diff,mix,mix,((hs 4).iterate_left j).iterate_right u _,
      ((hs 3).iterate_left i).iterate_right u _,
      ((hs t).iterate_left k).iterate_right u _]



end Absolute
end Rect

end
end Koala7054

end RectAbsoluteLength7054

section RectAbsoluteBound7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Absolute
open K1_14 (L)
open Koala7000.StaticDiff (dX dX_add dX_algebraMap dX_zero dX_mul dX_one dX_sub dX_neg dX_C)


variable {s : Op} {u v : ℕ}

structure Extra (W : Ideal Jets5) (t : Fin 5) (s : Op) (q : Jets5) where
  mem : q ∈ W
  z : pderiv 3 q = 0
  v : pderiv 4 q = 0
  live : s q ∉ W
  commute : good s
  other : pderiv t q = 0

lemma Extra.diff_product (h : Extra W t s q) (i j k : ℕ) (f : Jets5) :
    diff t i j k (f*q) = diff t i j k f * q := by
  rw [diff,mix,fixed_factor _ _ h.v,fixed_factor _ _ h.z,fixed_factor _ _ h.other,diff,mix]

lemma Extra.cancel (hp : W.IsPrime) (h : Extra W t s q) (hc : 0 < c) (hn : n ≤ p7000)
    (hf : test t s W a c n (f*q)) : test t s W a c (n-c) f := by
  intro u i j k
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro he
    have h1 : a*i+a*j+c*k < n-c*(u+1) := by rw [Nat.mul_succ];omega
    have h2 := hf (u+1) i j k h1
    rw [commute_test h.commute,h.diff_product] at h2
    have hl : ∀ v < u, ((s)^[v]) (diff t i j k f) ∈ W := by
      intro v hlt
      have hle : c*v ≤ c*u := Nat.mul_le_mul_left _ hlt.le
      rw [←commute_test h.commute]
      exact ih v hlt (by omega)
    have hm := absTerm s u hl h.mem
    have hv := (W.sub_mem_iff_right h2).mp hm
    have hk : u+1 < p7000 := by
      have hle : u+1 ≤ c*(u+1) := Nat.le_mul_of_pos_left _ hc
      omega
    have hu : ((u : Jets5)+1) ∉ W := by
      rw [←Nat.cast_succ]
      exact small_cast5 W (by omega) hk
    rw [commute_test h.commute]
    exact (hp.mem_or_mem ((hp.mem_or_mem hv).resolve_right h.live)).resolve_left hu

lemma Extra.lower_step (hp : W.IsPrime) (h : Extra W t s q) (hc : 0 < c) (hn : n ≤ p7000) :
    localLength (shell t s W a c (n-c)) W hp + localLength (thick t W a a c n) W hp ≤
      localLength (shell t s W a c n) W hp := by
  rw [length_cyclic (shell t s W a c n) _ hp q]
  apply add_le_add (length_mono hp ?_) (length_mono hp ?_)
  · intro f hf
    rw [Submodule.mem_colon_singleton,smul_eq_mul] at hf
    exact h.cancel hp hc hn hf
  apply sup_le
  · intro f hf
    apply mem_thick.mpr
    simpa only [mul_zero,Nat.sub_zero,Function.iterate_zero_apply] using (mem_shell.mp hf) 0
  rw [Ideal.span_singleton_le_iff_mem]
  intro i j k _
  rw [←one_mul q,h.diff_product]
  exact W.mul_mem_left _ h.mem





lemma quartic_difference (n c : ℕ) : n^4 ≤ (n-c)^4 + 4*c*(n^3) := by
  have he : n^4 = (n-c)^4 + (n-(n-c)) * (n^3+n^2*(n-c)+n*(n-c)^2+(n-c)^3) := by
    have h : n-(n-c)+(n-c) = n := by omega
    generalize (n - c) = d at *
    generalize (n - d) = k at *
    rw [←h]
    ring
  apply he.le.trans
  apply Nat.add_le_add_left
  calc
    _ ≤ c*(n^3+n^2*n+n*n^2+n^3) := by
      have h := Nat.sub_le n c
      have hk : n - (n - c) ≤ c := by omega
      gcongr
    _ = _ := by ring

lemma four_lower {r : Jets5} (hxy : Axes W x y) (ht : Axis W t r) (hs : Extra W t s q)
    (ha : 0 < a) (hc : 0 < c) (hn : n ≤ p7000) :
    ↑(n^4 : ℕ) ≤ ↑(24*a*a*c*c) * localLength (shell t s W a c n) W hxy.prime := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 0
    · simp [he]
    have h1 := hs.lower_step (a:=a) hxy.prime hc hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 zero_le)
    rw [mul_add]
    have h3 : ↑(n^4 : ℕ) ≤ (↑((n-c)^4 : ℕ) : ℕ∞) + ↑(4*c*(n^3) : ℕ) := by
      rw [←Nat.cast_add];exact Nat.cast_le.mpr (quartic_difference n c)
    apply h3.trans
    refine add_le_add (ih _ (by omega : n-c < n) (by omega)) ?_
    have he₂ := mul_le_mul_of_nonneg_left
      (three_lower hxy ht ha ha hc hn) (show 0 ≤ (↑(4*c):ℕ∞) from zero_le)
    rw [←mul_assoc,←Nat.cast_mul,←Nat.cast_mul,show 4*c*(6*a*a*c)=24*a*a*c*c by ring] at he₂
    exact he₂

theorem quad_length {x₁ x₂ : Jets5} (hxy : Axes W x y)
    (ht : Axis W t x₁) (hs : Extra W t s x₂) (ha : 0 < a) (hc : 0 < c)
    {r g : Jets5} {d e w : ℕ}
    (hf : test t s W a c l f) (hl : 0 < l)
    (hq : test t s W a c m q) (hm : 0 < m)
    (hr : test t s W a c d r) (hd : 0 < d)
    (hg : test t s W a c e g) (he : 0 < e)
    (hw : (24*a*a*c*c)*(p7000+e+d+m+l)^4*(w-1) < p7000^4*(24*l*m*d*e)) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,q,r,g}) W hxy.prime :=
  length_compare (four_lower hxy ht hs ha hc le_rfl)
    (four_upper hxy.prime hf hl hq hm hr hd hg he p7000) hw



end Absolute
end Rect

end
end Koala7054

end RectAbsoluteBound7054

section RectAbsoluteRadical7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Absolute
open K1_14 (L)
open Koala7000.StaticDiff (dX dX_add dX_algebraMap dX_zero dX_mul dX_one dX_sub dX_neg dX_C)


abbrev TriL := MvPolynomial (Fin 3) L

lemma charL : CharP L p7000 := by
  have : CharP K p7000 := by unfold p7000; infer_instance
  exact charP_of_injective_algebraMap (algebraMap K L).injective p7000

lemma exponents {r : TriL} (h : ∀ i, pderiv i r = 0)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ r.support) : ∃ s : Fin 3 →₀ ℕ, p7000 • s = d := by
  let _ := charL
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => d i / p7000),?_⟩
  ext i
  have he : p7000 ∣ d i := by
    by_cases hi : d i = 0
    · simp [hi]
    let u := d - Finsupp.single i 1
    have hu : u + Finsupp.single i 1 = d := by
      ext j
      by_cases he : j = i
      · subst j;simp only [u,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
      simp [u,Ne.symm he]
    have hs : u i + 1 = d i := by
      simp only [u,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
    have hz := coeff_pderiv (i:=i) r u
    rw [hu,← Nat.cast_succ,Nat.succ_eq_add_one,hs,h,AddMonoidAlgebra.coeff_zero] at hz
    exact (CharP.cast_eq_zero_iff L p7000 (d i)).mp
      ((mul_eq_zero.mp hz.symm).resolve_left (mem_support_iff.mp hd))
  rw [Finsupp.smul_apply,smul_eq_mul]
  exact Nat.mul_div_cancel' he

lemma radical {r : TriL} (h : ∀ i, pderiv i r = 0) : ∃ z : TriL, z^p7000 = r := by
  let _ := charL
  have hp : Fact p7000.Prime := by unfold p7000;infer_instance
  have he (d : Fin 3 →₀ ℕ) (hd : d ∈ r.support) :
      ∃ z : TriL, z^p7000 = monomial d (r.coeff d) := by
    obtain ⟨s,hs⟩ := exponents h hd
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (r.coeff d) hp.out.pos
    exact ⟨monomial s a,by rw [monomial_pow,ha,hs]⟩
  choose! z hz using he
  refine ⟨∑ d ∈ r.support, z d,?_⟩
  rw [sum_pow_char]
  exact (sum_congr rfl hz).trans (as_sum _).symm

lemma degree_pow (r : TriL) (hr : r ≠ 0) (n : ℕ) :
    (r^n).totalDegree = n * r.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ hr) hr,ih,Nat.succ_mul]


end Absolute
end Rect

end
end Koala7054

end RectAbsoluteRadical7054

section RectAbsolutePivot7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Absolute
open K1_14 (L)
open Koala7000.StaticDiff (dX dX_add dX_algebraMap dX_zero dX_mul dX_one dX_sub dX_neg dX_C)


lemma minimal {I : Ideal TriL} (hp : I.IsPrime) {r : TriL} (hr : r ≠ 0) (hi : r ∈ I) :
    ∃ z ∈ I, ∃ i : Fin 3, pderiv i z ∉ I := by
  induction r using WellFounded.induction (_root_.measure (fun u : TriL => u.totalDegree)).wf with
  | h r ih =>
    have ht : 0 < r.totalDegree := by
      by_contra! hh
      have hq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hh)
      have h : r.coeff 0 ≠ 0 := fun hz => hr (hq.trans (by rw [hz,map_zero]))
      have he : IsUnit r := hq.symm ▸ ((isUnit_iff_ne_zero.mpr h).map MvPolynomial.C)
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem I hi he)
    by_cases hv : ∀ i, pderiv i r = 0
    · obtain ⟨s,hs⟩ := radical hv
      have hne : s ≠ 0 := fun hz => hr (hs.symm.trans (by rw [hz,zero_pow (by decide : p7000 ≠ 0)]))
      have hlt : s.totalDegree < r.totalDegree := by
        have hz := degree_pow s hne p7000
        rw [hs] at hz
        have hp : p7000 = 2130706433 := rfl
        rw [hp] at hz;omega
      exact ih s hlt hne (hp.mem_of_pow_mem p7000 (hs.symm ▸ hi))
    push Not at hv
    obtain ⟨i,he⟩ := hv
    by_cases h : pderiv i r ∈ I
    · have hle : (pderiv i r).totalDegree ≤ r.totalDegree - 1 := by
        simpa only [weightedTotalDegree_one,Pi.one_apply] using
          weightedTotalDegree_pderiv_le_sub (1 : Fin 3 → ℕ) i r
      exact ih _ (hle.trans_lt (Nat.sub_lt ht (by decide))) he h
    exact ⟨r,hi,i,h⟩

lemma trdegL : Algebra.trdeg L BaseField = 1 := by
  have ha : Algebra.IsAlgebraic (Polynomial L) BaseField :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff _ BaseField _).mpr (Algebra.IsAlgebraic.isAlgebraic z)⟩
  have : FaithfulSMul (Polynomial L) BaseField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  rw [←trdeg_add_eq L (Polynomial L) (A:=BaseField),trdeg_eq_zero (R:=Polynomial L),
    add_zero,Polynomial.trdeg_of_isDomain]

lemma drop3 (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 1)
    (z : Fin 3 → (Jets5 ⧸ W)) : ¬ AlgebraicIndependent L z := by
  have : IsDomain (Jets5 ⧸ W) := Ideal.Quotient.isDomain _
  intro hi
  have h := hi.cardinalMk_le_trdeg
  rw [← trdeg_add_eq L BaseField,trdegL,Ladder.trdeg hp,Cardinal.mk_fin] at h
  have h' : (3 : Cardinal) ≤ 1 + (1 : Cardinal) := h.trans (by exact add_le_add le_rfl (by exact_mod_cast hw))
  norm_num at h'


end Absolute
end Rect

end
end Koala7054

end RectAbsolutePivot7054

section RectAbsoluteFree7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Absolute
open K1_14 (L)
open Koala7000.StaticDiff (dX dX_add dX_algebraMap dX_zero dX_mul dX_one dX_sub dX_neg dX_C)


def time : Jets5 := MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)
lemma basic_X (i j : Fin 5) : basic i (MvPolynomial.X j) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [basic_apply,pderiv_X,h,Ne.symm]
lemma basic_time (i : Fin 5) : basic i time = 0 := by simp [time,basic_apply]
lemma time_time : changeX time = 1 := by
  rw [time,changeX_apply,pderivX_C,dX_algebraMap,Polynomial.derivative_X,map_one,map_one]

lemma kills (D : Op) (hd : allowed D) (v : L) : D (algebraMap L Jets5 v) = 0 := by
  have hv : algebraMap L Jets5 v = MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C v)) := by
    rw [IsScalarTower.algebraMap_apply L BaseField,IsScalarTower.algebraMap_apply L (Polynomial L) BaseField]
    rfl
  rw [hv]
  rcases hd with rfl | ⟨i,rfl⟩
  · rw [changeX_apply,pderivX_C,dX_C,map_zero]
  rw [basic_apply,pderiv_C]

variable {z : Fin 3 → Jets5} {D : Op}

lemma constant (hd : allowed D) (hz : ∀ j, D (z j) = 0) (r : TriL) :
    D (aeval z r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C,kills _ hd]
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf => rw [map_mul,aeval_X,Derivation.leibniz,hf,hz,smul_zero,smul_zero,add_zero]

lemma deriv (hd : allowed D) (i : Fin 3) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    (r : TriL) : D (aeval z r) = aeval z (pderiv i r) := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C,kills _ hd,pderiv_C,map_zero]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f j hf =>
    rw [map_mul,aeval_X,Derivation.leibniz,hf,hz,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul,aeval_X,pderiv_X,Pi.single_apply]
    by_cases h : i = j <;> simp [h,Ne.symm]

lemma free (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 1)
    (z : Fin 3 → Jets5) : ∃ r : TriL, aeval z r ∈ W ∧ ∃ i : Fin 3, aeval z (pderiv i r) ∉ W := by
  let φ := (Ideal.Quotient.mkₐ L W).comp (aeval (R:=L) z)
  have he : φ = aeval (fun i => Ideal.Quotient.mk W (z i)) := by
    ext i; simp [φ]
  have hn := drop3 hp hw (fun i => Ideal.Quotient.mk W (z i))
  rw [algebraicIndependent_iff,←he] at hn
  push Not at hn
  obtain ⟨r,hr,hne⟩ := hn
  have ht : aeval z r ∈ W := Ideal.Quotient.eq_zero_iff_mem.mp hr
  exact minimal (Ideal.comap_isPrime (aeval (R:=L) z).toRingHom W) hne ht


end Absolute
end Rect

end
end Koala7054

end RectAbsoluteFree7054

section RectAbsoluteTwo7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Absolute
open K1_14 (L)
open Koala7000.StaticDiff (dX dX_add dX_algebraMap dX_zero dX_mul dX_one dX_sub dX_neg dX_C)


lemma first (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 1) :
    ∃ t : Fin 5, t.val < 3 ∧ ∃ q, Axis W t q := by
  let z : Fin 3 → Jets5 := fun i => MvPolynomial.X (Fin.castLE (by decide : 3 ≤ 5) i)
  obtain ⟨r,hr,i,hi⟩ := free hp hw z
  let t : Fin 5 := Fin.castLE (by decide : 3 ≤ 5) i
  have ht : ∀ j, basic t (z j) = if i = j then 1 else 0 := by
    intro j; simp [z,t,basic_X]
  have empty (k : Fin 5) (hk : 3 ≤ k.val) : pderiv k (aeval z r) = 0 := by
    apply constant (D:=basic k) (.inr ⟨_,rfl⟩)
    intro j
    have he : k ≠ Fin.castLE (by decide : 3 ≤ 5) j := by intro h;rw [h] at hk;exact not_le_of_gt j.isLt hk
    simp [z,basic_X,he]
  refine ⟨t,i.isLt,_,hr,empty 3 (by decide),empty 4 (by decide),?_⟩
  rw [←basic_apply,deriv (.inr ⟨_,rfl⟩) i ht]
  exact hi

lemma second (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 1)
    (ht : t.val < 3) : ∃ D, allowed D ∧ ∃ q, Extra W t D q := by
  have hchoice : ∃ a b : Fin 5, a.val < 3 ∧ b.val < 3 ∧ t ≠ a ∧ t ≠ b ∧ a ≠ b := by
    exact (show ∀ v : Fin 5, v.val < 3 → ∃ a b : Fin 5, a.val < 3 ∧ b.val < 3 ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b
      by decide) t ht
  obtain ⟨a,b,ha,hb,hta,htb,hab⟩ := hchoice
  let z : Fin 3 → Jets5 := ![MvPolynomial.X a,MvPolynomial.X b,time]
  obtain ⟨r,hr,i,hi⟩ := free hp hw z
  let D : Fin 3 → Op := ![basic a,basic b,changeX]
  have ho : allowed (D i) := by
    fin_cases i
    · exact .inr ⟨a,rfl⟩
    · exact .inr ⟨b,rfl⟩
    · exact .inl rfl
  have he k (h1 : k ≠ a) (h2 : k ≠ b) : pderiv k (aeval z r) = 0 := by
    apply constant (D:=basic k) (.inr ⟨_,rfl⟩)
    intro j; fin_cases j <;> simp [z,basic_X,basic_time,h1,h2]
  have hD : ∀ j, D i (z j) = if i = j then 1 else 0 := by
    intro j
    fin_cases i <;> fin_cases j <;> simp [D,z,basic_X,basic_time,time_time,hab,Ne.symm hab] <;>
      rw [changeX_apply,pderivX_X]
  refine ⟨D i,ho,_,hr,he 3 (by omega) (by omega),he 4 (by omega) (by omega),
      ?_,ho.goodOp,he t hta htb⟩
  rw [deriv ho _ hD]
  exact hi


end Absolute
end Rect

end
end Koala7054

end RectAbsoluteTwo7054

section RectAbsoluteLower7054

set_option maxHeartbeats 670000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingAbsoluteLower : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute


def act (D : Op) (f : Poly5) := (pack BaseField).symm (D (pack BaseField f))

lemma packed_act (D : Op) (f : Poly5) :
    pack BaseField (act D f) = D (pack BaseField f) := (pack BaseField).apply_symm_apply _

lemma act_C (g : Poly4) :
    pderivX (rename Fin.castSucc g) = rename Fin.castSucc (Koala7000.StaticDiff.pderivX g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [rename_C,pderivX_C,Koala7000.StaticDiff.pderivX_C,rename_C]
  | add f g hf hg => rw [map_add,pderivX_add,hf,hg,Koala7000.StaticDiff.pderivX_add,map_add]
  | mul_X f i hf =>
    rw [map_mul,rename_X,pderivX_mul,hf,pderivX_X,Koala7000.StaticDiff.pderivX_mul,
      Koala7000.StaticDiff.pderivX_X,map_add,map_mul,map_mul,map_zero,rename_X]

lemma act_eq (f : Poly5) :
    act changeX f =
      ∑ j ∈ Finset.range (f.natDegree+1),
        Polynomial.C (Koala7000.StaticDiff.pderivX (f.coeff j)) * Polynomial.X ^ j := by
  apply (pack BaseField).injective
  rw [packed_act]
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,Derivation.leibniz_pow,
    changeX_apply (MvPolynomial.X 4),pderivX_X,changeX_apply,act_C,map_mul,map_pow,pack_C,pack_X]
  simp [mul_comm]

lemma act_size (hf : Size f C b) {D : Op} (h : allowed D) : Size (act D f) C b := by
  rcases h with rfl | ⟨i,rfl⟩
  case inr => exact lower_size hf i
  rw [act_eq]
  have aux (j : ℕ) (hj : j ∈ range (f.natDegree+1)) :
      Size (Polynomial.C (Koala7000.StaticDiff.pderivX (f.coeff j)) * Polynomial.X ^ j) C b := by
    constructor
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow j).le.trans ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hf.deg))
    intro e
    rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split
    · exact Koala7000.StaticDiff.hasCap4_pderivX (hf.cap j)
    · exact hasCap4_zero _
  generalize he : range (f.natDegree+1) = S at *
  clear he
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact ⟨by simp,by intro j;simpa using hasCap4_zero C⟩
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact sum_size (aux _ (Finset.mem_insert_self _ _)) (ih fun k hk => aux _ (Finset.mem_insert_of_mem hk))




end Ladder
end Rect

end
end Koala7054

end RectAbsoluteLower7054
