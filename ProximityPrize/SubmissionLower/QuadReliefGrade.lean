import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import ProximityPrize.SubmissionLower.QuadTopRecur
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import ProximityPrize.SubmissionLower.QuadEulerGrid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Polynomial.Basic
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
set_option linter.all false
namespace Aster71.Plane.Cubic.Top
open Polynomial
variable {k : Type} [Field k]
set_option maxHeartbeats 950000
private theorem euler_power («Y» : Polynomial k) (m n : ℕ) :
    ((m+1:ℕ):k) * («Y»^m * (Polynomial.X * «Y».derivative)).coeff n =
      (n:k) * («Y»^(m+1)).coeff n := by
  have h : Polynomial.C ((m+1:ℕ):k) * («Y»^m * (Polynomial.X * «Y».derivative)) =
      Polynomial.X * («Y»^(m+1)).derivative := by
    rw [derivative_pow_succ, Nat.cast_succ]
    ring
  rw [← coeff_C_mul, h]
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private theorem diagonal_one {«Y» : Polynomial k} (hz : «Y».coeff 0=0) (hu : «Y».coeff 1=1)
    (n : ℕ) : («Y»^n).coeff n = 1 := by
  obtain ⟨Z₀,rfl⟩ := Polynomial.X_dvd_iff.mpr hz
  have hc : Z₀.coeff 0=1 := (coeff_X_mul Z₀ 0).symm.trans hu
  rw [mul_pow]
  have hh : (Z₀^n).coeff 0=1 := by
    change constantCoeff Z₀ = 1 at hc
    change constantCoeff (Z₀^n)=1
    rw [map_pow, hc, one_pow]
  simpa only [zero_add] using (coeff_X_pow_mul (Z₀^n) n 0).trans hh

variable [CharP k 2130706433]

private theorem small_nonzero (m : ℕ) (hm : 0<m) (hb : m<2130706433) :
    (m:k) ≠ 0 := by
  intro h
  exact (Nat.not_le.mpr hb) (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff k 2130706433 m).mp h))

private theorem separate_cast {a b : ℕ} (ha : a<2130706433) (hb : b<2130706433)
    (h : (a:k)=(b:k)) : a=b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact False.elim (small_nonzero (k:=k) (b-a) (by omega) (by omega)
      (by rw [Nat.cast_sub lt.le,h,sub_self]))
  · exact eq
  exact False.elim (small_nonzero (k:=k) (a-b) (by omega) (by omega)
      (by rw [Nat.cast_sub gt.le,h,sub_self]))

/-- At the first power with a nonzero coefficient, the preceding zero
coefficient forces a resonance between the two constants. -/
private theorem resonance (A B : k) («Y» : Polynomial k) (hz : «Y».coeff 0=0)
    (hu : «Y».coeff 1=1) (he : Polynomial.X^132187 ∣
      (1+Polynomial.C B*«Y»)*(Polynomial.X*«Y».derivative) - («Y»+Polynomial.C A*«Y»^2))
    (n : ℕ) (hpos : 0<n) (hn : n≤132186) (hv : «Y».coeff n=0) :
    ∃ i : ℕ, 2≤ i ∧ i≤n ∧ (i:k)*A=(n:k)*B := by
  by_contra hno
  have vanish : ∀ j : ℕ, j<n → («Y»^(j+1)).coeff n=0 := by
    intro j
    induction j with
    | zero => intro _; simpa using hv
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      by_contra hnext
      let T := Polynomial.X*«Y».derivative
      have hd : («Y»^j*T).coeff n=0 := by
        have h := euler_power «Y» j n
        rw [prev,mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left
          (small_nonzero (j+1) (by omega) (by omega))
      have ident : «Y»^j*((1+Polynomial.C B*«Y»)*T-(«Y»+Polynomial.C A*«Y»^2)) =
          «Y»^j*T + Polynomial.C B*(«Y»^(j+1)*T) -
            («Y»^(j+1)+Polynomial.C A*«Y»^(j+1+1)) := by ring
      have ec := (Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right he («Y»^j))) n (by omega)
      rw [ident,coeff_sub,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
          hd,prev,zero_add,zero_add,sub_eq_zero] at ec
      refine hno ⟨j+1+1,by omega,by omega,mul_right_cancel₀ hnext ?_⟩
      rw [mul_assoc, ← ec, mul_left_comm, euler_power]
      ring
  have h := vanish (n-1) (by omega)
  rw [Nat.sub_add_cancel hpos,diagonal_one hz hu] at h
  exact one_ne_zero h

private theorem incompatible (A B : k) (hne : A≠B)
    {i j l : ℕ} (ia : 2≤ i) (ib : i≤132163)
    (jb : j≤132164) (lb : l≤132186)
    (hi : (i:k)*A=132163*B) (hj : (j:k)*A=132164*B) (hl : (l:k)*A=132186*B) :
    False := by
  have ha : A≠0 := by
    intro h
    have h' : (132163:k)≠0 := by
      simpa using (small_nonzero (k:=k) 132163 Dp Dp)
    rw [h,mul_zero,eq_comm] at hi
    exact hne (h.trans ((mul_eq_zero.mp hi).resolve_left h').symm)
  have step : 23*j=l+22*i := by
    apply separate_cast (k:=k) (by omega) (by omega)
    apply mul_right_cancel₀ ha
    push_cast
    rw [add_mul, mul_assoc, mul_assoc, hi, hj, hl]
    ring
  have offset : 132163*(j+6000-i)=i+132163*6000 := by
    apply separate_cast (k:=k) (by omega) (by omega)
    apply mul_right_cancel₀ ha
    rw [Nat.cast_mul,Nat.cast_sub (show i≤j+6000 by omega)]
    push_cast
    rw [mul_assoc,sub_mul,add_mul,add_mul,hi,hj]
    ring
  have step' : j=i+1 := by omega
  rw [step',Nat.cast_add,Nat.cast_one,add_mul,hi,one_mul] at hj
  apply hne
  exact add_left_cancel (show 132163*B+A=132163*B+B by rw [hj];ring)

theorem survives (A B : k) («Y» : Polynomial k) (hne : A≠B)
    (hz : «Y».coeff 0=0) (hu : «Y».coeff 1=1)
    (he : Polynomial.X^132187 ∣
      (1+Polynomial.C B*«Y»)*(Polynomial.X*«Y».derivative) - («Y»+Polynomial.C A*«Y»^2)) :
    ∃ n : ℕ, 132163≤n ∧ n≤132186 ∧ «Y».coeff n≠0 := by
  by_contra h
  have van (n : ℕ) (hl : 132163≤n) (hr : n≤132186) : «Y».coeff n=0 :=
    by by_contra hn; exact h ⟨n, hl, hr, hn⟩
  obtain ⟨i,ia,ib,hi⟩ := resonance A B «Y» hz hu he 132163 Dp Dp
    (van _ Dp Dp)
  obtain ⟨j,_,jb,hj⟩ := resonance A B «Y» hz hu he 132164 Dp Dp
    (van _ Dp Dp)
  obtain ⟨l,_,lb,hl⟩ := resonance A B «Y» hz hu he 132186 Dp Dp
    (van _ Dp Dp)
  push_cast at hi hj hl
  exact incompatible A B hne ia ib jb lb hi hj hl

end Aster71.Plane.Cubic.Top
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000
section
namespace Simple
open MvPolynomial
variable {k ι κ : Type} [Field k]

open Finset
abbrev Four (k : Type) [Field k] := MvPolynomial (Fin 4) k
abbrev Idx := (ℕ × ℕ) × ℕ
variable {D N : Four k} {Γ : Finset ι} {S T v : ι → k} {δ : ι → Polynomial k}
    {j : ℕ}

def pick (P : Four k) (a b : ℕ) : PairPoly k :=
  ∑ m∈P.support, if m 0=a ∧ m 1=b then
    C (P.coeff m) * «X» 0 ^ m 2 * «X» 1 ^ m 3 else 0

def narrow (P : Four k) : Prop := degreeOf 2 P ≤ 1 ∧ degreeOf 3 P ≤ 1

def applyTo (f : Polynomial k) (s t : k) : Four k →+* Polynomial k :=
  eval₂Hom Polynomial.C ![Polynomial.X, f, Polynomial.C s, Polynomial.C t]

def bounds (P : Four k) : Finset (ℕ × ℕ) := P.support.image (fun m => (m 0,m 1))

def plane (D N : Four k) : Finset (ℕ × ℕ) :=
  bounds D ∪ bounds N ∪ {(0,0),(1,0),(0,1),(0,2)}

theorem pick_bound (h : narrow N) (a b : ℕ) (l : Fin 2) : degreeOf l (pick N a b) ≤ 1 := by
  unfold pick
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  split
  · have hx := (monomial_le_degreeOf 2 hm).trans h.1
    have hy := (monomial_le_degreeOf 3 hm).trans h.2
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add
      ((degreeOf_C_mul_le ..).trans (degreeOf_pow_le ..))
      (degreeOf_pow_le ..)).trans ?_)
    fin_cases l <;> simp [degreeOf_X_of_ne (by decide : (0:Fin 2) ≠ 1),
      degreeOf_X_of_ne (by decide : (1:Fin 2) ≠ 0)] <;> omega
  · simp

private theorem apply_term (s t : k) (f : Polynomial k)
    (m : Fin 4 →₀ ℕ) (a : k) :
    applyTo f s t (monomial m a) =
      Polynomial.C (eval ![s,t] (C a * «X» 0 ^ m 2 * «X» 1 ^ m 3)) *
        (Polynomial.X^(m 0) * f^(m 1)) := by
  rw [applyTo,eval₂Hom_monomial,Finsupp.prod_fintype]
  · simp [Fin.prod_univ_succ]
    ring
  · intro i
    exact pow_zero _

theorem collect (P : Four k) (s t : k) (f : Polynomial k) {L : Finset (ℕ×ℕ)}
    (hl : bounds P ⊆ L) :
    applyTo f s t P = ∑ x∈L, Polynomial.C (eval ![s,t] (pick P x.1 x.2)) *
        (Polynomial.X^(x.1) * f^(x.2)) := by
  calc
    _ = ∑ m∈P.support, applyTo f s t (monomial m (P.coeff m)) := by
      rw [← map_sum,← MvPolynomial.as_sum]
    _ = _ := by
      simp only [pick,map_sum,Finset.sum_mul]
      rw [Finset.sum_comm (s:=L)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have he : (m 0,m 1) ∈ L := hl (Finset.mem_image_of_mem (fun m => (m 0,m 1)) hm)
      rw [Finset.sum_eq_single_of_mem (m 0,m 1) he]
      · rw [if_pos (by simp),apply_term]
      · intro x _ hx
        rw [if_neg (fun h => hx (Prod.ext h.1.symm h.2.symm)),map_zero,map_zero,zero_mul]

def ar (u : Idx) := u.1.1
def br (u : Idx) := u.1.2
def cr (u : Idx) := u.2

def coeffR (D N : Four k) (u : Idx) :=
  if cr u=0 then pick N (ar u) (br u) else -pick D (ar u) (br u)
def allSet (D N : Four k) : Finset Idx := (plane D N).product {0,1}
def rest (D N : Four k) : Finset Idx :=
  (allSet D N).filter (fun u => 2 ≤ ar u + br u + cr u)

theorem rest_bound (hd : narrow D) (hn : narrow N) :
    ∀ u∈rest D N, 2 ≤ ar u + br u + cr u ∧ (∀ l, degreeOf l (coeffR D N u) ≤ 1) := by
  intro u hu
  refine ⟨(mem_filter.mp hu).2, fun l => ?_⟩
  rw [coeffR]
  split
  · exact pick_bound hn _ _ _
  · rw [degreeOf_neg]
    exact pick_bound hd _ _ _



end Simple
end
section
namespace Simple
open MvPolynomial
variable {k ι κ : Type} [Field k]

open Finset


variable {D N : Four k} {Γ : Finset ι} {S T v : ι → k} {δ : ι → Polynomial k}
    {j : ℕ}

def item (D N : Four k) (f : Polynomial k) (s t : k) (u : Idx) :=
  Polynomial.C (eval ![s,t] (coeffR D N u)) * product (ar u) (br u) (cr u) f

def linearSet : Finset Idx := {((0,0),0),((1,0),0),((0,1),0),((0,0),1)}

theorem decomp (D N : Four k) :
    allSet D N = rest D N ∪ linearSet := by
  ext u
  obtain ⟨⟨a,b⟩,c⟩ := u
  by_cases hh : 2 ≤ a+b+c
  · simp [rest,linearSet,ar,br,cr,hh]
    <;> grind
  · have hu : a=0 ∧ b=0 ∧ c=0 ∨ a=1 ∧ b=0 ∧ c=0 ∨
        a=0 ∧ b=1 ∧ c=0 ∨ a=0 ∧ b=0 ∧ c=1 := by omega
    rcases hu with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [allSet,linearSet,plane]

theorem separate (D N : Four k) : Disjoint (rest D N) linearSet := by
  apply Finset.disjoint_left.mpr
  intro u hu h
  have hr := (mem_filter.mp hu).2
  simp only [linearSet,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact (by decide : ¬ 2≤0) (by norm_num [ar,br,cr] at hr)

theorem total (D N : Four k) (f : Polynomial k) (s t : k) :
    ∑ u∈allSet D N, item D N f s t u =
    applyTo f s t N - applyTo f s t D * theta f := by
  change ∑ u∈plane D N ×ˢ ({0,1}:Finset ℕ),item D N f s t u = _
  rw [sum_product,collect N s t f
    (show bounds N ⊆ plane D N from fun x hx => by simp [plane,hx]),
    collect D s t f (show bounds D ⊆ plane D N from fun x hx => by simp [plane,hx]),
    sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp [item,coeffR,ar,br,cr,product,euler,theta]
  ring

theorem tail_eq (f : Polynomial k) (s t : k) (h₀ : pick N 0 0 = 0)
    (hj : pick N 0 1 = C (j:k) * pick D 0 0) :
    Polynomial.C (eval ![s,t] (pick D 0 0)) *
        (theta f - Polynomial.C (j:k) * f) -
        ∑ u∈rest D N,item D N f s t u =
      applyTo f s t D * theta f - applyTo f s t N +
        Polynomial.C (eval ![s,t] (pick N 1 0)) * Polynomial.X := by
  have hh := total D N f s t
  rw [decomp,Finset.sum_union (separate D N)] at hh
  have hj' : ∑ u∈linearSet, item D N f s t u =
      Polynomial.C (eval ![s,t] (pick N 1 0)) * Polynomial.X -
      Polynomial.C (eval ![s,t] (pick D 0 0)) * (theta f - Polynomial.C (j:k)*f) := by
    simp [linearSet,item,coeffR,ar,br,cr,product,euler,theta,h₀,hj]
    ring
  rw [hj'] at hh
  linear_combination -hh


end Simple
end
end Aster71.Plane.QuadTaylor.Euler
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
abbrev Bi (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev incl : Bi k →+* Tri k := (rename Fin.castSucc).toRingHom
def expand : Polynomial (Bi k) →+* Tri k := Polynomial.eval₂RingHom incl («X» 2)
def back : Tri k →+* Polynomial (Bi k) :=
  eval₂Hom (Polynomial.C.comp C) ![Polynomial.C («X» 0), Polynomial.C («X» 1), Polynomial.X]

theorem incl_no (P : Bi k) : degreeOf 2 (incl P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [incl]
  | add P Q hp hq =>
    rw [map_add]
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_add_le 2 (incl P) (incl Q)).trans (by rw [hp,hq];decide)
  | mul_X P i hp =>
    rw [map_mul]
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_mul_le ..).trans
    rw [hp,zero_add]
    change degreeOf 2 (rename Fin.castSucc («X» i:Bi k)) ≤ _
    rw [rename_X,degreeOf_X_of_ne (by fin_cases i <;> decide)]

theorem incl_bound {M : Mode} (ho : M ≠ .euler) {b : ℕ} {P : Bi k}
    (h : ∀ i, degreeOf i P ≤ b) (j : ℕ) : Row M b j (incl P) := by
  have h₀ : degreeOf 0 (incl P) ≤ b :=
    (degreeOf_rename_of_injective (p:=P) (Fin.castSucc_injective 2) (0:Fin 2)).le.trans (h 0)
  have h₁ : degreeOf 1 (incl P) ≤ b :=
    (degreeOf_rename_of_injective (p:=P) (Fin.castSucc_injective 2) (1:Fin 2)).le.trans (h 1)
  refine ⟨incl_no P,?_,?_⟩
  · cases M <;> simp [Mode.width] at * <;> omega
  · simpa [ho]

theorem incl_eval (P : Bi k) (S T v : k) :
    eval ![S,T,v] (incl P) = eval ![S,T] P := by
  change eval _ (rename Fin.castSucc P) = _
  rw [eval_rename]
  congr 2
  ext i
  fin_cases i <;> rfl

theorem expand_eval (F : Polynomial (Bi k)) (S T v : k) :
    eval ![S,T,v] (expand F) = Polynomial.eval₂ (eval ![S,T]) v F := by
  change eval _ (Polynomial.eval₂ incl («X» 2) F) = _
  rw [Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range]
  simp only [map_sum,map_mul,incl_eval,map_pow,eval_X]
  rfl

theorem expand_back (F : Polynomial (Bi k)) : back (expand F) = F := by
  have h : back.comp (incl (k:=k)) = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [incl,back]
    · intro i
      simp [incl,back]
      fin_cases i <;> rfl
  have hh : (back (k:=k)).comp expand = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro P
      change back (Polynomial.eval₂ incl («X» 2) (Polynomial.C P)) = Polynomial.C P
      rw [Polynomial.eval₂_C]
      exact DFunLike.congr_fun h _
    · change back (Polynomial.eval₂ incl («X» 2) Polynomial.X) = Polynomial.X
      simp [back]
  exact DFunLike.congr_fun hh F

theorem expand_mem (M : Mode) (d : Bi k) (n : ℕ) (F : Polynomial (Bi k))
    (hl : F.natDegree ≤ M.last n)
    (hr : ∀ j ≤ F.natDegree, ∃ (B : Bi k) (l : ℕ), l ≤ M.budget n j ∧
      l ≤ n-1 ∧ Row M l j (incl B) ∧ F.coeff j = d^(n-1-l) * B) :
    ρ (incl d) (expand F) * inv (incl d) ^ (n-1) ∈ rows M (incl d) n := by
  change ρ _ (Polynomial.eval₂ incl («X» 2) F) * _ ∈ _
  rw [Polynomial.eval₂_eq_sum_range,map_sum,sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨B,l,h₁,h₂,h₃,h₄⟩ := hr i h
  have e : ρ (incl d) (incl d) ^ (n-1-l) * inv (incl d) ^ (n-1) = inv (incl d)^l := by
    conv_lhs => right;arg 2;rw [←Nat.sub_add_cancel h₂]
    rw [pow_add,←mul_assoc,←mul_pow,denom,one_pow,one_mul]
  convert place (d:=incl d) (h.trans hl) h₁ h₃ using 1
  rw [h₄]
  simp only [piece,map_mul,map_pow]
  rw [←e]
  ring

theorem standard (M : Mode) (ho : M≠.euler) (d : Bi k) (n : ℕ) (F : Polynomial (Bi k))
    (hl : F.natDegree ≤ M.last n)
    (hw : ∀ j i, degreeOf i (F.coeff j) ≤ n-1)
    (ht : M=.tight → ∀ j, ∃ B : Bi k, (∀ i,degreeOf i B ≤ n-(j+1)/2) ∧
      F.coeff j=d^((j-1)/2)*B) :
    ρ (incl d) (expand F) * inv (incl d) ^ (n-1) ∈ rows M (incl d) n := by
  refine expand_mem M d n F hl ?_
  intro j hj
  by_cases h : M=.tight ∧ 0<j
  · obtain ⟨rfl,hj'⟩ := h
    obtain ⟨B,hB,hb⟩ := ht rfl j
    simp only [Mode.last] at hl
    refine ⟨B,n-(j+1)/2,le_rfl,by omega,incl_bound ho hB _,?_⟩
    rw [hb,show n-1-(n-(j+1)/2) = (j-1)/2 by omega]
  · refine ⟨F.coeff j,n-1,?_,le_rfl,incl_bound ho (hw j) _,by simp⟩
    cases M <;> simp [Mode.budget] at * <;> omega
end Aster71.Plane.Cubic.Grid
end
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Plane.Cubic.Top
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k]
local notation "B" => MvPolynomial (Fin 2) k
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
open Polynomial in
private theorem linked (p q : Polynomial k) (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1)
    (hz : ∀ x : k, p.eval x = 0 → q.eval x = 0)
    (ht : p.coeff 1 = 0 → q.coeff 1 = 0) (x y : k) :
    p.eval x * q.eval y = p.eval y * q.eval x := by
  have h₀ (z : k) : p.eval z = p.coeff 1*z+p.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hp]
    simp
  have h₁ (z : k) : q.eval z = q.coeff 1*z+q.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hq]
    simp
  rw [h₀,h₀,h₁,h₁]
  by_cases h : p.coeff 1=0
  · rw [ht h,h]; simp
  have e := hz (-p.coeff 0/p.coeff 1) (by rw [h₀];field_simp;ring)
  rw [h₁] at e
  field_simp at e
  linear_combination (x-y)*e

private def ray (i : Fin 2) (a : k) : B →+* Polynomial k :=
  eval₂Hom pc (fun j => if i=j then px else pc a)

private theorem budget (i : Fin 2) (a : k) (P : B) :
    (ray i a P).natDegree ≤ P.degreeOf i := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine (Polynomial.natDegree_sum_le ..).trans (Finset.sup_le fun j hj => ?_)
  simp only [Function.comp_apply]
  rw [ray,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_two]
  refine (Polynomial.natDegree_mul_le ..).trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  refine (Polynomial.natDegree_mul_le ..).trans ?_
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  refine le_trans ?_ (monomial_le_degreeOf i hj)
  fin_cases i <;> simp

private theorem along (i : Fin 2) (a b : k) (P : B) :
    (ray i a P).eval b = eval (fun j => if i=j then b else a) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [ray]
  | add _ _ hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X _ j h => rw [map_mul,Polynomial.eval_mul,h,map_mul];by_cases he : i=j <;> simp [ray,he]

private theorem restrict (a x y : k) (P : B) :
    eval ![x,y] (eval₂Hom C ![C a,«X» 1] P) = eval ![a,y] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X _ j h => rw [map_mul,map_mul,h,map_mul];fin_cases j <;> simp

theorem witness [Infinite k] {D G : B}
    (hD : ∀ i, degreeOf i D ≤ 1) (hG : ∀ i, degreeOf i G ≤ 1)
    (hd : D ≠ 0) (hne : ¬∃ c : k, G = C c*D) :
    ∃ (η : B →+* Polynomial k) (e : ℕ),
      (∀ a : k, η (C a)=pc a) ∧
      (∀ (n : ℕ) {P : B}, (∀ i, degreeOf i P≤n) → (η P).natDegree≤e*n) ∧
      (η D).coeff e=0 ∧ (η G).coeff e≠0 := by
  by_contra hall
  have hz (x : Fin 2 → k) (hx : eval x D=0) : eval x G=0 := by
    by_contra hn
    apply hall
    exact ⟨Polynomial.C.comp (eval x),0,by simp,by simp,by simp [hx],by simp [hn]⟩
  have ht (i : Fin 2) (a : k) (h : (ray i a D).coeff 1=0) :
      (ray i a G).coeff 1=0 := by
    by_contra hn
    apply hall
    exact ⟨ray i a,1,by simp [ray],fun n P hp => (budget i a P).trans
      ((hp i).trans (by rw [one_mul])),h,hn⟩
  have hl (i : Fin 2) (a x y : k) :=
    linked _ _ ((budget i a D).trans (hD i)) ((budget i a G).trans (hG i))
      (fun t ht => by rw [along] at ht ⊢;exact hz _ ht) (ht i a) x y
  have hbase : ∃ z : Fin 2 → k, eval z D≠0 := by
    by_contra! h
    exact hd (MvPolynomial.funext fun z => by rw [map_zero,h])
  obtain ⟨z,hz⟩ := hbase
  let a := z 0
  let b := z 1
  have he : z = ![a,b] := by funext i;fin_cases i <;> rfl
  rw [he] at hz
  let L : B := eval₂Hom C ![C a,«X» 1] D
  have hn : L≠0 := by
    intro h
    exact hz (by rw [←restrict a a b];change eval ![a,b] L=0;rw [h,map_zero])
  have h0 (a x : k) : (fun j : Fin 2 => if 0=j then x else a)=![x,a] := by
    funext j;fin_cases j <;> simp
  have h1 (a x : k) : (fun j : Fin 2 => if 1=j then x else a)=![a,x] := by
    funext j;fin_cases j <;> simp
  have hu : L*(C (eval ![a,b] D)*G)=L*(C (eval ![a,b] G)*D) := by
    apply MvPolynomial.funext
    intro t
    let x := t 0
    let y := t 1
    have htw : t=![x,y] := by funext j;fin_cases j <;> rfl
    rw [htw,map_mul,map_mul,map_mul,map_mul,eval_C,eval_C]
    unfold L
    rw [restrict]
    have hu₀ := hl 0 y a x
    have hu₁ := hl 1 a b y
    simp only [along,h0] at hu₀
    simp only [along,h1] at hu₁
    linear_combination eval ![a,b] D*hu₀ + eval ![x,y] D*hu₁
  refine hne ⟨(eval ![a,b] D)⁻¹*eval ![a,b] G,?_⟩
  rw [map_mul,mul_assoc,←mul_left_cancel₀ hn hu,←mul_assoc,←map_mul,inv_mul_cancel₀ hz,map_one,one_mul]

end Aster71.Plane.Cubic.Top
end
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic.Top
open MvPolynomial Finset
open Grid (Bi)
open QuadTaylor.Euler (theta theta_coeff)

variable {k κ : Type} [Field k] {D : Bi k}
    {R : κ → Bi k} {a b c : κ → ℕ} {γ : Finset κ}

def part (R : κ → Bi k) (a b c : κ → ℕ) (γ : Finset κ) (i : ℕ) : Bi k :=
  ∑ u∈γ, if a u=0 ∧ b u+c u=2 ∧ c u=i then R u else 0

def delta (R : κ → Bi k) (a b c : κ → ℕ) (γ : Finset κ) : Bi k :=
  part R a b c γ 0 + part R a b c γ 1


theorem vanishes (A B : k) («Y» : Polynomial k)
    (hz : «Y».coeff 0=0)
    (hr : ∀ n : ℕ,1<n → n≤132186 →
      ((n:k)-1)*«Y».coeff n =
        A*(«Y»^2).coeff n + B*(«Y» * theta «Y»).coeff n) :
    Polynomial.X^132187 ∣
      (1+Polynomial.C (-B)*«Y»)*(Polynomial.X*«Y».derivative) - («Y»+Polynomial.C A*«Y»^2) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  have h : ((n:k)-1)*«Y».coeff n = A*(«Y»^2).coeff n + B*(«Y» * theta «Y»).coeff n := by
    by_cases hn' : 1<n
    · exact hr n hn' (by omega)
    · have hv : Polynomial.X^2 ∣ «Y»^2 := pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr hz) 2
      have hd : Polynomial.X^2 ∣ «Y» * theta «Y» := by
        rw [pow_two]
        exact mul_dvd_mul (Polynomial.X_dvd_iff.mpr hz) (dvd_mul_right _ _)
      have h₁ := Polynomial.X_pow_dvd_iff.mp hv n (by omega)
      have h₂ := Polynomial.X_pow_dvd_iff.mp hd n (by omega)
      rw [h₁,h₂]
      rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> simp [hz]
  change ((1+Polynomial.C (-B)*«Y»)*theta «Y» - («Y»+Polynomial.C A*«Y»^2)).coeff n = 0
  rw [add_mul,one_mul,mul_assoc,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,theta_coeff]
  linear_combination h


theorem top_product {U V L : Polynomial k} {e n t : ℕ}
    (hd : U.natDegree ≤ e) (hu : U.coeff e = 0) (hv : V.natDegree ≤ e)
    (ht : 2≤t) (hn : t≤n) (hL : L.natDegree ≤ e*n-t*e) :
    (U^(t-2)*V*L).coeff (e*n-e) =
      if t=2 then V.coeff e * L.coeff (e*n-t*e) else 0 := by
  have h : e*n-e = (t-1)*e + (e*n-t*e) := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_left e hn
    rw [Nat.mul_comm e t] at this
    have := Nat.mul_le_mul_right e (show 1≤t by omega)
    rw [one_mul] at this
    omega
  rw [h]
  by_cases eq : t=2
  · subst t
    simpa using Polynomial.coeff_mul_add_eq_of_natDegree_le hv hL
  · rw [if_neg eq]
    have hf : (U^(t-2)*V).natDegree ≤ (t-1)*e := by
      refine (Polynomial.natDegree_mul_le ..).trans ?_
      have hpow := Polynomial.natDegree_pow_le_of_le (t-2) hd
      rw [show t-1=t-2+1 by omega,add_mul,one_mul]
      exact Nat.add_le_add hpow hv
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hf hL]
    have heq : (U^(t-2)*V).coeff ((t-1)*e) = 0 := by
      rw [show t-2=t-3+1 by omega,pow_succ,mul_comm _ U,mul_assoc,
        show t-1=1+(t-3+1) by omega,add_mul,one_mul]
      have hh : (U^(t-3)*V).natDegree ≤ (t-3+1)*e := by
        rw [add_mul,one_mul]
        exact (Polynomial.natDegree_mul_le ..).trans
          (Nat.add_le_add ((Polynomial.natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd)) hv)
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hd hh,hu,zero_mul]
    rw [heq,zero_mul]
end Aster71.Plane.Cubic.Top
