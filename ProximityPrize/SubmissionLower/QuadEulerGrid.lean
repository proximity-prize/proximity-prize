import ProximityPrize.SubmissionLower.QuadCubic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Choose
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import ProximityPrize.SubmissionLower.TwinJetFlow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
import ArkLib.Data.MvPolynomial.WeightedDegree
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cubic.Grid
section
open MvPolynomial Module Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
section
abbrev Tri (k : Type) [Field k] := MvPolynomial (Fin 3) k
inductive Mode | full | half | tight | euler
  deriving DecidableEq
def Mode.last : Mode → ℕ → ℕ
  | .full | .tight => fun n => n
  | .half | .euler => fun n => n/2

def Mode.budget : Mode → ℕ → ℕ → ℕ
  | .tight => fun n j => n - (j+1)/2
  | _ => fun n _ => n

def Mode.width : Mode → ℕ → ℕ
  | .euler => fun b => 2*b
  | _ => id

def Mode.height : Mode → ℕ → ℕ → ℕ
  | .euler => fun b j => b-2*j
  | _ => fun b _ => b

def Mode.rate : Mode → ℕ
  | .full => 6
  | .half | .euler => 3
  | .tight => 4

variable {k : Type} [Field k]
def Row (M : Mode) (b j : ℕ) (A : Tri k) : Prop :=
  degreeOf 2 A = 0 ∧ degreeOf 0 A ≤ M.width b ∧
    (if M = .euler then 2*j else 0) + degreeOf 1 A ≤ b

abbrev RingAt (d : Tri k) := Localization.Away d
abbrev ρ (d : Tri k) := algebraMap (Tri k) (RingAt d)
abbrev inv (d : Tri k) : RingAt d := IsLocalization.Away.invSelf d

def piece (d : Tri k) (b j : ℕ) (A : Tri k) : RingAt d :=
  ρ d A * inv d ^ b * ρ d («X» 2) ^ j

def rows (M : Mode) (d : Tri k) (n : ℕ) : Submodule k (RingAt d) :=
  Submodule.span k { f | ∃ j b A, j ≤ M.last n ∧ b ≤ M.budget n j ∧ Row M b j A ∧
    f = piece d b j A }

variable {M : Mode} {d : Tri k} {n m j b : ℕ} {A : Tri k}

theorem place (hj : j ≤ M.last n) (hb : b ≤ M.budget n j) (ha : Row M b j A) :
    piece d b j A ∈ rows M d n :=
  Submodule.subset_span ⟨j,b,A,hj,hb,ha,rfl⟩

theorem mono (M : Mode) (d : Tri k) : Monotone (rows M d) := by
  intro a b hab
  apply Submodule.span_le.mpr
  rintro _ ⟨j,c,F,hj,hc,hF,rfl⟩
  exact place (by cases M <;> simp only [Mode.last] at * <;> omega)
    (by cases M <;> simp only [Mode.budget] at * <;> omega) hF

theorem one (M : Mode) (d : Tri k) : (1:RingAt d) ∈ rows M d 0 := by
  have h : Row M 0 0 (1:Tri k) := by simp [Row]
  simpa [piece] using (place (d:=d) (n:=0) (Nat.zero_le _) (Nat.zero_le _) h)

theorem Row.times {l c : ℕ} {B : Tri k} (ha : Row M b j A) (hb : Row M c l B) :
    Row M (b+c) (j+l) (A*B) := by
  obtain ⟨h₂,h₀,h₁⟩ := ha
  obtain ⟨i₂,i₀,i₁⟩ := hb
  refine ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_),
    (degreeOf_mul_le _ _ _).trans ?_,?_⟩
  · omega
  · cases M <;> simp only [Mode.width,id_eq] at * <;> omega
  · have := degreeOf_mul_le 1 A B
    by_cases e : M = .euler <;> simp only [e,↓reduceIte] at * <;> omega

theorem multiply {f g : RingAt d} (hf : f ∈ rows M d n) (hg : g ∈ rows M d m) :
    f*g ∈ rows M d (n+m) := by
  unfold rows at hf hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,c,P,hi,hc,hP,rfl⟩ := hx
    obtain ⟨l,a,Q,hl,ha,hQ,rfl⟩ := hy
    have hij : i+l ≤ M.last (n+m) := by
      cases M <;> simp only [Mode.last] at * <;> omega
    have hca : c+a ≤ M.budget (n+m) (i+l) := by
      cases M <;> simp only [Mode.last,Mode.budget] at * <;> omega
    convert place (d:=d) hij hca (hP.times hQ) using 1
    simp only [piece,pow_add,map_mul]
    ring
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h i => rw [add_mul]; exact Submodule.add_mem _ h i
  | add_right _ _ _ _ _ _ h i => rw [mul_add]; exact Submodule.add_mem _ h i
  | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem denom (d : Tri k) : ρ d d * inv d = 1 :=
  IsLocalization.Away.mul_invSelf d

theorem inv_unit (d : Tri k) : IsUnit (inv d) :=
  ⟨⟨inv d, ρ d d, by rw [mul_comm,denom], denom d⟩,rfl⟩

theorem numerator (M : Mode) (d : Tri k) (F : Tri k) :
    ∃ n b, inv d^b * ρ d F ∈ rows M d n := by
  have hu : inv d ∈ rows M d 1 := by
    have h : Row M 1 0 (1:Tri k) := by simp [Row]
    simpa [piece] using (place (d:=d) (n:=1) (Nat.zero_le _)
      (by cases M <;> decide) h)
  have hall (l : ℕ) : inv d ^ l ∈ rows M d l := by
    induction l with
    | zero => simpa using one M d
    | succ l ih => rw [pow_succ]; exact multiply ih hu
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,0,?_⟩
    simpa [piece] using (place (d:=d) (n:=0) (j:=0) (b:=0) (M:=M)
      (Nat.zero_le _) (Nat.zero_le _) (A:=C a) (by simp [Row]))
  | add P Q ih jh =>
    obtain ⟨n,b,hb⟩ := ih
    obtain ⟨m,c,hc⟩ := jh
    refine ⟨max (c+n) (b+m), b+c, ?_⟩
    rw [map_add,mul_add]
    apply Submodule.add_mem
    · rw [add_comm b c,pow_add,mul_assoc]
      exact mono M d (le_max_left ..) (multiply (hall c) hb)
    · rw [pow_add,mul_assoc]
      exact mono M d (le_max_right ..) (multiply (hall b) hc)
  | mul_X P i ih =>
    obtain ⟨n,b,hb⟩ := ih
    by_cases hi : i=2
    · subst i
      have hx : inv d^2 * ρ d («X» 2) ∈ rows M d 3 := by
        have h : Row M 2 1 (1:Tri k) := by cases M <;> simp [Row]
        simpa [piece] using (place (d:=d) (n:=3)
          (by cases M <;> decide) (by cases M <;> decide) h)
      refine ⟨n+3,b+2,?_⟩
      convert multiply hb hx using 1
      rw [pow_add,map_mul]
      ring
    · have hx : inv d * ρ d («X» i) ∈ rows M d 1 := by
        have h : Row M 1 0 («X» i:Tri k) := by
          cases M <;> simp [Row,Mode.width,degreeOf_X,Ne.symm hi] <;> split_ifs <;> decide
        simpa [piece,mul_comm] using (place (d:=d) (n:=1) (Nat.zero_le _)
          (by cases M <;> decide) h)
      refine ⟨n+1,b+1,?_⟩
      convert multiply hb hx using 1
      rw [pow_succ,map_mul]
      ring
end
section
def slots (M : Mode) (n : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (range (M.last n + 1)).sigma fun j =>
    range (M.width (M.budget n j)+1) ×ˢ range (M.height (M.budget n j) j+1)

variable {k : Type} [Field k] {d : Tri k}
  {M : Mode} {n j b : ℕ} {A : Tri k}

def basisRow (M : Mode) (d : Tri k) (n : ℕ) (w : Σ _ : ℕ, ℕ × ℕ) : RingAt d :=
  piece d (M.budget n w.1) w.1 («X» 0 ^ w.2.1 * «X» 1 ^ w.2.2)

theorem normalize (hd : Row M 1 0 d) (hA : Row M b j A)
    (hb : b ≤ M.budget n j) :
    ∃ B, Row M (M.budget n j) j B ∧ piece d b j A = piece d (M.budget n j) j B := by
  let r := M.budget n j - b
  have hr : b + r = M.budget n j := Nat.add_sub_of_le hb
  have hpow (l : ℕ) : Row M l 0 (d^l) := by
    induction l with
    | zero => simp [Row]
    | succ l ih => rw [pow_succ]; exact ih.times hd
  refine ⟨A*d^r,?_,?_⟩
  · rw [←hr]
    exact hA.times (hpow r)
  · rw [←hr]
    simp only [piece,map_mul,pow_add]
    have h : ρ d d ^ r * inv d ^ r = 1 := by rw [←mul_pow,denom,one_pow]
    calc
      _ = ρ d A * inv d ^ b * ρ d («X» 2) ^ j * (ρ d d ^ r * inv d ^ r) := by rw [h,mul_one]
      _ = _ := by simp only [map_pow];ring

theorem upper (hd : Row M 1 0 d) (n : ℕ) :
    rows M d n ≤ Submodule.span k (Set.range fun w : ↥(slots M n) => basisRow M d n w.val) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,b,F,hj,hb,hF,rfl⟩
  obtain ⟨B,hB,he⟩ := normalize hd hF hb
  rw [he]
  change piece _ _ _ _ ∈ Submodule.span k _
  rw [B.as_sum]
  simp only [piece,map_sum,sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have h₀ : i 0 ≤ M.width (M.budget n j) := (monomial_le_degreeOf _ hi).trans hB.2.1
  have h₁ : i 1 ≤ M.height (M.budget n j) j := by
    have ht := hB.2.2
    have := monomial_le_degreeOf 1 hi
    cases M <;> simp [Mode.height] at * <;> omega
  have h₂ : i 2 = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hi).trans hB.1.le)
  let w : ↥(slots M n) := ⟨⟨j,i 0,i 1⟩,by
    simp only [slots,mem_sigma,mem_product,mem_range,Nat.lt_succ_iff]
    exact ⟨hj,h₀,h₁⟩⟩
  have hw : basisRow M d n w.val ∈ Submodule.span k
      (Set.range fun t : ↥(slots M n) => basisRow M d n t.val) :=
    Submodule.subset_span ⟨w,rfl⟩
  convert Submodule.smul_mem _ (B.coeff i) hw using 1
  have ha : ρ d (C (B.coeff i)) = algebraMap k (RingAt d) (B.coeff i) :=
    (IsScalarTower.algebraMap_apply k (Tri k) (RingAt d) _).symm
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),
    Fin.prod_univ_three,map_mul,ha,Algebra.smul_def]
  change _ = _ * (ρ d («X» 0 ^ i 0 * «X» 1 ^ i 1) * inv d ^ M.budget n j * ρ d («X» 2) ^ j)
  rw [h₂,pow_zero,mul_one]
  ring

theorem finite (hd : Row M 1 0 d) (n : ℕ) : Module.Finite k (rows M d n) := by
  letI : Module.Finite k (Submodule.span k (Set.range fun w : ↥(slots M n) =>
      basisRow M d n w.val)) := Module.Finite.span_of_finite k (Set.finite_range _)
  exact Module.Finite.of_injective (Submodule.inclusion (upper hd n))
    (Submodule.inclusion_injective _)

theorem bound (hd : Row M 1 0 d) (n : ℕ) : finrank k (rows M d n) ≤ (slots M n).card := by
  letI : Module.Finite k (Submodule.span k (Set.range fun w : ↥(slots M n) =>
      basisRow M d n w.val)) := Module.Finite.span_of_finite k (Set.finite_range _)
  refine (Submodule.finrank_mono (upper hd n)).trans ?_
  simpa [Set.finrank] using (finrank_range_le_card (R:=k) (fun w : ↥(slots M n) => basisRow M d n w.val))

def grid (d : Tri k) (M : Mode) (hd : Row M 1 0 d) : Filtered k (RingAt d) where
  W := rows M d
  finite := finite hd
  mono := mono M d
  one := one M d
  mul := multiply
  all := by
    intro F
    obtain ⟨r,A,e⟩ := IsLocalization.Away.surj d F
    obtain ⟨n,b,h⟩ := numerator M d A
    refine ⟨n,inv d ^ b * ρ d d ^ r,((inv_unit d).pow _).mul ?_,?_⟩
    · exact (show IsUnit (ρ d d) from ⟨⟨_,_,denom d,by rw [mul_comm,denom]⟩,rfl⟩).pow _
    · rw [mul_assoc,mul_comm _ F]
      change inv d ^ b * (F * (algebraMap (Tri k) (RingAt d)) d ^ r) ∈ _
      rw [e]
      exact h

theorem axis (d : Tri k) (M : Mode) (i : Fin 3) :
    ∃ (u : RingAt d), IsUnit u ∧ u ∈ rows M d 2 ∧ u * ρ d («X» i) ∈ rows M d 2 := by
  by_cases hi : i=2
  · subst i
    let r : ℕ := M.budget 2 1
    refine ⟨inv d ^ r,(inv_unit d).pow _,?_,?_⟩
    · simpa [piece] using (place (d:=d) (n:=2) (M:=M) (j:=0) (b:=r) (A:=1)
        (Nat.zero_le _) (by unfold r; cases M <;> decide) (by simp [Row]))
    · simpa [piece] using (place (d:=d) (n:=2) (M:=M) (j:=1) (b:=r) (A:=1)
        (by cases M <;> decide) le_rfl (by unfold r;cases M <;> simp [Row,Mode.budget]))
  · have h : Row M 1 0 («X» i:Tri k) := by
      cases M <;> simp [Row,Mode.width,degreeOf_X,Ne.symm hi] <;> split_ifs <;> decide
    refine ⟨inv d,inv_unit d,?_,?_⟩
    · simpa [piece] using (place (d:=d) (n:=2) (M:=M) (j:=0) (b:=1) (A:=1)
        (Nat.zero_le _) (by cases M <;> decide) (by simp [Row]))
    · simpa [piece,mul_comm] using (place (d:=d) (n:=2) (Nat.zero_le _)
        (by cases M <;> decide) h)

theorem free {α : Type} {Λ : Finset α} {φ : α → RingAt d →ₐ[k] k}
    (hd : Row M 1 0 d) : Free (grid d M hd) Λ φ := by
  apply Free.localized d
  intro z hz i
  obtain ⟨u,hu,hu₂,hx⟩ := axis d M i
  refine ⟨u,hu,?_⟩
  rw [mul_sub]
  apply Submodule.sub_mem _ hx
  rw [mul_comm,←Algebra.smul_def]
  exact Submodule.smul_mem _ _ hu₂

private theorem tight_count (n : ℕ) :
    6 * (∑ i ∈ range (n+1), (n-(i+1)/2+1)*(n-(i+1)/2+1)) ≤ 4*(n+4)^3 := by
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      4*((n-(i+1)/2+1)*(n-(i+1)/2+1))+3*(n+1)*i ≤ 4*(n+1)^2 := by
    rw [mem_range] at hi
    let a := n-(i+1)/2+1
    have ha : 2*a+i ≤ 2*(n+1) := by unfold a;omega
    change 4*(a*a)+_ ≤ _
    nlinarith [Nat.mul_le_mul ha ha, Nat.mul_le_mul_left i hi.le]
  have hs := sum_le_sum h
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_range,smul_eq_mul] at hs
  have he := sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at he
  nlinarith only [hs,congrArg (fun i => (n+1)*i) he, Nat.zero_le n, Nat.zero_le (n^2),Nat.zero_le (n^3)]

private theorem euler_count (n : ℕ) :
    6 * (∑ i ∈ range (n/2+1), (2*n+1)*(n-2*i+1)) ≤ 3*(n+4)^3 := by
  let r := n/2
  have hs : (∑ i ∈ range (r+1), (n-2*i+1)) + (∑ i ∈ range (r+1), i)*2 = (r+1)*(n+1) := by
    rw [sum_mul,←sum_add_distrib]
    convert sum_congr (rfl : range (r+1) = range (r+1))
      (g:=fun _ => n+1) (f:=fun i => n-2*i+1+i*2) ?_ using 1
    · rw [sum_const,card_range,smul_eq_mul]
    · intro i hi;rw [mem_range] at hi;unfold r at *;omega
  rw [sum_range_id_mul_two,Nat.add_sub_cancel] at hs
  have h : 4*(∑ i ∈ range (r+1), (n-2*i+1)) ≤ (n+3)^2 := by
    nlinarith [sq_nonneg ((n:ℤ)+1-2*r)]
  rw [←mul_sum]
  change 6 * ((2*n+1)*(∑ i ∈ range (r+1), (n-2*i+1))) ≤ _
  nlinarith [Nat.mul_le_mul_left (2*n+1) h]

theorem count (M : Mode) (n : ℕ) : 6*(slots M n).card ≤ M.rate*(n+4)^3 := by
  unfold slots
  simp only [card_sigma,card_product,card_range]
  cases M <;> simp only [Mode.rate,Mode.last,Mode.budget,Mode.width,Mode.height,id_eq]
  · rw [sum_const,card_range,smul_eq_mul]
    nlinarith
  · rw [sum_const,card_range,smul_eq_mul]
    have h : (n/2+1)*2 ≤ n+2 := by omega
    nlinarith [Nat.mul_le_mul_right ((n+1)*(n+1)) h]
  · exact tight_count n
  · exact euler_count n

theorem growth (hd : Row M 1 0 d) : Growth (grid d M hd) M.rate :=
  ⟨4,fun n => (Nat.mul_le_mul_left 6 (bound hd n)).trans (count M n)⟩

end
end
section
open Finset Polynomial
variable {K : Type} [Field K] {ι α : Type*}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
private def lowEval (β : K) (n : ℕ) (f : K[X]) (ξ : K) : K :=
  ∑ j : Fin (n+1), (taylor β f).coeff j * (ξ-β)^j.val

private theorem eval_split (β ξ : K) (n : ℕ) (f : K[X]) :
    f.eval ξ = lowEval β n f ξ + (ξ-β)^(n+1) *
      ((taylor β f) /ₘ («X» : K[X])^(n+1)).eval (ξ-β) := by
  let T := taylor β f
  let Q : K[X] := «X»^(n+1)
  have hm : Q.Monic := monic_X.pow _
  have hQ : Q.degree = (n+1 : ℕ) := degree_X_pow _
  have hqr := modByMonic_add_div T Q
  have hcoeff (j : Fin (n+1)) : (T %ₘ Q).coeff j = T.coeff j := by
    have h := congrArg (fun p : K[X] => p.coeff j) hqr
    simpa [Q, coeff_X_pow_mul', Nat.not_le.mpr j.isLt] using h
  have hlow : (T %ₘ Q).eval (ξ-β) = lowEval β n f ξ := by
    rw [← sum_modByMonic_coeff (p:=T) hm (le_of_eq hQ)]
    simp [lowEval, eval_finsetSum, hcoeff, T]
  have h := congrArg (eval (ξ-β)) hqr
  change (T %ₘ Q + Q * (T /ₘ Q)).eval (ξ-β) = T.eval (ξ-β) at h
  rw [eval_add, eval_mul, hlow] at h
  simpa [Q, T, taylor_eval_sub] using h.symm

private theorem quotient_degree (β : K) (n m : ℕ) (f : K[X])
    (hf : f.natDegree ≤ n+m) :
    ((taylor β f) /ₘ («X» : K[X])^(n+1)).degree < (m : ℕ) := by
  let T := taylor β f
  let Q : K[X] := «X»^(n+1)
  have hm : Q.Monic := monic_X.pow _
  have hT : T.natDegree = f.natDegree := natDegree_taylor f β
  change (T /ₘ Q).degree < (m : ℕ)
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hq : T /ₘ Q = 0 := (divByMonic_eq_zero_iff hm).2 (by
      have hlt : T.natDegree < n+1 := by omega
      rw [show Q.degree = ↑(n+1 : ℕ) from degree_X_pow _]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt))
    simp [hq]
  by_cases hq : T /ₘ Q = 0
  · simp [hq]
  rw [degree_eq_natDegree hq]
  simp only [Nat.cast_withBot, WithBot.coe_lt_coe, natDegree_divByMonic _ hm, hT]
  have : Q.natDegree = n+1 := natDegree_X_pow _
  omega

private theorem eval_interpolated [DecidableEq ι] (β ξ : K) (n : ℕ) (S : Finset ι)
    (site : ι → K) (hinj : Set.InjOn site S) (hβ : ∀ i∈S, site i ≠ β)
    (f : K[X]) (hf : f.natDegree ≤ n+S.card) :
    f.eval ξ = lowEval β n f ξ + (ξ-β)^(n+1) *
      ∑ i ∈ S, ((f.eval (site i) - lowEval β n f (site i)) / (site i-β)^(n+1)) *
        (Lagrange.basis S (fun i => site i-β) i).eval (ξ-β) := by
  let R := (taylor β f) /ₘ («X» : K[X])^(n+1)
  let v := fun i => site i-β
  let r := fun i => (f.eval (site i) - lowEval β n f (site i)) / v i ^ (n+1)
  have hv : Set.InjOn v S := by
    intro i hi j hj he
    exact hinj hi hj (sub_left_inj.mp he)
  have hR : R = Lagrange.interpolate S v r := by
    refine Lagrange.eq_interpolate_of_eval_eq r hv (quotient_degree β n S.card f hf) ?_
    intro i hi
    dsimp [r]
    apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr (hβ i hi)))).2
    rw [mul_comm, eq_sub_iff_add_eq, add_comm]
    exact (eval_split β (site i) n f).symm
  have h := eval_split β ξ n f
  change f.eval ξ = lowEval β n f ξ + (ξ-β)^(n+1) * R.eval (ξ-β) at h
  rw [h, hR, Lagrange.interpolate_apply]
  simp [eval_finsetSum, r, v]

variable {R : Type} [CommRing R] [Algebra K R]

def Packet (W : Filtered K R) (Λ : Finset α) (φ : α → R →ₐ[K] K) (δ : α → Polynomial K) : Prop :=
  ∀ n ≤ 132162, ∃ P ∈ W.W n, ∀ z∈Λ, φ z P = (δ z).coeff n

theorem Packet.inj {W : Filtered K R} {Λ : Finset α} {φ : α → R →ₐ[K] K}
    {δ : α → Polynomial K} (h : Packet W Λ φ δ)
    (hd : ∀ z∈Λ,(δ z).natDegree ≤ 132162) (hi : Set.InjOn δ ↑Λ) :
    Set.InjOn φ ↑Λ := by
  intro z hz w hw hzw
  apply hi hz hw
  ext n
  by_cases hn : n ≤ 132162
  · obtain ⟨P,_,he⟩ := h n hn
    rw [←he z hz, ←he w hw,hzw]
  · rw [coeff_eq_zero_of_natDegree_lt ((hd _ hz).trans_lt (not_le.mp hn)),
      coeff_eq_zero_of_natDegree_lt ((hd _ hw).trans_lt (not_le.mp hn))]

theorem Packet.tests {W : Filtered K R} {Λ : Finset α} {φ : α → R →ₐ[K] K}
    {δ : α → Polynomial K} (h : Packet W Λ φ δ)
    (hd : ∀ z∈Λ,(δ z).natDegree ≤ 132162)
    (I : Finset ι) (site value : ι → K) (hi : Set.InjOn site ↑I) (hs : ∀ i∈I, site i ≠ 0) :
    Tests W Λ I φ (fun i z => (δ z).eval (site i) = value i) := by
  classical
  intro Γ hΓ _ S hS hcard hh i _ _
  let n := 132162 - S.card
  have hn : n ≤ 132162 := Nat.sub_le _ _
  have hn' : n + S.card = 132162 := Nat.sub_add_cancel hcard
  have hs' : n ≤ 132163-S.card := by omega
  choose P hp he using
    (fun j : Fin (n+1) => h j.val (le_trans (Nat.le_of_lt_succ j.isLt) hn))
  let L := fun ξ : K => ∑ j : Fin (n+1), ξ^j.val • P j
  let ξ := site i
  let c := fun j : ι => (Lagrange.basis S (fun l => site l-0) j).eval (ξ-0)
  let D := fun j : ι => (c j / site j^(n+1)) • (value j • (1:R) - L (site j))
  refine ⟨L ξ + ξ^(n+1) • (∑ j∈S,D j) - value i • (1:R),?_,?_⟩
  · have hL (x : K) : L x ∈ W.W n := by
      apply Submodule.sum_mem
      exact fun j _ => Submodule.smul_mem _ _ (W.mono (Nat.le_of_lt_succ j.isLt) (hp j))
    have h₀ : (1:R) ∈ W.W n := W.mono (Nat.zero_le _) W.one
    apply W.mono hs'
    refine Submodule.sub_mem _ (Submodule.add_mem _ (hL _)
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_))) (Submodule.smul_mem _ _ h₀)
    exact fun j _ => Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ h₀) (hL _))
  · intro z hz
    have hL x : φ z (L x) = lowEval 0 n (δ z) x := by
      simp only [L, lowEval,map_sum,map_smul,he _ z (hΓ hz),smul_eq_mul,taylor_zero,sub_zero]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    have hD : φ z (∑ j∈S,D j) =
        ∑ j∈S, (((δ z).eval (site j) - lowEval 0 n (δ z) (site j)) / (site j-0)^(n+1)) * c j := by
      rw [map_sum]
      refine sum_congr rfl fun j hj => ?_
      simp only [D,map_smul,map_sub,map_one,hL,hh j hj z hz,smul_eq_mul,mul_one,sub_zero]
      ring
    have eqn := eval_interpolated 0 ξ n S site (hi.mono hS)
      (fun j hj => hs _ (hS hj)) (δ z) (by rw [hn'];exact hd _ (hΓ hz))
    change (δ z).eval ξ = lowEval 0 n (δ z) ξ + (ξ-0)^(n+1) *
      (∑ j∈S, (((δ z).eval (site j) - lowEval 0 n (δ z) (site j)) / (site j-0)^(n+1)) * c j) at eqn
    rw [←hD,sub_zero] at eqn
    simp only [map_sub,map_add,map_smul,map_one,smul_eq_mul,mul_one,hL,←eqn,
      sub_eq_zero]
    rfl
end
section
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {α : Type} {ι : Type*} {d : Tri k} {M : Mode}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
structure Chart (Γ : Finset α) (δ : α → Polynomial k) (I : Finset ι) (site value : ι → k) : Prop where
  hN : I.card ≤ 262144
  hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (δ z).eval (site i) = value i).card
  hs : Set.InjOn site ↑I
  hz : ∀ i∈I,site i ≠ 0
  hi : Set.InjOn δ ↑Γ
  hd : ∀ z∈Γ,(δ z).natDegree ≤ 132162

variable {Γ : Finset α} {δ : α → Polynomial k} {I : Finset ι} {site value : ι → k}

theorem Chart.overlap (C : Chart Γ δ I site value) :
    ∀ z∈Γ,∀ w∈Γ,z≠w →
      (I.filter fun i => (δ z).eval (site i)=value i ∧
        (δ w).eval (site i)=value i).card ≤ 132162 := by
  intro z hz w hw hn
  let T := I.filter fun i => (δ z).eval (site i)=value i ∧ (δ w).eval (site i)=value i
  have h₀ : δ z - δ w ≠ 0 := sub_ne_zero.mpr (fun h => hn (C.hi hz hw h))
  have h : T.image site ⊆ (δ z - δ w).roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have e := (mem_filter.mp hi).2
    rw [Multiset.mem_toFinset,Polynomial.mem_roots h₀,Polynomial.IsRoot.def,Polynomial.eval_sub,
      e.1,e.2,sub_self]
  change T.card ≤ _
  rw [←card_image_of_injOn (C.hs.mono (filter_subset _ I))]
  exact (card_le_card h).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_sub_le _ _).trans
    (max_le (C.hd _ hz) (C.hd _ hw)))))

def atPoint (d : Tri k) (x : Fin 3 → k) (h : eval x d ≠ 0) : RingAt d →ₐ[k] k where
  toRingHom := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr h)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k (Tri k) (RingAt d)]
    change IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr h) (ρ d (C a)) = a
    rw [IsLocalization.Away.lift_eq]
    exact eval_C _

def points (d : Tri k) (x : α → Fin 3 → k) (h : ∀ z∈Γ,eval (x z) d≠0)
    (nz : Γ.Nonempty) : α → RingAt d →ₐ[k] k :=
  fun z => if hz : z∈Γ then atPoint d (x z) (h z hz)
    else atPoint d (x nz.choose) (h _ nz.choose_spec)

variable {x : α → Fin 3 → k} {h : ∀ z∈Γ,eval (x z) d ≠ 0} {nz : Γ.Nonempty}

theorem on_point {z : α} (hz : z ∈ Γ) (P : Tri k) :
    points d x h nz z (ρ d P) = eval (x z) P := by
  rw [points,dif_pos hz]
  exact IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr (h z hz)) P

theorem on_frac {z : α} (hz : z∈Γ) (P : Tri k) (n : ℕ) (a : k)
    (he : eval (x z) P = (eval (x z) d)^n * a) :
    points d x h nz z (ρ d P * inv d ^ n) = a := by
  have hu := congrArg (points d x h nz z) (denom d)
  rw [map_mul,map_one,on_point hz] at hu
  rw [map_mul,map_pow,on_point hz,he,mul_comm _ a,mul_assoc,←mul_pow,hu,one_pow,mul_one]

theorem Chart.price (C : Chart Γ δ I site value) (hd : Row M 1 0 d)
    (hp : Packet (grid d M hd) Γ (points d x h nz) δ) :
    Γ.card ≤ M.rate*194310^3 := by
  have hdn : d ≠ 0 := by
    intro he
    exact h _ nz.choose_spec (by rw [he,map_zero])
  letI : IsDomain (RingAt d) := IsLocalization.Away.isDomain _ hdn
  exact project (grid d M hd) Γ I (points d x h nz)
    (fun i z => (δ z).eval (site i)=value i) C.hN C.hA C.overlap
    (hp.inj C.hd C.hi) (hp.tests C.hd I site value C.hs C.hz) (free hd) (growth hd)


end
end Aster71.Plane.Cubic.Grid
end
set_option maxHeartbeats 1250000
set_option maxRecDepth 7500

noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler
open MvPolynomial Finset
variable {k ι : Type} [Field k]
abbrev Tri (k : Type) [Field k] := MvPolynomial (Fin 3) k

def wt : Fin 3 → ℕ := ![0,1,2]

structure Grid (ι k : Type) [Field k] where
  labels : Finset ι
  s : ι → k
  v : ι → k
  w : ι → k
  D : Polynomial k
  hd : D.natDegree ≤ 2
  hs : ∀ z∈labels, D.eval (s z) ≠ 0

namespace Grid

def point (c : Grid ι k) (z : ι) := ![c.s z,c.v z,c.w z]
def denom (c : Grid ι k) (z : ι) := c.D.eval (c.s z)

def Can (c : Grid ι k) (r n : ℕ) (f : ι → k) : Prop :=
  ∃ P : Tri k, P.degreeOf 0 ≤ 2*r ∧ P.weightedTotalDegree wt ≤ n ∧
    ∀ z∈c.labels, eval (c.point z) P = (c.denom z)^r * f z

variable {c : Grid ι k} {r n p u i : ℕ} {f g : ι → k}

theorem Can.like (h : c.Can r n f) (he : ∀ z∈c.labels, f z=g z) : c.Can r n g := by
  obtain ⟨P,hp,hq,hr⟩ := h
  exact ⟨P,hp,hq,fun z hz => by rw [←he z hz,hr z hz]⟩

theorem Can.mul (h : c.Can r n f) (k : c.Can p u g) :
    c.Can (r+p) (n+u) (fun z => f z * g z) := by
  obtain ⟨P,hp,hq,hr⟩ := h
  obtain ⟨Q,kp,kq,kr⟩ := k
  refine ⟨P*Q,(degreeOf_mul_le ..).trans ?_,(weightedTotalDegree_mul_le ..).trans
    (Nat.add_le_add hq kq),?_⟩
  · rw [Nat.mul_add]; exact Nat.add_le_add hp kp
  intro z hz
  rw [map_mul,hr z hz,kr z hz,pow_add]
  ring

theorem const (c : Grid ι k) (n : ℕ) (x : k) : c.Can 0 n (fun _ => x) :=
  ⟨C x, by simp, by simp [weightedTotalDegree_C], by simp⟩

theorem zero (c : Grid ι k) (r n : ℕ) : c.Can r n (fun _ => 0) :=
  ⟨0,by simp,by simp [weightedTotalDegree_zero],by simp⟩

theorem Can.scale (h : c.Can r n f) (a : k) : c.Can r n (fun z => f z * a) :=
  by simpa using h.mul (c.const 0 a)

theorem can_sum {α : Type} {t : Finset α} {F : α → ι → k}
    (h : ∀ x∈t, c.Can r n (F x)) : c.Can r n (fun z => ∑ x∈t, F x z) := by
  classical
  choose! P hp hq he using h
  refine ⟨∑ x∈t, P x, (degreeOf_sum_le ..).trans (Finset.sup_le hp),?_,?_⟩
  · rw [← mem_restrictWeightedDegree_iff_weightedTotalDegree_le]
    exact Submodule.sum_mem _ fun i hi =>
      mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr (hq i hi)
  intro z hz
  rw [map_sum,mul_sum]
  exact Finset.sum_congr rfl fun x hx => he x hx z hz

theorem term (c : Grid ι k) (a : k) (hi : i ≤ 2) :
    c.Can 1 0 (fun z => a * c.s z ^ i / c.denom z) := by
  have hx : weightedTotalDegree wt («X» 0 : Tri k) ≤ 0 :=
    mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp (X_mem_restrictWeightedDegree wt 0 0 le_rfl)
  refine ⟨C a * «X» 0^i,(degreeOf_C_mul_le ..).trans ((degreeOf_pow_le ..).trans ?_),
    (weightedTotalDegree_mul_le ..).trans ?_,?_⟩
  · simpa using hi
  · have hb := (weightedTotalDegree_pow_le wt («X» 0 : Tri k) i).trans (Nat.mul_le_mul_left i hx)
    rw [weightedTotalDegree_C]
    simpa using hb
  intro z hz
  rw [map_mul,eval_C,map_pow,eval_X,pow_one]
  exact (mul_div_cancel₀ (a*c.s z^i) (c.hs z hz)).symm

theorem one (c : Grid ι k) : c.Can 1 0 (fun _ => 1) := by
  have h := can_sum (t:=c.D.support)
    (F:=fun i z => c.D.coeff i*c.s z^i/c.denom z)
    (fun i hi => c.term (c.D.coeff i) ((Polynomial.le_natDegree_of_mem_supp _ hi).trans c.hd))
  apply h.like
  intro z hz
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  change (c.D.sum (fun e a => a*c.s z^e))*(c.denom z)⁻¹ = 1
  rw [← Polynomial.eval_eq_sum]
  exact mul_inv_cancel₀ (c.hs z hz)

theorem Can.raise (h : c.Can r n f) (hp : r ≤ p) : c.Can p n f := by
  induction p, hp using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    simpa only [add_zero,mul_one] using ih.mul c.one

theorem init (c : Grid ι k) (i : Fin 3) (hi : i ≠ 0) (hn : wt i ≤ n) :
    c.Can 0 n (fun z => c.point z i) := by
  refine ⟨«X» i,?_,mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    (X_mem_restrictWeightedDegree _ _ _ hn),by simp⟩
  rw [degreeOf_X_of_ne (Ne.symm hi)]

end Grid
end Aster71.Plane.QuadTaylor.Euler
end
