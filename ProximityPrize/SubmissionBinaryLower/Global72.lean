import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6300
namespace Global72
noncomputable section
open Polynomial
open scoped Classical
variable {L : Type} [Field L] {I : Type}
local notation "X" => Polynomial.X

-- The two definitions and the content lemma use the promoted conventions.
def form {R:Type} [CommRing R] (p:R[X]) (n:ℕ) (u v:R):R:=
 ∑i∈Finset.range (n+1),p.coeff i*u^i*v^(n-i)
def kernel (P Q:I→ L[X]) (M:I→ℕ) (i j:I):ℝ:=
 if P i*Q j-Q i*P j=0 then (min (M i) (M j):ℕ)
 else (min (min (M i) (M j)) ((P i*Q j-Q i*P j).rootMultiplicity 0):ℕ)
theorem primitiveFactor {h:L[X][X]} (hn:h≠0):
  ∃ (c:ℕ) (H:L[X][X]),h=C (X^c)*H∧H.map (evalRingHom 0)≠0:=by
  suffices ∀n,∀p:L[X][X],p≠0→ p.leadingCoeff.natDegree=n→
    ∃ (c:ℕ) (H:L[X][X]),p=C (X^c)*H∧H.map (evalRingHom 0)≠0 from
   this _ h hn rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   intro p pn d
   by_cases z:p.map (evalRingHom 0)=0
   case neg=>exact ⟨0,p,by simp,z⟩
   have f:C (X:L[X])∣p:=by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) z
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   obtain ⟨u,rfl⟩:=f
   have un:=right_ne_zero_of_mul pn
   rw[leadingCoeff_mul,leadingCoeff_C,natDegree_mul X_ne_zero (leadingCoeff_ne_zero.mpr un),
    natDegree_X] at d
   obtain ⟨c,H,e,v⟩:=ih u.leadingCoeff.natDegree (by omega) u un rfl
   exact ⟨c+1,H,by rw[pow_succ',map_mul,mul_assoc,e],v⟩

def pull (B : L[X][X]) (j : ℕ) : L[X][X] :=
 ∑ i ∈ Finset.range 15, monomial i (B.coeff i * (X^j)^(14-i))

theorem pull_coeff (B : L[X][X]) (j i : ℕ) (hi : i < 15) :
 (pull B j).coeff i = B.coeff i * (X^j)^(14-i) := by
 rw [pull, finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
 · simp [coeff_monomial]
 intro k _ h
 simp [coeff_monomial, h, Ne.symm h]

theorem pull_form (B : L[X][X]) (j : ℕ) (P Q : L[X]) :
 form (pull B j) 14 P Q = form B 14 P (X^j*Q) := by
 apply Finset.sum_congr rfl
 intro i hi
 rw [pull_coeff B j i (Finset.mem_range.mp hi),mul_pow]
 ring

theorem shiftK (P Q : I → L[X]) (j m : ℕ) (i k : I) :
 kernel P (fun t => X^j*Q t) (fun _ => m+j) i k =
 kernel P Q (fun _ => m) i k + (j:ℝ) := by
 have eq : P i*(X^j*Q k)-X^j*Q i*P k = (P i*Q k-Q i*P k)*X^j := by ring
 unfold kernel
 dsimp only
 rw [eq]
 by_cases h : P i*Q k-Q i*P k = 0
 · simp [h]
 have nz : (P i*Q k-Q i*P k)*X^j ≠ 0 := mul_ne_zero h (pow_ne_zero _ X_ne_zero)
 have ord := rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=j) h
 rw [C_0,sub_zero] at ord
 rw [if_neg nz,if_neg h,ord,min_self,min_self,←Nat.cast_add]
 congr 1
 omega

-- This is the exact type of the imported Pole69.contactDegree65 input.
def Contact14 (L I : Type) [Field L] [Fintype I] : Prop :=
 ∀ {P Q : I → L[X]} {B : L[X][X]} {M : I → ℕ}, 0 < Fintype.card I →
 B.natDegree ≤ 14 → B.map (evalRingHom 0) ≠ 0 →
 (∀ i, Q i ≠ 0) → (∀ i, (P i).eval 0 ≠ 0 ∨ (Q i).eval 0 ≠ 0) →
 ∀ D : ℕ, (∀ i, D ≤ M i) → (∀ i, X^D ∣ form B 14 (P i) (Q i)) →
 (D:ℝ) ≤ 14*(1/(Fintype.card I:ℝ))^2*∑ i, ∑ k, kernel P Q M i k

theorem poleVolume [Fintype I] (contact : Contact14 L I)
 (P Q : I → L[X]) (B : L[X][X]) (j a g : ℕ)
 (pos : 0 < Fintype.card I) (pn : ∀ i, (P i).eval 0 ≠ 0)
 (qn : ∀ i, Q i ≠ 0) (dv : ∀ i, X^j ∣ Q i) (top : B.coeff 14 ≠ 0)
 (raw : ∀ i, X^(10*j+3*a+2*g) ∣ form B 14 (P i) (Q i)) :
 let K := (1/(Fintype.card I:ℝ))^2 *
   ∑ i, ∑ k, kernel P Q (fun _ => 12*j+3*a+2*g) i k
 10*(j:ℝ)+3*a+2*g ≤ 14*(K-j)+((B.coeff 14).rootMultiplicity 0:ℝ) := by
 choose R hr using dv
 have rn (i : I) : R i ≠ 0 := right_ne_zero_of_mul (hr i ▸ qn i : X^j*R i ≠ 0)
 have te : (pull B j).coeff 14 = B.coeff 14 := by simp [pull_coeff]
 have nz : pull B j ≠ 0 := by intro h; rw [h,coeff_zero] at te; exact top te.symm
 have bd : (pull B j).natDegree ≤ 14 :=
   natDegree_sum_le_of_forall_le _ _ fun k hk =>
     (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
 obtain ⟨s,F,fac,pr⟩ := primitiveFactor nz
 have fn : F ≠ 0 := by intro h; rw [h,Polynomial.map_zero] at pr; contradiction
 rw [fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at bd
 have sc : s ≤ (B.coeff 14).rootMultiplicity 0 := by
   apply (le_rootMultiplicity_iff top).mpr
   rw [←te,fac,coeff_C_mul,C_0,sub_zero]
   exact dvd_mul_right _ _
 let m := 11*j+3*a+2*g
 let D := 10*j+3*a+2*g
 have pay (i : I) : X^(D-s) ∣ form F 14 (P i) (R i) := by
   have p := raw i
   rw [hr i,←pull_form,fac] at p
   have eq : form (C (X^s)*F) 14 (P i) (R i) = X^s*form F 14 (P i) (R i) := by
     simp only [form,coeff_C_mul,Finset.mul_sum,mul_assoc]
   rw [eq] at p
   by_cases h : D ≤ s
   · rw [Nat.sub_eq_zero_of_le h,pow_zero]; exact one_dvd _
   apply (mul_dvd_mul_iff_left (pow_ne_zero s X_ne_zero)).mp
   rw [←pow_add,Nat.add_sub_of_le (by omega : s ≤ D)]
   exact p
 have vol := contact (P:=P) (Q:=R) (M:=fun _ => m) pos bd pr rn
   (fun i => Or.inl (pn i)) (D-s) (fun _ => by unfold D m;omega) pay
 have np : (Fintype.card I:ℝ) ≠ 0 := by positivity
 have add : (D:ℝ) ≤ ((D-s:ℕ):ℝ) + ((B.coeff 14).rootMultiplicity 0:ℝ) :=
   by exact_mod_cast (show D ≤ D-s+(B.coeff 14).rootMultiplicity 0 by omega)
 have km : (1/(Fintype.card I:ℝ))^2 *
    (∑ i, ∑ k, kernel P Q (fun _ => 12*j+3*a+2*g) i k) =
    (1/(Fintype.card I:ℝ))^2 * (∑ i, ∑ k, kernel P R (fun _ => m) i k) + j := by
   rw [show Q = fun i => X^j*R i from funext hr,show 12*j+3*a+2*g=m+j by unfold m;omega]
   simp only [shiftK,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
   field_simp
   <;> ring
 dsimp only
 rw [km,add_sub_cancel_right]
 have dn : (D:ℝ) = 10*(j:ℝ)+3*a+2*g := by unfold D;push_cast;rfl
 linarith only [dn,vol,add]

end
end Global72

namespace Global72
noncomputable section
open Polynomial
open scoped Classical
variable {L : Type} [Field L] {I : Type}
local notation "X" => Polynomial.X

-- The zero-order contact notation is parametric so the same proof works
-- over FractionRing and over any valued extension with the listed rules.
section
variable {E : Type} [Field E] (φ : L[X] →+* E)
  (d₂ : E →+ E) (high : ℕ → E → Prop)

theorem deepCorrection
 (h B : L[X][X]) (r : L[X]) (P Q : I → L[X]) (a p hi : I → ℕ) (y : I → E)
 (hd : h.natDegree ≤ 4) (bd : B.natDegree ≤ 13)
 (raw : ∀ i, X^(3*a i) ∣ form B 13 (P i) (Q i))
 (recover : ∀ i, eval₂RingHom φ (y i) B =
     φ r * (eval₂RingHom φ (y i) h ^ 3 * d₂ (y i)))
 (hh : ∀ i, p i = 1 → high (a i) (eval₂RingHom φ (y i) h))
 (reg : ∀ i, p i = 1 → high 0 (d₂ (y i)))
 (hit : ∀ i, hi i = 1 → p i = 1)
 (binary : ∀ i, hi i = 0 ∨ hi i = 1)
 (share : ∀ i j, hi i = 1 → hi j = 1 → high 4 (y i-y j))
 (pay : ∀ i (G:L[X][X]) n, G.natDegree ≤ 13 → high n (eval₂RingHom φ (y i) G) →
     X^n ∣ form G 13 (P i) (Q i))
 (basic : ∀ R, high 0 (φ R))
 (add : ∀ {i a b}, high i a → high i b → high i (a+b))
 (mul : ∀ {i j a b}, high i a → high j b → high (i+j) (a*b))
 (lower : ∀ {i j a}, high i a → j ≤ i → high j a)
 (jet : ∀ {a}, high 4 a → high 2 (d₂ a))
 (approx : ∀ {a}, high 0 a → ∃ t, high 1 (a+φ t))
 (same : ∀ i j, (P i*Q j-Q i*P j).eval 0 = 0 → p i = p j) :
 ∀ i, ∃ B' : L[X][X], B'.natDegree ≤ 13 ∧ h ∣ B'-B ∧ B'.coeff 13 = B.coeff 13 ∧
   ∀ j, (P i*Q j-Q i*P j).eval 0 = 0 →
     X^(2*a j+(a j+hi j)) ∣ form B' 13 (P j) (Q j) := by
 intro i
 by_cases active : p i = 1 ∧ ∃ k, hi k = 1
 case neg =>
   refine ⟨B,bd,by simp,rfl,?_⟩
   intro j e
   have hj : hi j = 0 := (binary j).resolve_right fun v =>
     active ⟨(same i j e).trans (hit j v),j,v⟩
   rw [show 2*a j+(a j+hi j) = 3*a j by omega]
   exact raw j
 obtain ⟨ip,k,hk⟩ := active
 obtain ⟨t,ht⟩ := approx (reg k (hit k hk))
 let U := C (r*t)*h^3
 have ud : U.natDegree ≤ 12 := by
   apply (natDegree_C_mul_le _ _).trans
   rw [natDegree_pow]; omega
 have gd : (B+U).natDegree ≤ 13 := natDegree_add_le _ _ |>.trans (by omega)
 refine ⟨B+U,gd,?_,?_,?_⟩
 · rw [add_sub_cancel_left]
   exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
 · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree < 13),add_zero]
 intro j eq
 have jp := (same i j eq).symm.trans ip
 have cost : high (hi j) (d₂ (y j)+φ t) := by
   rcases binary j with h0|h1
   · rw [h0]; exact add (reg j jp) (basic t)
   rw [h1]
   have d := lower (jet (share j k h1 hk)) (by decide : 1 ≤ 2)
   rw [map_sub] at d
   simpa only [←add_assoc,sub_add_cancel] using add d ht
 have hv := hh j jp
 have hc := mul (basic r) (mul (mul (mul hv hv) hv) cost)
 rw [show 0+(a j+a j+a j+hi j)=2*a j+(a j+hi j) by omega] at hc
 apply pay _ _ _ gd
 dsimp only [U]
 rw [map_add,recover,map_mul,map_pow]
 simp only [coe_eval₂RingHom,eval₂_C,map_mul]
 simp only [coe_eval₂RingHom] at hc
 convert hc using 1
 ring
end

section
variable [Fintype I] {D : I → I → ℝ} {a p : I → ℝ}
def potential (D : I → I → ℝ) (u : I → ℝ) (i : I) := ∑ j,D i j*u j

-- Algebra of the promoted tangent54, included to make the new application standalone.
theorem tangent54 (v:I→ℝ) (sym:∀i j,D i j=D j i)
  (ve:∀i,potential D v i=a i)
  (c r m η z ρ:ℝ)
  (cap:∑i,v i*p i≤ m)
  (bill:∑i,(3*a i+c*p i)*v i≤r)
  (le:c≤6*η)
  (cov:∀t:I→ℝ,0≤η^2*ρ+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i-3*η^2*ρ+(c-6*η)*m≤ r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have act (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[←ve i,potential,t,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mul_comm z]
 have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[←ve]
  apply Finset.sum_congr rfl
  intro j _
  rw[sym i j,mul_comm]
 have cost:(∑i,(3*a i+c*p i)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i*p i):=by
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have residual:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have eq (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[act];unfold t;ring
  simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,av]
  ring
 have hit:(∑i,t i*p i)=(∑i,v i*p i)-z*(∑i,p i):=by
  simp only[t,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
 have pay:=cov t
 rw[hit,residual] at pay
 rw[cost] at bill
 linarith only[pay,bill,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr le)]
end
theorem deepBill [Fintype I] (D : I → I → ℝ) (v a p hi : I → ℝ) (res z reward : ℝ)
 (sym : ∀ i j,D i j=D j i)
 (ve : ∀ i,potential D v i=a i) (nonneg : ∀ i,0 ≤ v i)
 (hit : ∑ i,v i*p i ≤ 2)
 (slope : ∀ i, hi i ≠ p i → a i ≤ 2 ∧ ∀ j,2*p j-hi j ≤ D i j)
 (bill : ∑ i,(3*a i+hi i)*v i ≤ res)
 (rw1 : reward ≤ 1)
 (cover : ∀ t:I→ℝ,0≤(49/25:ℝ)^2*(4/7)+2*(49/25)*(∑i,t i*p i)+
    ∑i,t i*(∑j,D i j*t j)) :
 6*z*∑i,a i+6*z*(49/25)*∑i,p i-res-3*z^2*∑i,∑j,D i j+reward ≤ 1469/50 := by
 have mass : (∑ i,(2*p i-hi i)*v i) ≤ 2 := by
   by_cases all : ∀ i,hi i=p i
   · apply le_trans _ hit
     exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [all];ring)
   push Not at all
   obtain ⟨i,ne⟩ := all
   obtain ⟨small,lo⟩ := slope i ne
   exact (Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
       mul_le_mul_of_nonneg_right (lo j) (nonneg j)).trans ((ve i).le.trans small)
 have comb : ∑ i,(3*a i+2*p i)*v i ≤ res+2 := by
   apply le_trans _ (add_le_add bill mass)
   rw [←Finset.sum_add_distrib]
   apply le_of_eq
   exact Finset.sum_congr rfl fun _ _ => by ring
 have t := tangent54 v sym ve 2 _ 2 (49/25) z (4/7) hit comb (by norm_num) cover
 linarith only [t,rw1]

theorem splitSlope {A B C₀ : L[X]} [CharP L 2]
 (h : L[X][X]) (src : h=C A*X^4+C B*X^2+C C₀)
 (P Q R S : L[X]) (bn : B.eval 0 ≠ 0)
 (at1 : X^3 ∣ form h 4 P Q) (at2 : X^3 ∣ form h 4 R S)
 (qu : Q.eval 0 ≠ 0 ∧ S.eval 0 ≠ 0) (meet : X ∣ P*S-Q*R) : X^2 ∣ P*S-Q*R := by
 have ev (u v : L[X]) : form h 4 u v = A*u^4+B*u^2*v^2+C₀*v^4 := by
   rw [src]
   norm_num [form, Finset.sum_range_succ, coeff_C_mul, coeff_X_pow]
   <;> ring
 rw [ev] at at1 at2
 have same : X^3 ∣ B * (P*S-Q*R)^2 * Q^2 * S^2 := by
   have x4 : X^3 ∣ A * (P*S-Q*R)^4 := dvd_mul_of_dvd_right
     ((pow_dvd_pow _ (by decide : 3≤4)).trans (pow_dvd_pow_of_dvd meet _)) _
   have t := dvd_sub (dvd_sub (dvd_mul_of_dvd_left at1 (S^4)) (dvd_mul_of_dvd_left at2 (Q^4))) x4
   have sq (x y : L[X]) : (x-y)^2=x^2-y^2 := by
     simp only [CharTwo.sub_eq_add, add_sq, CharTwo.two_eq_zero]
     ring
   rw [show (P*S-Q*R)^4=((P*S-Q*R)^2)^2 by ring,sq,sq] at t
   rw [sq]
   convert t using 1
   ring
 -- The denominator units are used only for the cancellation below.
 by_cases qq : Q.eval 0 ≠ 0 ∧ S.eval 0 ≠ 0
 · obtain ⟨u,eu⟩ := meet
   rw [eu,mul_pow,show B*(X^2*u^2)*Q^2*S^2 = X^2*(B*u^2*Q^2*S^2) by ring,
     show (X:L[X])^3=X^2*X by ring,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),
     X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_mul,eval_pow,eval_pow,eval_pow] at same
   have un : X ∣ u := by
     rw [X_dvd_iff,coeff_zero_eq_eval_zero]
     by_contra hu
     exact (mul_ne_zero (mul_ne_zero (mul_ne_zero bn (pow_ne_zero _ hu))
       (pow_ne_zero _ qq.1)) (pow_ne_zero _ qq.2)) same
   rw [eu,pow_two]
   exact mul_dvd_mul dvd_rfl un
 · contradiction
end
end Global72

namespace Global72
noncomputable section
/-- A row of survey prices. -/
structure Rates where
  e : ℝ
  q : ℝ
  h : ℝ
  recovery : ℝ
  unit : ℝ
  low : ℝ
  bonus : ℝ
  peak : ℝ
  aux : ℝ
  pole : ℝ
  rebate : ℝ
  gcd : ℝ
  lead : ℝ
  remote : ℝ

def priceD : Rates := ⟨13,7,49/25,801/100,6,1469/50,14,37,19,25/4,429/16,0,0,1⟩
def priceA : Rates := ⟨14,429/50,376/125,1642277/100000,13/2,123/2,8,30,
  687/25,-65,6269/100,13,210569/50000,0⟩
def priceB : Rates := ⟨14,8,13/5,1513999/100000,6,53,7,30,24,-45,48,13,356999/100000,0⟩

def budget (p : Rates) (t n m v b u z i a J τ tags hG : ℝ) :=
  p.aux*u+p.pole*z+p.gcd*hG-p.rebate*b+p.unit*(15*i+
   7*t-2097166+8*(n+m)-11*v-12*b-7*u-18*z-18*i-2*a-5*hG-5*J)+
   p.peak*v+p.low*m+p.remote*(tags+n+u+z-τ)

/-- The input gift is in gate units, so the survey sees gift/5. -/
def Pay (p : Rates) (t n m v b u z i a J τ tags ℓ hG k G j gift : ℝ) : Prop :=
 let w := 1048575+i
 let H := 4*w+t
 let R := b-k+z
 6*p.q*(H+4*R+p.h*(1477140-ℓ-J))-3*p.q^2*(w+2*R) ≤
    budget p t n m v b u z i a J τ tags hG + p.lead*(j-14*w) -
    p.bonus/40*gift-(29-3*(p.h+3)^2)*(2097152-n-m)-p.recovery*G+
    (p.e*t+4*j)+70+G/100000

-- Updated normalization lemma from FlexSignal60.
theorem scale72 (z η n w H G q p N A r budget:ℝ)
  (zl:13/2≤ z) (zu:z≤46/5) (hl:1≤ η) (nn:70000000≤ n) (wl:0≤ w) (hlH:0≤ H)
  (hu:H≤4569306) (gl:0≤ G) (nl:0≤ N) (nu:N≤2097152)
  (al:0≤ A) (au:A≤1477140) (ru:r≤8701)
  (ql:0≤ q) (qu:q≤ n*r) (pn:n*A≤ p)
  (ineq:6*(z/n)*(n*H+4*q)+6*(z/n)*η*p-
  3*(z/n)^2*(3*(n*H+4*q)+2*n*G+2*p+n*N+(n-1)*(n*w+2*q))≤ budget):
  6*z*(H+4*r+η*A)-3*z^2*(w+2*r)≤ budget+70+G/100000:=by
 have n0:0< n:=by linarith
 have z0:0≤ z:=by linarith
 have s0:0≤ z/n:=by positivity
 have sl:z/n≤1/1000:=(div_le_iff₀ n0).mpr (by linarith)
 have pay:=mul_nonneg (mul_nonneg s0
   (show 0≤ η-z/n by linarith)) (sub_nonneg.mpr pn)
 have ext:=mul_nonneg (sq_nonneg (z/n)) (show 0≤ n*w+2*q by positivity)
 have pq:=mul_nonneg (sq_nonneg (z/n)) (sub_nonneg.mpr qu)
 have rr:0≤ r:=nonneg_of_mul_nonneg_right (ql.trans qu) n0
 have qr:=(div_le_iff₀ n0).mpr (show q≤ r*n by rwa [mul_comm])
 have aux:6*(z/n)*(n*H+4*q)+6*(z/n)*η*(n*A)-
    3*(z/n)^2*(3*(n*H+4*(n*r))+2*n*G+2*(n*A)+n*N+n*(n*w+2*q))≤ budget:=by
  linarith only[ineq,pay,ext,pq]
 have pc:6*z*(H+4*(q/n)+η*A)-3*z^2*(w+2*(q/n))≤
   budget+3*z^2/n*(3*(H+4*r)+2*G+2*A+N):=by
  field_simp at aux ⊢
  linarith only[aux]
 have dc:3*z^2/n≤254/70000000:=(div_le_iff₀ n0).mpr (by
   linarith only[nn,mul_self_le_mul_self z0 zu])
 have dm:=mul_le_mul_of_nonneg_right dc (show 0≤3*(H+4*r)+2*G+2*A+N by positivity)
 have qz:=mul_nonneg (mul_nonneg z0 (show 0≤ z-4 by linarith)) (sub_nonneg.mpr qr)
 linarith only[pc,qz,dm,nu,au,hu,ru,gl]
theorem lowCount72 {I L : Type} [DecidableEq L] (S : Finset I) (f : I → L)
    (P : I → Prop) [DecidablePred P] (V : Finset L)
    (incl : V ⊆ (S.filter (fun i => ¬P i)).image f) :
    V.card + (S.filter P).card ≤ S.card := by
  have h := (Finset.card_le_card incl).trans Finset.card_image_le
  have h' := Finset.card_filter_add_card_filter_not (s:=S) P
  omega

theorem validRates {p : Rates} (select : p = priceD ∨ p = priceA ∨ p = priceB) :
  13/2 ≤ p.q ∧ p.q ≤ 46/5 ∧ 1 ≤ p.h ∧ 0 < p.bonus ∧
  p.bonus ≤ 3*p.q^2/10 ∧ 0 ≤ p.low ∧ 0 ≤ p.unit ∧ 0 ≤ p.lead ∧
  p.bonus+6*p.q^2/70000000 ≤ 6*p.q*p.h := by
 rcases select with rfl|rfl|rfl <;> norm_num [priceD,priceA,priceB]

theorem cash72 {p : Rates} (select : p = priceD ∨ p = priceA ∨ p = priceB)
 (N M src dst g : ℝ) (pos : 0 < N) (le : M ≤ N) (gn : 0 ≤ g)
 (paid : src+M^2 ≤ dst ∨ src ≤ dst ∧ 1 ≤ g) :
 3*(p.q/N)^2*src+p.bonus/N*M ≤ 3*(p.q/N)^2*dst+p.bonus/40+p.bonus*g := by
 obtain ⟨_,_,_,up,ub,_⟩ := validRates select
 rcases paid with k|⟨k,b⟩
 · have v := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 3*(p.q/N)^2)
   have w : p.bonus/N*M ≤ 3*(p.q/N)^2*M^2+p.bonus/40 := by
     field_simp
     linarith only [mul_nonneg up.le (sq_nonneg (N-20*M)),
                     mul_le_mul_of_nonneg_right ub (sq_nonneg M)]
   linarith only [v,w,mul_nonneg up.le gn]
 have h := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 3*(p.q/N)^2)
 have d : p.bonus/N*M ≤ p.bonus := by field_simp; exact le
 linarith only [h,d,up,mul_le_mul_of_nonneg_left b up.le]

/-- Derive the area inequality directly from the value, resultant and metric
totals. In the zero-gift case take idle=zero=0, dst=src and count=mass. -/
theorem fromTotals72 {ι : Type} [Fintype ι] (p : Rates)
 (t n m i G j gift N W count tok : ℝ)
 (net val hit badge ord res src dst home : ι → ℝ)
 (mass idle zero : ℝ)
 (defn : ∀ x, net x = 6*(p.q/N)*val x+6*(p.q/N)*p.h*hit x+
    (29-3*(p.h+3)^2)*badge x+p.recovery*ord x-res x-3*(p.q/N)^2*src x+home x)
 (totalA : ∑ x, val x = N*(4*(1048575+i)+t)+4*W)
 (totalG : ∑ x, ord x = G) (totalHit : ∑ x, hit x = mass)
 (totalToken : ∑ x, badge x = 2097152-n-m)
 (totalRes : ∑ x, res x ≤ p.e*(4*(1048575+i)+t)+4*j-4*p.e*(1048575+i))
 (totalMetric : ∑ x, dst x ≤
    3*(N*(4*(1048575+i)+t)+4*W)+2*N*G+2*mass+N*tok+(N-1)*(N*(1048575+i)+2*W))
 (tally : 3*(p.q/N)^2*(∑ x, src x)+p.bonus/N*zero ≤
    3*(p.q/N)^2*(∑ x, dst x)+p.bonus*idle/40+(∑ x,home x))
 (extra : p.bonus/40*gift+p.bonus*idle/40 ≤ p.bonus/N*zero+
   (6*(p.q/N)*p.h-6*(p.q/N)^2)*(mass-count)) :
   let H := 4*(1048575+i)+t
   6*(p.q/N)*(N*H+4*W)+6*(p.q/N)*p.h*count-
   3*(p.q/N)^2*(3*(N*H+4*W)+2*N*G+2*count+N*tok+(N-1)*(N*(1048575+i)+2*W))
    ≤ (∑ x,net x)-p.bonus/40*gift-(29-3*(p.h+3)^2)*(2097152-n-m)-
      p.recovery*G+(p.e*t+4*j) := by
 intro H
 have s := Finset.sum_congr (show (Finset.univ : Finset ι) = Finset.univ by rfl) (fun x _ => defn x)
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,totalA,totalG,
    totalHit,totalToken] at s
 have h := mul_le_mul_of_nonneg_left totalMetric (show 0 ≤ 3*(p.q/N)^2 by positivity)
 unfold H
 linarith only [s,totalRes,h,tally,extra]

/-- Summation interface. The components of the site charge are separate so
that neither a duplicated non-grid payment nor an unearned remote
credit can be introduced by the merger. -/
theorem global72 {ι : Type} [Fintype ι] (p : Rates)
 (select : p = priceD ∨ p = priceA ∨ p = priceB)
 (t n m v b u z i a J τ tags ℓ hG k G j gift N W count tok : ℝ)
 (net lo peak aux pole gcd anchor fuel away lead : ι → ℝ)
 (pointwise : ∀ x, net x ≤ p.low*lo x+p.peak*peak x+p.aux*aux x+
   p.pole*pole x+p.gcd*gcd x-p.rebate*anchor x+p.unit*fuel x-away x+p.lead*lead x)
 (low : ∑ x, lo x ≤ m)
 (hi : ∑ x, peak x = v) (au : ∑ x, aux x ≤ u) (den : ∑ x, pole x = z)
 (gg : ∑ x, gcd x ≤ hG) (anc : ∑ x, anchor x = b)
 (cap : ∑ x, fuel x ≤ 15*i+7*t-2097166+8*(n+m)-11*v-12*b-7*u-18*z-18*i-2*a-5*hG-5*J)
 (remote : p.remote*(τ-tags-n-u-z) ≤ ∑ x, away x)
 (top : p.lead*(∑ x, lead x) ≤ p.lead*(j-14*(1048575+i)))
 (pop : 70000000 ≤ N) (ww : 0 ≤ 1048575+i)
 (ht : 0 ≤ 4*(1048575+i)+t) (height : 4*(1048575+i)+t ≤ 4569306)
 (g0 : 0 ≤ G) (tk : 0 ≤ tok) (tk1 : tok ≤ 2097152)
 (sig : 0 ≤ 1477140-ℓ-J) (sig1 : 1477140-ℓ-J ≤ 1477140)
 (wid : b-k+z ≤ 8701) (w0 : 0 ≤ W) (w1 : W ≤ N*(b-k+z))
 (cnt : N*(1477140-ℓ-J) ≤ count)
 (area :
   let H := 4*(1048575+i)+t
   6*(p.q/N)*(N*H+4*W)+6*(p.q/N)*p.h*count-
   3*(p.q/N)^2*(3*(N*H+4*W)+2*N*G+2*count+N*tok+(N-1)*(N*(1048575+i)+2*W))
    ≤ (∑ x,net x)-p.bonus/40*gift-(29-3*(p.h+3)^2)*(2097152-n-m)-
      p.recovery*G+(p.e*t+4*j)) :
 Pay p t n m v b u z i a J τ tags ℓ hG k G j gift := by
 obtain ⟨zl,zu,hl,_,_,pl,pu,pt,_⟩ := validRates select
 have fee := Finset.sum_le_sum (s:=Finset.univ) fun x _ => pointwise x
 simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.mul_sum,
            hi,den,anc] at fee
 have pos : 0 ≤ p.aux ∧ 0 ≤ p.gcd := by
   rcases select with rfl|rfl|rfl <;> norm_num [priceD,priceA,priceB]
 have sum : (∑ x,net x) ≤ budget p t n m v b u z i a J τ tags hG + p.lead*(j-14*(1048575+i)) := by
   unfold budget
   linarith only [fee,mul_le_mul_of_nonneg_left low pl,mul_le_mul_of_nonneg_left cap pu,
     mul_le_mul_of_nonneg_left au pos.1,mul_le_mul_of_nonneg_left gg pos.2,remote,top]
 exact scale72 p.q p.h N _ _ G W count tok _ _ _ zl zu hl pop ww ht height g0 tk tk1 sig sig1
   wid w0 w1 cnt (by dsimp only at area;linarith only [area,sum])


theorem closeD_short (t n m v b u z i a J τ tags ℓ hG limit k G j gift : ℝ)
  (an : 0 ≤ a) (gn : 0 ≤ G) (fg : 0 ≤ gift)
  (tier : j+1 ≤ 2*G+13*(1048575+i)+3*t)
  (lk : limit ≤ k) 
  (gate : 13000000*i+27187500*b+25250000*z+82320000*ℓ+52320000*J+4195200*n+32575200*m+25000000*t+1000000*tags <
    7712793870400+126000000*limit+22000000*u+29000000*v+30000000*hG+1000000*τ)
  (pay : Pay priceD t n m v b u z i a J τ tags ℓ hG k G j gift) : False := by
  norm_num [Pay, budget, priceD] at pay
  linarith

theorem closeA_short (t n m v b u z i a J τ tags ℓ hG limit k G j gift : ℝ)
  (an : 0 ≤ a) (gn : 0 ≤ G) (fg : 0 ≤ gift)
  (tier : j+1 ≤ 2*G+13*(1048575+i)+3*t)
  (lk : limit ≤ k) (half : b ≤ 2*k)
  (gate : 43217820*i+32654140*t+70088400*b+53778400*z+154851840*ℓ+122351840*J+34211808*m <
    10325635613296+185778400*limit+18020000*u+19500000*hG+27288192*n+41500000*v)
  (pay : Pay priceA t n m v b u z i a J τ tags ℓ hG k G j gift) : False := by
  norm_num [Pay, budget, priceA] at pay
  linarith

theorem closeA_full (t n m v b u z i a J τ tags ℓ hG limit k G j gift : ℝ)
  (an : 0 ≤ a) (gn : 0 ≤ G) (fg : 0 ≤ gift)
  (tier : j+1 ≤ 2*G+13*(1048575+i)+3*t)
  (lk : limit ≤ k) 
  (gate : 43217820*i+32654140*t+95088400*b+53778400*z+154851840*ℓ+122351840*J+34211808*m <
    10325635613296+235778400*limit+18020000*u+19500000*hG+27288192*n+41500000*v)
  (pay : Pay priceA t n m v b u z i a J τ tags ℓ hG k G j gift) : False := by
  norm_num [Pay, budget, priceA] at pay
  linarith

theorem closeB_full (t n m v b u z i a J τ tags ℓ hG limit k G j gift : ℝ)
  (an : 0 ≤ a) (gn : 0 ≤ G) (fg : 0 ≤ gift)
  (tier : j+1 ≤ 2*G+13*(1048575+i)+3*t)
  (lk : limit ≤ k) 
  (gate : 30709970*t+72000000*b+39000000*z+124800000*ℓ+94800000*J+30430010*i+35920000*m <
    9664855674240+192000000*limit+18000000*u+17000000*hG+17080000*n+36000000*v)
  (pay : Pay priceB t n m v b u z i a J τ tags ℓ hG k G j gift) : False := by
  norm_num [Pay, budget, priceB] at pay
  linarith

theorem closeD_scalar (t n m v a τ tags ℓ G j gift : ℝ)
  (an : 0 ≤ a) (gn : 0 ≤ G) (fg : 0 ≤ gift)
  (tier : j+1 ≤ 2*G+13*(1048575+0)+3*t)
   
  (gate : 82320000*ℓ+4195200*n+32575200*m+25000000*t+1000000*tags <
    7712793870400+29000000*v+350000*gift+1000000*τ)
  (pay : Pay priceD t n m v 0 0 0 0 a 0 τ tags ℓ 0 0 G j gift) : False := by
  norm_num [Pay, budget, priceD] at pay
  linarith

theorem closeB_scalar (t n m v a τ tags ℓ G j gift : ℝ)
  (an : 0 ≤ a) (gn : 0 ≤ G) (fg : 0 ≤ gift)
  (tier : j+1 ≤ 2*G+13*(1048575+0)+3*t)
   
  (gate : 30709970*t+124800000*ℓ+35920000*m <
    9664855674240+17080000*n+36000000*v+175000*gift)
  (pay : Pay priceB t n m v 0 0 0 0 a 0 τ tags ℓ 0 0 G j gift) : False := by
  norm_num [Pay, budget, priceB] at pay
  linarith

end
end Global72

namespace Global72
set_option maxHeartbeats 6000000
theorem Dregular :
    ((29-3*(49/25+3)^2+3*(49/25)^2+(6*49/25-2)*3+4) : ℝ) ≤ 0 := by norm_num
theorem Dthick1_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+2*T+1*U ≤ 13) (p7 : 1*H ≤ 3)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*1+(6*49/25-1)*H-2*1*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (34/25)]
theorem Dthick1_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+2*T+1*U ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*1+(6*49/25-1)*H-2*1*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 14 := by linarith [bd (1707/1000)]
theorem Dthick2_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+4*T+1*U ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*2+(6*49/25-1)*H-2*2*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (2373/1000)]
theorem Dthick3_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+6*T+1*U ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*3+(6*49/25-1)*H-2*3*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (76/25)]
theorem Dthick4_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+8*T+1*U ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*4+(6*49/25-1)*H-2*4*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (3707/1000)]
theorem Dthick5_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+10*T+1*U ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*5+(6*49/25-1)*H-2*5*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (4373/1000)]
theorem Dthick6_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+12*T+1*U ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*6+(6*49/25-1)*H-2*6*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (126/25)]
theorem Dthick7_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+14*T+1*U ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*7+(6*49/25-1)*H-2*7*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (6117/1000)]
theorem Dthick8_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+16*T+1*U ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*8+(6*49/25-1)*H-2*8*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (3597/500)]
theorem Dthick9_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+18*T+1*U ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*49/25+801/100*9+(6*49/25-1)*H-2*9*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (8271/1000)]
theorem DthickTail (H R W X Y g : ℝ)
    (p0 : 10 ≤ 1*g) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*W) (p4 : 10*W ≤ 1*Y) (p5 : 0 ≤ 1*X)
    (p6 : 3*X+2*Y+1*W ≤ 13*g) (p7 : 10*R ≤ 1*X) :
    0 ≤ 832/25+1999/100*g-269/25*H-2*X-196/25*W-4/3*Y := by linarith
theorem Ddiscount0 :
    ((29-3*(49/25+3)^2+3*(49/25)^2*(5/6)+(801/100-4*7+2*13/3)*0+6*49/25*(5/6)*(4+2*0/3)) : ℝ) ≤ 6 := by norm_num
theorem Dthin0 :
    ((29-3*(49/25+3)^2+3*(49/25)^2*(5/6)+(801/100-4*7+2*13/3)*0+24*49/25) : ℝ) ≤ 3*6 := by norm_num
theorem Ddiscount1 :
    ((29-3*(49/25+3)^2+3*(49/25)^2*(5/6)+(801/100-4*7+2*13/3)*1+6*49/25*(5/6)*(4+2*1/3)) : ℝ) ≤ 6 := by norm_num
theorem Dthin1 :
    ((29-3*(49/25+3)^2+3*(49/25)^2*(5/6)+(801/100-4*7+2*13/3)*1+28*49/25) : ℝ) ≤ 3*6 := by norm_num
theorem Dordinary (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+1*T ≤ 5) (p8 : 1*H+1*U ≤ 4)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(49/25+3)^2+3*(49/25)^2+(6*7-13)*1+6*49/25*H-4*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 18 := by linarith [bd (51/50)]
theorem Dpeak (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+1*T ≤ 5)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(49/25+3)^2+3*(49/25)^2+(6*7-13)*1+6*49/25*H-4*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 37 := by linarith [bd (26/25)]
theorem Dshallow (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+2*T ≤ 5)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(49/25+3)^2+3*(49/25)^2+(6*7-13)*2+6*49/25*H-7*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 18 := by linarith [bd (2027/1000)]
theorem Ddeep (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+2*T ≤ 5)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(49/25+3)^2+3*(49/25)^2+(6*7-13)*2+6*49/25*H-7*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 36 := by linarith [bd (51/25)]
theorem Dthird (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+3*T ≤ 5) (p8 : 1*H+3*U ≤ 4)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(49/25+3)^2+3*(49/25)^2+(6*7-13)*3+6*49/25*H-10*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 30 := by linarith [bd (303/100)]
theorem DheavyTail (H R T U d : ℝ)
    (p0 : 4 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 1*H ≤ 1*R)
    (p3 : 1*U ≤ 1*T) (p4 : 1*R+1*T ≤ 5) :
    0 ≤ 6*(3*d-4)-(-832/25+294/25*(H+U)-R+2*d) := by linarith
theorem DmarkPrim :
    ((29-3*(49/25+3)^2+6*7-13+3*(49/25)^2+20*49/25-8*7+4*13/3) : ℝ) ≤ 0 := by norm_num
theorem DmarkDiv :
    ((29-3*(49/25+3)^2+6*7-13-4+3*(49/25)^2+12*49/25+15-6*7+6*49/25) : ℝ) ≤ 0 := by norm_num
theorem Dpaint2 :
    ((29-3*(49/25+3)^2+6*7*2-13*2+6*49/25*1-7*1-3*(7-49/25-1)^2+3*(49/25)^2) : ℝ) ≤ 0 := by norm_num
theorem Dpaint3 :
    ((29-3*(49/25+3)^2+6*7*3-13*3+6*49/25*0-7*0-3*(7-49/25-0)^2+3*(49/25)^2) : ℝ) ≤ 0 := by norm_num
theorem DlowOne :
    ((3*(49/25)^2*(1)+6*49/25*(1)) : ℝ) ≤ 1419/50 := by norm_num
theorem DlowSimple :
    ((3*(49/25)^2*(3/4)+6*49/25*(3/2)) : ℝ) ≤ 1419/50 := by norm_num
theorem DlowShared :
    ((3*(49/25)^2*(1/2)+6*49/25*(2)) : ℝ) ≤ 1469/50 := by norm_num
theorem Dwide :
    ((3*(49/25)^2*(5/8)+6*49/25*(15/8)) : ℝ) ≤ 1469/50 := by norm_num
theorem Dmiddle :
    ((3*(49/25)^2*(3/5)+6*49/25*(8/5)) : ℝ) ≤ 1469/50 := by norm_num
theorem DdeepFan (H L : ℝ)
    (p0 : 0 ≤ 1*H) (p1 : 1*H ≤ 2) (p2 : 0 ≤ 1*L)
    (p3 : 1*L+1*H ≤ 2) :
    0 ≤ 28493/1250-294/25*H+(H-L) := by linarith
theorem Dlow1_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+2*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*1-2*1*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (101/125)]
theorem Dlow1_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+4*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*2-2*2*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (202/125)]
theorem Dlow1_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+6*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*3-2*3*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (303/125)]
theorem Dlow1_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+8*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*4-2*4*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (404/125)]
theorem Dlow1_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+10*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*5-2*5*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (101/25)]
theorem Dlow1_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+12*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*6-2*6*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (4707/1000)]
theorem Dlow1_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+14*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*7-2*7*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (2789/500)]
theorem Dlow1_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+16*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*8-2*8*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (1331/200)]
theorem Dlow1_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+18*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*9-2*9*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (1933/250)]
theorem Dlow1_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+20*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*10-2*10*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (8809/1000)]
theorem Dlow1_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+22*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*11-2*11*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (4943/500)]
theorem Dlow1_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+24*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*12-2*12*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (10963/1000)]
theorem Dlow1_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+26*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*13-2*13*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (12)]
theorem Dlow1_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+28*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*14-2*14*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (12)]
theorem Dlow1_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+30*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*15-2*15*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (12)]
theorem Dlow1_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+32*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*16-2*16*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (12)]
theorem Dlow2_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+2*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*1-2*1*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (481/500)]
theorem Dlow2_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+4*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*2-2*2*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (481/250)]
theorem Dlow2_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+6*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*3-2*3*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (1443/500)]
theorem Dlow2_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+8*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*4-2*4*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (481/125)]
theorem Dlow2_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+10*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*5-2*5*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (4573/1000)]
theorem Dlow2_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+12*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*6-2*6*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (131/25)]
theorem Dlow2_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+14*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*7-2*7*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (5907/1000)]
theorem Dlow2_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+16*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*8-2*8*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (1331/200)]
theorem Dlow2_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+18*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*9-2*9*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (1933/250)]
theorem Dlow2_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+20*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*10-2*10*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (8809/1000)]
theorem Dlow2_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+22*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*11-2*11*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (4943/500)]
theorem Dlow2_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+24*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*12-2*12*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (10963/1000)]
theorem Dlow2_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+26*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*13-2*13*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (12)]
theorem Dlow2_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+28*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*14-2*14*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (12)]
theorem Dlow2_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+30*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*15-2*15*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (12)]
theorem Dlow2_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+32*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(5/6)+6*49/25*H+801/100*16-2*16*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1419/50 := by linarith [bd (12)]
theorem Dlow3_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+2*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*1-2*1*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (151/100)]
theorem Dlow3_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+4*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*2-2*2*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (151/50)]
theorem Dlow3_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+6*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*3-2*3*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (453/100)]
theorem Dlow3_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+8*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*4-2*4*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (5899/1000)]
theorem Dlow3_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+10*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*5-2*5*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (6707/1000)]
theorem Dlow3_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+12*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*6-2*6*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (7373/1000)]
theorem Dlow3_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+14*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*7-2*7*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (201/25)]
theorem Dlow3_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+16*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*8-2*8*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (8707/1000)]
theorem Dlow3_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+18*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*9-2*9*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (9373/1000)]
theorem Dlow3_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+20*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*10-2*10*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (251/25)]
theorem Dlow3_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+22*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*11-2*11*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (10707/1000)]
theorem Dlow3_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+24*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*12-2*12*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (11373/1000)]
theorem Dlow3_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+26*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*13-2*13*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (12)]
theorem Dlow3_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+28*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*14-2*14*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (12)]
theorem Dlow3_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+30*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*15-2*15*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (12)]
theorem Dlow3_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+32*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*16-2*16*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1469/50 := by linarith [bd (12)]
theorem Dlow4_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+2*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*1-2*1*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (2283/1000)]
theorem Dlow4_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+4*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*2-2*2*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (3619/1000)]
theorem Dlow4_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+6*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*3-2*3*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (24/5)]
theorem Dlow4_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+8*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*4-2*4*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (5899/1000)]
theorem Dlow4_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+10*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*5-2*5*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (6707/1000)]
theorem Dlow4_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+12*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*6-2*6*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (7373/1000)]
theorem Dlow4_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+14*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*7-2*7*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (201/25)]
theorem Dlow4_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+16*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*8-2*8*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (8707/1000)]
theorem Dlow4_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+18*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*9-2*9*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (9373/1000)]
theorem Dlow4_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+20*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*10-2*10*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (251/25)]
theorem Dlow4_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+22*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*11-2*11*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (10707/1000)]
theorem Dlow4_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+24*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*12-2*12*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (11373/1000)]
theorem Dlow4_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+26*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*13-2*13*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (12)]
theorem Dlow4_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+28*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*14-2*14*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (12)]
theorem Dlow4_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+30*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*15-2*15*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (12)]
theorem Dlow4_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+32*T ≤ 13)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*16-2*16*R+
      6*l*(R-7+49/25*U)+3*l^2*T) :
    S ≤ 1769/50 := by linarith [bd (12)]
theorem DlowTail (H W X Y g : ℝ)
    (p0 : 17 ≤ 1*g) (p1 : 1*H ≤ 4) (p2 : 0 ≤ 1*H)
    (p3 : 17*H ≤ 1*X) (p4 : 0 ≤ 1*W) (p5 : 17*W ≤ 1*Y)
    (p6 : 3*X+2*Y ≤ 13*g) :
    0 ≤ 21069/1250+1999/100*g-294/25*H-2*X-196/25*W-4/3*Y := by linarith
theorem Dvert1_1_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 1*V ≤ 32) (p16 : 1*V+32*H ≤ 1*X+32) (p17 : 1*X ≤ 32*R)
    (p18 : 32*H+1*X ≤ 32*R+29+1*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*g-X+(6*7-13)*d+
      6*l*(X-7*V+49/25*W)+3*l^2*Y) :
    S ≤ 1419/50+3*6*d := by linarith [bd (337/1000)]
theorem Dvert1_1_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 32 ≤ 1*V) (p16 : 32*W ≤ 1*Y) (p17 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*g-X+(6*7-13)*d+
      6*l*(X-7*V+49/25*W)+3*l^2*Y) :
    S ≤ 1419/50+3*6*d := by linarith [bd (1/3)]
theorem Dvert1_0_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 13*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 1*V ≤ 32)
    (p15 : 1*V+32*H ≤ 1*X+32) (p16 : 1*X ≤ 32*R) (p17 : 32*H+1*X ≤ 32*R+27+1*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*g-X+(6*7-13)*d+
      6*l*(X-7*V+49/25*W)+3*l^2*Y) :
    S ≤ 1419/50+3*6*d := by linarith [bd (101/250)]
theorem Dvert1_0_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 13*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 32 ≤ 1*V)
    (p15 : 32*W ≤ 1*Y) (p16 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1)+6*49/25*H+801/100*g-X+(6*7-13)*d+
      6*l*(X-7*V+49/25*W)+3*l^2*Y) :
    S ≤ 1419/50+3*6*d := by linarith [bd (1/3)]
theorem Dvert4_1_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 2) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 1*V ≤ 32) (p16 : 2*V+32*H ≤ 1*X+64) (p17 : 1*X ≤ 32*R)
    (p18 : 32*H+1*X ≤ 32*R+58+2*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*g-X+(6*7-13)*d+
      6*l*(X-7*V+49/25*W)+3*l^2*Y) :
    S ≤ 1419/50+3*6*d := by linarith [bd (447/1000)]
theorem Dvert4_1_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 2) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 32 ≤ 1*V) (p16 : 32*W ≤ 1*Y) (p17 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*g-X+(6*7-13)*d+
      6*l*(X-7*V+49/25*W)+3*l^2*Y) :
    S ≤ 1419/50+3*6*d := by linarith [bd (1/3)]
theorem Dvert4_0_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 4) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 13*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 1*V ≤ 32)
    (p15 : 4*V+32*H ≤ 1*X+128) (p16 : 1*X ≤ 32*R) (p17 : 32*H+1*X ≤ 32*R+108+4*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*g-X+(6*7-13)*d+
      6*l*(X-7*V+49/25*W)+3*l^2*Y) :
    S ≤ 1419/50+3*6*d := by linarith [bd (403/500)]
theorem Dvert4_0_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 4) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 13*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 32 ≤ 1*V)
    (p15 : 32*W ≤ 1*Y) (p16 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(49/25)^2*(1/2)+6*49/25*H+801/100*g-X+(6*7-13)*d+
      6*l*(X-7*V+49/25*W)+3*l^2*Y) :
    S ≤ 1419/50+3*6*d := by linarith [bd (1/3)]
theorem Doutside0 (V c g k s : ℝ)
    (p0 : 0 ≤ 1*c) (p1 : 0 ≤ 1*g) (p2 : 0 ≤ 1*s)
    (p3 : 0 ≤ 1*k) (p4 : 0 ≤ 1*V) (p5 : 3*c+2*g+1*k ≤ 1*V+1*s)
    (p6 : 1*V+1*s ≤ 3*c+2*g+1*k) (p7 : 0 ≤ 1*g) (p8 : 1*g ≤ 0) :
    0 ≤ -12*c-801/100*g+29/3*V+4*s-4*k := by linarith
theorem Doutside1 (V c g k s : ℝ)
    (p0 : 0 ≤ 1*c) (p1 : 0 ≤ 1*g) (p2 : 0 ≤ 1*s)
    (p3 : 0 ≤ 1*k) (p4 : 0 ≤ 1*V) (p5 : 3*c+2*g+1*k ≤ 1*V+1*s)
    (p6 : 1*V+1*s ≤ 3*c+2*g+1*k) (p7 : 0 ≤ 1*s) (p8 : 1*s ≤ 0) :
    0 ≤ -12*c-801/100*g+29/3*V+4*s-4*k := by linarith
theorem Dhome (V X Y c g : ℝ)
    (p0 : 0 ≤ 1*c) (p1 : 0 ≤ 1*g) (p2 : 3*c+2*g ≤ 1*V)
    (p3 : 1*V ≤ 3*c+2*g) (p4 : 0 ≤ 1*X) (p5 : 3*X+1*Y ≤ 13*V) :
    0 ≤ -11*c-2201/100*g+X-42/13*(X-7*V)-147/169*Y := by linarith
theorem Dshared0 (V c g k s t : ℝ)
    (p0 : 0 ≤ 1*c) (p1 : 0 ≤ 1*g) (p2 : 0 ≤ 1*s)
    (p3 : 0 ≤ 1*k) (p4 : 0 ≤ 1*V) (p5 : 0 ≤ 1*t)
    (p6 : 3*c+2*g+1*k ≤ 1*V+1*s+2*t) (p7 : 1*V+1*s+2*t ≤ 3*c+2*g+1*k) (p8 : 0 ≤ 1*g)
    (p9 : 1*g ≤ 0) :
    0 ≤ -12*c+16*t-801/100*g+25/6*V+4*s-4*k := by linarith
theorem Dshared1 (V c g k s t : ℝ)
    (p0 : 0 ≤ 1*c) (p1 : 0 ≤ 1*g) (p2 : 0 ≤ 1*s)
    (p3 : 0 ≤ 1*k) (p4 : 0 ≤ 1*V) (p5 : 0 ≤ 1*t)
    (p6 : 3*c+2*g+1*k ≤ 1*V+1*s+2*t) (p7 : 1*V+1*s+2*t ≤ 3*c+2*g+1*k) (p8 : 0 ≤ 1*s)
    (p9 : 1*s ≤ 0) :
    0 ≤ -12*c+16*t-801/100*g+25/6*V+4*s-4*k := by linarith
theorem Danchor (K a c j : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 1*a ≤ 1*j)
    (p3 : 1*c ≤ 1*a) (p4 : 1*j ≤ 1*K) :
    0 ≤ 19*a-429/16*j-(1/2*c+33/2*(4*j+a)-1485/16*K) := by linarith
theorem Dpole (D K a c j : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 1*a ≤ 1*j)
    (p3 : 3*c ≤ 3*j+1*D) (p4 : 0 ≤ 1*D) (p5 : 1*j ≤ 1*K) :
    0 ≤ 25/4*j+6*D-(1/2*c+16*j+33/2*(4*j+a)-1485/16*K) := by linarith
theorem Aregular :
    ((29-3*(376/125+3)^2+3*(376/125)^2+(6*376/125-2)*3+4) : ℝ) ≤ 0 := by norm_num
theorem Athick1_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+2*T+1*U ≤ 14) (p7 : 1*H ≤ 3)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*1+(6*376/125-1)*H-2*1*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (643/500)]
theorem Athick1_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+2*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*1+(6*376/125-1)*H-2*1*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 14 := by linarith [bd (381/200)]
theorem Athick2_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+4*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*2+(6*376/125-1)*H-2*2*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (643/250)]
theorem Athick3_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+6*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*3+(6*376/125-1)*H-2*3*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (3239/1000)]
theorem Athick4_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+8*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*4+(6*376/125-1)*H-2*4*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (781/200)]
theorem Athick5_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+10*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*5+(6*376/125-1)*H-2*5*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (1143/250)]
theorem Athick6_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+12*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*6+(6*376/125-1)*H-2*6*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (5239/1000)]
theorem Athick7_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+14*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*7+(6*376/125-1)*H-2*7*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (1237/200)]
theorem Athick8_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+16*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*8+(6*376/125-1)*H-2*8*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (7411/1000)]
theorem Athick9_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+18*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*376/125+1642277/100000*9+(6*376/125-1)*H-2*9*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (2159/250)]
theorem AthickTail (H R W X Y g : ℝ)
    (p0 : 10 ≤ 1*g) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*W) (p4 : 10*W ≤ 1*Y) (p5 : 0 ≤ 1*X)
    (p6 : 3*X+2*Y+1*W ≤ 14*g) (p7 : 10*R ≤ 1*X) :
    0 ≤ 6518/125+1789723/100000*g-2131/125*H-2*X-1504/125*W-4/3*Y := by linarith
theorem Adiscount0 :
    ((29-3*(376/125+3)^2+3*(376/125)^2*(5/6)+(1642277/100000-4*429/50+2*14/3)*0+6*376/125*(5/6)*(4+2*0/3)) : ℝ) ≤ 13/2 := by norm_num
theorem Athin0 :
    ((29-3*(376/125+3)^2+3*(376/125)^2*(5/6)+(1642277/100000-4*429/50+2*14/3)*0+24*376/125) : ℝ) ≤ 3*13/2 := by norm_num
theorem Adiscount1 :
    ((29-3*(376/125+3)^2+3*(376/125)^2*(5/6)+(1642277/100000-4*429/50+2*14/3)*1+6*376/125*(5/6)*(4+2*1/3)) : ℝ) ≤ 13/2 := by norm_num
theorem Athin1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(376/125+3)^2+3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*1-2*1*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 39/2 := by linarith [bd (2073/1000)]
theorem Aordinary (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+1*T ≤ 5) (p8 : 1*H+1*U ≤ 4)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(376/125+3)^2+3*(376/125)^2+(6*429/50-14)*1+6*376/125*H-4*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 39/2 := by linarith [bd (643/500)]
theorem Apeak (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+1*T ≤ 5)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(376/125+3)^2+3*(376/125)^2+(6*429/50-14)*1+6*376/125*H-4*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 1710569/50000 := by linarith [bd (393/250)]
theorem Ashallow (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+2*T ≤ 5)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(376/125+3)^2+3*(376/125)^2+(6*429/50-14)*2+6*376/125*H-7*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 39/2 := by linarith [bd (2381/1000)]
theorem Adeep (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+2*T ≤ 5)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(376/125+3)^2+3*(376/125)^2+(6*429/50-14)*2+6*376/125*H-7*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 39 := by linarith [bd (643/250)]
theorem Athird (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+3*T ≤ 5) (p8 : 1*H+3*U ≤ 4)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(376/125+3)^2+3*(376/125)^2+(6*429/50-14)*3+6*376/125*H-10*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 65/2 := by linarith [bd (3429/1000)]
theorem AheavyTail (H R T U d : ℝ)
    (p0 : 4 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 1*H ≤ 1*R)
    (p3 : 1*U ≤ 1*T) (p4 : 1*R+1*T ≤ 5) :
    0 ≤ 13/2*(3*d-4)-(-6518/125+2256/125*(H+U)-R+1*d) := by linarith
theorem ApeakPrim (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(376/125+3)^2+3*(376/125)^2+(6*429/50-14)*1+6*376/125*H-4*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 30 := by linarith [bd (2239/1000)]
theorem AmarkPrim :
    ((29-3*(376/125+3)^2+6*429/50-14+3*(376/125)^2+20*376/125-8*429/50+4*14/3) : ℝ) ≤ 0 := by norm_num
theorem AmarkDiv :
    ((29-3*(376/125+3)^2+6*429/50-14-4+3*(376/125)^2+12*376/125+15-6*429/50+6*376/125) : ℝ) ≤ 0 := by norm_num
theorem Apaint2 :
    ((29-3*(376/125+3)^2+6*429/50*2-14*2+6*376/125*1-7*1-3*(429/50-376/125-1)^2+3*(376/125)^2) : ℝ) ≤ 0 := by norm_num
theorem Apaint3 :
    ((29-3*(376/125+3)^2+6*429/50*3-14*3+6*376/125*0-7*0-3*(429/50-376/125-0)^2+3*(376/125)^2) : ℝ) ≤ 0 := by norm_num
theorem AlowOne :
    ((3*(376/125)^2*(1)+6*376/125*(1)) : ℝ) ≤ 123/2 := by norm_num
theorem AlowSimple :
    ((3*(376/125)^2*(3/4)+6*376/125*(3/2)) : ℝ) ≤ 123/2 := by norm_num
theorem AlowShared :
    ((3*(376/125)^2*(1/2)+6*376/125*(2)) : ℝ) ≤ 123/2 := by norm_num
theorem AtwoFan :
    ((3*(376/125)^2*(2/3)+6*376/125*(2)) : ℝ) ≤ 123/2 := by norm_num
theorem Alow1_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*1-2*1*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (831/1000)]
theorem Alow1_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*2-2*2*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (1663/1000)]
theorem Alow1_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+6*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*3-2*3*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (1247/500)]
theorem Alow1_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+8*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*4-2*4*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (133/40)]
theorem Alow1_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+10*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*5-2*5*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (1039/250)]
theorem Alow1_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+12*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*6-2*6*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (981/200)]
theorem Alow1_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+14*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*7-2*7*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (1393/250)]
theorem Alow1_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+16*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*8-2*8*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (3399/500)]
theorem Alow1_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+18*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*9-2*9*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (8023/1000)]
theorem Alow1_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+20*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*10-2*10*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (9249/1000)]
theorem Alow1_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+22*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*11-2*11*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (419/40)]
theorem Alow1_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+24*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*12-2*12*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (11701/1000)]
theorem Alow1_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+26*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*13-2*13*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow1_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+28*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*14-2*14*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow1_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+30*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*15-2*15*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow1_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+32*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*16-2*16*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow2_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*1-2*1*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (509/500)]
theorem Alow2_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*2-2*2*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (2037/1000)]
theorem Alow2_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+6*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*3-2*3*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (611/200)]
theorem Alow2_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+8*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*4-2*4*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (4073/1000)]
theorem Alow2_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+10*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*5-2*5*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (5021/1000)]
theorem Alow2_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+12*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*6-2*6*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (711/125)]
theorem Alow2_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+14*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*7-2*7*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (1271/200)]
theorem Alow2_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+16*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*8-2*8*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (7021/1000)]
theorem Alow2_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+18*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*9-2*9*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (8023/1000)]
theorem Alow2_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+20*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*10-2*10*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (9249/1000)]
theorem Alow2_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+22*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*11-2*11*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (419/40)]
theorem Alow2_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+24*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*12-2*12*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (11701/1000)]
theorem Alow2_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+26*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*13-2*13*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow2_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+28*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*14-2*14*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow2_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+30*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*15-2*15*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow2_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+32*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(5/6)+6*376/125*H+1642277/100000*16-2*16*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow3_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*1-2*1*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (163/100)]
theorem Alow3_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*2-2*2*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (3261/1000)]
theorem Alow3_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+6*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*3-2*3*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (4891/1000)]
theorem Alow3_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+8*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*4-2*4*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (3261/500)]
theorem Alow3_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+10*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*5-2*5*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (7811/1000)]
theorem Alow3_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+12*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*6-2*6*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (8819/1000)]
theorem Alow3_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+14*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*7-2*7*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (1897/200)]
theorem Alow3_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+16*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*8-2*8*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (1269/125)]
theorem Alow3_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+18*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*9-2*9*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (10819/1000)]
theorem Alow3_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+20*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*10-2*10*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (2297/200)]
theorem Alow3_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+22*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*11-2*11*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow3_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+24*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*12-2*12*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow3_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+26*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*13-2*13*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow3_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+28*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*14-2*14*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow3_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+30*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*15-2*15*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow3_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+32*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*16-2*16*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 123/2 := by linarith [bd (12)]
theorem Alow4_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*1-2*1*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (2669/1000)]
theorem Alow4_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*2-2*2*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (833/200)]
theorem Alow4_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+6*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*3-2*3*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (1367/250)]
theorem Alow4_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+8*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*4-2*4*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (834/125)]
theorem Alow4_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+10*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*5-2*5*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (7811/1000)]
theorem Alow4_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+12*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*6-2*6*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (8819/1000)]
theorem Alow4_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+14*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*7-2*7*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (1897/200)]
theorem Alow4_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+16*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*8-2*8*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (1269/125)]
theorem Alow4_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+18*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*9-2*9*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (10819/1000)]
theorem Alow4_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+20*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*10-2*10*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (2297/200)]
theorem Alow4_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+22*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*11-2*11*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (12)]
theorem Alow4_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+24*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*12-2*12*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (12)]
theorem Alow4_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+26*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*13-2*13*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (12)]
theorem Alow4_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+28*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*14-2*14*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (12)]
theorem Alow4_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+30*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*15-2*15*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (12)]
theorem Alow4_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+32*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*16-2*16*R+
      6*l*(R-429/50+376/125*U)+3*l^2*T) :
    S ≤ 68 := by linarith [bd (12)]
theorem AlowTail (H W X Y g : ℝ)
    (p0 : 17 ≤ 1*g) (p1 : 1*H ≤ 4) (p2 : 0 ≤ 1*H)
    (p3 : 17*H ≤ 1*X) (p4 : 0 ≤ 1*W) (p5 : 17*W ≤ 1*Y)
    (p6 : 3*X+2*Y ≤ 14*g) :
    0 ≤ 1073619/31250+1789723/100000*g-2256/125*H-2*X-1504/125*W-4/3*Y := by linarith
theorem Avert1_1_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 1*V ≤ 32) (p16 : 1*V+32*H ≤ 1*X+32) (p17 : 1*X ≤ 32*R)
    (p18 : 32*H+1*X ≤ 32*R+29+1*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*g-X+(6*429/50-14)*d+
      6*l*(X-429/50*V+376/125*W)+3*l^2*Y) :
    S ≤ 123/2+3*13/2*d := by linarith [bd (381/1000)]
theorem Avert1_1_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 32 ≤ 1*V) (p16 : 32*W ≤ 1*Y) (p17 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*g-X+(6*429/50-14)*d+
      6*l*(X-429/50*V+376/125*W)+3*l^2*Y) :
    S ≤ 123/2+3*13/2*d := by linarith [bd (1/3)]
theorem Avert1_0_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 14*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 1*V ≤ 32)
    (p15 : 1*V+32*H ≤ 1*X+32) (p16 : 1*X ≤ 32*R) (p17 : 32*H+1*X ≤ 32*R+27+1*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*g-X+(6*429/50-14)*d+
      6*l*(X-429/50*V+376/125*W)+3*l^2*Y) :
    S ≤ 123/2+3*13/2*d := by linarith [bd (52/125)]
theorem Avert1_0_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 14*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 32 ≤ 1*V)
    (p15 : 32*W ≤ 1*Y) (p16 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1)+6*376/125*H+1642277/100000*g-X+(6*429/50-14)*d+
      6*l*(X-429/50*V+376/125*W)+3*l^2*Y) :
    S ≤ 123/2+3*13/2*d := by linarith [bd (1/3)]
theorem Avert4_1_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 2) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 1*V ≤ 32) (p16 : 2*V+32*H ≤ 1*X+64) (p17 : 1*X ≤ 32*R)
    (p18 : 32*H+1*X ≤ 32*R+58+2*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*g-X+(6*429/50-14)*d+
      6*l*(X-429/50*V+376/125*W)+3*l^2*Y) :
    S ≤ 123/2+3*13/2*d := by linarith [bd (141/250)]
theorem Avert4_1_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 2) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 32 ≤ 1*V) (p16 : 32*W ≤ 1*Y) (p17 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*g-X+(6*429/50-14)*d+
      6*l*(X-429/50*V+376/125*W)+3*l^2*Y) :
    S ≤ 123/2+3*13/2*d := by linarith [bd (1/3)]
theorem Avert4_0_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 4) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 14*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 1*V ≤ 32)
    (p15 : 4*V+32*H ≤ 1*X+128) (p16 : 1*X ≤ 32*R) (p17 : 32*H+1*X ≤ 32*R+108+4*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*g-X+(6*429/50-14)*d+
      6*l*(X-429/50*V+376/125*W)+3*l^2*Y) :
    S ≤ 123/2+3*13/2*d := by linarith [bd (803/1000)]
theorem Avert4_0_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 4) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 14*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 32 ≤ 1*V)
    (p15 : 32*W ≤ 1*Y) (p16 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(376/125)^2*(1/2)+6*376/125*H+1642277/100000*g-X+(6*429/50-14)*d+
      6*l*(X-429/50*V+376/125*W)+3*l^2*Y) :
    S ≤ 123/2+3*13/2*d := by linarith [bd (1/3)]
theorem Aoutside0 (V c g k s : ℝ)
    (p0 : 0 ≤ 1*c) (p1 : 0 ≤ 1*g) (p2 : 0 ≤ 1*s)
    (p3 : 0 ≤ 1*k) (p4 : 0 ≤ 1*V) (p5 : 3*c+2*g+1*k ≤ 1*V+1*s)
    (p6 : 1*V+1*s ≤ 3*c+2*g+1*k) (p7 : 0 ≤ 1*g) (p8 : 1*g ≤ 0) :
    0 ≤ -899/50*c-2442277/100000*g+937/75*V+410569/50000*s-4*k := by linarith
theorem Aoutside1 (V c g k s : ℝ)
    (p0 : 0 ≤ 1*c) (p1 : 0 ≤ 1*g) (p2 : 0 ≤ 1*s)
    (p3 : 0 ≤ 1*k) (p4 : 0 ≤ 1*V) (p5 : 3*c+2*g+1*k ≤ 1*V+1*s)
    (p6 : 1*V+1*s ≤ 3*c+2*g+1*k) (p7 : 0 ≤ 1*s) (p8 : 1*s ≤ 0) :
    0 ≤ -899/50*c-2442277/100000*g+937/75*V+410569/50000*s-4*k := by linarith
theorem Aanchor0 (K a j : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 1*a ≤ 1*j)
    (p3 : 1*j ≤ 1*K) :
    0 ≤ 687/25*a-6269/100*j-(687/25*(4*j+a)-432123/2500*K) := by linarith
theorem Aanchor1 (K W a g j s : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 0 ≤ 1*g)
    (p3 : 0 ≤ 1*s) (p4 : 1*j ≤ 1*K) (p5 : 11*W+1*j ≤ 12*K)
    (p6 : 13*j+3*a+2*g ≤ 14*W+1*s) (p7 : 1*g ≤ 1*j) :
    0 ≤ 687/25*a-6269/100*j+210569/50000*s-(587/25*(4*j+a)+2126831/300000*g-552123/2500*K+196/3*W-14/3*j+2/3*s) := by linarith
theorem Aanchor2 (K W a g j s : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 0 ≤ 1*g)
    (p3 : 0 ≤ 1*s) (p4 : 1*j ≤ 1*K) (p5 : 11*W+1*j ≤ 12*K)
    (p6 : 13*j+3*a+2*g ≤ 14*W+1*s) (p7 : 0 ≤ 1*s) (p8 : 1*s ≤ 0) :
    0 ≤ 687/25*a-6269/100*j+210569/50000*s-(587/25*(4*j+a)+2126831/300000*g-552123/2500*K+196/3*W-14/3*j+2/3*s) := by linarith
theorem Apole (D K a c g j s : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 1*a ≤ 1*j)
    (p3 : 0 ≤ 1*g) (p4 : 0 ≤ 1*s) (p5 : 1*j ≤ 1*K)
    (p6 : 3*c ≤ 3*j+1*D) (p7 : 0 ≤ 1*D) (p8 : 24*j+3*a+2*g ≤ 14*K+1*s) :
    0 ≤ (-65)*j+13*a+13/2*D+210569/50000*s-(587/25*(4*j+a)+2126831/300000*g-1166369/7500*K+2*c+28/3*j) := by linarith
theorem Bregular :
    ((29-3*(13/5+3)^2+3*(13/5)^2+(6*13/5-2)*3+4) : ℝ) ≤ 0 := by norm_num
theorem Bthick1_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+2*T+1*U ≤ 14) (p7 : 1*H ≤ 3)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*1+(6*13/5-1)*H-2*1*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (6/5)]
theorem Bthick1_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+2*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*1+(6*13/5-1)*H-2*1*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 14 := by linarith [bd (1733/1000)]
theorem Bthick2_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+4*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*2+(6*13/5-1)*H-2*2*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (12/5)]
theorem Bthick3_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+6*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*3+(6*13/5-1)*H-2*3*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (3067/1000)]
theorem Bthick4_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+8*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*4+(6*13/5-1)*H-2*4*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (3733/1000)]
theorem Bthick5_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+10*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*5+(6*13/5-1)*H-2*5*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (22/5)]
theorem Bthick6_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+12*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*6+(6*13/5-1)*H-2*6*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (5067/1000)]
theorem Bthick7_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+14*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*7+(6*13/5-1)*H-2*7*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (5971/1000)]
theorem Bthick8_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+16*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*8+(6*13/5-1)*H-2*8*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (3557/500)]
theorem Bthick9_0 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*U) (p4 : 1*U ≤ 1*T) (p5 : 1*U ≤ 1)
    (p6 : 3*R+18*T+1*U ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 2-18*13/5+1513999/100000*9+(6*13/5-1)*H-2*9*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 0 := by linarith [bd (8257/1000)]
theorem BthickTail (H R W X Y g : ℝ)
    (p0 : 10 ≤ 1*g) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 0 ≤ 1*W) (p4 : 10*W ≤ 1*Y) (p5 : 0 ≤ 1*X)
    (p6 : 3*X+2*Y+1*W ≤ 14*g) (p7 : 10*R ≤ 1*X) :
    0 ≤ 224/5+1686001/100000*g-73/5*H-2*X-52/5*W-4/3*Y := by linarith
theorem Bdiscount0 :
    ((29-3*(13/5+3)^2+3*(13/5)^2*(5/6)+(1513999/100000-4*8+2*14/3)*0+6*13/5*(5/6)*(4+2*0/3)) : ℝ) ≤ 6 := by norm_num
theorem Bthin0 :
    ((29-3*(13/5+3)^2+3*(13/5)^2*(5/6)+(1513999/100000-4*8+2*14/3)*0+24*13/5) : ℝ) ≤ 3*6 := by norm_num
theorem Bdiscount1 :
    ((29-3*(13/5+3)^2+3*(13/5)^2*(5/6)+(1513999/100000-4*8+2*14/3)*1+6*13/5*(5/6)*(4+2*1/3)) : ℝ) ≤ 6 := by norm_num
theorem Bthin1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(13/5+3)^2+3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*1-2*1*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 18 := by linarith [bd (1833/1000)]
theorem Bordinary (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+1*T ≤ 5) (p8 : 1*H+1*U ≤ 4)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(13/5+3)^2+3*(13/5)^2+(6*8-14)*1+6*13/5*H-4*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 18 := by linarith [bd (6/5)]
theorem Bpeak (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+1*T ≤ 5)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(13/5+3)^2+3*(13/5)^2+(6*8-14)*1+6*13/5*H-4*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 3356999/100000 := by linarith [bd (7/5)]
theorem Bshallow (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+2*T ≤ 5)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(13/5+3)^2+3*(13/5)^2+(6*8-14)*2+6*13/5*H-7*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 18 := by linarith [bd (2267/1000)]
theorem Bdeep (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+2*T ≤ 5)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(13/5+3)^2+3*(13/5)^2+(6*8-14)*2+6*13/5*H-7*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 36 := by linarith [bd (12/5)]
theorem Bthird (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 1*R+3*T ≤ 5) (p8 : 1*H+3*U ≤ 4)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(13/5+3)^2+3*(13/5)^2+(6*8-14)*3+6*13/5*H-10*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 30 := by linarith [bd (33/10)]
theorem BheavyTail (H R T U d : ℝ)
    (p0 : 4 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 1*H ≤ 1*R)
    (p3 : 1*U ≤ 1*T) (p4 : 1*R+1*T ≤ 5) :
    0 ≤ 6*(3*d-4)-(-224/5+78/5*(H+U)-R+1*d) := by linarith
theorem BpeakPrim (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 29-3*(13/5+3)^2+3*(13/5)^2+(6*8-14)*1+6*13/5*H-4*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 30 := by linarith [bd (2067/1000)]
theorem BmarkPrim :
    ((29-3*(13/5+3)^2+6*8-14+3*(13/5)^2+20*13/5-8*8+4*14/3) : ℝ) ≤ 0 := by norm_num
theorem BmarkDiv :
    ((29-3*(13/5+3)^2+6*8-14-4+3*(13/5)^2+12*13/5+15-6*8+6*13/5) : ℝ) ≤ 0 := by norm_num
theorem Bpaint2 :
    ((29-3*(13/5+3)^2+6*8*2-14*2+6*13/5*1-7*1-3*(8-13/5-1)^2+3*(13/5)^2) : ℝ) ≤ 0 := by norm_num
theorem Bpaint3 :
    ((29-3*(13/5+3)^2+6*8*3-14*3+6*13/5*0-7*0-3*(8-13/5-0)^2+3*(13/5)^2) : ℝ) ≤ 0 := by norm_num
theorem BlowOne :
    ((3*(13/5)^2*(1)+6*13/5*(1)) : ℝ) ≤ 53 := by norm_num
theorem BlowSimple :
    ((3*(13/5)^2*(3/4)+6*13/5*(3/2)) : ℝ) ≤ 53 := by norm_num
theorem BlowShared :
    ((3*(13/5)^2*(1/2)+6*13/5*(2)) : ℝ) ≤ 53 := by norm_num
theorem BtwoFan :
    ((3*(13/5)^2*(2/3)+6*13/5*(2)) : ℝ) ≤ 53 := by norm_num
theorem Blow1_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*1-2*1*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (4/5)]
theorem Blow1_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*2-2*2*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (8/5)]
theorem Blow1_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+6*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*3-2*3*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12/5)]
theorem Blow1_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+8*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*4-2*4*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (16/5)]
theorem Blow1_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+10*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*5-2*5*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (4)]
theorem Blow1_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+12*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*6-2*6*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (4733/1000)]
theorem Blow1_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+14*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*7-2*7*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (27/5)]
theorem Blow1_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+16*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*8-2*8*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (6543/1000)]
theorem Blow1_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+18*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*9-2*9*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (3843/500)]
theorem Blow1_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+20*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*10-2*10*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (8829/1000)]
theorem Blow1_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+22*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*11-2*11*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (9971/1000)]
theorem Blow1_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+24*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*12-2*12*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (5557/500)]
theorem Blow1_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+26*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*13-2*13*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow1_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+28*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*14-2*14*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow1_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+30*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*15-2*15*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow1_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 1) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 1*U ≤ 1) (p7 : 3*R+32*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*16-2*16*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow2_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*1-2*1*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (479/500)]
theorem Blow2_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*2-2*2*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (1917/1000)]
theorem Blow2_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+6*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*3-2*3*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (23/8)]
theorem Blow2_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+8*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*4-2*4*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (3833/1000)]
theorem Blow2_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+10*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*5-2*5*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (4733/1000)]
theorem Blow2_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+12*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*6-2*6*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (27/5)]
theorem Blow2_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+14*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*7-2*7*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (6067/1000)]
theorem Blow2_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+16*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*8-2*8*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (6733/1000)]
theorem Blow2_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+18*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*9-2*9*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (3843/500)]
theorem Blow2_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+20*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*10-2*10*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (8829/1000)]
theorem Blow2_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+22*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*11-2*11*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (9971/1000)]
theorem Blow2_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+24*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*12-2*12*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (5557/500)]
theorem Blow2_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+26*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*13-2*13*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow2_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+28*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*14-2*14*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow2_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+30*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*15-2*15*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow2_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 2) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 6*U ≤ 5) (p7 : 3*R+32*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(5/6)+6*13/5*H+1513999/100000*16-2*16*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow3_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*1-2*1*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (37/25)]
theorem Blow3_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*2-2*2*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (74/25)]
theorem Blow3_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+6*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*3-2*3*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (111/25)]
theorem Blow3_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+8*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*4-2*4*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (148/25)]
theorem Blow3_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+10*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*5-2*5*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (37/5)]
theorem Blow3_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+12*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*6-2*6*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (8067/1000)]
theorem Blow3_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+14*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*7-2*7*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (8733/1000)]
theorem Blow3_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+16*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*8-2*8*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (47/5)]
theorem Blow3_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+18*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*9-2*9*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (10067/1000)]
theorem Blow3_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+20*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*10-2*10*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (10733/1000)]
theorem Blow3_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+22*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*11-2*11*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (57/5)]
theorem Blow3_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+24*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*12-2*12*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow3_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+26*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*13-2*13*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow3_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+28*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*14-2*14*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow3_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+30*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*15-2*15*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow3_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 3) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+32*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*16-2*16*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 53 := by linarith [bd (12)]
theorem Blow4_1 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+2*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*1-2*1*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (316/125)]
theorem Blow4_2 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+4*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*2-2*2*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (1983/500)]
theorem Blow4_3 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+6*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*3-2*3*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (653/125)]
theorem Blow4_4 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+8*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*4-2*4*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (639/100)]
theorem Blow4_5 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+10*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*5-2*5*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (37/5)]
theorem Blow4_6 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+12*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*6-2*6*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (8067/1000)]
theorem Blow4_7 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+14*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*7-2*7*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (8733/1000)]
theorem Blow4_8 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+16*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*8-2*8*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (47/5)]
theorem Blow4_9 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+18*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*9-2*9*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (10067/1000)]
theorem Blow4_10 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+20*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*10-2*10*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (10733/1000)]
theorem Blow4_11 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+22*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*11-2*11*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (57/5)]
theorem Blow4_12 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+24*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*12-2*12*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (12)]
theorem Blow4_13 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+26*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*13-2*13*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (12)]
theorem Blow4_14 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+28*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*14-2*14*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (12)]
theorem Blow4_15 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+30*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*15-2*15*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (12)]
theorem Blow4_16 (H R T U : ℝ)
    (p0 : 0 ≤ 1*R) (p1 : 0 ≤ 1*H) (p2 : 1*H ≤ 1*R)
    (p3 : 1*H ≤ 4) (p4 : 0 ≤ 1*U) (p5 : 1*U ≤ 1*T)
    (p6 : 2*U ≤ 1) (p7 : 3*R+32*T ≤ 14)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*16-2*16*R+
      6*l*(R-8+13/5*U)+3*l^2*T) :
    S ≤ 59 := by linarith [bd (12)]
theorem BlowTail (H W X Y g : ℝ)
    (p0 : 17 ≤ 1*g) (p1 : 1*H ≤ 4) (p2 : 0 ≤ 1*H)
    (p3 : 17*H ≤ 1*X) (p4 : 0 ≤ 1*W) (p5 : 17*W ≤ 1*Y)
    (p6 : 3*X+2*Y ≤ 14*g) :
    0 ≤ 818/25+1686001/100000*g-78/5*H-2*X-52/5*W-4/3*Y := by linarith
theorem Bvert1_1_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 1*V ≤ 32) (p16 : 1*V+32*H ≤ 1*X+32) (p17 : 1*X ≤ 32*R)
    (p18 : 32*H+1*X ≤ 32*R+29+1*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*g-X+(6*8-14)*d+
      6*l*(X-8*V+13/5*W)+3*l^2*Y) :
    S ≤ 53+3*6*d := by linarith [bd (367/1000)]
theorem Bvert1_1_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 32 ≤ 1*V) (p16 : 32*W ≤ 1*Y) (p17 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*g-X+(6*8-14)*d+
      6*l*(X-8*V+13/5*W)+3*l^2*Y) :
    S ≤ 53+3*6*d := by linarith [bd (1/3)]
theorem Bvert1_0_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 14*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 1*V ≤ 32)
    (p15 : 1*V+32*H ≤ 1*X+32) (p16 : 1*X ≤ 32*R) (p17 : 32*H+1*X ≤ 32*R+27+1*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*g-X+(6*8-14)*d+
      6*l*(X-8*V+13/5*W)+3*l^2*Y) :
    S ≤ 53+3*6*d := by linarith [bd (2/5)]
theorem Bvert1_0_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 1) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 1*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 14*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 32 ≤ 1*V)
    (p15 : 32*W ≤ 1*Y) (p16 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1)+6*13/5*H+1513999/100000*g-X+(6*8-14)*d+
      6*l*(X-8*V+13/5*W)+3*l^2*Y) :
    S ≤ 53+3*6*d := by linarith [bd (1/3)]
theorem Bvert4_1_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 2) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 1*V ≤ 32) (p16 : 2*V+32*H ≤ 1*X+64) (p17 : 1*X ≤ 32*R)
    (p18 : 32*H+1*X ≤ 32*R+58+2*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*g-X+(6*8-14)*d+
      6*l*(X-8*V+13/5*W)+3*l^2*Y) :
    S ≤ 53+3*6*d := by linarith [bd (261/500)]
theorem Bvert4_1_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 2) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 15*V)
    (p12 : 3*R ≤ 1*X) (p13 : 0 ≤ 1*g) (p14 : 1*g ≤ 0)
    (p15 : 32 ≤ 1*V) (p16 : 32*W ≤ 1*Y) (p17 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*g-X+(6*8-14)*d+
      6*l*(X-8*V+13/5*W)+3*l^2*Y) :
    S ≤ 53+3*6*d := by linarith [bd (1/3)]
theorem Bvert4_0_1 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 4) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 14*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 1*V ≤ 32)
    (p15 : 4*V+32*H ≤ 1*X+128) (p16 : 1*X ≤ 32*R) (p17 : 32*H+1*X ≤ 32*R+108+4*V)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*g-X+(6*8-14)*d+
      6*l*(X-8*V+13/5*W)+3*l^2*Y) :
    S ≤ 53+3*6*d := by linarith [bd (753/1000)]
theorem Bvert4_0_0 (H R V W X Y d g : ℝ)
    (p0 : 1 ≤ 1*d) (p1 : 0 ≤ 1*R) (p2 : 0 ≤ 1*H)
    (p3 : 1*H ≤ 1*R) (p4 : 1*H ≤ 4) (p5 : 0 ≤ 1*W)
    (p6 : 1*W ≤ 1*Y) (p7 : 1*W ≤ 15) (p8 : 2*W ≤ 1*V)
    (p9 : 3*d+2*g ≤ 1*V) (p10 : 1*V ≤ 3*d+2*g) (p11 : 3*X+1*Y ≤ 14*V)
    (p12 : 5*R ≤ 1*X) (p13 : 1 ≤ 1*g) (p14 : 32 ≤ 1*V)
    (p15 : 32*W ≤ 1*Y) (p16 : 32*R ≤ 1*X)
    (S : ℝ) (bd : ∀ l : ℝ, S ≤ 3*(13/5)^2*(1/2)+6*13/5*H+1513999/100000*g-X+(6*8-14)*d+
      6*l*(X-8*V+13/5*W)+3*l^2*Y) :
    S ≤ 53+3*6*d := by linarith [bd (1/3)]
theorem Boutside0 (V c g k s : ℝ)
    (p0 : 0 ≤ 1*c) (p1 : 0 ≤ 1*g) (p2 : 0 ≤ 1*s)
    (p3 : 0 ≤ 1*k) (p4 : 0 ≤ 1*V) (p5 : 3*c+2*g+1*k ≤ 1*V+1*s)
    (p6 : 1*V+1*s ≤ 3*c+2*g+1*k) (p7 : 0 ≤ 1*g) (p8 : 1*g ≤ 0) :
    0 ≤ -16*c-2213999/100000*g+34/3*V+756999/100000*s-4*k := by linarith
theorem Boutside1 (V c g k s : ℝ)
    (p0 : 0 ≤ 1*c) (p1 : 0 ≤ 1*g) (p2 : 0 ≤ 1*s)
    (p3 : 0 ≤ 1*k) (p4 : 0 ≤ 1*V) (p5 : 3*c+2*g+1*k ≤ 1*V+1*s)
    (p6 : 1*V+1*s ≤ 3*c+2*g+1*k) (p7 : 0 ≤ 1*s) (p8 : 1*s ≤ 0) :
    0 ≤ -16*c-2213999/100000*g+34/3*V+756999/100000*s-4*k := by linarith
theorem Banchor0 (K a j : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 1*a ≤ 1*j)
    (p3 : 1*j ≤ 1*K) :
    0 ≤ 24*a-48*j-(24*(4*j+a)-144*K) := by linarith
theorem Banchor1 (K W a g j s : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 0 ≤ 1*g)
    (p3 : 0 ≤ 1*s) (p4 : 1*j ≤ 1*K) (p5 : 11*W+1*j ≤ 12*K)
    (p6 : 13*j+3*a+2*g ≤ 14*W+1*s) (p7 : 1*g ≤ 1*j) :
    0 ≤ 24*a-48*j+356999/100000*s-(20*(4*j+a)+1741997/300000*g-192*K+196/3*W-14/3*j+2/3*s) := by linarith
theorem Banchor2 (K W a g j s : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 0 ≤ 1*g)
    (p3 : 0 ≤ 1*s) (p4 : 1*j ≤ 1*K) (p5 : 11*W+1*j ≤ 12*K)
    (p6 : 13*j+3*a+2*g ≤ 14*W+1*s) (p7 : 0 ≤ 1*s) (p8 : 1*s ≤ 0) :
    0 ≤ 24*a-48*j+356999/100000*s-(20*(4*j+a)+1741997/300000*g-192*K+196/3*W-14/3*j+2/3*s) := by linarith
theorem Bpole (D K a c g j s : ℝ)
    (p0 : 0 ≤ 1*j) (p1 : 0 ≤ 1*a) (p2 : 1*a ≤ 1*j)
    (p3 : 0 ≤ 1*g) (p4 : 0 ≤ 1*s) (p5 : 1*j ≤ 1*K)
    (p6 : 3*c ≤ 3*j+1*D) (p7 : 0 ≤ 1*D) (p8 : 24*j+3*a+2*g ≤ 14*K+1*s) :
    0 ≤ (-45)*j+13*a+6*D+356999/100000*s-(20*(4*j+a)+1741997/300000*g-380/3*K+2*c+28/3*j) := by linarith

end Global72

namespace Global72
noncomputable section
/-- Specialization of the shared-slope tariff. The far projection saves the
remote unit in its resultant bill. The ordinary projection takes reward zero. -/
theorem sharedBill {I : Type} [Fintype I] (D : I → I → ℝ) (v a p : I → ℝ)
 (res z reward : ℝ) (sym : ∀ i j,D i j=D j i)
 (ve : ∀ i,potential D v i=a i) (hit : ∑ i,v i*p i ≤ 2)
 (bill : ∑ i,(3*a i)*v i ≤ res-reward)
 (cover : ∀ t:I→ℝ,0≤(49/25:ℝ)^2*(1/2)+2*(49/25)*(∑i,t i*p i)+
    ∑i,t i*(∑j,D i j*t j)) :
 6*z*∑i,a i+6*z*(49/25)*∑i,p i-res-3*z^2*∑i,∑j,D i j+reward ≤ 1469/50 := by
 have b : ∑ i,(3*a i+0*p i)*v i ≤ res-reward := by simpa using bill
 have t := tangent54 v sym ve 0 _ 2 (49/25) z (1/2) hit b (by norm_num) cover
 linarith only [t,DlowShared]

/-- Linear constraints used in the vertical rows, deduced before choosing l. -/
theorem verticalLift (R T H U V M B c ρ : ℝ)
 (rn : 0 ≤ R) (ar : H ≤ R) (aw : H ≤ M) (mn : 0 ≤ M)
 (un : 0 ≤ U) (ut : U ≤ T) (uo : U ≤ ρ)
 (bl : 1 ≤ B) (bv : B ≤ V) (vol : 3*R+V*T ≤ c) :
 let X := V*R
 let Y := V^2*T
 let W := V*U
 0 ≤ W ∧ W ≤ Y ∧ W ≤ c ∧ W ≤ ρ*V ∧ 3*X+Y ≤ c*V ∧ B*R ≤ X ∧
 (32 ≤ V → 32*W ≤ Y ∧ 32*R ≤ X) ∧
 (V ≤ 32 → M*V-32*(M-H) ≤ X ∧ X ≤ 32*R ∧
   X ≤ 32*R-B*M+M*V+32*(M-H)) := by
 have vn : 0 ≤ V := by linarith
 have tn := un.trans ut
 have wt := mul_le_mul_of_nonneg_left ut vn
 have wt' := mul_le_mul_of_nonneg_left wt vn
 have wn := mul_nonneg vn un
 dsimp only
 refine ⟨wn,?_,?_,?_,?_,?_,?_,?_⟩
 · linarith only [wt',mul_le_mul_of_nonneg_right (bl.trans bv) wn]
 · linarith only [rn,wt,vol]
 · linarith only [mul_le_mul_of_nonneg_left uo vn]
 · linarith only [mul_le_mul_of_nonneg_left vol vn]
 · exact mul_le_mul_of_nonneg_right bv rn
 · intro h
   exact ⟨by linarith only [wt',mul_le_mul_of_nonneg_right h wn],mul_le_mul_of_nonneg_right h rn⟩
 intro h
 have xr := mul_le_mul_of_nonneg_right h rn
 refine ⟨?_,xr,?_⟩
 · linarith only [mul_le_mul_of_nonneg_left ar vn,
     mul_le_mul_of_nonneg_right h (sub_nonneg.mpr aw)]
 · linarith only [xr,mul_le_mul_of_nonneg_right bv mn,aw]

/-- The area and signal transfer from CashTotal70.extra70, in gate units. -/
theorem giftArea72 {p : Rates} (select : p = priceD ∨ p = priceA ∨ p = priceB)
 (N n ℓ q gift count zero : ℝ) (pop : 70000000 ≤ N)
 (signal : N*(1477140-ℓ) ≤ count)
 (cash : N*(1477140-q) ≤ count+zero)
 (upper : gift ≤ 40*(ℓ-q)-n) :
 p.bonus/40*gift+p.bonus*n/40 ≤ p.bonus/N*zero+
   (6*(p.q/N)*p.h-6*(p.q/N)^2)*(count-N*(1477140-ℓ)) := by
 obtain ⟨_,_,_,bp,_,_,_,_,_⟩ := validRates select
 have np : 0 < N := by linarith
 have rate : p.bonus/N ≤ 6*(p.q/N)*p.h-6*(p.q/N)^2 := by
   rcases select with rfl|rfl|rfl <;> norm_num [priceD,priceA,priceB] <;> field_simp <;> linarith
 have w := mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr signal)
 have z := mul_le_mul_of_nonneg_left cash (show 0 ≤ p.bonus/N by positivity)
 have i : p.bonus/N*N=p.bonus := div_mul_cancel₀ _ np.ne'
 rw [←mul_assoc,i] at z
 rw [mul_sub (p.bonus/N) count,←mul_assoc,i] at w
 linarith only [z,w,mul_le_mul_of_nonneg_left upper bp.le]

/-- Match the two disjoint multiplicity sums with the sky charge. -/
theorem roof72 (b u z g J q l E c i a R t n m v : ℝ)
 (finite : 12*b+7*u+18*z+5*g+5*J+q+l ≤ E+2*c)
 (roof : E+2*c+18*i+2*a+3*(R-5*i) ≤ 7*t-2097166+8*(n+m)) :
 q+(l-11*v)+3*R ≤ 15*i+7*t-2097166+8*(n+m)-11*v-12*b-7*u-18*z-18*i-2*a-5*g-5*J := by
 linarith only [finite,roof]

def priceLast : Rates := ⟨15,222/25,161/50,23/2,9,70,0,37,55/2,3,40,0,0,0⟩

theorem closeLast (t n m v b u z i a J τ tags ℓ hG limit k G j gift : ℝ)
  (an : 0 ≤ a) (un : 0 ≤ u) (tier : j+1 ≤ 2*G+13*(1048575+i)+3*t)
  (high : 15*(1048575+i) ≤ j) (lk : limit ≤ k)
  (gate : 8393997*t+10986960*m+22401280*b+100000*u+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+9000000*hG+52001280*limit+2853624367569)
  (pay : Pay priceLast t n m v b u z i a J τ tags ℓ hG k G j gift) : False := by
  norm_num [Pay, budget, priceLast] at pay
  linarith only [an,un,tier,high,lk,gate,pay]

end
end Global72

namespace Global72
noncomputable section
open Polynomial
open scoped Classical
variable {L : Type} [Field L] {I : Type}
local notation "X" => Polynomial.X

/-- Turn the two actual slope classes into the extra row of the projection.
The split assumption is supplied by splitSlope, or by splitLow71 in the source. -/
theorem deepSlope (P Q : I → L[X]) (a p : I → ℕ) (s : I → Bool)
  (pp : ∀ i, p i = 0 ∨ p i = 1)
  (meet : ∀ i j, p i = 1 → p j = 1 → X ∣ P i*Q j-Q i*P j)
  (classes : ∀ i j, p i = 1 → p j = 1 → (s i=s j ↔ X^2 ∣ P i*Q j-Q i*P j))
  (split : ∀ i j, p i = 1 → p j = 1 → 3 ≤ a i → 3 ≤ a j → X^2 ∣ P i*Q j-Q i*P j)
  (k : I) (kp : p k = 1) (ks : s k=true) (ka : 5 ≤ a k) :
 let hi := fun i => if s i then p i else 0
 let D := kernel P Q (fun i => 3*a i+2*p i)
 ∀ i, (hi i:ℝ) ≠ p i → (a i:ℝ) ≤ 2 ∧ ∀ j, 2*(p j:ℝ)-hi j ≤ D i j := by
 intro hi D i ne
 have h : s i = false := by cases e:s i <;> simp [hi,e] at ne ⊢
 have ip := (pp i).resolve_left (by intro hp;apply ne;simp [hi,hp])
 have low : a i ≤ 2 := by
   by_contra! n
   have q := (classes i k ip kp).mpr (split i k ip kp n (by omega))
   simp [h,ks] at q
 refine ⟨by exact_mod_cast low,?_⟩
 intro j
 have floorK (r : ℕ) (dv : X^r ∣ P i*Q j-Q i*P j)
   (ib : r ≤ 3*a i+2*p i) (jb : r ≤ 3*a j+2*p j) : (r:ℝ) ≤ D i j := by
   unfold D kernel
   split
   · exact_mod_cast le_min ib jb
   rename_i nz
   exact_mod_cast le_min (le_min ib jb) ((le_rootMultiplicity_iff nz).mpr (by simpa using dv))
 rcases pp j with jp|jp
 · simpa [hi,jp] using floorK 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)
 cases sj:s j
 · have q := (classes i j ip jp).mp (h.trans sj.symm)
   have b := floorK 2 q (by omega) (by omega)
   norm_num [hi,jp,sj]
   exact b
 · have b := floorK 1 (by simpa using meet i j ip jp) (by omega) (by omega)
   norm_num [hi,jp,sj]
   exact b

/-- Simultaneous application of the new degree-fourteen pole bounds.
The fee hypothesis is the unchanged normalized billed70 at 14/3. -/
theorem pricePole [Fintype I] (contact : Contact14 L I)
 (P Q : I → L[X]) (B : L[X][X]) (j a g : ℕ)
 (pos : 0 < Fintype.card I) (pn : ∀ i, (P i).eval 0 ≠ 0)
 (qn : ∀ i, Q i ≠ 0) (dv : ∀ i, X^j ∣ Q i) (top : B.coeff 14 ≠ 0)
 (raw : ∀ i, X^(3*(4*j+a)+2*g) ∣ X^(2*j)*form B 14 (P i) (Q i))
 (c D R : ℝ) (cap : 3*c ≤ 3*j+D) (nn : 0 ≤ D) (aj : a ≤ j) :
 let K := (1/(Fintype.card I:ℝ))^2 *
   ∑ i, ∑ k, kernel P Q (fun _ => 12*j+3*a+2*g) i k
 let s := ((B.coeff 14).rootMultiplicity 0:ℝ)
 (j:ℝ) ≤ K → 6*(14/3)*(4*(j:ℝ)+a)+28/3*g-R-3*(14/3)^2*K ≤ 2*c+28/3*j →
 ∀ p : Rates, p=priceA ∨ p=priceB →
 6*p.q*(4*j+a)+p.recovery*g-R-3*p.q^2*K ≤ p.pole*j+p.gcd*a+p.unit*D+p.lead*s := by
 intro K s jk fee p which
 have div i := raw i
 have vol := poleVolume contact P Q B j a g pos pn qn dv top (by
   intro i
   have f := div i
   rw [show 3*(4*j+a)+2*g=2*j+(10*j+3*a+2*g) by omega,pow_add,
       mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at f
   exact f)
 change 10*(j:ℝ)+3*a+2*g ≤ 14*(K-j)+s at vol
 have sn : 0 ≤ s := Nat.cast_nonneg _
 have an : (a:ℝ) ≤ j := by exact_mod_cast aj
 rcases which with rfl|rfl
 · have b := Apole D K a c g j s (by positivity) (by positivity) (by linarith) (by positivity)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
   norm_num [priceA]
   linarith only [fee,b]
 · have b := Bpole D K a c g j s (by positivity) (by positivity) (by linarith) (by positivity)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
   norm_num [priceB]
   linarith only [fee,b]

end
end Global72

namespace Global72
noncomputable section
/-- The gate parameter short selects the b ≤ 2*k branch. The two
fourteen prices are alternatives only in the unrestricted case. -/
def MotionGate (short : Prop) [Decidable short]
 (t n m v b u z i J τ tags ℓ hG limit gift : ℝ) : Prop :=
 (13000000*i+27187500*b+25250000*z+82320000*ℓ+52320000*J+4195200*n+32575200*m+25000000*t+1000000*tags <
    7712793870400+126000000*limit+22000000*u+29000000*v+30000000*hG+1000000*τ+350000*gift) ∧
 (if short then
   (43217820*i+32654140*t+70088400*b+53778400*z+154851840*ℓ+122351840*J+34211808*m <
    10325635613296+185778400*limit+18020000*u+19500000*hG+27288192*n+41500000*v+200000*gift)
  else
   (43217820*i+32654140*t+95088400*b+53778400*z+154851840*ℓ+122351840*J+34211808*m <
    10325635613296+235778400*limit+18020000*u+19500000*hG+27288192*n+41500000*v+200000*gift) ∨
   (30709970*t+72000000*b+39000000*z+124800000*ℓ+94800000*J+30430010*i+35920000*m <
    9664855674240+192000000*limit+18000000*u+17000000*hG+17080000*n+36000000*v+175000*gift)) ∧
 (8393997*t+10986960*m+22401280*b+100000*u+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+9000000*hG+52001280*limit+2853624367569)

theorem solve72 (short : Prop) [Decidable short]
 (t n m v b u z i a J τ tags ℓ hG limit k G j gift e : ℝ)
 (an : 0 ≤ a) (un : 0 ≤ u) (gn : 0 ≤ G)
 (tier : j+1 ≤ 2*G+13*(1048575+i)+3*t)
 (high : e = 15 → 15*(1048575+i) ≤ j) (lk : limit ≤ k)
 (half : e=14 → short → b ≤ 2*k) (degree : e=13 ∨ e=14 ∨ e=15)
 (gate : MotionGate short t n m v b u z i J τ tags ℓ hG limit gift)
 (pay : ∀ p : Rates, (p=priceD ∨ p=priceA ∨ p=priceB ∨ p=priceLast) → p.e=e →
   Pay p t n m v b u z i a J τ tags ℓ hG k G j gift) : False := by
 obtain ⟨gD,gAB,gL⟩ := gate
 rcases degree with rfl|rfl|rfl
 · have b := pay priceD (.inl rfl) rfl
   norm_num [Pay,budget,priceD] at b
   linarith only [an,gn,tier,lk,gD,b]
 · by_cases s : short
   · rw [if_pos s] at gAB
     have b := pay priceA (.inr (.inl rfl)) rfl
     norm_num [Pay,budget,priceA] at b
     linarith only [an,tier,lk,half rfl s,gAB,b]
   rw [if_neg s] at gAB
   rcases gAB with g|g
   · have b := pay priceA (.inr (.inl rfl)) rfl
     norm_num [Pay,budget,priceA] at b
     linarith only [an,tier,lk,g,b]
   have b := pay priceB (.inr (.inr (.inl rfl))) rfl
   norm_num [Pay,budget,priceB] at b
   linarith only [an,tier,lk,g,b]
 exact closeLast _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ an un tier (high rfl) lk gL
   (pay priceLast (.inr (.inr (.inr rfl))) rfl)
end
end Global72
