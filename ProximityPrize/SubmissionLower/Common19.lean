import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option linter.all false
noncomputable section
open Polynomial Finset
namespace aaa.bn8
/-- The filtration consists of the images of the original box sections in a field. -/
structure bGE(K:Type*) [Field K] where
 part:ℕ→ Set K
 zero:∀n,0∈part n
 one:1∈part 0
 plus:∀{n x y},x∈part n→y∈part n→x+y∈part n
 minus:∀{n x},x∈part n→ -x∈part n
 times:∀{m n x y},x∈part m→y∈part n→x*y∈part (m+n)
 mono:∀{m n x},m≤n→x∈part m→x∈part n
variable{K L:Type*} [Field K][Field L]
theorem dTd(S:Subring L){y:L}
  (hv:∀V:ValuationSubring L,S≤V.toSubring→V.valuation y≤1):
  IsIntegral S y:=by
 have he:=iInf_valuationSubring_superset (K:=L) (s:=(S:Set L))
 rw[Subring.closure_eq] at he
 rw[←mem_integralClosure_iff]
 change y∈(integralClosure S L).toSubring
 rw[←he,Subring.mem_iInf]
 intro V
 exact V.1.mem_of_valuation_le_one y (hv V.1 V.2)
/-- A common multiplier for the standard generators also works for every power. -/
theorem dTc{S:Subring L}{y z:L}(hy:IsIntegral S y)
  (hz:∀i<(minpoly S y).natDegree,z*y^i∈S)(n:ℕ):z*y^n∈S:=by
 have h:=hy.mem_span_pow (y:=y^n) ⟨Polynomial.X^n,by rw[map_pow,aeval_X]⟩
 generalize y^n=w at h ⊢
 induction h using Submodule.span_induction with
 | mem x hx=>
  obtain⟨i,rfl⟩:=hx
  exact hz i.val i.isLt
 | zero=>rw[mul_zero];exact S.zero_mem
 | add x y _ _ hx hy=>rw[mul_add];exact S.add_mem hx hy
 | smul a x _ hx=>
  change z*((a:L)*x)∈S
  rw[mul_left_comm]
  exact S.mul_mem a.property hx
namespace bGE
variable(B:bGE K)
theorem power{x:K}{n:ℕ}(hx:x∈B.part n)(j:ℕ):
  x^j∈B.part (j*n):=by
 induction j with
 | zero=>simpa using B.one
 | succ j ih=>
  rw[pow_succ,Nat.succ_mul]
  exact B.times ih hx
theorem sum_mem{ι:Type*}{s:Finset ι}{x:ι→K}{n:ℕ}
  (h:∀i∈s,x i∈B.part n): ∑i∈s,x i∈B.part n:=by
 classical
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty];exact B.zero n
 | @insert i s hi ih=>
  rw[sum_insert hi]
  exact B.plus (h i (mem_insert_self ..)) (ih (fun j hj=>h j (mem_insert_of_mem hj)))
def dTe:Subring K[X] where
 carrier:={p | ∀n,p.coeff n∈B.part n}
 zero_mem':=by intro n;rw[coeff_zero];exact B.zero n
 one_mem':=by
  intro n
  by_cases h:n=0
  · subst n;rw[coeff_one,if_pos rfl];exact B.one
  · rw[coeff_one,if_neg h];exact B.zero n
 add_mem':=by
  intro p q hp hq n
  rw[coeff_add]
  exact B.plus (hp n) (hq n)
 neg_mem':=by
  intro p hp n
  rw[coeff_neg]
  exact B.minus (hp n)
 mul_mem':=by
  intro p q hp hq n
  rw[coeff_mul]
  apply B.sum_mem
  intro i hi
  exact B.mono (Finset.mem_antidiagonal.mp hi).le (B.times (hp _) (hq _))
variable[Algebra K[X] L][IsFractionRing K[X] L]
variable(L)
def ring:Subring L:=B.dTe.map (algebraMap K[X] L)
def tag(x:K)(i:ℕ):L:=algebraMap K[X] L (monomial i x)
variable{L}
theorem bGM(x y:K)(a b:ℕ):
  tag L x a*tag L y b=tag L (x*y) (a+b):=by
 rw[tag,tag,tag,←map_mul,monomial_mul_monomial]
theorem bGO(x:K)(a n:ℕ):
  (tag L x a)^n=tag L (x^n) (n*a):=by
 induction n with
 | zero=>simp[tag]
 | succ n ih=>
  rw[pow_succ,ih,bGM,pow_succ,Nat.succ_mul]
theorem tag_mem{x:K}{d:ℕ}:
  tag L x d∈B.ring L↔x∈B.part d:=by
 constructor
 · intro h
   obtain⟨p,hp,he⟩:=Subring.mem_map.mp h
   have h':p=monomial d x:=IsFractionRing.injective K[X] L he
   subst p
   simpa only[coeff_monomial,Finsupp.single_eq_same] using hp d
 · intro hx
   refine Subring.mem_map.mpr ⟨monomial d x,?_,rfl⟩
   intro n
   by_cases h:d=n
   · subst n
     simpa only[coeff_monomial,Finsupp.single_eq_same] using hx
   · rw[coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm h)]
     exact B.zero n
/-- Exact slope for every power, with a single multiplier independent of n. -/
theorem clear{y g:K}{w d:ℕ}
  (hg:g∈B.part w)(hf:g*y∈B.part w)
  (hy:IsIntegral (B.ring L) (tag L y d)):
  ∃m:ℕ, ∀n:ℕ,g^m*y^n∈B.part (m*w+n*d):=by
 let m:=(minpoly (B.ring L) (tag L y d)).natDegree
 have h (i:ℕ) (hi:i< m):
   tag L (g^m) (m*w)*tag L y d^i∈B.ring L:=by
  rw[bGO,bGM,B.tag_mem]
  have h₀:g^m*y^i=g^(m-i)*(g*y)^i:=by
   rw[mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le]
  rw[h₀]
  apply B.mono _ (B.times (B.power hg (m-i)) (B.power hf i))
  rw[←add_mul,Nat.sub_add_cancel hi.le]
  exact Nat.le_add_right _ _
 refine⟨m,fun n=> ?_⟩
 have h':=dTc hy h n
 rw[bGO,bGM,B.tag_mem] at h'
 exact h'
/-- The input requires only the valuation test in K(t). -/
theorem bGH{y f g:K}{w d:ℕ}
  (he:g*y=f)(hg:g∈B.part w)(hf:f∈B.part w)
  (hv:∀V:ValuationSubring L,B.ring L≤V.toSubring →
   V.valuation (tag L y d)≤1):
  ∃m:ℕ, ∀n:ℕ, ∃p∈B.part (m*w+n*d),g^m*f^n=g^n*p:=by
 subst f
 obtain⟨m,hm⟩:=B.clear hg hf (dTd _ hv)
 refine⟨m,fun n=>⟨_,hm n,?_⟩⟩
 rw[mul_pow,mul_left_comm]
end bGE
end aaa.bn8
end
