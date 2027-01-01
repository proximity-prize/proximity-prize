import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Derivation.Basic
set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option linter.all false
noncomputable section
open Polynomial Finset
namespace Aster71.Integral19
/-- The filtration consists of the images of the original box sections in a field. -/
structure Levels(K:Type*) [Field K] where
 part:ℕ→ Set K
 zero:∀n,0∈part n
 one:1∈part 0
 plus:∀{n x y},x∈part n→y∈part n→x+y∈part n
 minus:∀{n x},x∈part n→ -x∈part n
 times:∀{m n x y},x∈part m→y∈part n→x*y∈part (m+n)
 mono:∀{m n x},m≤n→x∈part m→x∈part n
variable{K L:Type*} [Field K][Field L]
theorem integral_of_bounds(S:Subring L){y:L}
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
theorem bound_powers{S:Subring L}{y z:L}(hy:IsIntegral S y)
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
namespace Levels
variable(B:Levels K)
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
def polys:Subring K[X] where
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
def ring:Subring L:=B.polys.map (algebraMap K[X] L)
def tag(x:K)(i:ℕ):L:=algebraMap K[X] L (monomial i x)
variable{L}
theorem tag_mul(x y:K)(a b:ℕ):
  tag L x a*tag L y b=tag L (x*y) (a+b):=by
 rw[tag,tag,tag,←map_mul,monomial_mul_monomial]
theorem tag_pow(x:K)(a n:ℕ):
  (tag L x a)^n=tag L (x^n) (n*a):=by
 induction n with
 | zero=>simp[tag]
 | succ n ih=>
  rw[pow_succ,ih,tag_mul,pow_succ,Nat.succ_mul]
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
  rw[tag_pow,tag_mul,B.tag_mem]
  have h₀:g^m*y^i=g^(m-i)*(g*y)^i:=by
   rw[mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le]
  rw[h₀]
  apply B.mono _ (B.times (B.power hg (m-i)) (B.power hf i))
  rw[←add_mul,Nat.sub_add_cancel hi.le]
  exact Nat.le_add_right _ _
 refine⟨m,fun n=> ?_⟩
 have h':=bound_powers hy h n
 rw[tag_pow,tag_mul,B.tag_mem] at h'
 exact h'
/-- The input requires only the valuation test in K(t). -/
theorem bounds_clear{y f g:K}{w d:ℕ}
  (he:g*y=f)(hg:g∈B.part w)(hf:f∈B.part w)
  (hv:∀V:ValuationSubring L,B.ring L≤V.toSubring →
   V.valuation (tag L y d)≤1):
  ∃m:ℕ, ∀n:ℕ, ∃p∈B.part (m*w+n*d),g^m*f^n=g^n*p:=by
 subst f
 obtain⟨m,hm⟩:=B.clear hg hf (integral_of_bounds _ hv)
 refine⟨m,fun n=>⟨_,hm n,?_⟩⟩
 rw[mul_pow,mul_left_comm]
end Levels
end Aster71.Integral19
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option linter.all false
noncomputable section
namespace Aster71.Integral19
open Finset
variable{Γ K:Type*} [LinearOrderedCommGroupWithZero Γ][Field K]
/-- Positive integral powers are enough. No divisibility of the value group is assumed. -/
def raised(v:Valuation K Γ)(d:ℕ)(hd:0<d):Valuation K Γ where
 toFun x:=v x^d
 map_one':=by simp
 map_zero':=by simp[hd.ne']
 map_mul' x y:=by rw[map_mul,mul_pow]
 map_add_le_max' x y:=by
  have h:=pow_le_pow_left₀ zero_le (v.map_add_le_max' x y) d
  change v (x+y)^d≤(max (v x) (v y))^d at h
  rcases le_total (v x) (v y) with hx|hx
  · rw[max_eq_right hx] at h
    exact h.trans (le_max_right ..)
  · rw[max_eq_left hx] at h
    exact h.trans (le_max_left ..)
/-- Maximize one of finitely many rational powers, by cross-multiplication. -/
theorem cross_max(s:Finset ℕ)(b:ℕ→Γ)(p:ℕ→ℕ)
  (hp:∀i∈s,0<p i):
  ∃(Q:Γ) (r:ℕ),1≤Q∧0<r ∧
   ((Q=1∧r=1)∨ ∃i∈s,Q=b i∧r=p i) ∧
   ∀i∈s,b i^r≤Q^p i:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,1,le_rfl,by decide,Or.inl ⟨rfl,rfl⟩,by simp⟩
 | @insert i s _ ih=>
  obtain⟨Q,r,hQ,hr,he,hm⟩:=ih (fun j hj=>hp j (mem_insert_of_mem hj))
  have hi:=hp i (mem_insert_self ..)
  rcases le_total (b i^r) (Q^p i) with h|h
  · refine⟨Q,r,hQ,hr,?_,?_⟩
    · rcases he with he|⟨j,hj,e,f⟩
      · exact Or.inl he
      exact Or.inr ⟨j,mem_insert_of_mem hj,e,f⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact h
    exact hm j hj
  have hb:1≤b i:=by
   apply le_of_pow_le_pow_left₀ hr.ne' zero_le
   rw[one_pow]
   exact(one_le_pow₀ hQ).trans h
  refine⟨b i,p i,hb,hi,Or.inr ⟨i,mem_insert_self ..,rfl,rfl⟩,?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact le_rfl
  apply le_of_pow_le_pow_left₀ hr.ne' zero_le
  calc
   _=(b j^r)^p i:=by rw[←pow_mul,←pow_mul,mul_comm]
   _≤(Q^p j)^p i:=pow_le_pow_left₀ zero_le (hm j hj) _
   _=(Q^p i)^p j:=by rw[←pow_mul,←pow_mul,mul_comm]
   _≤(b i^r)^p j:=pow_le_pow_left₀ zero_le h _
   _=_:=by rw[←pow_mul,←pow_mul,mul_comm]
variable{A B:ℕ}{Y:ℕ→Γ}{T:Γ}
/-- These are the pure and mixed monomials exposed by the two constraints of the box. -/
structure Faces(A B:ℕ) (Y:ℕ→Γ) (T:Γ):Prop where
 one:1≤T
 low:∀j<4,A*j≤B→Y j^A≤T
 high:∀i<4,B<A*i→Y i^B≤T^i
 cross:∀i<4, ∀j<4,B<A*i→ A*j≤B →
  Y i^(B-A*j)*Y j^(A*i-B)≤T^(i-j)
namespace Faces
theorem mixed(h:Faces A B Y T){i j:ℕ}(hi:i<4)(hj:j<4)
  (hu:B<A*i)(hl:A*j≤B):
  (Y j^A/T)^(A*i-B)*(Y i^A/T)^(B-A*j)≤1:=by
 have hT:0<T:=lt_of_lt_of_le zero_lt_one h.one
 have he:(A*i-B)+(B-A*j)=(i-j)*A:=by
  rw[mul_comm (i-j),Nat.mul_sub]
  omega
 rw[div_pow,div_pow,div_mul_div_comm,←pow_add,he]
 apply(div_le_iff₀ (pow_pos hT _)).mpr
 rw[one_mul,pow_mul,mul_comm]
 have he':=pow_le_pow_left₀ zero_le (h.cross i hi j hj hu hl) A
 rw[mul_pow,pow_right_comm (Y i),pow_right_comm (Y j)] at he'
 exact he'
theorem height(h:Faces A B Y T){i:ℕ}(hi:i<4)(hu:B<A*i):
  (Y i^A/T)^B≤T^(A*i-B):=by
 have hT:0<T:=lt_of_lt_of_le zero_lt_one h.one
 rw[div_pow,div_le_iff₀ (pow_pos hT _),←pow_add,Nat.sub_add_cancel hu.le]
 rw[pow_right_comm,pow_mul']
 exact pow_le_pow_left₀ zero_le (h.high i hi hu) A
theorem scales(h:Faces A B Y T)(ha:0<A):
  ∃(d:ℕ) (U V:Γ),0<d∧1≤U∧1≤V ∧
   U^A*V^B=T^d∧ ∀i<4,Y i^d≤U*V^i:=by
 let s:=(range 4).filter (fun i=>B<A*i)
 have hs {i}:i∈s↔i<4∧B<A*i:=by simp[s]
 obtain⟨Q,r,hQ,hr,he,hm⟩:=cross_max s (fun i=>Y i^A/T) (fun i=>A*i-B)
  (fun _ hi=>Nat.sub_pos_of_lt (hs.mp hi).2)
 have hT:0<T:=lt_of_lt_of_le zero_lt_one h.one
 have hQ':0<Q:=lt_of_lt_of_le zero_lt_one hQ
 have hQB:Q^B≤T^r:=by
  rcases he with ⟨rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
  · rw[one_pow,pow_one]
    exact h.one
  exact h.height (hs.mp hi).1 (hs.mp hi).2
 have hsmall (j:ℕ) (hj:j<4) (hl:A*j≤B):
   (Y j^A/T)^r*Q^(B-A*j)≤1:=by
  rcases he with ⟨rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
  · rw[one_pow,pow_one,mul_one,div_le_iff₀ hT,one_mul]
    exact h.low j hj hl
  exact h.mixed (hs.mp hi).1 hj (hs.mp hi).2 hl
 refine⟨A*r,T^r/Q^B,Q^A,Nat.mul_pos ha hr,(one_le_div₀ (pow_pos hQ' _)).mpr hQB,
  one_le_pow₀ hQ,?_,?_⟩
 · rw[div_pow,pow_right_comm Q B A,div_mul_cancel₀ _ (pow_pos (pow_pos hQ' _) _).ne',pow_mul']
 intro i hi
 have hu:(Y i^A/T)^r*Q^B≤Q^(A*i):=by
  rcases lt_or_ge B (A*i) with h₀|h₀
  · have ht:=mul_le_mul' (hm i (hs.mpr ⟨hi,h₀⟩)) (le_refl (Q^B))
    rw[←pow_add,Nat.sub_add_cancel h₀.le] at ht
    exact ht
  have ht:=mul_le_mul' (hsmall i hi h₀) (le_refl (Q^(A*i)))
  rw[mul_assoc,←pow_add,Nat.sub_add_cancel h₀,one_mul] at ht
  exact ht
 rw[div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hT _)] at hu
 rw[pow_mul,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hQ' _),mul_comm (T^r),←pow_mul Q]
 exact hu
end Faces
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i:ℕ}{x y:K}{A B:Γ}
/-- A Taylor homomorphism modulo the terms of degree greater than N.
The scale belongs to the value group and is held constant. -/
structure Jet(K Γ:Type) [Field K] [LinearOrderedCommGroupWithZero Γ] (N:ℕ) where
 v:Valuation K Γ
 ρ:Γ
 pos:0<ρ
 c:ℕ→K →+ K
 at_zero:∀x,c 0 x=x
 unit:∀i,0< i→c i 1=0
 product:∀i≤N, ∀x y,c i (x*y)= ∑j∈range (i+1),c j x*c (i-j) y
namespace Jet
variable{J:Jet K Γ N}
def size(J:Jet K Γ N)(x:K)(i:ℕ):=J.v (J.c i x)*J.ρ^i
@[simp] theorem size_zero (J:Jet K Γ N) (x:K):J.size x 0=J.v x:=by
 simp[size,J.at_zero]
theorem mul_term(ht:i≤n):
  J.v (J.c i x*J.c (n-i) y)*J.ρ^n=J.size x i*J.size y (n-i):=by
 unfold size
 rw[map_mul,mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le ht]
theorem mul_le(hn:n≤N)
  (h:∀i≤n,J.size x i*J.size y (n-i)≤A):
  J.size (x*y) n≤A:=by
 have hp:=pow_pos J.pos n
 rw[size,J.product n hn,←le_div_iff₀ hp]
 apply J.v.map_sum_le
 intro i hi
 have hi':i≤n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
 rw[le_div_iff₀ hp,mul_term hi']
 exact h i hi'
theorem mul_lt(hn:n≤N)(ha:0<A)
  (h:∀i≤n,J.size x i*J.size y (n-i)<A):
  J.size (x*y) n<A:=by
 have hp:=pow_pos J.pos n
 rw[size,J.product n hn,←lt_div_iff₀ hp]
 apply J.v.map_sum_lt (div_pos ha hp).ne'
 intro i hi
 have hi':i≤n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
 rw[lt_div_iff₀ hp,mul_term hi']
 exact h i hi'
theorem mul_peak(hn:n≤N)(hk:k≤n)
  (h:∀i≤n,i≠k→J.size x i*J.size y (n-i)<J.size x k*J.size y (n-k)):
  J.size (x*y) n=J.size x k*J.size y (n-k):=by
 rw[size,J.product n hn,←mul_term hk]
 congr 1
 apply J.v.map_sum_eq_of_lt (mem_range.mpr (Nat.lt_succ_of_le hk))
 intro i hi
 simp only[mem_sdiff,mem_range,mem_singleton] at hi
 have hi':i≤n:=by omega
 apply lt_of_mul_lt_mul_right _ (pow_pos J.pos n).le
 rw[mul_term hi',mul_term hk]
 exact h i hi' hi.2
theorem sum_lt{ι:Type}{s:Finset ι}{f:ι→K}(ha:0<A)
  (h:∀j∈s,J.size (f j) i<A):
  J.size (∑j∈s,f j) i<A:=by
 have hp:=pow_pos J.pos i
 rw[size,map_sum,←lt_div_iff₀ hp]
 apply J.v.map_sum_lt (div_pos ha hp).ne'
 intro j hj
 rw[lt_div_iff₀ hp]
 exact h j hj
/-- Upper bound, with a strict bound in degrees greater than d. -/
structure Cap(J:Jet K Γ N) (x:K) (A:Γ) (d:ℕ):Prop where
 pos:0<A
 bound:∀i≤N,J.size x i≤A
 above:∀i≤N,d< i→J.size x i<A
structure Top(J:Jet K Γ N) (x:K) (A:Γ) (d:ℕ):Prop extends J.Cap x A d where
 place:d≤N
 at_peak:J.size x d=A
theorem Cap.excess(u:J.Cap x A k)(w:J.Cap y B l)
  (hi:i≤N)(hj:n≤N)(h:k< i∨l<n):
  J.size x i*J.size y n<A*B:=by
 rcases h with h | h
 · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (u.above i hi h) (w.bound n hj) zero_le w.pos
 exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
   (u.bound i hi) (w.above n hj h) zero_le u.pos
theorem Cap.mul(u:J.Cap x A k)(w:J.Cap y B l):J.Cap (x*y) (A*B) (k+l):=by
 refine⟨mul_pos u.pos w.pos,fun n hn=>mul_le hn ?_,fun n hn h=>mul_lt hn (mul_pos u.pos w.pos) ?_⟩
 · intro i hi
   exact mul_le_mul' (u.bound i (by omega)) (w.bound (n-i) (by omega))
 intro i hi
 exact u.excess w (by omega) (by omega) (by omega)
theorem Top.mul(u:J.Top x A k)(w:J.Top y B l)(hl:k+l≤N):
  J.Top (x*y) (A*B) (k+l):=by
 refine⟨u.toCap.mul w.toCap,hl,?_⟩
 rw[mul_peak hl (Nat.le_add_right k l),Nat.add_sub_cancel_left,u.at_peak,w.at_peak]
 intro i hi hn
 rw[Nat.add_sub_cancel_left,u.at_peak,w.at_peak]
 exact u.excess w.toCap (by omega) (by omega) (by omega)
theorem one_top(J:Jet K Γ N):J.Top 1 1 0:=by
 have h (i:ℕ) (hi:0< i):J.size 1 i<1:=by simp[size,J.unit i hi]
 refine⟨⟨zero_lt_one,?_,fun i _ hi=>h i hi⟩,Nat.zero_le _,by simp⟩
 rintro (_ | i) hi
 · simp
 exact(h _ (by omega)).le
theorem Top.pow(u:J.Top x A k)(h:k*n≤N):J.Top (x^n) (A^n) (k*n):=by
 induction n with
 | zero=>simpa using J.one_top
 | succ n ih=>
  rw[Nat.mul_succ] at h
  rw[Nat.mul_succ,pow_succ,pow_succ]
  exact(ih (by omega)).mul u h
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
/-- Pick the last coefficient whose value is maximal in a finite jet. -/
theorem last_peak(hx:0<J.v x)(hd:∀i≤N,d< i→J.size x i<J.v x):
  ∃(A:Γ) (k:ℕ),J.v x≤A∧k≤d∧J.Top x A k:=by
 obtain⟨u,hu,hm⟩:=exists_max_image (range (N+1)) (J.size x) ⟨0,by simp⟩
 let s:=(range (N+1)).filter fun j=>J.size x j=J.size x u
 have mem (j:ℕ):j∈s↔j≤N∧J.size x j=J.size x u:=by
  simp[s,Nat.lt_succ_iff]
 have hs:s.Nonempty:=⟨u,(mem u).mpr ⟨Nat.lt_succ_iff.mp (mem_range.mp hu),rfl⟩⟩
 let k:=s.max' hs
 have hk:=(mem k).mp (max'_mem s hs)
 have hv:J.v x≤J.size x u:=by simpa using hm 0 (by simp)
 have hb (i) (hi:i≤N):J.size x i≤J.size x u:=
  hm i (mem_range.mpr (Nat.lt_succ_of_le hi))
 refine⟨_,k,hv,?_,⟨⟨lt_of_lt_of_le hx hv,hb,?_⟩,hk.1,hk.2⟩⟩
 · by_contra! hh
   exact(hd k hk.1 hh).not_ge (hk.2.symm ▸ hv:J.v x≤J.size x k)
 intro i hi hi'
 exact lt_of_le_of_ne (hb i hi) fun e=>
  hi'.not_ge (le_max' s i ((mem i).mpr ⟨hi,e⟩))
theorem positive_peak(hc:J.Cap W B (h-1))
  (hp:∃i,i≤N∧0< i∧J.size W i=B):
  ∃k,0<k∧k≤h-1∧J.Top W B k:=by
 let s:=(range (N+1)).filter fun i=>J.size W i=B
 have mem (j:ℕ):j∈s↔j≤N∧J.size W j=B:=by simp[s,Nat.lt_succ_iff]
 obtain⟨i,hi,hi',e⟩:=hp
 have hs:s.Nonempty:=⟨i,(mem i).mpr ⟨hi,e⟩⟩
 let k:=s.max' hs
 have hk:=(mem k).mp (max'_mem s hs)
 refine⟨k,lt_of_lt_of_le hi' (le_max' s i ((mem i).mpr ⟨hi,e⟩)),?_,
  ⟨⟨hc.pos,hc.bound,?_⟩,hk.1,hk.2⟩⟩
 · by_contra! he
   exact(hc.above k hk.1 he).ne hk.2
 intro j hj hj'
 exact lt_of_le_of_ne (hc.bound j hj) fun e'=>
  hj'.not_ge (le_max' s j ((mem j).mpr ⟨hj,e'⟩))
/-- A marked nonconstant polynomial jet cannot satisfy a relation with a gap of r
in its top powers if the leading coefficient becomes small in high degrees. -/
theorem exclude_peak{f:ℕ→K}(hr:0<r)(hq:r≤q)
  (e:a*W^q= ∑i∈range (q-r+1),f i*W^i)
  (hn:d+(h-1)*q≤N)
  (ha:0<J.v a)(hd:∀i≤N,d< i→J.size a i<J.v a)
  (hs:∀i≤q-r, ∃C,J.Cap (f i) C 0∧C*B^i≤J.v a*B^q)
  (hw:J.Cap W B (h-1))
  (hp:∃i,i≤N∧0< i∧J.size W i=B):False:=by
 obtain⟨A,u,hA,hu,t⟩:=last_peak ha hd
 obtain⟨k,hk,hk',z⟩:=positive_peak hw hp
 have hdeg:u+k*q≤N:=(Nat.add_le_add hu (Nat.mul_le_mul_right _ hk')).trans hn
 have zq:=z.pow (show k*q≤N by omega)
 have ht:=t.mul zq hdeg
 have hlt:J.size (a*W^q) (u+k*q)<A*B^q:=by
  rw[e]
  apply sum_lt ht.pos
  intro i hi
  have hi':i≤q-r:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  obtain⟨C,hC,hC'⟩:=hs i hi'
  have hki:k*i<k*q:=Nat.mul_lt_mul_of_pos_left (by omega) hk
  have x:=z.pow (show k*i≤N by omega)
  apply lt_of_lt_of_le ((hC.mul x.toCap).above _ hdeg (by omega))
  exact hC'.trans (mul_le_mul' hA le_rfl)
 exact hlt.ne ht.at_peak
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{D E:Γ}
/-- Radius adjustment leaves coefficients fixed. -/
def shrink(J:Jet K Γ N)(s:Γ)(hs:0<s):Jet K Γ N:=
 { J with ρ:=J.ρ*s,pos:=mul_pos J.pos hs }
theorem shrink_size{s:Γ}(hs:0<s):
  (J.shrink s hs).size x n=J.size x n*s^n:=by
 simp[size,shrink,mul_pow,mul_assoc]
def Small(J:Jet K Γ N)(x:K)(A:Γ)(k:ℕ):Prop:=
 ∀i≤k,J.size x i≤A
structure Variation(J:Jet K Γ N) (x:K) (A D:Γ) (k:ℕ):Prop where
 base:J.v x≤A
 inc:∀i≤k,0< i→J.size x i≤A*D
theorem Variation.expand(u:J.Variation x A D n)(h:A≤B):J.Variation x B D n:=
 ⟨u.base.trans h,fun i hi h'=>(u.inc _ hi h').trans (mul_le_mul' h le_rfl)⟩
theorem Variation.small(u:J.Variation x A D n)(h:D≤1):J.Small x A n:=by
 rintro (_|i) hi
 · simpa using u.base
 exact(u.inc _ hi (by omega)).trans (by simpa using mul_le_mul' (le_refl A) h)
theorem plus_le(hx:J.size x i≤A)(hy:J.size y i≤A):J.size (x+y) i≤A:=by
 have hp:=pow_pos J.pos i
 rw[size,map_add,←le_div_iff₀ hp]
 exact J.v.map_add_le ((le_div_iff₀ hp).mpr hx) ((le_div_iff₀ hp).mpr hy)
theorem sum_le{ι:Type}{s:Finset ι}{f:ι→K}
  (h:∀j∈s,J.size (f j) i≤A):
  J.size (∑j∈s,f j) i≤A:=by
 have hp:=pow_pos J.pos i
 rw[size,map_sum,←le_div_iff₀ hp]
 apply J.v.map_sum_le
 intro j hj
 rw[le_div_iff₀ hp]
 exact h j hj
theorem Variation.mul(u:J.Variation x A D k)(w:J.Variation y B D k)
  (h:D≤1)(hk:k≤N):J.Variation (x*y) (A*B) D k:=by
 refine⟨by rw[map_mul];exact mul_le_mul' u.base w.base,?_⟩
 intro n hn hn'
 apply J.mul_le (hn.trans hk)
 intro i hi
 by_cases hi':i=0
 · rw[hi',Nat.sub_zero,size_zero,mul_assoc]
   exact mul_le_mul' u.base (w.inc n hn hn')
 rw[mul_right_comm A B]
 exact mul_le_mul' (u.inc i (hi.trans hn) (by omega)) (w.small h _ (by omega))
theorem Variation.one(J:Jet K Γ N)(D:Γ)(k:ℕ):J.Variation 1 1 D k:=
 ⟨by simp,fun i _ hi=>by simp[size,J.unit i hi]⟩
theorem Variation.pow(u:J.Variation x A D k)(h:D≤1)(hk:k≤N)(i:ℕ):
  J.Variation (x^i) (A^i) D k:=by
 induction i with
 | zero=>simpa using Variation.one J D k
 | succ i ih=>
  rw[pow_succ,pow_succ]
  exact ih.mul u h hk
theorem Small.mul(u:J.Small x A k)(w:J.Small y B k)(hk:k≤N):J.Small (x*y) (A*B) k:=
 fun i hi=>J.mul_le (hi.trans hk) fun j hj=>
  mul_le_mul' (u _ (hj.trans hi)) (w _ (by omega))
theorem Small.shrink{s:Γ}(u:J.Small x A N)(ha:0<A)
  (hs:0<s)(hs':s<1):(J.shrink s hs).Cap x A 0:=by
 have H (i) (hi:i≤N):(J.shrink s hs).size x i≤A*s^i:=by
  rw[shrink_size];exact mul_le_mul' (u i hi) le_rfl
 refine⟨ha,fun i hi=>(H i hi).trans ?_,fun i hi hi'=>(H i hi).trans_lt ?_⟩
 · simpa using mul_le_mul' (le_refl A) (pow_le_one₀ hs.le hs'.le (n:=i))
 simpa using mul_lt_mul_of_pos_left (pow_lt_one₀ hs.le hs' hi'.ne') ha
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
theorem isolate(hn:n≤N)(u:J.size (x*y) n≤A)
  (h:∀i≤n,0< i→J.size x i*J.size y (n-i)≤A):
  J.v x*J.size y n≤A:=by
 have hp:=pow_pos J.pos n
 let f:=fun j=>J.c j x*J.c (n-j) y
 have lt:J.v (∑j∈range n,f (j+1))≤A/J.ρ^n:=by
  apply J.v.map_sum_le
  intro i hi
  have hi':i+1≤n:=mem_range.mp hi
  rw[le_div_iff₀ hp]
  change J.v (J.c (i+1) x*J.c (n-(i+1)) y)*_≤_
  rw[mul_term hi']
  exact h _ hi' (by omega)
 have e:J.c 0 x*J.c n y=J.c n (x*y) - ∑j∈range n,f (j+1):=by
  rw[J.product n hn,sum_range_succ']
  change _=_+f 0-_
  rw[add_sub_cancel_left]
  simp[f]
 have hb:=(J.v.map_sub (J.c n (x*y)) (∑j∈range n,f (j+1))).trans
  (max_le ((le_div_iff₀ hp).mpr (show J.v (J.c n (x*y))*J.ρ^n≤A from u)) lt)
 rw[←e,map_mul,J.at_zero,le_div_iff₀ hp,mul_assoc] at hb
 exact hb
/-- Differential shifts measured in a finite Taylor jet. -/
def Shifts(J:Jet K Γ N)(T:ℕ→K):Prop:=
 ∀j i,i+j≤N→J.size (T j) i*J.ρ^j=J.size (T 0) (i+j)
structure Linear(J:Jet K Γ N) (T:ℕ→K) (G C:K) (F:ℕ→K) (h:ℕ):Prop where
 nonzero:0<J.v G
 shifts:J.Shifts T
 law:G*T h=C + ∑j∈range h,F j*T j
/-- Bounds needed at step n+h include only previous coefficients of T 0. -/
structure AtStep(J:Jet K Γ N) (G C:K) (F:ℕ→K) (h n:ℕ) (B:Γ):Prop where
 high:∀i≤n,0< i→J.size G i≤J.v G
 source:J.size C n*J.ρ^h≤J.v G*B
 below:∀j<h, ∀i≤n,J.size (F j) i*J.ρ^h≤J.v G*J.ρ^j
variable{T F:ℕ→K}{G C:K}
theorem Linear.step(a:J.Linear T G C F h)(hn:n+h≤N)
  (pr:∀i<n+h,J.size (T 0) i≤B)
  (b:J.AtStep G C F h n B):J.size (T 0) (n+h)≤B:=by
 have hρ:=pow_pos J.pos h
 have hN:n≤N:=by omega
 have hp:J.size (G*T h) n≤J.v G*B/J.ρ^h:=by
  rw[a.law]
  apply plus_le ((le_div_iff₀ hρ).mpr b.source)
  apply sum_le
  intro j hj
  have hj':=mem_range.mp hj
  apply mul_le hN
  intro i hi
  rw[le_div_iff₀ hρ,mul_right_comm]
  calc
   _≤J.v G*J.ρ^j*J.size (T j) (n-i):=mul_le_mul' (b.below _ hj' i hi) le_rfl
   _=J.v G*J.size (T 0) (n-i+j):=by rw[mul_assoc,mul_comm (J.ρ^j),a.shifts _ _ (by omega)]
   _≤_:=mul_le_mul' le_rfl (pr _ (by omega))
 have hc:J.v G*J.size (T h) n≤J.v G*B/J.ρ^h:=by
  apply isolate hN hp
  intro i hi hi'
  rw[le_div_iff₀ hρ,mul_assoc,a.shifts _ _ (by omega)]
  exact mul_le_mul' (b.high i hi hi') (pr _ (by omega))
 rw[le_div_iff₀ hρ,mul_assoc,a.shifts _ _ hn] at hc
 exact le_of_mul_le_mul_left hc a.nonzero
theorem Linear.propagate(a:J.Linear T G C F h)
  (start:∀i<h,J.size (T 0) i≤B)
  (next:∀n,n+h≤N→(∀i<n+h,J.size (T 0) i≤B)→J.AtStep G C F h n B):
  J.Small (T 0) B N:=by
 intro k hk
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases h0:k<h
  · exact start k h0
  obtain⟨m,hm⟩:=Nat.exists_eq_add_of_le (le_of_not_gt h0)
  rw[Nat.add_comm] at hm
  subst k
  have pr (i) (hi:i< m+h):=ih i hi (by omega)
  exact a.step hk pr (next m hk pr)
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
theorem scale_exists(u:ℕ→Γ)(b:0<B)(z:u 0≤B)
  (root:∀i,0< i→i<h→B<u i→ ∃t:Γ,0<t∧u i*(t^h)^i=B):
  ∃t:Γ,0<t∧t≤1∧(∀i<h,u i*(t^h)^i≤B) ∧
   (t<1→ ∃i<h,0< i∧u i*(t^h)^i=B):=by
 suffices ∀k≤h, ∃t:Γ,0<t∧t≤1∧(∀i<k,u i*(t^h)^i≤B) ∧
   (t<1→ ∃i<k,0< i∧u i*(t^h)^i=B) from this h le_rfl
 intro k hk
 induction k with
 | zero=>exact⟨1,zero_lt_one,le_rfl,fun _ hi=>False.elim (by omega),fun e=>False.elim (lt_irrefl _ e)⟩
 | succ k ih=>
  obtain⟨t,ht,h1,all,eq⟩:=ih (by omega)
  by_cases y:u k*(t^h)^k≤B
  · refine⟨t,ht,h1,?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (show j≤k by omega) with lo|rfl
      · exact all _ lo
      exact y
    intro lt
    obtain⟨j,hj,hj',e⟩:=eq lt
    exact⟨j,by omega,hj',e⟩
  have H:B<u k:=by
   apply lt_of_lt_of_le (lt_of_not_ge y)
   simpa using mul_le_mul' (le_refl (u k))
    (pow_le_one₀ (pow_pos ht h).le (pow_le_one₀ ht.le h1) (n:=k))
  have hk':0<k:=Nat.pos_of_ne_zero fun e=>by subst k;exact H.not_ge z
  obtain⟨s,hs,e⟩:=root k hk' (by omega) H
  have hst:s≤t:=by
   by_contra! gg
   exact y ((mul_le_mul' (le_refl (u k)) (pow_le_pow_left₀ (pow_pos ht h).le
    (pow_le_pow_left₀ ht.le gg.le h) k)).trans e.le)
  refine⟨s,hs,hst.trans h1,?_,fun _=>⟨k,by omega,hk',e⟩⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (show j≤k by omega) with lo|rfl
  · exact(mul_le_mul' (le_refl (u j)) (pow_le_pow_left₀ (pow_pos hs h).le
     (pow_le_pow_left₀ hs.le hst h) j)).trans (all _ lo)
  exact e.le
theorem adjust_first{t:Γ}(ht:0<t)(h1:t≤1)
  (u:∀i<h,J.size x i*(t^h)^i≤B):
  ∀i<h,(J.shrink (t^(h-1)) (pow_pos ht _)).size x i≤B/t^(h-1):=by
 intro i hi
 rw[shrink_size,le_div_iff₀ (pow_pos ht _),mul_assoc]
 apply le_trans _ (u _ hi)
 apply mul_le_mul' le_rfl
 rw[←pow_mul,←pow_mul,←pow_add]
 exact pow_le_pow_of_le_one ht.le h1 (by rw[Nat.sub_mul,one_mul];omega)
theorem adjust_last{t:Γ}(hh0:0<h)(ht:0<t)(h1:t<1)(hb:0<B)
  (u:∀i<h,J.size x i*(t^h)^i≤B)
  (bound:(J.shrink (t^(h-1)) (pow_pos ht _)).Small x (B/t^(h-1)) N):
  ((J.shrink (t^(h-1)) (pow_pos ht _)).shrink t ht).Cap x B (h-1):=by
 have sub (i:ℕ) (hi:i≤N) (h':h-1< i):
   ((J.shrink (t^(h-1)) (pow_pos ht _)).shrink t ht).size x i<B:=by
  rw[shrink_size]
  exact lt_of_le_of_lt (mul_le_mul' (bound i hi) le_rfl) (by
   rw[div_mul_eq_mul_div,div_lt_iff₀ (pow_pos ht _)]
   apply mul_lt_mul_of_pos_left _ hb
   exact lt_of_le_of_lt (pow_le_pow_of_le_one ht.le h1.le h') (by
    rw[pow_succ];simpa using mul_lt_mul_of_pos_left h1 (pow_pos ht (h-1))))
 refine⟨hb,?_,sub⟩
 intro i hi
 by_cases hh:i<h
 · rw[shrink_size,shrink_size,mul_assoc,←mul_pow,←pow_succ,Nat.sub_add_cancel (show 1≤h by omega)]
   exact u _ hh
 exact(sub i hi (by omega)).le
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{f:ℕ→K}{Z:ℕ→Γ}{L:ℕ}{P:Γ}
/-- The univariate relation with a gap in degrees, and the Taylor information
at a slightly enlarged radius. -/
structure Gap(J:Jet K Γ N) (W a:K) (f:ℕ→K) (B A P:Γ) (Z:ℕ→Γ)
  (q r:ℕ):Prop where
 bpos:0<B
 large:1≤P
 vanish:a*W^q= ∑i∈range (q-r+1),f i*W^i
 apos:0<J.v a
 scale:A≤J.v a*P^r
 cost:∀i≤q-r,0<Z i∧Z i*B^i≤J.v a*B^q
structure Extended(J:Jet K Γ N) (W a:K) (f:ℕ→K) (B A:Γ) (Z:ℕ→Γ)
  (q r:ℕ):Prop where
 w:J.Small W B N
 lead:J.Small a A N
 tail:∀i≤q-r,J.Small (f i) (Z i) N
theorem small_last{s:Γ}(hs:0<s)(hs':s<1)
  (u:J.Small x A N)(hx:0<J.v x)(h:A*s^d≤J.v x):
  ∀i≤N,d< i→(J.shrink s hs).size x i<J.v x:=by
 intro i hi hi'
 rw[shrink_size]
 apply lt_of_lt_of_le _ h
 have hp:0<A:=lt_of_lt_of_le hx (by simpa using u 0 (Nat.zero_le _))
 apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (u _ hi) _ zero_le hp
 exact lt_of_le_of_lt (pow_le_pow_of_le_one hs.le hs'.le hi') (by
  rw[pow_succ];simpa using mul_lt_mul_of_pos_left hs' (pow_pos hs d))
theorem shrink_pair(hh:0<h){t:Γ}(ht:0<t):
  ((J.shrink (t^(h-1)) (pow_pos ht _)).shrink t ht).size W i =
   J.size W i*(t^h)^i:=by
 rw[shrink_size,shrink_size,mul_assoc,←mul_pow,←pow_succ,Nat.sub_add_cancel hh]
theorem Gap.radius(a₀:J.Gap W a f B A P Z q r)(hh:0<h)(hr:0<r)
  (hq:r≤q)(hN:h≤N)(hn:h*L*r+(h-1)*q≤N)
  {t:Γ}(ht:0<t)(h1:t≤1)
  (start:∀i<h,J.size W i*(t^h)^i≤B)
  (touch:t<1→ ∃i<h,0< i∧J.size W i*(t^h)^i=B)
  (bounds:(J.shrink (t^(h-1)) (pow_pos ht _)).Extended W a f (B/t^(h-1)) A Z q r):
  1≤(t^h)^L*P∧ ∀i≤N,J.size W i*(t^h)^i≤B:=by
 rcases h1.eq_or_lt with e|hlt
 · subst t
   refine⟨by simpa using a₀.large,fun i hi=> ?_⟩
   have hb:=bounds.w i hi
   rw[shrink_size] at hb
   simpa using hb
 have hw:=adjust_last hh ht hlt a₀.bpos start bounds.w
 refine⟨?_,fun i hi=>by rw[←shrink_pair hh ht];exact hw.bound i hi⟩
 by_contra! he
 have ha:A*t^(h*L*r)≤J.v a:=by
  have le:=pow_le_one₀ (mul_pos (pow_pos (pow_pos ht h) L) (lt_of_lt_of_le zero_lt_one a₀.large)).le
   he.le (n:=r)
  rw[mul_pow,←pow_mul,←pow_mul] at le
  apply(mul_le_mul' a₀.scale le_rfl).trans
  rw[mul_assoc,mul_comm (P^r)]
  simpa[Nat.mul_assoc] using mul_le_mul' (le_refl (J.v a)) le
 have hd:=small_last ht hlt bounds.lead a₀.apos ha
 refine exclude_peak (J:=((J.shrink (t^(h-1)) (pow_pos ht _)).shrink t ht)) hr hq a₀.vanish hn a₀.apos hd ?_ hw ?_
 · intro i hi
   exact⟨Z i,(bounds.tail i hi).shrink (a₀.cost i hi).1 ht hlt,(a₀.cost i hi).2⟩
 obtain⟨i,hi,hp,e⟩:=touch hlt
 exact⟨i,by omega,hp,by rw[shrink_pair hh ht];exact e⟩
theorem Gap.estimate(a₀:J.Gap W a f B A P Z q r)(hh:0<h)(hr:0<r)
  (hq:r≤q)(hN:h≤N)(hn:h*L*r+(h-1)*q≤N)
  (hzero:J.v W≤B)
  (roots:∀i,0< i→i<h→B<J.size W i →
   ∃t:Γ,0<t∧J.size W i*(t^h)^i=B)
  (extend:∀t:Γ, ∀ht:0<t,t≤1 →
   (∀i<h,(J.shrink (t^(h-1)) (pow_pos ht _)).size W i≤B/t^(h-1)) →
   (J.shrink (t^(h-1)) (pow_pos ht _)).Extended W a f (B/t^(h-1)) A Z q r):
  ∀i≤N,J.size W i^L≤B^L*P^i:=by
 obtain⟨t,ht,h1,start,touch⟩:=scale_exists (J.size W) a₀.bpos
  (by simpa using hzero) roots
 obtain⟨hw,hu⟩:=a₀.radius hh hr hq hN hn ht h1 start touch
  (extend t ht h1 (adjust_first ht h1 start))
 intro i hi
 have hn':=pow_le_pow_left₀ zero_le hw i
 rw[one_pow,mul_pow,pow_right_comm (t^h) L i] at hn'
 calc
  _≤J.size W i^L*(((t^h)^i)^L*P^i):=by simpa using mul_le_mul' (le_refl (J.size W i^L)) hn'
  _=(J.size W i*(t^h)^i)^L*P^i:=by rw[mul_pow,mul_assoc]
  _≤_:=mul_le_mul' (pow_le_pow_left₀ zero_le (hu i hi) _) le_rfl
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{Y T F:ℕ→K}{D U V H P:Γ}{C G:K}
/-- The jet of the base variables is a chain ending at W. -/
structure Chain(J:Jet K Γ N) (Y:ℕ→K) (W:K):Prop where
 at_four:Y 4=W
 next:∀j<4, ∀i<N,J.size (Y j) (i+1)=J.size (Y (j+1)) i*J.ρ
structure Frame(J:Jet K Γ N) (U V D B:Γ):Prop where
 u:1≤U
 v:1≤V
 d:D≤1
 base:J.ρ*V≤D
 last:J.ρ*B≤U*V^3*D
 large:U*V^4≤B
def Chart(J:Jet K Γ N)(Y:ℕ→K)(U V D:Γ)(k:ℕ):=
 ∀i<4,J.Variation (Y i) (U*V^i) D k
theorem Chain.chart(c:J.Chain Y W)(e:J.Frame U V D B)
  (base:∀j<4,J.v (Y j)≤U*V^j)(hn:n≤N)
  (hw:∀i<n,J.size W i≤B):J.Chart Y U V D n:=by
 induction n with
 | zero=>
  exact fun j hj=>⟨base _ hj,fun _ hi hi'=>False.elim (by omega)⟩
 | succ n ih=>
  have sm:=ih (by omega) (fun i hi=>hw i (by omega))
  intro j hj
  refine⟨base j hj,?_⟩
  rintro (_ | i) hi hi'
  · omega
  rw[c.next j hj i (by omega)]
  by_cases h:j=3
  · subst j
    rw[show 3+1=4 by decide,c.at_four,mul_comm]
    exact(mul_le_mul' le_rfl (hw _ (by omega))).trans e.last
  have hb:=(sm (j+1) (by omega)).small e.d i (by omega)
  calc
   _≤U*V^(j+1)*J.ρ:=mul_le_mul' hb le_rfl
   _=U*V^j*(J.ρ*V):=by rw[pow_succ];ac_rfl
   _≤_:=mul_le_mul' le_rfl e.base
theorem Chain.shrink(c:J.Chain Y W){s:Γ}(hs:0<s):
  (J.shrink s hs).Chain Y W:=by
 refine⟨c.at_four,?_⟩
 intro j hj i hi
 rw[shrink_size,shrink_size,c.next j hj i hi,pow_succ]
 change _=_*(J.ρ*s)
 ac_rfl
theorem Frame.shrink(e:J.Frame U V D B){s:Γ}(hs:0<s)(h:s≤1):
  (J.shrink s hs).Frame U V D (B/s):=by
 refine⟨e.u,e.v,e.d,?_,?_,?_⟩
 · change J.ρ*s*V≤D
   exact(mul_le_mul' (show J.ρ*s≤J.ρ by simpa using mul_le_mul' (le_refl J.ρ) h) le_rfl).trans e.base
 · change J.ρ*s*(B/s)≤_
   rw[mul_assoc,mul_div_cancel₀ _ hs.ne']
   exact e.last
 rw[le_div_iff₀ hs]
 exact(show U*V^4*s≤U*V^4 by simpa using mul_le_mul' (le_refl (U*V^4)) h).trans e.large
theorem Linear.shrink(a:J.Linear T G C F h){s:Γ}(hs:0<s):
  (J.shrink s hs).Linear T G C F h:=by
 refine⟨a.nonzero,?_,a.law⟩
 intro j i hi
 rw[shrink_size,shrink_size,←a.shifts j i hi,pow_add]
 change _*(J.ρ*s)^j=_
 rw[mul_pow,mul_mul_mul_comm]
theorem Frame.advance(e:J.Frame U V D B)(hh:0<h):
  V^h*J.ρ^h≤D:=by
 rw[←mul_pow,mul_comm]
 have hle:=e.base.trans e.d
 exact(pow_le_pow_of_le_one zero_le hle (show 1≤h by omega)).trans (by simpa using e.base)
theorem Frame.source(e:J.Frame U V D B)(hh:0<h)
  (hG:H*D=J.v G)(hc:J.size C n≤H*(U*V^4)*V^h):
  J.size C n*J.ρ^h≤J.v G*B:=by
 apply(mul_le_mul' hc le_rfl).trans
 rw[mul_assoc,←hG,mul_right_comm H D]
 exact mul_le_mul' (mul_le_mul' le_rfl e.large) (e.advance hh)
theorem Frame.term(e:J.Frame U V D B)(hi:i<h)
  (hG:H*D=J.v G)(hf:J.size x n≤H*V^(h-i)):
  J.size x n*J.ρ^h≤J.v G*J.ρ^i:=by
 apply(mul_le_mul' hf le_rfl).trans
 rw[←hG,show J.ρ^h=J.ρ^(h-i)*J.ρ^i by rw[←pow_add,Nat.sub_add_cancel hi.le]]
 rw[←mul_assoc,mul_assoc H]
 exact mul_le_mul' (mul_le_mul' le_rfl (e.advance (by omega))) le_rfl
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{T Y F f:ℕ→K}{Z:ℕ→Γ}
variable{U V D H P:Γ}{C G:K}{L:ℕ}
/-- Coefficient control at every inward adjustment of the initial radius. -/
def Cost(J:Jet K Γ N)(Y:ℕ→K)(U V D:Γ)(x:K)(A:Γ):=
 ∀s:Γ, ∀hs:0<s,s≤1→ ∀k≤N,
  (J.shrink s hs).Chart Y U V D k→(J.shrink s hs).Variation x A D k
theorem Cost.expand(u:J.Cost Y U V D x A)(h:A≤B):J.Cost Y U V D x B:=
 fun s hs he k hk hv=>(u s hs he k hk hv).expand h
theorem Cost.mul(u:J.Cost Y U V D x A)(v:J.Cost Y U V D y B)
  (hd:D≤1):J.Cost Y U V D (x*y) (A*B):=
 fun s hs he k hk hv=>(u s hs he k hk hv).mul (v s hs he k hk hv) hd hk
theorem Cost.letter(hj:i<4):J.Cost Y U V D (Y i) (U*V^i):=
 fun _ _ _ _ _ hv=>hv _ hj
theorem Cost.pow(u:J.Cost Y U V D x A)(hd:D≤1)(i:ℕ):
  J.Cost Y U V D (x^i) (A^i):=
 fun s hs he k hk hv=>(u s hs he k hk hv).pow hd hk i
structure Control(J:Jet K Γ N) (Y T:ℕ→K) (G C:K) (F:ℕ→K)
  (U V D B H:Γ)(h:ℕ):Prop where
 chain:J.Chain Y (T 0)
 frame:J.Frame U V D B
 initial:∀i<4,J.v (Y i)≤U*V^i
 pos:0<h
 lead:H*D=J.v G
 linear:J.Linear T G C F h
 g:J.Cost Y U V D G H
 c:J.Cost Y U V D C (H*(U*V^4)*V^h)
 f:∀j<h,J.Cost Y U V D (F j) (H*V^(h-j))
theorem Control.continueAt(a₀:J.Control Y T G C F U V D B H h)
  {s:Γ}(hs:0<s)(hs':s≤1)(hn:n+h≤N)
  (older:∀i<n+h,(J.shrink s hs).size (T 0) i≤B/s):
  (J.shrink s hs).AtStep G C F h n (B/s):=by
 have e:=a₀.frame.shrink hs hs'
 have h':n≤N:=by omega
 have H':=(a₀.chain.shrink hs).chart e a₀.initial h'
  (fun i hi=>older i (by omega))
 have hg:H*D=(J.shrink s hs).v G:=a₀.lead
 refine⟨fun i hi hi'=> ?_,?_,?_⟩
 · rw[←hg];exact(a₀.g _ hs hs' n h' H').inc i hi hi'
 · exact e.source a₀.pos hg ((a₀.c _ hs hs' n h' H').small e.d _ le_rfl)
 intro j hj i hi
 exact e.term hj hg ((a₀.f j hj _ hs hs' n h' H').small e.d _ hi)
theorem Control.continueAll(a₀:J.Control Y T G C F U V D B H h)
  (ha:J.Cost Y U V D a A)(hf:∀i≤q-r,J.Cost Y U V D (f i) (Z i))
  (s:Γ)(hs:0<s)(hs':s≤1)
  (u:∀i<h,(J.shrink s hs).size (T 0) i≤B/s):
  (J.shrink s hs).Extended (T 0) a f (B/s) A Z q r:=by
 have hw:=(a₀.linear.shrink hs).propagate u
  (fun _ hn h'=>a₀.continueAt hs hs' hn h')
 have hv:=(a₀.chain.shrink hs).chart (a₀.frame.shrink hs hs') a₀.initial le_rfl
  (fun _ hi=>hw _ hi.le)
 exact⟨hw,(ha _ hs hs' _ le_rfl hv).small a₀.frame.d,fun i hi=>
  (hf i hi _ hs hs' _ le_rfl hv).small a₀.frame.d⟩
theorem Control.estimate(a₀:J.Control Y T G C F U V D B H h)
  (a₁:J.Gap (T 0) a f B A P Z q r)(hr:0<r)(hq:r≤q)
  (hN:h≤N)(hn:h*L*r+(h-1)*q≤N)
  (ha:J.Cost Y U V D a A)(hf:∀i≤q-r,J.Cost Y U V D (f i) (Z i))
  (hzero:J.v (T 0)≤B)
  (roots:∀i,0< i→i<h→B<J.size (T 0) i →
   ∃t:Γ,0<t∧J.size (T 0) i*(t^h)^i=B):
  ∀i≤N,J.size (T 0) i^L≤B^L*P^i:=
 a₁.estimate a₀.pos hr hq hN hn hzero roots fun _ ht ht'=>
  a₀.continueAll ha hf _ (pow_pos ht _) (pow_le_one₀ ht.le ht')
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{δ:Derivation ℤ K K}{v:Valuation K Γ}
theorem iterate_zero(δ:Derivation ℤ K K)(i:ℕ):δ^[i] 0=0:=by
 induction i with
 | zero=>rfl
 | succ i ih=>rw[Function.iterate_succ_apply',ih,map_zero]
theorem iterate_add(δ:Derivation ℤ K K)(i:ℕ)(x y:K):
  δ^[i] (x+y)=δ^[i] x+δ^[i] y:=by
 induction i with
 | zero=>rfl
 | succ i ih=>simp only[Function.iterate_succ_apply',ih,map_add]
def coefficient(δ:Derivation ℤ K K)(i:ℕ):K →+ K where
 toFun x:=δ^[i] x/(i.factorial:K)
 map_zero':=by simp[iterate_zero]
 map_add' x y:=by rw[iterate_add,add_div]
@[simp] theorem coefficient_zero (δ:Derivation ℤ K K) (x:K):
  coefficient δ 0 x=x:=by simp[coefficient]
theorem coefficient_one(δ:Derivation ℤ K K)(i:ℕ)(hi:0< i):
  coefficient δ i 1=0:=by
 cases i with
 | zero=>omega
 | succ i=>
  change δ^[i+1] 1/_=_
  rw[Function.iterate_succ_apply,δ.map_one_eq_zero,iterate_zero,zero_div]
theorem coefficient_next(δ:Derivation ℤ K K)(i:ℕ)
  (h:((i+1:ℕ):K)≠0)(x:K):
  coefficient δ i (δ x)=((i+1:ℕ):K)*coefficient δ (i+1) x:=by
 change δ^[i] (δ x)/_=_*(δ^[i+1] x/_)
 rw[Function.iterate_succ_apply,Nat.factorial_succ,Nat.cast_mul,←mul_div_assoc,
   mul_div_mul_left _ _ h]
theorem coefficient_product(δ:Derivation ℤ K K)(h:∀i<N,((i+1:ℕ):K)≠0)
  (n:ℕ)(hn:n≤N)(x y:K):
  coefficient δ n (x*y)= ∑i∈range (n+1),coefficient δ i x*coefficient δ (n-i) y:=by
 induction n generalizing x y with
 | zero=>simp
 | succ n ih=>
  have h₀:=h n hn
  apply mul_left_cancel₀ h₀
  rw[←coefficient_next δ n h₀,δ.leibniz,smul_eq_mul,smul_eq_mul,map_add,
   ih (by omega) x (δ y),mul_comm y,ih (by omega) (δ x) y]
  let a:=fun i=>coefficient δ i x*coefficient δ (n+1-i) y
  let left:=fun i=>((n+1-i:ℕ):K)*a i
  let right:=fun i:ℕ=>(i:K)*a i
  have he:((n+1:ℕ):K)*(∑i∈range (n+1+1),a i) =
    (∑i∈range (n+1+1),left i) + ∑i∈range (n+1+1),right i:=by
   rw[mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro i hi
   have hi':i≤n+1:=Nat.lt_succ_iff.mp (mem_range.mp hi)
   simp only[left,right,←add_mul,←Nat.cast_add,Nat.sub_add_cancel hi']
  rw[he,sum_range_succ left,sum_range_succ' right]
  have e0:left (n+1)=0:=by simp[left]
  have e1:right 0=0:=by simp[right]
  rw[e0,e1,add_zero,add_zero]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hi':i≤n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
    change _=((n+1-i:ℕ):K)*(coefficient δ i x*coefficient δ (n+1-i) y)
    rw[show n+1-i=n-i+1 by omega,coefficient_next δ (n-i) (h _ (by omega)),mul_left_comm]
  apply sum_congr rfl
  intro i hi
  have hi':i≤n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  change _=((i+1:ℕ):K)*(coefficient δ (i+1) x*coefficient δ (n+1-(i+1)) y)
  rw[Nat.add_sub_add_right,coefficient_next δ i (h _ (by omega)),mul_assoc]
def taylor(δ:Derivation ℤ K K)(v:Valuation K Γ)(B:Γ)(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0):Jet K Γ N:=
 ⟨v,B,hb,coefficient δ,coefficient_zero δ,coefficient_one δ,coefficient_product δ h⟩
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{δ:Derivation ℤ K K}{v:Valuation K Γ}{p:ℕ}
theorem of_nat_one[CharP K p](v:Valuation K Γ){i:ℕ}(hi:0< i)(h:i<p):
  v (i:K)=1:=by
 have h':(i:K)≠0:=fun e=>h.not_ge (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff K p i).mp e))
 letI:Fact p.Prime:=⟨by
  have hn:p≠0:=by omega
  exact(CharP.char_is_prime_or_zero K p).resolve_right hn⟩
 have e:(i:K)^p=(i:K):=by
  change frobenius K p (i:K)=(i:K)
  rw[map_natCast]
 have hv:v (i:K)^p=v (i:K):=by rw[←map_pow,e]
 have hp:1<p:=by omega
 have hz:=v.ne_zero_iff.mpr h'
 have hpow:v (i:K)^(p-1)=1:=by
  apply mul_right_cancel₀ hz
  rw[←pow_succ,Nat.sub_add_cancel hp.le,hv,one_mul]
 apply le_antisymm
 · apply le_of_pow_le_pow_left₀ (show p-1≠0 by omega) zero_le
   rw[hpow,one_pow]
 apply le_of_pow_le_pow_left₀ (show p-1≠0 by omega) zero_le
 rw[hpow,one_pow]
theorem fact_one(v:Valuation K Γ)(u:∀i<N,v ((i+1:ℕ):K)=1)
  (hi:i≤N):v (i.factorial:K)=1:=by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[Nat.factorial_succ,Nat.cast_mul,map_mul,u i hi,ih (by omega),mul_one]
theorem taylor_size(δ:Derivation ℤ K K)(v:Valuation K Γ){B:Γ}(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0)(u:∀i<N,v ((i+1:ℕ):K)=1)
  (x:K)(hi:i≤N):
  (taylor δ v B hb h).size x i=v (δ^[i] x)*B^i:=by
 change v (δ^[i] x/(i.factorial:K))*B^i=_
 rw[map_div₀,fact_one v u hi,div_one]
theorem taylor_shifts(δ:Derivation ℤ K K)(v:Valuation K Γ){B:Γ}(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0)(u:∀i<N,v ((i+1:ℕ):K)=1)
  (x:K):(taylor δ v B hb h).Shifts (fun i=>δ^[i] x):=by
 intro j i hi
 rw[taylor_size δ v hb h u _ (by omega),taylor_size δ v hb h u _ hi,
   Function.iterate_add_apply,pow_add,mul_assoc]
 rfl
theorem taylor_chain(δ:Derivation ℤ K K)(v:Valuation K Γ){B:Γ}(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0)(u:∀i<N,v ((i+1:ℕ):K)=1)(Y:ℕ→K)
  (hy:∀i<4,δ (Y i)=Y (i+1)):(taylor δ v B hb h).Chain Y (Y 4):=by
 refine⟨rfl,?_⟩
 intro j hj i hi
 rw[taylor_size δ v hb h u _ hi,taylor_size δ v hb h u _ hi.le,
   Function.iterate_succ_apply,hy j hj,pow_succ,mul_assoc]
 rfl
theorem constant_cost(δ:Derivation ℤ K K)(v:Valuation K Γ){B D:Γ}(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0)(u:∀i<N,v ((i+1:ℕ):K)=1)
  {U V:Γ}{Y:ℕ→K}(hd:B≤D)(h₁:D≤1)
  (w:∀i≤N,v (δ^[i] x)≤1):
  (taylor δ v B hb h).Cost Y U V D x 1:=by
 intro s hs hs' k hk _
 refine⟨w 0 (Nat.zero_le _),?_⟩
 intro i hi hi'
 rw[shrink_size,taylor_size δ v hb h u _ (hi.trans hk)]
 calc
  _≤1*B*1:=by
   apply mul_le_mul' _ (pow_le_one₀ hs.le hs')
   apply mul_le_mul' (w _ (hi.trans hk))
   simpa using pow_le_pow_of_le_one hb.le (hd.trans h₁) (show 1≤ i by omega)
  _≤_:=by simpa
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{f:ℕ→K}{L:ℕ}{P H V g ρ X y₀:Γ}
theorem gap_scale(hp:1≤P)(eq:y₀*P^r=A)
  (hi:i≤q-r)(hr:r≤q):
  (A*B^(q-i))*(B*P)^i≤y₀*(B*P)^q:=by
 rw[←eq,mul_pow,mul_pow]
 calc
  _=y₀*(B^(q-i)*B^i)*(P^r*P^i):=by simp only[mul_assoc,mul_left_comm,mul_comm]
  _≤_:=by
   rw[←pow_add,←pow_add,Nat.sub_add_cancel (show i≤q by omega),←mul_assoc]
   exact mul_le_mul' le_rfl (pow_le_pow_right₀ hp (by omega))
theorem Gap.zero_bound{Z:ℕ→Γ}(a₀:J.Gap W a f B A P Z q r)
  (hr:0<r)(hq:r≤q)(h:∀i≤q-r,J.v (f i)≤Z i):J.v W≤B:=by
 by_contra! hw
 have hx:=lt_trans a₀.bpos hw
 have hv:=mul_pos a₀.apos (pow_pos hx q)
 have hlt:J.v (∑i∈range (q-r+1),f i*W^i)<J.v a*J.v W^q:=by
  apply J.v.map_sum_lt hv.ne'
  intro i hi
  have hi':i≤q-r:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1:i<q:=by omega
  have h':Z i≤J.v a*B^(q-i):=by
   apply le_of_mul_le_mul_right _ (pow_pos a₀.bpos i)
   rw[mul_assoc,←pow_add,Nat.sub_add_cancel h1.le]
   exact(a₀.cost i hi').2
  rw[map_mul,map_pow]
  calc
   _≤J.v a*B^(q-i)*J.v W^i:=mul_le_mul' ((h i hi').trans h') le_rfl
   _<J.v a*J.v W^(q-i)*J.v W^i:=by
    apply mul_lt_mul_of_pos_right _ (pow_pos hx i)
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hw zero_le (by omega)) a₀.apos
   _=J.v a*J.v W^q:=by rw[mul_assoc,←pow_add,Nat.sub_add_cancel h1.le]
 rw[←a₀.vanish,map_mul,map_pow] at hlt
 exact lt_irrefl _ hlt
theorem clear(hg:ρ*(H*V*P)=g)(ha:y₀*P^r=A)
  (h:(X*ρ^i)^L≤(B*P)^L*P^i):
  (g^i*X)^(r*L)*y₀^(L+(L+1)*i) ≤
   ((H*V)^i*B)^(r*L)*A^(L+(L+1)*i):=by
 have hc:(g^i*X)^L≤((H*V)^i*B)^L*P^(L+(L+1)*i):=by
  calc
   _=(X*ρ^i)^L*((H*V*P)^i)^L:=by
    rw[←mul_pow,mul_assoc,←mul_pow,hg,mul_comm X]
   _≤((B*P)^L*P^i)*((H*V*P)^i)^L:=mul_le_mul' h le_rfl
   _=_:=by
    rw[mul_pow,mul_pow (H*V) P,mul_pow,mul_pow ((H*V)^i),←pow_mul P i L,
     show L+(L+1)*i=L+i+i*L by ring,pow_add P (L+i),pow_add P L]
    simp only[mul_assoc,mul_left_comm,mul_comm]
 rw[Nat.mul_comm r L,pow_mul,pow_mul]
 apply(mul_le_mul' (pow_le_pow_left₀ zero_le hc r) le_rfl).trans
 rw[mul_pow,pow_right_comm P _ r,mul_assoc,mul_comm _ (y₀^_),←mul_pow,ha]
theorem envelope{U:Γ}{c j b e:ℕ}
  (h:(g^i*X)^(r*L)*y₀^(L+(L+1)*i) ≤
   (((U^c*V^j)*V)^i*(U*V^4))^(r*L)*(U^b*V^e)^(L+(L+1)*i)):
  (g^i*X)^(r*L)*y₀^(L+(L+1)*i) ≤
   U^(r*L*(1+c*i)+b*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+e*(L+(L+1)*i)):=by
 apply h.trans
 rw[mul_assoc (U^c),←pow_succ,mul_pow _ _ i,mul_mul_mul_comm _ _ U _,←pow_mul U,
  ←pow_mul V,←pow_succ,←pow_add,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
  mul_mul_mul_comm,←pow_add,←pow_add]
 exact le_of_eq (by congr 2<;>ring)
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{Y:ℕ→K}{U V D E:Γ}{δ:Derivation ℤ K K}{v:Valuation K Γ}
/-- An expression built from the four base coordinates and coefficients
whose derivatives up to order N are in the valuation ring. -/
inductive Recipe(δ:Derivation ℤ K K) (v:Valuation K Γ) (Y:ℕ→K)
  (U V:Γ)(N:ℕ):K→Γ→ Prop where
 | const {x:K} (h:∀i≤N,v (δ^[i] x)≤1):Recipe δ v Y U V N x 1
 | letter {j:ℕ} (hj:j<4):Recipe δ v Y U V N (Y j) (U*V^j)
 | zero (A:Γ):Recipe δ v Y U V N 0 A
 | add {x y:K} {A:Γ} (a:Recipe δ v Y U V N x A) (b:Recipe δ v Y U V N y A):
   Recipe δ v Y U V N (x+y) A
 | mul {x y:K} {A B:Γ} (a:Recipe δ v Y U V N x A) (b:Recipe δ v Y U V N y B):
   Recipe δ v Y U V N (x*y) (A*B)
 | expand {x:K} {A B:Γ} (a:Recipe δ v Y U V N x A) (h:A≤B):Recipe δ v Y U V N x B
theorem Recipe.first(h:Recipe δ v Y U V N x A)(hy:∀j<4,v (Y j)≤U*V^j):
  v x≤A:=by
 induction h with
 | const t=>exact t 0 (Nat.zero_le _)
 | letter hi=>exact hy _ hi
 | zero=>rw[map_zero];exact zero_le
 | add _ _ hx hy'=>exact v.map_add_le hx hy'
 | mul _ _ hx hy'=>rw[map_mul];exact mul_le_mul' hx hy'
 | expand _ h ih=>exact ih.trans h
theorem Recipe.raise(h:Recipe δ v Y U V N x A)
  {w:Valuation K Γ}{k:ℕ}(hw:∀u,w u=v u^k):
  Recipe δ w Y (U^k) (V^k) N x (A^k):=by
 induction h with
 | const t=>
  rw[one_pow]
  exact .const fun i hi=>by rw[hw];exact pow_le_one₀ zero_le (t i hi)
 | letter hi=>rw[mul_pow,pow_right_comm V];exact .letter hi
 | zero=>exact .zero _
 | add _ _ hx hy=>exact hx.add hy
 | mul _ _ hx hy=>rw[mul_pow];exact hx.mul hy
 | expand _ h ih=>exact ih.expand (pow_le_pow_left₀ zero_le h _)
theorem Recipe.one(δ:Derivation ℤ K K)(v:Valuation K Γ)(Y:ℕ→K)
  (U V:Γ)(N:ℕ):Recipe δ v Y U V N 1 1:=by
 apply Recipe.const
 rintro (_ | i) _
 · simp
 rw[Function.iterate_succ_apply,δ.map_one_eq_zero,iterate_zero,map_zero]
 exact zero_le
theorem Recipe.pow(h:Recipe δ v Y U V N x A)(i:ℕ):Recipe δ v Y U V N (x^i) (A^i):=by
 induction i with
 | zero=>rw[pow_zero,pow_zero];exact Recipe.one ..
 | succ i ih=>rw[pow_succ,pow_succ];exact ih.mul h
theorem Recipe.sum{ι:Type}{s:Finset ι}{f:ι→K}
  (h:∀i∈s,Recipe δ v Y U V N (f i) A):
  Recipe δ v Y U V N (∑i∈s,f i) A:=by
 classical
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty];exact .zero _
 | insert a s hn ih=>
  rw[sum_insert hn]
  exact(h _ (mem_insert_self ..)).add (ih (fun _ hi=>h _ (mem_insert_of_mem hi)))
theorem Recipe.prod{ι:Type}{s:Finset ι}{f:ι→K}{g:ι→Γ}
  (h:∀i∈s,Recipe δ v Y U V N (f i) (g i)):
  Recipe δ v Y U V N (∏i∈s,f i) (∏i∈s,g i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty];exact Recipe.one ..
 | insert a s hn ih=>
  rw[prod_insert hn,prod_insert hn]
  exact(h _ (mem_insert_self ..)).mul (ih (fun _ hi=>h _ (mem_insert_of_mem hi)))
theorem Recipe.cost(a₀:Recipe δ v Y U V N x A)
  (hb:0<B)(h:∀i<N,((i+1:ℕ):K)≠0)
  (u:∀i<N,v ((i+1:ℕ):K)=1)(hd:B≤D)(h1:D≤1):
  (taylor δ v B hb h).Cost Y U V D x A:=by
 induction a₀ with
 | const t=>exact constant_cost δ v hb h u hd h1 t
 | letter hi=>exact Cost.letter hi
 | zero=>
  intro s hs hs' k hk a
  exact⟨by rw[map_zero];exact zero_le,fun i hi _=>by simp[size]⟩
 | add _ _ hx hy=>
  intro s hs hs' k hk a
  have l:=hx s hs hs' k hk a
  have r:=hy s hs hs' k hk a
  exact⟨v.map_add_le l.base r.base,fun i hi hh=>plus_le (l.inc _ hi hh) (r.inc _ hi hh)⟩
 | mul _ _ hx hy=>exact hx.mul hy h1
 | expand _ hb ih=>exact ih.expand hb
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{Y F f:ℕ→K}{U V D H P R:Γ}{δ:Derivation ℤ K K}{v:Valuation K Γ}
variable{L p:ℕ}{G C:K}
/-- Data of the two relations on the function field and the fixed bidegree scales. -/
structure Law(δ:Derivation ℤ K K) (v:Valuation K Γ) (Y:ℕ→K)
  (U V H A:Γ)(G C a:K)(F f:ℕ→K)(N h q r:ℕ):Prop where
 u:1≤U
 v₁:1≤V
 initial:∀i<4,v (Y i)≤U*V^i
 along:∀i<4,δ (Y i)=Y (i+1)
 order:0<h
 upto:h≤N
 roots:0<r
 degree:r≤q
 lead:G≠0
 usable:a≠0
 ode:G*δ^[h] (Y 4)=C + ∑i∈range h,F i*δ^[i] (Y 4)
 gap:a*(Y 4)^q= ∑i∈range (q-r+1),f i*(Y 4)^i
 g:Recipe δ v Y U V N G H
 c:Recipe δ v Y U V N C (H*(U*V^4)*V^h)
 b:∀i<h,Recipe δ v Y U V N (F i) (H*V^(h-i))
 first:Recipe δ v Y U V N a A
 rest:∀i≤q-r,Recipe δ v Y U V N (f i) (A*(U*V^4)^(q-i))
theorem Law.raise(s:Law δ v Y U V H A G C a F f N h q r){w:Valuation K Γ}
  (hw:∀x,w x=v x^k):Law δ w Y (U^k) (V^k) (H^k) (A^k) G C a F f N h q r:=by
 refine⟨one_le_pow₀ s.u,one_le_pow₀ s.v₁,?_,s.along,s.order,s.upto,s.roots,s.degree,
  s.lead,s.usable,s.ode,s.gap,s.g.raise hw,?_,?_,s.first.raise hw,?_⟩
 · intro i hi
   rw[hw,pow_right_comm V,←mul_pow]
   exact pow_le_pow_left₀ zero_le (s.initial _ hi) k
 · simpa only[mul_pow,pow_right_comm V _ k] using s.c.raise hw
 · intro i hi
   simpa only[mul_pow,pow_right_comm V _ k] using (s.b i hi).raise hw
 intro i hi
 have e:=(s.rest i hi).raise hw
 rw[mul_pow,pow_right_comm (U*V^4),mul_pow U,pow_right_comm V] at e
 exact e
theorem Law.setup(s:Law δ v Y U V H A G C a F f N h q r)
  (hp:1≤P)(ha:v a*P^r=A)(hr:0<R)(he:R*(H*V*P)=v G)
  (hn:∀i<N,((i+1:ℕ):K)≠0)(hν:∀i<N,v ((i+1:ℕ):K)=1):
  (taylor δ v R hr hn).Control Y (fun i=>δ^[i] (Y 4)) G C F U V (R*(V*P)) (U*V^4*P) H h ∧
  (taylor δ v R hr hn).Gap (Y 4) a f (U*V^4*P) A P (fun i=>A*(U*V^4)^(q-i)) q r:=by
 have huv:=lt_of_lt_of_le zero_lt_one s.u
 have hv:=lt_of_lt_of_le zero_lt_one s.v₁
 have hp':=lt_of_lt_of_le zero_lt_one hp
 have hg:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.lead).symm
 have hz:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.usable).symm
 have hb:=s.g.first s.initial
 have hh:=hg.trans_le hb
 have eq:H*(R*(V*P))=v G:=by
  rw[←he];simp only[mul_assoc,mul_left_comm,mul_comm]
 have hD:R*(V*P)≤1:=by
  apply le_of_mul_le_mul_left _ hh
  rw[eq,mul_one];exact hb
 have hR:R≤R*(V*P):=by simpa using mul_le_mul' (le_refl R) (one_le_mul_of_one_le_of_one_le s.v₁ hp)
 have hframe:(taylor δ v R hr hn).Frame U V (R*(V*P)) (U*V^4*P):=by
  refine⟨s.u,s.v₁,hD,?_,?_,?_⟩
  · exact mul_le_mul' (le_refl R) (by simpa using mul_le_mul' (le_refl V) hp)
  · change R*_≤_
    rw[show V^4=V^3*V by rw[pow_succ]];exact le_of_eq (by simp only[mul_assoc,mul_left_comm,mul_comm])
  simpa using mul_le_mul' (le_refl (U*V^4)) hp
 refine⟨⟨taylor_chain δ v hr hn hν Y s.along,hframe,s.initial,s.order,eq,
  ⟨hg,taylor_shifts δ v hr hn hν _,s.ode⟩,s.g.cost hr hn hν hR hD,s.c.cost hr hn hν hR hD,
  fun i hi=>(s.b i hi).cost hr hn hν hR hD⟩,?_⟩
 refine⟨mul_pos (mul_pos huv (pow_pos hv 4)) hp',hp,s.gap,hz,ha.ge,?_⟩
 intro i hi
 have hA:=hz.trans_le (s.first.first s.initial)
 exact⟨mul_pos hA (pow_pos (mul_pos huv (pow_pos hv 4)) _),gap_scale hp ha hi s.degree⟩
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{Y F f:ℕ→K}{U V D H P R:Γ}{δ:Derivation ℤ K K}{v:Valuation K Γ}
variable{L p:ℕ}{G C:K}
theorem Law.priced[CharP K p](s:Law δ v Y U V H A G C a F f N h q r)
  (hchar:N<p)(enough:h*L*r+(h-1)*q≤N)
  (hp:1≤P)(ha:v a*P^r=A)(hr:0<R)(he:R*(H*V*P)=v G)
  (roots:∀i,0< i→i<h→U*V^4*P<v (δ^[i] (Y 4))*R^i →
   ∃t:Γ,0<t∧(v (δ^[i] (Y 4))*R^i)*(t^h)^i=U*V^4*P):
  ∀i≤N,v (G^i*δ^[i] (Y 4))^(r*L)*v a^(L+(L+1)*i) ≤
   ((H*V)^i*(U*V^4))^(r*L)*A^(L+(L+1)*i):=by
 have hν (i) (hi:i<N):=of_nat_one (p:=p) v (show 0< i+1 by omega) (by omega)
 have hn (i) (hi:i<N):((i+1:ℕ):K)≠0:=by
  intro z
  have hh:=hν i hi
  rw[z,map_zero] at hh
  exact zero_ne_one hh
 obtain⟨hc,hg⟩:=s.setup hp ha hr he hn hν
 have hR:R≤R*(V*P):=by
  simpa using mul_le_mul' (le_refl R) (one_le_mul_of_one_le_of_one_le s.v₁ hp)
 have hh:=hc.frame.d
 have hzero:v (Y 4)≤U*V^4*P:=hg.zero_bound s.roots s.degree
  (fun i hi=>(s.rest i hi).first s.initial)
 have hroots (i:ℕ) (hi:0< i) (hi':i<h)
   (u:U*V^4*P<(taylor δ v R hr hn).size (Y 4) i):
   ∃t:Γ,0<t∧(taylor δ v R hr hn).size (Y 4) i*(t^h)^i=U*V^4*P:=by
  rw[taylor_size δ v hr hn hν _ (hi'.le.trans s.upto)] at u ⊢
  exact roots i hi hi' u
 have pay:=hc.estimate hg s.roots s.degree s.upto enough (s.first.cost hr hn hν hR hh)
  (fun i hi=>(s.rest i hi).cost hr hn hν hR hh) hzero hroots
 intro i hi
 have ht:(taylor δ v R hr hn).size (Y 4) i^L≤(U*V^4*P)^L*P^i:=pay _ hi
 rw[taylor_size δ v hr hn hν _ hi] at ht
 rw[map_mul,map_pow]
 exact clear he ha ht
theorem root_of_multiple{s:ℕ}{Z W:Γ}(hz:0<Z)(hw:Z^s<W^s)
  (hs:h*i∣s):
  ∃t:Γ,0<t∧W^s*(t^h)^i=Z^s:=by
 have hp:0<W:=by
  by_contra! hy
  have hh:W≤Z:=hy.trans hz.le
  exact hw.not_ge (pow_le_pow_left₀ zero_le hh _)
 obtain⟨m,hm⟩:=hs
 refine⟨(Z/W)^m,pow_pos (div_pos hz hp) m,?_⟩
 rw[←pow_mul,←pow_mul,Nat.mul_comm m _,←hm,div_pow,mul_div_cancel₀ _ (pow_pos hp s).ne']
theorem fact_dvd(h0:0<h)(hi:0< i)(hi':i<h):h*i∣h.factorial:=by
 cases h with
 | zero=>omega
 | succ h=>
  rw[Nat.factorial_succ]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hi (by omega))
end Jet
end Aster71.Ascent
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Ascent
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{Y F f:ℕ→K}{U V D H P R:Γ}{δ:Derivation ℤ K K}{v:Valuation K Γ}
variable{L p:ℕ}{G C:K}
open Aster71.Integral19
def Paid(δ:Derivation ℤ K K)(v:Valuation K Γ)(Y:ℕ→K)
  (U V H A:Γ)(G a:K)(N L r:ℕ):Prop:=
 ∀i≤N,v (G^i*δ^[i] (Y 4))^(r*L)*v a^(L+(L+1)*i) ≤
   ((H*V)^i*(U*V^4))^(r*L)*A^(L+(L+1)*i)
theorem Paid.down{w:Valuation K Γ}(hk:0<k)(hw:∀u,w u=v u^k)
  (t:Paid δ w Y (U^k) (V^k) (H^k) (A^k) G a N L r):
  Paid δ v Y U V H A G a N L r:=by
 intro i hi
 apply le_of_pow_le_pow_left₀ hk.ne' zero_le
 have hh:=t i hi
 rw[hw,hw] at hh
 simpa only[mul_pow,pow_right_comm _ _ k] using hh
theorem Law.with_root[CharP K p](s:Law δ v Y U V H A G C a F f N h q r)
  (hchar:N<p)(enough:h*L*r+(h-1)*q≤N)
  (hp:1≤P)(ha:v a*P^r=A):
  Paid δ v Y U V H A G a N L r:=by
 have hG:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.lead).symm
 have hh:=hG.trans_le (s.g.first s.initial)
 have h1:=zero_lt_one.trans_le hp
 have hu:=zero_lt_one.trans_le s.u
 have hv:=zero_lt_one.trans_le s.v₁
 let R:=v G/(H*V*P)
 have hq':=mul_pos (mul_pos hh hv) h1
 have hr:0<R:=div_pos hG hq'
 have he:R*(H*V*P)=v G:=div_mul_cancel₀ _ hq'.ne'
 let m:=h.factorial
 have hm:0< m:=Nat.factorial_pos _
 let w:=raised v m hm
 have hw (x):w x=v x^m:=rfl
 apply Paid.down hm hw
 refine(s.raise hw).priced (P:=P^m) hchar enough (one_le_pow₀ hp) ?_ (pow_pos hr m) ?_ ?_
 · rw[hw,pow_right_comm P,←mul_pow,ha]
 · rw[hw,←mul_pow,←mul_pow,←mul_pow,he]
 · intro i hi hi' hbig
   have e:(U^m)*(V^m)^4*(P^m)=(U*V^4*P)^m:=by
    rw[mul_pow,mul_pow,pow_right_comm V]
   have e':w (δ^[i] (Y 4))*(R^m)^i=(v (δ^[i] (Y 4))*R^i)^m:=by
    rw[hw,mul_pow,pow_right_comm R]
   rw[e,e'] at hbig ⊢
   exact root_of_multiple (mul_pos (mul_pos hu (pow_pos hv 4)) h1) hbig (fact_dvd s.order hi hi')
theorem Law.paid[CharP K p](s:Law δ v Y U V H A G C a F f N h q r)
  (hchar:N<p)(enough:h*L*r+(h-1)*q≤N):
  Paid δ v Y U V H A G a N L r:=by
 have hw (x):raised v r s.roots x=v x^r:=rfl
 have ha:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.usable).symm
 apply Paid.down s.roots hw
 apply(s.raise hw).with_root hchar enough (P:=A/v a)
 · rw[le_div_iff₀ ha,one_mul]
   exact s.first.first s.initial
 rw[hw,←mul_pow,mul_div_cancel₀ _ ha.ne']
theorem Law.bidegree[CharP K p]{c j b e:ℕ}
  (s:Law δ v Y U V (U^c*V^j) (U^b*V^e) G C a F f N h q r)
  (hchar:N<p)(enough:h*L*r+(h-1)*q≤N):
  ∀i≤N,v (G^i*δ^[i] (Y 4))^(r*L)*v a^(L+(L+1)*i) ≤
   U^(r*L*(1+c*i)+b*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+e*(L+(L+1)*i)):=by
 intro i hi
 rw[map_mul,map_pow]
 apply envelope
 rw[←map_pow,←map_mul]
 exact s.paid hchar enough i hi
end Jet
end Aster71.Ascent
end
end
