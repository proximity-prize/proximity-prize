import ProximityPrize.SubmissionLower.ShiftWidth20
import Mathlib.RingTheory.Localization.Integer
import Mathlib.FieldTheory.RatFunc.AsPolynomial
/-! Encoding relations over the rational subfield with no extension of constants. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset MvPolynomial
open scoped Classical
variable{k E:Type*} [Field k][Field E][Algebra k E]{m n t b d:ℕ}
local notation "R" => MvPolynomial (Fin 5) k
local notation "D" => (Fin 5 →₀ ℕ)
local notation "L" => RatFunc k
def code(i j r:ℕ):D:=
 Finsupp.single 0 (i+2*r)+Finsupp.single 1 r+Finsupp.single 3 j
@[simp] theorem code_zero (i j r:ℕ):code i j r 0=i+2*r:=by
 simp[code,Finsupp.single_apply]
@[simp] theorem code_one (i j r:ℕ):code i j r 1=r:=by
 simp[code,Finsupp.single_apply]
@[simp] theorem code_two (i j r:ℕ):code i j r 2=0:=by
 simp[code,Finsupp.single_apply]
@[simp] theorem code_three (i j r:ℕ):code i j r 3=j:=by
 simp[code,Finsupp.single_apply]
@[simp] theorem code_four (i j r:ℕ):code i j r 4=0:=by
 simp[code,Finsupp.single_apply]
@[simp] theorem code_charge (i j r:ℕ):charge (code i j r)=(i:ℤ):=by
 simp[charge]
@[simp] theorem code_eq {i j r i' j' r':ℕ}:
  code i j r=code i' j' r'↔i=i'∧j=j'∧r=r':=by
 constructor
 · intro h
   have h₀:=DFunLike.congr_fun h 0
   have h₁:=DFunLike.congr_fun h 1
   have h₃:=DFunLike.congr_fun h 3
   simp only[code_zero,code_one,code_three] at h₀ h₁ h₃
   omega
 rintro ⟨rfl,rfl,rfl⟩
 rfl
def pack(f:Fin n×Fin t→ Polynomial k):R:=
 ∑p, ∑r∈(f p).support,monomial (code p.1.val p.2.val r) ((f p).coeff r)
theorem t6b{f:Fin n×Fin t→ Polynomial k}(h:pack f=0):
  ∀p,f p=0:=by
 intro p
 ext r
 rw[Polynomial.coeff_zero]
 by_cases hr:r∈(f p).support
 · have hc:=congrArg (fun Q:R=>Q.coeff (code p.1.val p.2.val r)) h
   simp only[pack,coeff_sum,coeff_monomial,code_eq] at hc
   rw[Finset.sum_eq_single p] at hc
   · rw[Finset.sum_eq_single_of_mem r hr] at hc
     · simpa using hc
     intro u hu hne
     simp[hne,Ne.symm hne]
   · intro q hq hne
     apply Finset.sum_eq_zero
     intro u hu
     split_ifs with h₀
     · exact(hne (Prod.ext (by apply Fin.ext;omega) (by apply Fin.ext;omega))).elim
     rfl
   simp
 exact Polynomial.notMem_support_iff.mp hr
theorem t7M{f:Fin n×Fin t→ Polynomial k}{m:D}(h:m∈(pack f).support):
  ∃i<n, ∃j<t, ∃r,m=code i j r:=by
 obtain⟨p,_,hp⟩:=mem_biUnion.mp (support_sum h)
 obtain⟨r,_,hr⟩:=mem_biUnion.mp (support_sum hp)
 refine⟨_,p.1.isLt,_,p.2.isLt,r,?_⟩
 by_contra hne
 rw[mem_support_iff,coeff_monomial] at hr
 simp[hne,Ne.symm hne] at hr
theorem t6c(f:Fin n×Fin t→ Polynomial k):
  degreeOf 2 (pack f)=0∧degreeOf 4 (pack f)=0:=by
 constructor<;>apply Nat.eq_zero_of_le_zero<;>rw[degreeOf_le_iff]<;>intro m hm <;>
  obtain⟨i,_,j,_,r,rfl⟩:=t7M hm<;>simp
theorem t6f{f:Fin n×Fin t→ Polynomial k}(hn:n≤b):
  ¬ aNp (pack f) b:=by
 rintro ⟨u,hu,v,hv,he⟩
 obtain⟨i,hi,j,_,r,rfl⟩:=t7M hu
 obtain⟨i',hi',j',_,r',rfl⟩:=t7M hv
 rw[code_charge,code_charge] at he
 omega
theorem t6d{f:Fin n×Fin t→ Polynomial k}(ht:0<t):
  degreeOf 3 (pack f)<t:=by
 have h:degreeOf 3 (pack f)≤t-1:=by
  rw[degreeOf_le_iff]
  intro m hm
  obtain⟨i,_,j,hj,r,rfl⟩:=t7M hm
  rw[code_three];omega
 omega
theorem t6e(i j r:ℕ)(c:k)(v:Fin 5→E):
  aeval v (monomial (code i j r) c) =
   algebraMap k E c*(v 0^2*v 1)^r*(v 0^i*v 3^j):=by
 rw[code,monomial_add_single,monomial_add_single]
 have h:(monomial (Finsupp.single 0 (i+2*r)) c:R)=C c*X 0^(i+2*r):=by
  simpa using (monomial_add_single (s:=(0:D)) (n:=0) (e:=i+2*r) (a:=c))
 rw[h]
 simp only[map_mul,map_pow,aeval_C,aeval_X,pow_add,pow_mul,mul_pow]
 ring
variable[Algebra (RatFunc k) E][IsScalarTower k (RatFunc k) E]
theorem a8u(f:Fin n×Fin t→ Polynomial k)(v:Fin 5→E)
  (hz:algebraMap L E RatFunc.X=v 0^2*v 1):
  aeval v (pack f) =
   ∑p,algebraMap (Polynomial k) L (f p)•(v 0^p.1.val*v 3^p.2.val):=by
 unfold pack
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro p _
 rw[map_sum,Algebra.smul_def]
 conv_rhs=>rw[(f p).as_sum_support_C_mul_X_pow]
 simp only[map_sum,map_mul,map_pow,RatFunc.algebraMap_X,hz,Finset.sum_mul,t6e]
 apply Finset.sum_congr rfl
 intro r _
 rw[RatFunc.algebraMap_C,IsScalarTower.algebraMap_apply k L E]
 rfl
theorem t58(v:Fin 5→E)
  (hz:algebraMap L E RatFunc.X=v 0^2*v 1)
  (h:∀f:Fin n×Fin t→ Polynomial k,aeval v (pack f)=0→pack f=0):
  LinearIndependent L (fun p:Fin n×Fin t=>v 0^p.1.val*v 3^p.2.val):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 obtain⟨s,hs⟩:=IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Polynomial k)) c
 have aux (i):∃q:Polynomial k,algebraMap (Polynomial k) L q =
   algebraMap (Polynomial k) L s.val*c i:=by
  simpa only[IsLocalization.IsInteger,Algebra.smul_def,RingHom.mem_rangeS] using hs i
 choose f hf using aux
 have he:aeval v (pack f)=0:=by
  rw[a8u f v hz]
  simp_rw [hf,mul_smul,←Finset.smul_sum,hc,smul_zero]
 intro i
 have hi:=hf i
 rw[t6b (h f he) i,map_zero] at hi
 exact(mul_eq_zero.mp hi.symm).resolve_left (RatFunc.algebraMap_ne_zero
  (mem_nonZeroDivisors_iff_ne_zero.mp s.property))
end ahk.Shift
