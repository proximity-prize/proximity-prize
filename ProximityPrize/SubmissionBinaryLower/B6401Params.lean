import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
namespace ubl
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped NNReal BigOperators
abbrev Fld:=BinaryIRSProfile.Field
abbrev Idx:=BinaryIRSProfile.Index
def N:ℕ:=2097152
def wY:ℕ:=1048575
lemma liE{a b:ℕ}(f:a<2^21)(g:b<2^21):
  BinaryIRSProfile.baseDomain ⟨a ^^^ b,Nat.xor_lt_two_pow f g⟩ =
   BinaryIRSProfile.baseDomain ⟨a,f⟩+BinaryIRSProfile.baseDomain ⟨b,g⟩:=by
 apply BF64.toBitVec_injective
 change BitVec.ofNat 64 (a ^^^ b)=BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b
 apply BitVec.eq_of_toNat_eq
 have d:a<2^64:=lt_trans f (by norm_num)
 have e:b<2^64:=lt_trans g (by norm_num)
 have c:a ^^^ b<2^64:=lt_trans (Nat.xor_lt_two_pow f g) (by norm_num)
 simp only[BitVec.toNat_ofNat,BitVec.toNat_xor,
  Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt c]
lemma iyU{a b:ℕ}(c:a<2^21)(d:b<2^21):
  BinaryIRSProfile.domain ⟨a ^^^ b,Nat.xor_lt_two_pow c d⟩ =
   BinaryIRSProfile.domain ⟨a,c⟩+BinaryIRSProfile.domain ⟨b,d⟩:=by
 change CompPoly.Extension.Ext.ofBase (BinaryIRSProfile.baseDomain ⟨a ^^^ b,_⟩)=
  CompPoly.Extension.Ext.ofBase (BinaryIRSProfile.baseDomain ⟨a,c⟩) +
   CompPoly.Extension.Ext.ofBase (BinaryIRSProfile.baseDomain ⟨b,d⟩)
 rw[liE c d]
 exact(CompPoly.Extension.Ext.ofBaseRingHom _).map_add _ _
noncomputable def aM4 (k:ℕ)(a:k<=21):Fld[X]:=
 ∏ i:Fin (2^k),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
  lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) a)⟩))
noncomputable def jF:Fld[X]:=
 ∏ i:Idx,((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain i))
lemma upX:aM4 21 le_rfl=jF:=by
 unfold aM4 jF
 apply Finset.prod_congr rfl
 intro i _
 rfl
lemma hTf(k:ℕ)(o:k+1<=21):
  let u:Fld:=BinaryIRSProfile.domain ⟨2^k,
   lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega:k<21)) le_rfl⟩
  aM4 (k+1) o=
   aM4 k (by omega)*(aM4 k (by omega)).comp ((Polynomial.X:Fld[X])+C u):=by
 intro u
 have f:k<=21:=by omega
 unfold aM4
 let j:ℕ->Fld[X]:=fun m=>
  if g:m<2^(k+1) then
   (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨m,lt_of_lt_of_le g (Nat.pow_le_pow_right (by norm_num) o)⟩)
  else 1
 let h:ℕ->Fld[X]:=fun m=>
  if g:m<2^k then
   (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨m,lt_of_lt_of_le g (Nat.pow_le_pow_right (by norm_num) f)⟩)
  else 1
 have v:(∏ i:Fin (2^(k+1)),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
   lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) o)⟩)))=
   ∏ m∈Finset.range (2^(k+1)),j m:=by
  rw[<- Fin.prod_univ_eq_prod_range j]
  apply Finset.prod_congr rfl;intro i _;simp[j,i.isLt]
 have w:(∏ i:Fin (2^k),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
   lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) f)⟩)))=
   ∏ m∈Finset.range (2^k),h m:=by
  rw[<- Fin.prod_univ_eq_prod_range h]
  apply Finset.prod_congr rfl;intro i _;simp[h,i.isLt]
 rw[v,w,pow_succ,mul_two,Finset.prod_range_add]
 congr 1
 ·apply Finset.prod_congr rfl
  intro m g
  have c:m<2^k:=Finset.mem_range.mp g
  have e:m<2^(k+1):=lt_of_lt_of_le c (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp[j,h,c,e]
 ·rw[Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro m g
  have c:m<2^k:=Finset.mem_range.mp g
  have e:2^k+m<2^(k+1):=by rw[pow_succ];omega
  have q:2^k+m=2^k ^^^ m:=by
   have t:2^k+m=2^k ||| m:=by
    simpa using Nat.two_pow_add_eq_or_of_lt c 1
   rw[t]
   apply Nat.eq_of_testBit_eq
   intro b
   rw[Nat.testBit_or,Nat.testBit_xor]
   have r:(Nat.testBit (2^k) b && Nat.testBit m b)=false:=by
    rw[Nat.testBit_two_pow]
    by_cases l:k=b
    ·subst l
     simp[Nat.testBit_lt_two_pow c]
    ·simp[l]
   cases h1:Nat.testBit (2^k) b<;>cases h2:Nat.testBit m b<;>simp_all
  have a:2^k<2^21:=Nat.pow_lt_pow_right (by norm_num) (by omega)
  have d:m<2^21:=lt_trans c a
  have n:BinaryIRSProfile.domain ⟨2^k+m,
    lt_of_lt_of_le e (Nat.pow_le_pow_right (by norm_num) o)⟩ =
    u+BinaryIRSProfile.domain ⟨m,d⟩:=by
   have s:(⟨2^k+m,lt_of_lt_of_le e (Nat.pow_le_pow_right (by norm_num) o)⟩:Idx)=
     ⟨2^k ^^^ m,Nat.xor_lt_two_pow a d⟩:=Fin.ext q
   rw[s,iyU a d]
  simp only[j,h,c,e, ↓reduceDIte,n,sub_comp,X_comp,C_comp,map_add]
  have p: ∀ x:Fld[X],-x=x:=CharTwo.neg_eq
  simp only[sub_eq_add_neg,p]
  ring
def aSD(p:Fld[X]):Prop:=
 ∀ n,p.coeff n≠0 -> ∃ j:ℕ,n=2^j
lemma l0P(p:Fld[X])(d:aSD p)(a:Fld):
  p.comp ((Polynomial.X:Fld[X])+C a)=p+C (p.eval a):=by
 have:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
 have b: ∀ n,n∈p.support->(C (p.coeff n)*(Polynomial.X:Fld[X])^n).comp ((Polynomial.X:Fld[X])+C a)=
   C (p.coeff n)*(Polynomial.X:Fld[X])^n+C (p.coeff n*a^n):=by
  intro n c
  obtain⟨j,rfl⟩:=d n (mem_support_iff.mp c)
  simp only[mul_comp,C_comp,pow_comp,X_comp,map_mul]
  rw[add_pow_char_pow (R:=Fld[X]) (Polynomial.X:Fld[X]) (C a) 2 j,<- C_pow,mul_add]
 calc
  p.comp ((Polynomial.X:Fld[X])+C a)
   = (∑ n∈p.support,C (p.coeff n)*(Polynomial.X:Fld[X])^n).comp ((Polynomial.X:Fld[X])+C a):=by
     conv_lhs=>rw[as_sum_support_C_mul_X_pow p]
  _= ∑ n∈p.support,(C (p.coeff n)*(Polynomial.X:Fld[X])^n).comp ((Polynomial.X:Fld[X])+C a):=
     Polynomial.sum_comp _ _ _
  _= ∑ n∈p.support,(C (p.coeff n)*(Polynomial.X:Fld[X])^n+C (p.coeff n*a^n)):=
     Finset.sum_congr rfl b
  _=(∑ n∈p.support,C (p.coeff n)*(Polynomial.X:Fld[X])^n) + ∑ n∈p.support,C (p.coeff n*a^n):=
     Finset.sum_add_distrib
  _=p+C (p.eval a):=by
     rw[<- as_sum_support_C_mul_X_pow,<- map_sum,Polynomial.eval_eq_sum]
     rfl
lemma l0Q(p:Fld[X])(e:aSD p):aSD (p^2):=by
 intro n d
 have b: ∀ s:Finset ℕ,∀ f:ℕ->Fld[X],
   (∑ k∈s,f k)^2= ∑ k∈s,(f k)^2:=fun s f=>by
  have h:=map_sum (frobenius Fld[X] 2) f s
  simp only[frobenius_def] at h
  exact h
 have c:p^2= ∑ k∈p.support,C (p.coeff k^2)*(Polynomial.X:Fld[X])^(2*k):=by
  conv_lhs=>rw[as_sum_support_C_mul_X_pow p]
  rw[b]
  apply Finset.sum_congr rfl
  intro k _
  rw[mul_pow,<- C_pow,<- pow_mul,mul_comm k 2]
 have a: ∀ (s:Finset ℕ)(f:ℕ->Fld[X])(m:ℕ),
   (∑ k∈s,f k).coeff m= ∑ k∈s,(f k).coeff m:=fun s f m=>by
  simp
 rw[c,a] at d
 obtain⟨k,hk,hkn⟩:=Finset.exists_ne_zero_of_sum_ne_zero d
 obtain⟨j,rfl⟩:=e k (mem_support_iff.mp hk)
 rw[coeff_C_mul_X_pow] at hkn
 split_ifs at hkn with h
 ·exact⟨j+1,by rw[h,pow_succ']⟩
 ·exact absurd rfl hkn
lemma l0O{p q:Fld[X]}(c:aSD p)(d:aSD q):
  aSD (p+q):=by
 intro n a
 rw[coeff_add] at a
 by_cases b:p.coeff n=0
 ·rw[b,zero_add] at a;exact d n a
 ·exact c n b
lemma l0N{p:Fld[X]}(b:aSD p)(c:Fld):
  aSD (C c*p):=by
 intro n a
 rw[Polynomial.coeff_C_mul] at a
 exact b n (right_ne_zero_of_mul a)
lemma uzT(k:ℕ)(c:k<=21):
  aSD (aM4 k c)/\(aM4 k c).coeff 1≠0:=by
 induction k with
 | zero=>
   have q:aM4 0 c=(Polynomial.X:Fld[X]):=by
    unfold aM4
    have r:(∏ i:Fin (2^0),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
      lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) c)⟩)))=
      (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨0,by norm_num⟩):=by
     change (∏ i:Fin 1,((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
      lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) c)⟩)))=_
     rw[Fin.prod_univ_one]
     rfl
    rw[r]
    have m:BinaryIRSProfile.domain ⟨0,by norm_num⟩=0:=by
     change CompPoly.Extension.Ext.ofBase (BF64.ofBitVec 0#64)=0
     have l:BF64.ofBitVec 0#64=0:=BF64.toBitVec_injective rfl
     rw[l]
     exact(CompPoly.Extension.Ext.ofBaseRingHom _).map_zero
    rw[m,map_zero,sub_zero]
   rw[q]
   refine⟨fun n p=> ?_,by simp⟩
   rw[coeff_X] at p
   split_ifs at p with h
   ·exact⟨0,by omega⟩
   ·exact absurd rfl p
 | succ k ih=>
   obtain⟨bbd,hc1⟩:=ih (by omega)
   set j:Fld:=BinaryIRSProfile.domain ⟨2^k,
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega:k<21)) le_rfl⟩
   have a:=hTf k c
   change aM4 (k+1) c=
    aM4 k (by omega)*(aM4 k (by omega)).comp ((Polynomial.X:Fld[X])+C j) at a
   rw[l0P _ bbd j] at a
   have e:aM4 (k+1) c=
     (aM4 k (by omega))^2 +
      C ((aM4 k (by omega)).eval j)*aM4 k (by omega):=by
    rw[a];ring
   have b:(aM4 k (by omega)).eval j≠0:=by
    unfold aM4
    rw[eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw[eval_sub,eval_X,eval_C,sub_ne_zero]
    intro o
    have d:=BinaryIRSProfile.domain.injective o
    have g:=congrArg Fin.val d
    dsimp only at g
    have:=i.isLt
    omega
   refine⟨?_, ?_⟩
   ·rw[e]
    exact l0O (l0Q _ bbd) (l0N bbd _)
   ·rw[e,coeff_add,coeff_C_mul]
    have f:((aM4 k (by omega))^2).coeff 1=0:=by
     rw[sq,coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
     simp only[zero_add]
     rw[mul_comm ((aM4 k (by omega)).coeff 1)]
     exact CharTwo.add_self_eq_zero _
    rw[f,zero_add]
    exact mul_ne_zero b hc1
private lemma l0R(P:Fld[X])(c:aSD P)(d:P.coeff 1≠0):
  ∃ c0 c1:Fld,c0≠0 /\
   ∀ n,(P-C c0*(Polynomial.X:Fld[X])-C c1*(Polynomial.X:Fld[X])^2).coeff n≠0->4∣n:=by
 refine⟨P.coeff 1,P.coeff 2,d,fun n e=> ?_⟩
 have f:n≠1:=by
  intro h;subst h
  apply e
  have a:(1:ℕ)≠2:=by omega
  simp only[coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow, ↓reduceIte,a,
   mul_one,mul_zero,sub_self]
 have g:n≠2:=by
  intro h;subst h
  apply e
  have a:(1:ℕ)≠2:=by omega
  simp only[coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow, ↓reduceIte,a,
   mul_one,mul_zero,sub_zero,sub_self]
 have m:P.coeff n≠0:=by
  intro l
  apply e
  simp only[coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow,Ne.symm f,g,l,
   ↓reduceIte,mul_zero,sub_zero]
 obtain⟨j,rfl⟩:=c n m
 have o:2<=j:=by
  by_contra k
  have b:j=0\/j=1:=by omega
  rcases b with rfl | rfl
  ·exact f rfl
  ·exact g rfl
 refine⟨2^(j-2), ?_⟩
 rw[show (4:ℕ)=2^2 from rfl,<- pow_add,Nat.add_sub_of_le o]
lemma ifI:
  ∃ c0 c1:Fld,c0≠0 /\
   ∀ n,(jF-C c0*(Polynomial.X:Fld[X])-C c1*(Polynomial.X:Fld[X])^2).coeff n≠0->4∣n:=by
 have⟨bbd,hc1⟩:=uzT 21 le_rfl
 rw[upX] at bbd hc1
 exact l0R jF bbd hc1
