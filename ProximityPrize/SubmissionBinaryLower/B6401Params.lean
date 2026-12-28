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
lemma b_ {a b:ℕ} (ha:a<2^21) (hb:b<2^21):
  BinaryIRSProfile.baseDomain ⟨a ^^^ b,Nat.xor_lt_two_pow ha hb⟩ =
   BinaryIRSProfile.baseDomain ⟨a,ha⟩+BinaryIRSProfile.baseDomain ⟨b,hb⟩:=by
 apply BF64.toBitVec_injective
 change BitVec.ofNat 64 (a ^^^ b)=BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b
 apply BitVec.eq_of_toNat_eq
 have ab:a<2^64:=lt_trans ha (by norm_num)
 have a9:b<2^64:=lt_trans hb (by norm_num)
 have a8:a ^^^ b<2^64:=lt_trans (Nat.xor_lt_two_pow ha hb) (by norm_num)
 simp only[BitVec.toNat_ofNat,BitVec.toNat_xor,
  Nat.mod_eq_of_lt ab,Nat.mod_eq_of_lt a9,Nat.mod_eq_of_lt a8]
lemma domain_xor {a b:ℕ} (ha:a<2^21) (hb:b<2^21):
  BinaryIRSProfile.domain ⟨a ^^^ b,Nat.xor_lt_two_pow ha hb⟩ =
   BinaryIRSProfile.domain ⟨a,ha⟩+BinaryIRSProfile.domain ⟨b,hb⟩:=by
 change CompPoly.Extension.Ext.ofBase (BinaryIRSProfile.baseDomain ⟨a ^^^ b,_⟩) =
  CompPoly.Extension.Ext.ofBase (BinaryIRSProfile.baseDomain ⟨a,ha⟩) +
   CompPoly.Extension.Ext.ofBase (BinaryIRSProfile.baseDomain ⟨b,hb⟩)
 rw[b_ ha hb]
 exact (CompPoly.Extension.Ext.ofBaseRingHom _).map_add _ _
noncomputable def YSm (k:ℕ) (hk:k<=21):Fld[X]:=
 ∏ i:Fin (2^k),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
  lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩))
noncomputable def Ndom:Fld[X]:=
 ∏ i:Idx,((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain i))
lemma upX:YSm 21 le_rfl=Ndom:=by
 unfold YSm Ndom
 apply Finset.prod_congr rfl
 intro i _
 rfl
lemma YSv (k:ℕ) (hk:k+1<=21):
  let vk:Fld:=BinaryIRSProfile.domain ⟨2^k,
   lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega:k<21)) le_rfl⟩
  YSm (k+1) hk =
   YSm k (by omega)*(YSm k (by omega)).comp ((Polynomial.X:Fld[X])+C vk):=by
 intro vk
 have ai:k<=21:=by omega
 unfold YSm
 let f1:ℕ->Fld[X]:=fun m=>
  if hm:m<2^(k+1) then
   (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨m,lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hk)⟩)
  else 1
 let f0:ℕ->Fld[X]:=fun m=>
  if hm:m<2^k then
   (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨m,lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) ai)⟩)
  else 1
 have hL:(∏ i:Fin (2^(k+1)),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
   lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩))) =
   ∏ m∈Finset.range (2^(k+1)),f1 m:=by
  rw[← Fin.prod_univ_eq_prod_range f1]
  apply Finset.prod_congr rfl;intro i _;simp[f1,i.isLt]
 have hR:(∏ i:Fin (2^k),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
   lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) ai)⟩))) =
   ∏ m∈Finset.range (2^k),f0 m:=by
  rw[← Fin.prod_univ_eq_prod_range f0]
  apply Finset.prod_congr rfl;intro i _;simp[f0,i.isLt]
 rw[hL,hR,pow_succ,mul_two,Finset.prod_range_add]
 congr 1
 ·apply Finset.prod_congr rfl
  intro m hm
  have hm':m<2^k:=Finset.mem_range.mp hm
  have ab:m<2^(k+1):=lt_of_lt_of_le hm' (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp[f1,f0,hm',ab]
 ·rw[Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro m hm
  have hm':m<2^k:=Finset.mem_range.mp hm
  have ab:2^k+m<2^(k+1):=by rw[pow_succ];omega
  have aj:2^k+m=2^k ^^^ m:=by
   have ao:2^k+m=2^k ||| m:=by
    simpa using Nat.two_pow_add_eq_or_of_lt hm' 1
   rw[ao]
   apply Nat.eq_of_testBit_eq
   intro b
   rw[Nat.testBit_or,Nat.testBit_xor]
   have hdisj:(Nat.testBit (2^k) b && Nat.testBit m b)=false:=by
    rw[Nat.testBit_two_pow]
    by_cases hbk:k=b
    ·subst hbk
     simp[Nat.testBit_lt_two_pow hm']
    ·simp[hbk]
   cases h1:Nat.testBit (2^k) b<;>cases h2:Nat.testBit m b<;>simp_all
  have a8:2^k<2^21:=Nat.pow_lt_pow_right (by norm_num) (by omega)
  have a9:m<2^21:=lt_trans hm' a8
  have ak:BinaryIRSProfile.domain ⟨2^k+m,
    lt_of_lt_of_le ab (Nat.pow_le_pow_right (by norm_num) hk)⟩ =
    vk+BinaryIRSProfile.domain ⟨m,a9⟩:=by
   have am:(⟨2^k+m,lt_of_lt_of_le ab (Nat.pow_le_pow_right (by norm_num) hk)⟩:Idx) =
     ⟨2^k ^^^ m,Nat.xor_lt_two_pow a8 a9⟩:=Fin.ext aj
   rw[am,domain_xor a8 a9]
  simp only[f1,f0,hm',ab,↓reduceDIte,ak,sub_comp,X_comp,C_comp,map_add]
  have hneg: ∀ x:Fld[X],-x=x:=CharTwo.neg_eq
  simp only[sub_eq_add_neg,hneg]
  ring
def YSi (p:Fld[X]):Prop:=
 ∀ n,p.coeff n≠0-> ∃ j:ℕ,n=2^j
lemma cI (p:Fld[X]) (hp:YSi p) (a:Fld):
  p.comp ((Polynomial.X:Fld[X])+C a)=p+C (p.eval a):=by
 have:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
 have hlin: ∀ n,n∈p.support->(C (p.coeff n)*(Polynomial.X:Fld[X])^n).comp ((Polynomial.X:Fld[X])+C a) =
   C (p.coeff n)*(Polynomial.X:Fld[X])^n+C (p.coeff n*a^n):=by
  intro n hn
  obtain ⟨j,rfl⟩:=hp n (mem_support_iff.mp hn)
  simp only[mul_comp,C_comp,pow_comp,X_comp,map_mul]
  rw[add_pow_char_pow (R:=Fld[X]) (Polynomial.X:Fld[X]) (C a) 2 j,← C_pow,mul_add]
 calc
  p.comp ((Polynomial.X:Fld[X])+C a)
   = (∑ n∈p.support,C (p.coeff n)*(Polynomial.X:Fld[X])^n).comp ((Polynomial.X:Fld[X])+C a):=by
    conv_lhs=> rw[as_sum_support_C_mul_X_pow p]
  _ = ∑ n∈p.support,(C (p.coeff n)*(Polynomial.X:Fld[X])^n).comp ((Polynomial.X:Fld[X])+C a):=
    Polynomial.sum_comp _ _ _
  _ = ∑ n∈p.support,(C (p.coeff n)*(Polynomial.X:Fld[X])^n+C (p.coeff n*a^n)):=
    Finset.sum_congr rfl hlin
  _=(∑ n∈p.support,C (p.coeff n)*(Polynomial.X:Fld[X])^n) + ∑ n∈p.support,C (p.coeff n*a^n):=
    Finset.sum_add_distrib
  _=p+C (p.eval a):=by
    rw[← as_sum_support_C_mul_X_pow,← map_sum,Polynomial.eval_eq_sum]
    rfl
lemma cJ (p:Fld[X]) (hp:YSi p):YSi (p^2):=by
 intro n hn
 have ab: ∀ s:Finset ℕ,∀ f:ℕ->Fld[X],
   (∑ k∈s,f k)^2 = ∑ k∈s,(f k)^2:=fun s f=> by
  have h:=map_sum (frobenius Fld[X] 2) f s
  simp only[frobenius_def] at h
  exact h
 have hsq:p^2 = ∑ k∈p.support,C (p.coeff k^2)*(Polynomial.X:Fld[X])^(2*k):=by
  conv_lhs=> rw[as_sum_support_C_mul_X_pow p]
  rw[ab]
  apply Finset.sum_congr rfl
  intro k _
  rw[mul_pow,← C_pow,← pow_mul,mul_comm k 2]
 have a8: ∀ (s:Finset ℕ) (f:ℕ->Fld[X]) (m:ℕ),
   (∑ k∈s,f k).coeff m = ∑ k∈s,(f k).coeff m:=fun s f m=> by
  simp
 rw[hsq,a8] at hn
 obtain ⟨k,hk,a9⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 obtain ⟨j,rfl⟩:=hp k (mem_support_iff.mp hk)
 rw[coeff_C_mul_X_pow] at a9
 split_ifs at a9 with h
 ·exact ⟨j+1,by rw[h,pow_succ']⟩
 ·exact absurd rfl a9
lemma cK {p q:Fld[X]} (hp:YSi p) (hq:YSi q):
  YSi (p+q):=by
 intro n hn
 rw[coeff_add] at hn
 by_cases h1:p.coeff n=0
 ·rw[h1,zero_add] at hn;exact hq n hn
 ·exact hp n h1
lemma cL {p:Fld[X]} (hp:YSi p) (c:Fld):
  YSi (C c*p):=by
 intro n hn
 rw[Polynomial.coeff_C_mul] at hn
 exact hp n (right_ne_zero_of_mul hn)
theorem uzT (k:ℕ) (hk:k<=21):
  YSi (YSm k hk)/\(YSm k hk).coeff 1≠0:=by
 induction k with
 | zero=>
   have h0:YSm 0 hk=(Polynomial.X:Fld[X]):=by
    unfold YSm
    have h1:(∏ i:Fin (2^0),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
      lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩))) =
      (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨0,by norm_num⟩):=by
     change (∏ i:Fin 1,((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
      lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩)))=_
     rw[Fin.prod_univ_one]
     rfl
    rw[h1]
    have al:BinaryIRSProfile.domain ⟨0,by norm_num⟩=0:=by
     change CompPoly.Extension.Ext.ofBase (BF64.ofBitVec 0#64)=0
     have aj:BF64.ofBitVec 0#64=0:=BF64.toBitVec_injective rfl
     rw[aj]
     exact (CompPoly.Extension.Ext.ofBaseRingHom _).map_zero
    rw[al,map_zero,sub_zero]
   rw[h0]
   refine ⟨fun n hn=> ?_,by simp⟩
   rw[coeff_X] at hn
   split_ifs at hn with h
   ·exact ⟨0,by omega⟩
   ·exact absurd rfl hn
 | succ k ih=>
   obtain ⟨hlin,ak⟩:=ih (by omega)
   set vk:Fld:=BinaryIRSProfile.domain ⟨2^k,
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega:k<21)) le_rfl⟩
   have a8:=YSv k hk
   change YSm (k+1) hk =
    YSm k (by omega)*(YSm k (by omega)).comp ((Polynomial.X:Fld[X])+C vk) at a8
   rw[cI _ hlin vk] at a8
   have hsq:YSm (k+1) hk =
     (YSm k (by omega))^2 +
      C ((YSm k (by omega)).eval vk)*YSm k (by omega):=by
    rw[a8];ring
   have a9:(YSm k (by omega)).eval vk≠0:=by
    unfold YSm
    rw[eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw[eval_sub,eval_X,eval_C,sub_ne_zero]
    intro heq
    have ab:=BinaryIRSProfile.domain.injective heq
    have hval:=congrArg Fin.val ab
    dsimp only at hval
    have:=i.isLt
    omega
   refine ⟨?_,?_⟩
   ·rw[hsq]
    exact cK (cJ _ hlin) (cL hlin _)
   ·rw[hsq,coeff_add,coeff_C_mul]
    have ai:((YSm k (by omega))^2).coeff 1=0:=by
     rw[sq,coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
     simp only[zero_add]
     rw[mul_comm ((YSm k (by omega)).coeff 1)]
     exact CharTwo.add_self_eq_zero _
    rw[ai,zero_add]
    exact mul_ne_zero a9 ak
private lemma a7 (P:Fld[X]) (hlin:YSi P) (ab:P.coeff 1≠0):
  ∃ c0 c1:Fld,c0≠0/\
   ∀ n,(P-C c0*(Polynomial.X:Fld[X])-C c1*(Polynomial.X:Fld[X])^2).coeff n≠0->4∣n:=by
 refine ⟨P.coeff 1,P.coeff 2,ab,fun n hn=> ?_⟩
 have h1:n≠1:=by
  intro h;subst h
  apply hn
  have a8:(1:ℕ)≠2:=by omega
  simp only[coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow,↓reduceIte,a8,
   mul_one,mul_zero,sub_self]
 have h2:n≠2:=by
  intro h;subst h
  apply hn
  have a8:(1:ℕ)≠2:=by omega
  simp only[coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow,↓reduceIte,a8,
   mul_one,mul_zero,sub_zero,sub_self]
 have hN:P.coeff n≠0:=by
  intro h0
  apply hn
  simp only[coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow,Ne.symm h1,h2,h0,
   ↓reduceIte,mul_zero,sub_zero]
 obtain ⟨j,rfl⟩:=hlin n hN
 have hj:2<=j:=by
  by_contra hjlt
  have a9:j=0\/j=1:=by omega
  rcases a9 with rfl|rfl
  ·exact h1 rfl
  ·exact h2 rfl
 refine ⟨2^(j-2),?_⟩
 rw[show (4:ℕ)=2^2 from rfl,← pow_add,Nat.add_sub_of_le hj]
theorem YSo:
  ∃ c0 c1:Fld,c0≠0/\
   ∀ n,(Ndom-C c0*(Polynomial.X:Fld[X])-C c1*(Polynomial.X:Fld[X])^2).coeff n≠0->4∣n:=by
 have ⟨hlin,hc1⟩:=uzT 21 le_rfl
 rw[upX] at hlin hc1
 exact a7 Ndom hlin hc1
