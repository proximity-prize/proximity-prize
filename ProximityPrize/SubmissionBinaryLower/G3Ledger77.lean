import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLevels
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Positivity
import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLines
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ledger77
namespace Cash
open Polynomial
open scoped BigOperators Classical
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma uAPs (n:ℕ) (f:ℕ->F[X]) :
 (∑ ij∈Finset.antidiagonal n,f ij.1*f ij.2)=
  if n % 2=0 then (f (n/2)) ^ 2 else 0:=by
 classical
 let s:=Finset.antidiagonal n
 let swap:ℕ × ℕ->ℕ × ℕ:=fun ij => (ij.2,ij.1)
 have hswap_mem:∀ ij∈s,swap ij∈s:=by
  intro ij hij
  rw[Finset.mem_antidiagonal] at hij ⊢
  dsimp only[swap]
  omega
 have hswap_inv:∀ ij,swap (swap ij)=ij:=fun ⟨_,_⟩ => rfl
 let lo:=s.filter (fun ij => ij.1 < ij.2)
 let hi:=s.filter (fun ij => ij.2 < ij.1)
 let eqSet:=s.filter (fun ij => ij.1=ij.2)
 have hdisj1:Disjoint lo hi:=by
  rw[Finset.disjoint_left]
  intro ij h1 h2
  have a:=(Finset.mem_filter.mp h1).2
  have b:=(Finset.mem_filter.mp h2).2
  omega
 have hdisj2:Disjoint (lo ∪ hi) eqSet:=by
  rw[Finset.disjoint_left]
  intro ij h1 h2
  have e:=(Finset.mem_filter.mp h2).2
  rcases Finset.mem_union.mp h1 with h | h
  ·have a:=(Finset.mem_filter.mp h).2;omega
  ·have a:=(Finset.mem_filter.mp h).2;omega
 have hcov:(lo ∪ hi) ∪ eqSet=s:=by
  ext ij
  simp only[lo,hi,eqSet,Finset.mem_union,Finset.mem_filter]
  constructor
  ·rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩)<;>exact h
  ·intro h
   rcases lt_trichotomy ij.1 ij.2 with h1 | h2 | h3
   ·exact Or.inl (Or.inl ⟨h,h1⟩)
   ·exact Or.inr ⟨h,h2⟩
   ·exact Or.inl (Or.inr ⟨h,h3⟩)
 have hhi_eq:(∑ ij∈hi,f ij.1*f ij.2)=∑ ij∈lo,f ij.1*f ij.2:=by
  refine Finset.sum_bij (fun ij _ => swap ij) ?_ ?_ ?_ ?_
  ·intro ij hij
   have ⟨hm,hlt⟩:=Finset.mem_filter.mp hij
   exact Finset.mem_filter.mpr ⟨hswap_mem ij hm,hlt⟩
  ·intro a _ b _ hab
   have:=congrArg swap hab
   simpa [hswap_inv] using this
  ·intro ij hij
   have ⟨hm,hlt⟩:=Finset.mem_filter.mp hij
   exact ⟨swap ij,Finset.mem_filter.mpr ⟨hswap_mem ij hm,hlt⟩,hswap_inv ij⟩
  ·intro ij _
   dsimp only[swap]
   ring
 have hsum_split:(∑ ij∈s,f ij.1*f ij.2)=∑ ij∈eqSet,f ij.1*f ij.2:=by
  rw[<- hcov,Finset.sum_union hdisj2,Finset.sum_union hdisj1,hhi_eq,
   CharTwo.add_self_eq_zero,zero_add]
 rw[hsum_split]
 by_cases hev:n % 2=0
 ·rw[ite_eq_left hev]
  have heq_single:eqSet={(n/2,n/2)}:=by
   ext ⟨a,b⟩
   simp only[eqSet,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.mem_singleton,
    Prod.mk.injEq]
   constructor
   ·rintro ⟨h1,h2⟩;omega
   ·rintro ⟨rfl,rfl⟩;omega
  rw[heq_single,Finset.sum_singleton,sq]
 ·rw[ite_eq_right hev]
  have heq_empty:eqSet=∅:=by
   ext ⟨a,b⟩
   simp only[eqSet,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.notMem_empty,
    iff_false]
   rintro ⟨h1,h2⟩
   omega
  rw[heq_empty,Finset.sum_empty]
private theorem uw0 (k:ℕ) (p:F[X]) :
 hasseDeriv (2*k) (p ^ 2)=(hasseDeriv k p) ^ 2:=by
 rw[sq,hasseDeriv_mul]
 have h:=uAPs (2*k) (fun i => hasseDeriv i p)
 rw[h]
 have hev:(2*k) % 2=0:=by omega
 rw[ite_eq_left hev,Nat.mul_div_cancel_left k (by decide:0<2)]
private theorem uAFm (k:ℕ) (p:F[X]) :
 hasseDeriv (2*k+1) (p ^ 2)=0:=by
 rw[sq,hasseDeriv_mul]
 have h:=uAPs (2*k+1) (fun i => hasseDeriv i p)
 rw[h]
 have hodd:(2*k+1) % 2≠0:=by omega
 rw[ite_eq_right hodd]
private theorem uyv (m k:ℕ) (p:F[X]) :
 hasseDeriv (k*2 ^ m) (p ^ (2 ^ m))=(hasseDeriv k p) ^ (2 ^ m):=by
 induction m generalizing k with
 | zero => simp
 | succ m ih =>
  have hpow:2 ^ (m+1)=2*2 ^ m:=by ring
  have hpow':p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[<- pow_mul,mul_comm,hpow]
  have hidx:k*2 ^ (m+1)=2*(k*2 ^ m):=by ring
  rw[hpow',hidx,uw0,ih k,<- pow_mul,mul_comm (2 ^ m) 2,<- hpow]
private theorem unl (m n:ℕ) (h:¬ (2 ^ m∣n)) (p:F[X]) :
 hasseDeriv n (p ^ (2 ^ m))=0:=by
 induction m generalizing n with
 | zero => exact (h (one_dvd n)).elim
 | succ m ih =>
  have hpow':p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[<- pow_mul,Nat.pow_succ]
  rw[hpow']
  by_cases hev:n % 2=0
  ·obtain ⟨k,rfl⟩:∃ k,n=2*k:=⟨n/2,by omega⟩
   rw[uw0]
   have hnd:¬ (2 ^ m∣k):=by
    intro hd
    apply h
    obtain ⟨q,rfl⟩:=hd
    exact ⟨q,by ring⟩
   rw[ih k hnd,zero_pow (by decide)]
  ·obtain ⟨k,rfl⟩:∃ k,n=2*k+1:=⟨n/2,by omega⟩
   exact uAFm k _
omit [CharP F 2] in
private theorem uAGd (k:ℕ) (p:F[X]) :
 (hasseDeriv k p).natDegree<=p.natDegree-k:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[hasseDeriv_coeff]
 have hgt:p.natDegree<n+k:=by omega
 rw[coeff_eq_zero_of_natDegree_lt hgt,mul_zero]
omit [CharP F 2] in
private theorem natDegree_hasseDeriv_le (k:ℕ) (p:F[X]) :
 (hasseDeriv k p).natDegree<=p.natDegree:=
 (uAGd k p).trans (Nat.sub_le _ _)
private theorem uAhA (r m:ℕ) (hm:0 < m) :
 hasseDeriv m ((Polynomial.X:F[X]) ^ (2 ^ r))=if m=2 ^ r then 1 else 0:=by
 by_cases heq:m=2 ^ r
 ·subst heq
  rw[ite_eq_left rfl]
  have h1:=uyv r 1 (Polynomial.X:F[X])
  rw[one_mul,hasseDeriv_one,derivative_X,one_pow] at h1
  exact h1
 ·rw[ite_eq_right heq]
  by_cases hlt:m<2 ^ r
  ·apply unl r m _ (Polynomial.X:F[X])
   intro hd
   have hle:=Nat.le_of_dvd hm hd
   omega
  ·have hgt:((Polynomial.X:F[X]) ^ (2 ^ r)).natDegree < m:=by
    rw[natDegree_X_pow]
    omega
   exact hasseDeriv_eq_zero_of_lt_natDegree _ _ hgt
private theorem u7Q (M:F[X])
 (hlin:∀ n:ℕ,M.coeff n≠0->∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0 < m) :
 hasseDeriv m M=C (M.coeff m):=by
 conv_lhs => rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum]
 have hterm:∀ n∈M.support,
  hasseDeriv m (C (M.coeff n)*(Polynomial.X:F[X]) ^ n)=if m=n then C (M.coeff n) else 0:=by
  intro n hn
  obtain ⟨r,rfl⟩:=hlin n (mem_support_iff.mp hn)
  rw[<- smul_eq_C_mul,map_smul,uAhA r m hm]
  split_ifs with h
  ·rw[smul_eq_C_mul,mul_one]
  ·rw[smul_zero]
 rw[Finset.sum_congr rfl hterm]
 by_cases hmem:m∈M.support
 ·rw[Finset.sum_eq_single m]
  ·simp
  ·intro n _ hne;simp[Ne.symm hne]
  ·intro hm';exact (hm' hmem).elim
 ·rw[Finset.sum_eq_zero]
  ·rw[notMem_support_iff.mp hmem,map_zero]
  ·intro n hn
   have hne:m≠n:=fun h => hmem (h ▸ hn)
   simp[hne]
private theorem u2G (M:F[X])
 (hlin:∀ n:ℕ,M.coeff n≠0->∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0 < m) :
 (hasseDeriv m M).natDegree<=0:=by
 rw[u7Q M hlin m hm,natDegree_C]
private noncomputable def hasseD (i:ℕ) (J E:F[X]):F[X]:=
 E*hasseDeriv i J+J*hasseDeriv i E
private theorem uAAy (M J E source:F[X]) (m i:ℕ) :
 let ℓ:=2 ^ m
 J ^ ℓ=M*E ^ ℓ+source->
 (hasseD i J E) ^ ℓ=
  (E ^ ℓ*hasseDeriv (i*ℓ) source+(hasseDeriv i E) ^ ℓ*source) +
  E ^ ℓ*(∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ):=by
 intro ℓ hloc
 have hℓpos:0<ℓ:=by positivity
 have h1:hasseDeriv (i*ℓ) (J ^ ℓ)=
  hasseDeriv (i*ℓ) (M*E ^ ℓ)+hasseDeriv (i*ℓ) source:=by
  rw[hloc,map_add]
 rw[uyv m i J] at h1
 have hprod:hasseDeriv (i*ℓ) (M*E ^ ℓ)=
  ∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ:=by
  rw[hasseDeriv_mul]
  have hzero:∀ ij∈Finset.antidiagonal (i*ℓ),¬ (ℓ∣ij.2)->
   hasseDeriv ij.1 M*hasseDeriv ij.2 (E ^ ℓ)=0:=by
   intro ij _ hnd
   rw[unl m ij.2 hnd E,mul_zero]
  have hstep_dvd:∀ a b:ℕ,a+b=i*ℓ->ℓ∣b->∃ q,q<=i/\b=q*ℓ/\a=(i-q)*ℓ:=by
   intro a b hab hd
   obtain ⟨q,rfl⟩:=hd
   have hqle:q<=i:=by
    have hle:ℓ*q<=ℓ*i:=by rw[mul_comm ℓ i];omega
    exact Nat.le_of_mul_le_mul_left hle hℓpos
   refine ⟨q,hqle,mul_comm ℓ q,?_⟩
   rw[Nat.sub_mul]
   have:q*ℓ<=i*ℓ:=Nat.mul_le_mul_right ℓ hqle
   have hcomm:ℓ*q=q*ℓ:=mul_comm ℓ q
   omega
  rw[<- Finset.sum_filter_of_ne (p:=fun ij => ℓ∣ij.2)]
  ·refine Finset.sum_bij (fun ij _ => ij.1/ℓ) ?_ ?_ ?_ ?_
   ·intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij
    rw[Finset.mem_antidiagonal] at ha
    obtain ⟨q,hqle,_,ha1⟩:=hstep_dvd ij.1 ij.2 ha hd
    rw[Finset.mem_range,ha1,Nat.mul_div_cancel _ hℓpos]
    omega
   ·intro a ha b hb hab
    have ⟨haa,hda⟩:=Finset.mem_filter.mp ha
    have ⟨hbb,hdb⟩:=Finset.mem_filter.mp hb
    rw[Finset.mem_antidiagonal] at haa hbb
    obtain ⟨qa,hqale,ha2,ha1⟩:=hstep_dvd a.1 a.2 haa hda
    obtain ⟨qb,hqble,hb2,hb1⟩:=hstep_dvd b.1 b.2 hbb hdb
    rw[ha1,hb1,Nat.mul_div_cancel _ hℓpos,Nat.mul_div_cancel _ hℓpos] at hab
    have hqeq:qa=qb:=by omega
    exact Prod.ext (by rw[ha1,hb1,hqeq]) (by rw[ha2,hb2,hqeq])
   ·intro k hk
    rw[Finset.mem_range] at hk
    refine ⟨(k*ℓ,(i-k)*ℓ),?_,?_⟩
    ·rw[Finset.mem_filter,Finset.mem_antidiagonal]
     refine ⟨?_,⟨i-k,by ring⟩⟩
     rw[<- Nat.add_mul,Nat.add_sub_of_le (by omega)]
    ·exact Nat.mul_div_cancel k hℓpos
   ·intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij
    rw[Finset.mem_antidiagonal] at ha
    obtain ⟨q,hqle,h2eq,h1eq⟩:=hstep_dvd ij.1 ij.2 ha hd
    have hdiv:ij.1/ℓ=i-q:=by rw[h1eq,Nat.mul_div_cancel _ hℓpos]
    have hsub:i-(i-q)=q:=by omega
    rw[hdiv,hsub,<- h1eq,h2eq,uyv m q E]
  ·intro ij hij hne
   by_contra hnd
   exact hne (hzero ij hij hnd)
 have hsplit_sum :
  (∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ)=
   M*(hasseDeriv i E) ^ ℓ +
   ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ:=by
  rw[Finset.sum_range_succ']
  simp only[zero_mul,hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero,add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
  ·intro k hk;rw[Finset.mem_range] at hk;rw[Finset.mem_Icc];omega
  ·intro a _ b _ hab;omega
  ·intro k hk;rw[Finset.mem_Icc] at hk;exact ⟨k-1,Finset.mem_range.mpr (by omega),by omega⟩
  ·intro k _;rfl
 rw[hprod,hsplit_sum] at h1
 have hDpow:(hasseD i J E) ^ ℓ=
  E ^ ℓ*(hasseDeriv i J) ^ ℓ+(hasseDeriv i E) ^ ℓ*J ^ ℓ:=by
  unfold hasseD
  rw[add_pow_char_pow _ _ 2 m,mul_pow,mul_pow,mul_comm (J ^ ℓ)]
 rw[hDpow,h1,hloc]
 linear_combination
  CharTwo.two_eq_zero (R:=F[X])*(M*E ^ ℓ*(hasseDeriv i E) ^ ℓ)
private theorem twoDrops (M J E source:F[X]) (i:ℕ) (hi:2<=i)
 (hlin: ∀ n:ℕ,M.coeff n≠0->∃ r:ℕ,n=2^r)
 (hloc:J^(512)=M*E^(512)+source)
 (lower:1024+512*E.natDegree<=source.natDegree):
 512*(hasseD i J E).natDegree+1024<=512*E.natDegree+source.natDegree:=by
 let ℓ : ℕ:=512
 have hℓ : ℓ=512:=rfl
 have hid:=uAAy M J E source 9 i hloc
 change (hasseD i J E)^ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have hden:1024+ℓ*E.natDegree<=source.natDegree:=lower
 let b:=ℓ*E.natDegree+source.natDegree-1024
 have hdeg1:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree<=b:=by
  have ub:=uAGd (i*ℓ) source
  have step:1024<=i*ℓ:=by omega
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have hdeg2:((hasseDeriv i E)^ℓ*source).natDegree<=b:=by
  by_cases small:E.natDegree< i
  ·rw[hasseDeriv_eq_zero_of_lt_natDegree _ _ small,zero_pow (by decide),zero_mul,natDegree_zero]
   exact Nat.zero_le _
  have ub:=uAGd i E
  have step:=Nat.mul_le_mul_left ℓ (show (hasseDeriv i E).natDegree+2<=E.natDegree by omega)
  rw[Nat.mul_add] at step
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have hdeg_sum:
  (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree<=
   ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1<=k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by unfold ℓ;positivity)
  have hM0:=u2G M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    <=(hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _<=0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
    rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _<=ℓ*E.natDegree:=by
    rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3:
  (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree<=
   2*(ℓ*E.natDegree):=by
  calc
   _<=(E^ℓ).natDegree +
    (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
    natDegree_mul_le
   _<=ℓ*E.natDegree+ℓ*E.natDegree:=by
    rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E)^ℓ).natDegree<=b:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le hdeg1 hdeg2)
  exact max_le ha (hdeg3.trans (by unfold b;omega))
 have ans:ℓ*(hasseD i J E).natDegree+1024<=ℓ*E.natDegree+source.natDegree:=by
  unfold b at htot
  omega
 rw[hℓ] at ans
 exact ans
end CharTwoHasse
theorem derivativeEven {F:Type*} [Field F] [CharP F 2] (P:F[X]) :
 2 ∣ P.derivative.natDegree:=by
 by_cases h:P.derivative=0
 ·simp [h]
 by_contra hn
 let k:=P.derivative.natDegree
 have hk:2 ∣ k+1:=by unfold k;omega
 have hzero:((k:F)+1)=0:=by
  rw [<- Nat.cast_one (R:=F),<- Nat.cast_add]
  exact (CharP.cast_eq_zero_iff F 2 _).2 hk
 have hc:P.derivative.coeff k ≠ 0:=leadingCoeff_ne_zero.mpr h
 rw [coeff_derivative,hzero,mul_zero] at hc
 exact hc rfl
theorem firstEven {F:Type*} [Field F] [CharP F 2] (J e:F[X]) :
 2 ∣ (e*hasseDeriv 1 J+J*hasseDeriv 1 e).natDegree:=by
 rw [hasseDeriv_one,mul_comm e,<- derivative_mul]
 exact derivativeEven _
/-- This is exactly the degree used in the two maximality clauses of uCrW
    at H = 128. Both conclusions concern the *same* deduction. -/
def fee {K:Type*} [Field K] (J e:K[X]) (i:ℕ):ℤ:=
 512*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)
theorem reserve {K:Type*} [Field K] [CharP K 2]
 (M J e source:K[X]) (yy z a cash:ℤ)
 (linear : ∀ n:ℕ,M.coeff n ≠ 0->∃ r:ℕ,n=2^r)
 (loc:J^512=M*e^512+source)
 (degree:(source.natDegree:ℤ)=yy) (den:z=128*(e.natDegree:ℤ))
 (top:yy=max (4*z+256) (512*a))
 (caps : ∀ i,fee J e i ≤ 8*z+(yy-4*z)-256)
 (top72 : ∀ k:ℤ,k=1024\/k=2048\/k=4096->4*z+k ≤ yy->
  (∀ i,fee J e i ≤ 8*z+(yy-4*z-k))->k ≤ cash)
 (top73 : ∀ k:ℤ,k=512\/k=4096->4*z+k ≤ yy->
  (∀ i,fee J e i ≤ 8*z+(yy-4*z-k))->k ≤ cash) :
 (yy-4*z<=5632\/6656<=yy-4*z\/1024<=cash)/\
 (yy-4*z<=256\/512<=cash):=by
 constructor
 ·by_cases lo:yy-4*z<=5632
  ·exact .inl lo
  by_cases hi:6656<=yy-4*z
  ·exact .inr (.inl hi)
  have mid:yy-4*z=6144:=by omega
  refine .inr (.inr (top72 1024 (.inl rfl) (by omega) ?_))
  intro i
  rcases i with _|_|i
  ·have h:e*hasseDeriv 0 J+J*hasseDeriv 0 e=0:=by
    simp only [hasseDeriv_zero,LinearMap.id_apply,mul_comm J e]
    linear_combination (e*J)*CharTwo.two_eq_zero (R:=K[X])
   unfold fee
   rw [h,natDegree_zero]
   omega
  ·change fee J e 1<=_
   have b:=caps 1
   have u:=firstEven J e
   unfold fee at b ⊢
   omega
  ·change fee J e (i+2)<=_
   have lb:1024+512*e.natDegree<=source.natDegree:=by omega
   have step:=twoDrops M J e source (i+2) (by omega) linear loc lb
   unfold hasseD at step
   unfold fee
   omega
 ·by_cases lo:yy-4*z<=256
  ·exact .inl lo
  refine .inr (top73 512 (.inl rfl) (by omega) ?_)
  intro i
  have b:=caps i
  unfold fee at b ⊢
  omega
/-- The selected cash is the one for the mapped pair used by the terminal
    jet. The locator and degree equation are over the base field. -/
theorem mapped {K L:Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
 (f:K →+* L) (hf:Function.Injective f) (M J e D yy:K[X]) (γ : K) (w:ℕ) (cash:ℤ)
 (γn : γ ≠ 0) (yn:yy ≠ 0)
 (linear : ∀ n:ℕ,M.coeff n ≠ 0->∃ r:ℕ,n=2^r)
 (ed:D=e^128)
 (loc:M*D^4=(C γ)^4*yy+(J^128)^4)
 (deg:yy.natDegree=max (256+4*D.natDegree) (512*w))
 (caps : ∀ i,fee (J.map f) (e.map f) i ≤
  8*(D.natDegree:ℤ)+((yy.natDegree:ℤ)-4*D.natDegree-256))
 (top72 : ∀ k:ℤ,k=1024\/k=2048\/k=4096->4*(D.natDegree:ℤ)+k ≤ yy.natDegree->
  (∀ i,fee (J.map f) (e.map f) i ≤ 8*(D.natDegree:ℤ)+((yy.natDegree:ℤ)-4*D.natDegree-k))->k ≤ cash)
 (top73 : ∀ k:ℤ,k=512\/k=4096->4*(D.natDegree:ℤ)+k ≤ yy.natDegree->
  (∀ i,fee (J.map f) (e.map f) i ≤ 8*(D.natDegree:ℤ)+((yy.natDegree:ℤ)-4*D.natDegree-k))->k ≤ cash) :
 ((yy.natDegree:ℤ)-4*D.natDegree<=5632\/6656<=(yy.natDegree:ℤ)-4*D.natDegree\/1024<=cash)/\
 ((yy.natDegree:ℤ)-4*D.natDegree<=256\/512<=cash):=by
 let src:=(C γ)^4*yy
 have eq:J^512=M*e^512+src:=by
  rw [ed,<- pow_mul,<- pow_mul] at loc
  change M*e^512=src+J^512 at loc
  linear_combination -loc-src*CharTwo.two_eq_zero (R:=K[X])
 have sd:src.natDegree=yy.natDegree:=by
  unfold src
  rw [natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr γn)) yn,natDegree_pow,natDegree_C]
  omega
 refine reserve (M.map f) (J.map f) (e.map f) (src.map f) _ _ w cash ?_ ?_ ?_ ?_ ?_ ?_ top72 top73
 ·intro n hn
  apply linear
  intro z
  exact hn (by rw [coeff_map,z,map_zero])
 ·simpa only [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_add] using
   congrArg (fun p:K[X] => p.map f) eq
 ·rw [natDegree_map_eq_of_injective hf,sd]
 ·rw [ed,natDegree_pow,natDegree_map_eq_of_injective hf]
  push_cast
  rfl
 ·omega
 ·intro i
  have:=caps i
  omega
theorem packed {yy z cash:ℤ} {x15 x18:ℚ}
 (coords:x15-2*x18=(yy:ℚ)-4*z)
 (p:(yy-4*z<=5632\/6656<=yy-4*z\/1024<=cash)/\
  (yy-4*z<=256\/512<=cash)) :
 (-5632+x15-2*x18<=0\/6656-x15+2*x18<=0\/1024-(cash:ℚ)<=0)/\
 (-256+x15-2*x18<=0\/512-(cash:ℚ)<=0):=by
 have a:((yy:ℚ)-4*z<=5632\/6656<=(yy:ℚ)-4*z\/1024<=(cash:ℚ))/\
  ((yy:ℚ)-4*z<=256\/512<=(cash:ℚ)):=by exact_mod_cast p
 rw [<- coords] at a
 constructor
 ·rcases a.1 with h|h|h
  ·left;linear_combination h
  ·right;left;linear_combination h
  ·right;right;linear_combination h
 ·rcases a.2 with h|h
  ·left;linear_combination h
  ·right;linear_combination h
end Cash
theorem shiftedFsc (p s q r u:ℤ) :
 (100*(100000*q-u)-p*u+s)*(100*(100000*r-u)-p*u+s)=
 10000*((100000*q-u)*(100000*r-u))+p*(200+p)*u^2-100*p*100000*u*(q+r) -
 (2*(100+p)*s*u-s^2-100*s*100000*(q+r)):=by ring
theorem clipRaw (raw affine:ℚ) (bad:raw+max 0 affine<=0) :
 raw<=0/\raw+affine<=0:=by
 constructor
 ·exact (le_add_of_nonneg_right (le_max_left (0:ℚ) affine)).trans bad
 ·exact (add_le_add_right (le_max_right (0:ℚ) affine) raw).trans bad
theorem shiftGram (p s q r u:ℤ) :
 ((100+p)*(100000*q-u)+s)*((100+p)*(100000*r-u)+s)=
 (100+p)^2*((100000*q-u)*(100000*r-u)) -
 (2*(100+p)*s*u-s^2-(100+p)*s*100000*(q+r)):=by ring
theorem movedGram (p s q r u:ℤ) :
 (100*(100000*q-u)+s)*(100*(100000*r-u)+s)=
 10000*((100000*q-u)*(100000*r-u)) -
 (2*100*s*u-s^2-100*s*100000*(q+r)):=by ring
theorem thirdGain (p h q r:ℤ) (hq:q<=1) (hr:r<=1) (dh:h<=29500*p) :
 let s:=70500*p+h
 let t:=100000*p
 2*(100+p)*s*100000-s^2-100*s*100000*(q+r)+(29500*p-h)^2<=
 2*(100+p)*t*100000-t^2-100*t*100000*(q+r):=by
 dsimp only
 have he:0<=(29500*p-h)*(2-q-r):=mul_nonneg (by omega) (by omega)
 linear_combination 10000000*he
theorem diag (h q:ℤ) (hq:q=0\/q=1) :
 (100*(100000*q-70500)+h)^2=
 (7050000-h)^2-(4100000-2*h)*10000000*q:=by
 rcases hq with rfl | rfl <;> ring
theorem highSavings9 (p h n m v yy l j xx:ℤ)
 (pc:p<=9) (hc:h<=8000) (nn:0<=n) (mn:0<=m) (vn:0<=v)
 (ln:0<=l) (jn:0<=j) (hy:1477437 < yy)
 (hb:xx+(81000000000000-600000000000*p-20000000*h)*(yy-1476740+l+j)<=
  10000*(519*10000000000-6000000*(n+m+v))) :
  xx<=-100000000000000:=by
 have hh:(75440000000000:ℤ)*698<=
  (81000000000000-600000000000*p-20000000*h)*(yy-1476740+l+j):=
  mul_le_mul (by omega) (by omega) (by decide) (by omega)
 omega
theorem highSavings22 (p h n m v yy l j xx:ℤ)
 (pc:p<=22) (hc:h<=8000) (nn:0<=n) (mn:0<=m) (vn:0<=v)
 (ln:0<=l) (jn:0<=j) (hy:1477517 < yy)
 (hb:xx+(81000000000000-600000000000*p-20000000*h)*(yy-1476740+l+j)<=
  10000*(519*10000000000-6000000*(n+m+v))) :
  xx<=-100000000000000:=by
 have hh:(67640000000000:ℤ)*778<=
  (81000000000000-600000000000*p-20000000*h)*(yy-1476740+l+j):=
  mul_le_mul (by omega) (by omega) (by decide) (by omega)
 omega
section
variable {t n m v db dt du ix back j l g boost cut q h ds yy F E : ℚ}
variable (c : Cost t n m v db dt du ix back j l g boost cut q h ds yy F E 0)
include c
theorem g3V10h0b4505000a51862s8 :
 -34716523200+2420*back+2948*boost-758000*db-939280*dt-113520*du+1120000*g-806400*ix-495635*j-756000*l+111100*t+363305*n+124670*m-135795*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨10,705000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 100000000*bad+12100*c.spend+2200000000*c.earn+112000000000000*c.sDeg+14740000000000*c.qDeg+11110000000000*c.sl+294800000000*c.bt+600000000000*c.l0
theorem g3V10h8000b4505000a51862s8 :
 -867876548032+60500*back+73700*boost-18950000*db-23482000*dt-2838000*du+28000000*g-20160000*ix-12365859*j-18900000*l+2777500*t+9054441*n+3103550*m-3383059*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨10,713000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+12100*c.spend+2200000000*c.earn+112000000000000*c.sDeg+14740000000000*c.qDeg+11110000000000*c.sl+294800000000*c.bt+760000000000*c.l0
theorem g3V11h0b4505000a51862s8 :
 -1736244365200+123210*back+148074*boost-37679000*db-46807640*dt-5678760*du+55600000*g-40143200*ix-24489930*j-37530000*l+5555550*t+18043700*n+6134495*m-6790850*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨11,775500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+12321*c.spend+2220000000*c.earn+111200000000000*c.sDeg+14807400000000*c.qDeg+11111100000000*c.sl+296148000000*c.bt+660000000000*c.l0
theorem g3V11h8000b4505000a51862s8 :
 -1736171301264+123210*back+148074*boost-37679000*db-46807640*dt-5678760*du+55600000*g-40143200*ix-24439658*j-37530000*l+5555550*t+17987332*n+6107855*m-6767218*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨11,783500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+12321*c.spend+2220000000*c.earn+111200000000000*c.sDeg+14807400000000*c.qDeg+11111100000000*c.sl+296148000000*c.bt+820000000000*c.l0
theorem g3V12h0b4505000a51862s8 :
 -868226426400+62720*back+74368*boost-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12098135*j-18630000*l+2777600*t+8960525*n+3016340*m-3395075*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨12,846000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+12544*c.spend+2240000000*c.earn+110400000000000*c.sDeg+14873600000000*c.qDeg+11110400000000*c.sl+297472000000*c.bt+720000000000*c.l0
theorem g3V12h8000b4505000a51862s8 :
 -868189894432+62720*back+74368*boost-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12072879*j-18630000*l+2777600*t+8932341*n+3002900*m-3383259*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨12,854000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+12544*c.spend+2240000000*c.earn+110400000000000*c.sDeg+14873600000000*c.qDeg+11110400000000*c.sl+297472000000*c.bt+880000000000*c.l0
theorem g3V13h0b4505000a51862s8 :
 -1736451622800+127690*back+149386*boost-37231000*db-46487960*dt-5681640*du+54800000*g-39784800*ix-23900770*j-36990000*l+5553950*t+17797300*n+5928055*m-6787650*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨13,916500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+12769*c.spend+2260000000*c.earn+109600000000000*c.sDeg+14938600000000*c.qDeg+11107900000000*c.sl+298772000000*c.bt+780000000000*c.l0
theorem g3V13h8000b4505000a51862s8 :
 -1736378558864+127690*back+149386*boost-37231000*db-46487960*dt-5681640*du+54800000*g-39784800*ix-23850018*j-36990000*l+5553950*t+17740932*n+5900935*m-6764018*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨13,924500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+12769*c.spend+2260000000*c.earn+109600000000000*c.sDeg+14938600000000*c.qDeg+11107900000000*c.sl+298772000000*c.bt+940000000000*c.l0
theorem g3V14h0b4505000a51862s8 :
 -868120337600+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11801715*j-18360000*l+2775900*t+8836225*n+2910310*m-3391675*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨14,987000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+12996*c.spend+2280000000*c.earn+108800000000000*c.sDeg+15002400000000*c.qDeg+11103600000000*c.sl+300048000000*c.bt+840000000000*c.l0
theorem g3V14h8000b4505000a51862s8 :
 -868083805632+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11776219*j-18360000*l+2775900*t+8808041*n+2896630*m-3379859*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨14,995000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+12996*c.spend+2280000000*c.earn+108800000000000*c.sDeg+15002400000000*c.qDeg+11103600000000*c.sl+300048000000*c.bt+1000000000000*c.l0
theorem g3V14h8000b4512000a51835s8 :
 -868090555632+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11776219*j-18360000*l+2775900*t+8808041*n+2896630*m-3379859*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51835 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨14,995000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+12996*c.spend+2280000000*c.earn+108800000000000*c.sDeg+15002400000000*c.qDeg+11103600000000*c.sl+300048000000*c.bt+1000000000000*c.l0
theorem g3V15h0b4505000a51862s8 :
 -69432800400+5290*back+6026*boost-1471000*db-1846360*dt-227240*du+2160000*g-1576800*ix-932170*j-1458000*l+221950*t+701860*n+228415*m-271090*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨15,1057500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 50000000*bad+13225*c.spend+2300000000*c.earn+108000000000000*c.sDeg+15065000000000*c.qDeg+11097500000000*c.sl+301300000000*c.bt+900000000000*c.l0
theorem g3V15h8000b4505000a51862s8 :
 -1735746946064+132250*back+150650*boost-36775000*db-46159000*dt-5681000*du+54000000*g-39420000*ix-23253018*j-36450000*l+5548750*t+17490132*n+5682775*m-6753618*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨15,1065500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+13225*c.spend+2300000000*c.earn+108000000000000*c.sDeg+15065000000000*c.qDeg+11097500000000*c.sl+301300000000*c.bt+1060000000000*c.l0
theorem g3V16h0b4505000a51862s8 :
 -867594813600+67280*back+75632*boost-18272000*db-22995520*dt-2839680*du+26800000*g-19617600*ix-11501615*j-18090000*l+2772400*t+8709725*n+2798660*m-3384675*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨16,1128000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+13456*c.spend+2320000000*c.earn+107200000000000*c.sDeg+15126400000000*c.qDeg+11089600000000*c.sl+302528000000*c.bt+960000000000*c.l0
theorem g3V16h8000b4505000a51862s8 :
 -867558281632+67280*back+75632*boost-18272000*db-22995520*dt-2839680*du+26800000*g-19617600*ix-11475879*j-18090000*l+2772400*t+8681541*n+2784740*m-3372859*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨16,1136000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+13456*c.spend+2320000000*c.earn+107200000000000*c.sDeg+15126400000000*c.qDeg+11089600000000*c.sl+302528000000*c.bt+1120000000000*c.l0
theorem g3V17h0b4505000a51862s8 :
 -1734349526800+136890*back+151866*boost-36311000*db-45820760*dt-5676840*du+53200000*g-39048800*ix-22700370*j-35910000*l+5539950*t+17291300*n+5481455*m-6759650*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨17,1198500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+13689*c.spend+2340000000*c.earn+106400000000000*c.sDeg+15186600000000*c.qDeg+11079900000000*c.sl+303732000000*c.bt+1020000000000*c.l0
theorem g3V17h8000b4505000a51862s8 :
 -1734276462864+136890*back+151866*boost-36311000*db-45820760*dt-5676840*du+53200000*g-39048800*ix-22648658*j-35910000*l+5539950*t+17234932*n+5453375*m-6736018*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨17,1206500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+13689*c.spend+2340000000*c.earn+106400000000000*c.sDeg+15186600000000*c.qDeg+11079900000000*c.sl+303732000000*c.bt+1180000000000*c.l0
theorem g3V17h8000b4512000a51835s8 :
 -1734289962864+136890*back+151866*boost-36311000*db-45820760*dt-5676840*du+53200000*g-39048800*ix-22648658*j-35910000*l+5539950*t+17234932*n+5453375*m-6736018*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51835 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨17,1206500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+13689*c.spend+2340000000*c.earn+106400000000000*c.sDeg+15186600000000*c.qDeg+11079900000000*c.sl+303732000000*c.bt+1180000000000*c.l0
theorem g3V18h0b4505000a51862s8 :
 -866649854400+69620*back+76228*boost-18038000*db-22824080*dt-2836720*du+26400000*g-19430400*ix-11197835*j-17820000*l+2767100*t+8581025*n+2681390*m-3374075*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨18,1269000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+13924*c.spend+2360000000*c.earn+105600000000000*c.sDeg+15245600000000*c.qDeg+11068400000000*c.sl+304912000000*c.bt+1080000000000*c.l0
theorem g3V18h8000b4505000a51862s8 :
 -866613322432+69620*back+76228*boost-18038000*db-22824080*dt-2836720*du+26400000*g-19430400*ix-11171859*j-17820000*l+2767100*t+8552841*n+2667230*m-3362259*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨18,1277000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+13924*c.spend+2360000000*c.earn+105600000000000*c.sDeg+15245600000000*c.qDeg+11068400000000*c.sl+304912000000*c.bt+1240000000000*c.l0
theorem g3V19h0b4505000a51862s8 :
 -1732040173200+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22089130*j-35370000*l+5527550*t+17031700*n+5241295*m-6734850*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨19,1339500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+14161*c.spend+2380000000*c.earn+104800000000000*c.sDeg+15303400000000*c.qDeg+11055100000000*c.sl+306068000000*c.bt+1140000000000*c.l0
theorem g3V19h8000b4505000a51862s8 :
 -1731967109264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨19,1347500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+14161*c.spend+2380000000*c.earn+104800000000000*c.sDeg+15303400000000*c.qDeg+11055100000000*c.sl+306068000000*c.bt+1300000000000*c.l0
theorem g3V19h8000b4512000a51835s8 :
 -1731980609264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51835 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨19,1347500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+14161*c.spend+2380000000*c.earn+104800000000000*c.sDeg+15303400000000*c.qDeg+11055100000000*c.sl+306068000000*c.bt+1300000000000*c.l0
theorem g3V20h0b4505000a51862s8 :
 -34611418400+2880*back+3072*boost-712000*db-905920*dt-113280*du+1040000*g-769600*ix-435615*j-702000*l+110400*t+338005*n+102340*m-134395*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨20,1410000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 100000000*bad+14400*c.spend+2400000000*c.earn+104000000000000*c.sDeg+15360000000000*c.qDeg+11040000000000*c.sl+307200000000*c.bt+1200000000000*c.l0
theorem g3V20h8000b4505000a51862s8 :
 -865248928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨20,1418000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+14400*c.spend+2400000000*c.earn+104000000000000*c.sDeg+15360000000000*c.qDeg+11040000000000*c.sl+307200000000*c.bt+1360000000000*c.l0
theorem g3V20h8000b4512000a51835s8 :
 -865255678032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51835 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨20,1418000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+14400*c.spend+2400000000*c.earn+104000000000000*c.sDeg+15360000000000*c.qDeg+11040000000000*c.sl+307200000000*c.bt+1360000000000*c.l0
theorem g3V21h0b4505000a51862s8 :
 -1728891949200+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21470530*j-34830000*l+5511550*t+16767700*n+4989895*m-6702850*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨21,1480500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+14641*c.spend+2420000000*c.earn+103200000000000*c.sDeg+15415400000000*c.qDeg+11023100000000*c.sl+308308000000*c.bt+1260000000000*c.l0
theorem g3V21h8000b4505000a51862s8 :
 -1728818885264+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21417858*j-34830000*l+5511550*t+16711332*n+4960855*m-6679218*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨21,1488500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+14641*c.spend+2420000000*c.earn+103200000000000*c.sDeg+15415400000000*c.qDeg+11023100000000*c.sl+308308000000*c.bt+1420000000000*c.l0
theorem g3V21h8000b4512000a51835s8 :
 -1728832385264+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21417858*j-34830000*l+5511550*t+16711332*n+4960855*m-6679218*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51835 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨21,1488500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+14641*c.spend+2420000000*c.earn+103200000000000*c.sDeg+15415400000000*c.qDeg+11023100000000*c.sl+308308000000*c.bt+1420000000000*c.l0
theorem g3V22h0b4505000a51862s8 :
 -863501630400+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10579235*j-17280000*l+2751100*t+8317025*n+2429990*m-3342075*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨22,1551000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+14884*c.spend+2440000000*c.earn+102400000000000*c.sDeg+15469600000000*c.qDeg+11004400000000*c.sl+309392000000*c.bt+1320000000000*c.l0
theorem g3V22h8000b4505000a51862s8 :
 -863465098432+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10552779*j-17280000*l+2751100*t+8288841*n+2415350*m-3330259*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨22,1559000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+14884*c.spend+2440000000*c.earn+102400000000000*c.sDeg+15469600000000*c.qDeg+11004400000000*c.sl+309392000000*c.bt+1480000000000*c.l0
theorem g3V22h8000b4512000a51835s8 :
 -863471848432+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10552779*j-17280000*l+2751100*t+8288841*n+2415350*m-3330259*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51835 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨22,1559000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+14884*c.spend+2440000000*c.earn+102400000000000*c.sDeg+15469600000000*c.qDeg+11004400000000*c.sl+309392000000*c.bt+1480000000000*c.l0
theorem g3V7h0b4505000a51862s8 :
 -1733313238800+114490*back+145306*boost-38551000*db-47419160*dt-5662440*du+57200000*g-40840800*ix-25646170*j-38610000*l+5547950*t+18523300*n+6513655*m-6775650*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨7,493500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+11449*c.spend+2140000000*c.earn+114400000000000*c.sDeg+14530600000000*c.qDeg+11095900000000*c.sl+290612000000*c.bt+420000000000*c.l0
theorem g3V7h8000b4505000a51862s8 :
 -1733240174864+114490*back+145306*boost-38551000*db-47419160*dt-5662440*du+57200000*g-40840800*ix-25596858*j-38610000*l+5547950*t+18466932*n+6487975*m-6752018*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨7,501500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+11449*c.spend+2140000000*c.earn+114400000000000*c.sDeg+14530600000000*c.qDeg+11095900000000*c.sl+290612000000*c.bt+580000000000*c.l0
theorem g3V8h0b4505000a51862s8 :
 -867180298400+58320*back+73008*boost-19168000*db-23634880*dt-2833920*du+28400000*g-20334400*ix-12679935*j-19170000*l+2775600*t+9202525*n+3211540*m-3391075*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨8,564000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+11664*c.spend+2160000000*c.earn+113600000000000*c.sDeg+14601600000000*c.qDeg+11102400000000*c.sl+292032000000*c.bt+480000000000*c.l0
theorem g3V8h8000b4505000a51862s8 :
 -867143766432+58320*back+73008*boost-19168000*db-23634880*dt-2833920*du+28400000*g-20334400*ix-12655159*j-19170000*l+2775600*t+9174341*n+3198580*m-3379259*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨8,572000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+11664*c.spend+2160000000*c.earn+113600000000000*c.sDeg+14601600000000*c.qDeg+11102400000000*c.sl+292032000000*c.bt+640000000000*c.l0
theorem g3V9h0b4505000a51862s8 :
 -1735198237200+118810*back+146714*boost-38119000*db-47118040*dt-5672360*du+56400000*g-40495200*ix-25071730*j-38070000*l+5553550*t+18285700*n+6329695*m-6786850*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨9,634500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+11881*c.spend+2180000000*c.earn+112800000000000*c.sDeg+14671400000000*c.qDeg+11107100000000*c.sl+293428000000*c.bt+540000000000*c.l0
theorem g3V9h8000b4505000a51862s8 :
 -1735125173264+118810*back+146714*boost-38119000*db-47118040*dt-5672360*du+56400000*g-40495200*ix-25021938*j-38070000*l+5553550*t+18229332*n+6303535*m-6763218*v<=0\/
 Under n m v db dt ix j l ds yy F E 40500 51862 62 1:=by
 refine rowOr fun bad => ?_
 refine ⟨9,642500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 2000000*bad+11881*c.spend+2180000000*c.earn+112800000000000*c.sDeg+14671400000000*c.qDeg+11107100000000*c.sl+293428000000*c.bt+700000000000*c.l0
end
section
variable {t n m v db dt du ix back j l g boost cut q h ds yy F E : ℚ} (c : Cost t n m v db dt du ix back j l g boost cut q h ds yy F E 0)
include c
theorem g5D53 :
 ((-1736378558864+127690*back+149386*boost-37231000*db-46487960*dt-5681640*du+54800000*g-39784800*ix-23850018*j-36990000*l+5553950*t+17740932*n+5900935*m-6764018*v<=0/\
  (-868083805632+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11776219*j-18360000*l+2775900*t+8808041*n+2896630*m-3379859*v<=0/\
  -1735746946064+132250*back+150650*boost-36775000*db-46159000*dt-5681000*du+54000000*g-39420000*ix-23253018*j-36450000*l+5548750*t+17490132*n+5682775*m-6753618*v<=0))\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51862 62 1):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (both (g3V13h8000b4505000a51862s8 c) (both (g3V14h8000b4505000a51862s8 c) (g3V15h8000b4505000a51862s8 c))) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D54 :
 (-868090555632+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11776219*j-18360000*l+2775900*t+8808041*n+2896630*m-3379859*v<=0\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=451200000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51835 62 1):=by
 by_cases wide:7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g3V14h8000b4512000a51835s8 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D55 :
 (-1734289962864+136890*back+151866*boost-36311000*db-45820760*dt-5676840*du+53200000*g-39048800*ix-22648658*j-35910000*l+5539950*t+17234932*n+5453375*m-6736018*v<=0\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=451200000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51835 62 1):=by
 by_cases wide:7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g3V17h8000b4512000a51835s8 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D56 :
 ((-1731967109264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0/\
  -865248928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0)\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51862 62 1):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (both (g3V19h8000b4505000a51862s8 c) (g3V20h8000b4505000a51862s8 c)) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D57 :
 ((-1731967109264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0/\
  (-865248928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0/\
  -1728818885264+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21417858*j-34830000*l+5511550*t+16711332*n+4960855*m-6679218*v<=0))\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51862 62 1):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (both (g3V19h8000b4505000a51862s8 c) (both (g3V20h8000b4505000a51862s8 c) (g3V21h8000b4505000a51862s8 c))) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D58 :
 ((-1731980609264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0/\
  -865255678032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0)\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=451200000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51835 62 1):=by
 by_cases wide:7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (both (g3V19h8000b4512000a51835s8 c) (g3V20h8000b4512000a51835s8 c)) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D59 :
 ((-1731980609264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0/\
  (-865255678032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0/\
  -1728832385264+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21417858*j-34830000*l+5511550*t+16711332*n+4960855*m-6679218*v<=0))\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=451200000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51835 62 1):=by
 by_cases wide:7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (both (g3V19h8000b4512000a51835s8 c) (both (g3V20h8000b4512000a51835s8 c) (g3V21h8000b4512000a51835s8 c))) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D60 :
 (-865248928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51862 62 1):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g3V20h8000b4505000a51862s8 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D61 :
 (-865255678032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=451200000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51835 62 1):=by
 by_cases wide:7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g3V20h8000b4512000a51835s8 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D62 :
 (-863465098432+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10552779*j-17280000*l+2751100*t+8288841*n+2415350*m-3330259*v<=0\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51862 62 1):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g3V22h8000b4505000a51862s8 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D63 :
 (-863471848432+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10552779*j-17280000*l+2751100*t+8288841*n+2415350*m-3330259*v<=0\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=451200000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51835 62 1):=by
 by_cases wide:7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g3V22h8000b4512000a51835s8 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D64 :
 ((((((-1733313238800+114490*back+145306*boost-38551000*db-47419160*dt-5662440*du+57200000*g-40840800*ix-25646170*j-38610000*l+5547950*t+18523300*n+6513655*m-6775650*v<=0/\
  -1733240174864+114490*back+145306*boost-38551000*db-47419160*dt-5662440*du+57200000*g-40840800*ix-25596858*j-38610000*l+5547950*t+18466932*n+6487975*m-6752018*v<=0)/\
  (-867180298400+58320*back+73008*boost-19168000*db-23634880*dt-2833920*du+28400000*g-20334400*ix-12679935*j-19170000*l+2775600*t+9202525*n+3211540*m-3391075*v<=0/\
  -867143766432+58320*back+73008*boost-19168000*db-23634880*dt-2833920*du+28400000*g-20334400*ix-12655159*j-19170000*l+2775600*t+9174341*n+3198580*m-3379259*v<=0))/\
  ((-1735198237200+118810*back+146714*boost-38119000*db-47118040*dt-5672360*du+56400000*g-40495200*ix-25071730*j-38070000*l+5553550*t+18285700*n+6329695*m-6786850*v<=0/\
  -1735125173264+118810*back+146714*boost-38119000*db-47118040*dt-5672360*du+56400000*g-40495200*ix-25021938*j-38070000*l+5553550*t+18229332*n+6303535*m-6763218*v<=0)/\
  (-34716523200+2420*back+2948*boost-758000*db-939280*dt-113520*du+1120000*g-806400*ix-495635*j-756000*l+111100*t+363305*n+124670*m-135795*v<=0/\
  -867876548032+60500*back+73700*boost-18950000*db-23482000*dt-2838000*du+28000000*g-20160000*ix-12365859*j-18900000*l+2777500*t+9054441*n+3103550*m-3383059*v<=0)))/\
  (((-1736244365200+123210*back+148074*boost-37679000*db-46807640*dt-5678760*du+55600000*g-40143200*ix-24489930*j-37530000*l+5555550*t+18043700*n+6134495*m-6790850*v<=0/\
  -1736171301264+123210*back+148074*boost-37679000*db-46807640*dt-5678760*du+55600000*g-40143200*ix-24439658*j-37530000*l+5555550*t+17987332*n+6107855*m-6767218*v<=0)/\
  (-868226426400+62720*back+74368*boost-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12098135*j-18630000*l+2777600*t+8960525*n+3016340*m-3395075*v<=0/\
  -868189894432+62720*back+74368*boost-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12072879*j-18630000*l+2777600*t+8932341*n+3002900*m-3383259*v<=0))/\
  ((-1736451622800+127690*back+149386*boost-37231000*db-46487960*dt-5681640*du+54800000*g-39784800*ix-23900770*j-36990000*l+5553950*t+17797300*n+5928055*m-6787650*v<=0/\
  -1736378558864+127690*back+149386*boost-37231000*db-46487960*dt-5681640*du+54800000*g-39784800*ix-23850018*j-36990000*l+5553950*t+17740932*n+5900935*m-6764018*v<=0)/\
  (-868120337600+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11801715*j-18360000*l+2775900*t+8836225*n+2910310*m-3391675*v<=0/\
  -868083805632+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11776219*j-18360000*l+2775900*t+8808041*n+2896630*m-3379859*v<=0))))/\
  ((((-69432800400+5290*back+6026*boost-1471000*db-1846360*dt-227240*du+2160000*g-1576800*ix-932170*j-1458000*l+221950*t+701860*n+228415*m-271090*v<=0/\
  -1735746946064+132250*back+150650*boost-36775000*db-46159000*dt-5681000*du+54000000*g-39420000*ix-23253018*j-36450000*l+5548750*t+17490132*n+5682775*m-6753618*v<=0)/\
  (-867594813600+67280*back+75632*boost-18272000*db-22995520*dt-2839680*du+26800000*g-19617600*ix-11501615*j-18090000*l+2772400*t+8709725*n+2798660*m-3384675*v<=0/\
  -867558281632+67280*back+75632*boost-18272000*db-22995520*dt-2839680*du+26800000*g-19617600*ix-11475879*j-18090000*l+2772400*t+8681541*n+2784740*m-3372859*v<=0))/\
  ((-1734349526800+136890*back+151866*boost-36311000*db-45820760*dt-5676840*du+53200000*g-39048800*ix-22700370*j-35910000*l+5539950*t+17291300*n+5481455*m-6759650*v<=0/\
  -1734276462864+136890*back+151866*boost-36311000*db-45820760*dt-5676840*du+53200000*g-39048800*ix-22648658*j-35910000*l+5539950*t+17234932*n+5453375*m-6736018*v<=0)/\
  (-866649854400+69620*back+76228*boost-18038000*db-22824080*dt-2836720*du+26400000*g-19430400*ix-11197835*j-17820000*l+2767100*t+8581025*n+2681390*m-3374075*v<=0/\
  -866613322432+69620*back+76228*boost-18038000*db-22824080*dt-2836720*du+26400000*g-19430400*ix-11171859*j-17820000*l+2767100*t+8552841*n+2667230*m-3362259*v<=0)))/\
  (((-1732040173200+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22089130*j-35370000*l+5527550*t+17031700*n+5241295*m-6734850*v<=0/\
  -1731967109264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0)/\
  (-34611418400+2880*back+3072*boost-712000*db-905920*dt-113280*du+1040000*g-769600*ix-435615*j-702000*l+110400*t+338005*n+102340*m-134395*v<=0/\
  -865248928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0))/\
  ((-1728891949200+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21470530*j-34830000*l+5511550*t+16767700*n+4989895*m-6702850*v<=0/\
  -1728818885264+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21417858*j-34830000*l+5511550*t+16711332*n+4960855*m-6679218*v<=0)/\
  (-863501630400+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10579235*j-17280000*l+2751100*t+8317025*n+2429990*m-3342075*v<=0/\
  -863465098432+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10552779*j-17280000*l+2751100*t+8288841*n+2415350*m-3330259*v<=0)))))\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 40500 51862 62 1):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (both (both (both (both (both (g3V7h0b4505000a51862s8 c) (g3V7h8000b4505000a51862s8 c)) (both (g3V8h0b4505000a51862s8 c) (g3V8h8000b4505000a51862s8 c))) (both (both (g3V9h0b4505000a51862s8 c) (g3V9h8000b4505000a51862s8 c)) (both (g3V10h0b4505000a51862s8 c) (g3V10h8000b4505000a51862s8 c)))) (both (both (both (g3V11h0b4505000a51862s8 c) (g3V11h8000b4505000a51862s8 c)) (both (g3V12h0b4505000a51862s8 c) (g3V12h8000b4505000a51862s8 c))) (both (both (g3V13h0b4505000a51862s8 c) (g3V13h8000b4505000a51862s8 c)) (both (g3V14h0b4505000a51862s8 c) (g3V14h8000b4505000a51862s8 c))))) (both (both (both (both (g3V15h0b4505000a51862s8 c) (g3V15h8000b4505000a51862s8 c)) (both (g3V16h0b4505000a51862s8 c) (g3V16h8000b4505000a51862s8 c))) (both (both (g3V17h0b4505000a51862s8 c) (g3V17h8000b4505000a51862s8 c)) (both (g3V18h0b4505000a51862s8 c) (g3V18h8000b4505000a51862s8 c)))) (both (both (both (g3V19h0b4505000a51862s8 c) (g3V19h8000b4505000a51862s8 c)) (both (g3V20h0b4505000a51862s8 c) (g3V20h8000b4505000a51862s8 c))) (both (both (g3V21h0b4505000a51862s8 c) (g3V21h8000b4505000a51862s8 c)) (both (g3V22h0b4505000a51862s8 c) (g3V22h8000b4505000a51862s8 c)))))) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
end
section
variable {t n m v db dt du ix back j l g boost cut q h ds yy F E : ℚ} (b : Line t n m v db dt du ix back j l g boost cut q h ds yy F E) (yn : 0 ≤ yy)
include b yn
theorem g5D67 :
 ((-360018005612569085380+24567811697820*back+30058367825832*boost+2456781169782000*db+609913414720920*dt-1158969027522120*du-8959810968904800*g+1965424935825600*ix+5042469604885170*j+5991873585455085*l+1134401215824300*t-851333297838715*n+1282732993745590*m-1384831906864920*v<=0)\/(76245431168985003724+4913562339564*back+491356233956400*db+422566361202504*dt+216196742940816*du-491356233956400*ix-593072289714699*j-221110305280380*t-315863587812446*n-1087425046586602*m-702557402395962*v < 0))\/
 Purchase n m j l g E 3359929113339300000
  (7370343509346*F-6214480746952366500000*(2097152-n-m-v)-8942125624383750000000*v-3444990926154586500000*(m-j)+50000*(1285215167222181879552000+548371820142525600*n+1473673119306960000*j+0*(307020890*db+36480*(db+dt+ix)))) 24400 0 1300 38332218000:=by
 apply or_iff_not_imp_left.mpr
 intro no
 have win:=lt_of_not_ge (fun a => no (.inl a))
 have room:=le_of_not_gt (fun a => no (.inr a))
 have earn:=b.credit 34250 (by norm_num) (by norm_num) yn
 intro L bound
 constructor
 ·linear_combination (6000000*win+7370343509346*b.sp+1343971645335720000*earn+53758865813428800000000*b.dn+9017510347749600000000*b.qs+6806407294945800000000*b.sl+bound) / 671985822667860000
 ·linear_combination (30000000*room+7370343509346*b.sp+4422206105607600000000*b.qn+6633309158411400000000*b.hn+bound) / 3359929113339300000
end
private theorem window3_0_0:Window 4512000 51835 62 8000 0 4363:=
 join 1939
  (join 848
   (join 282
    (cell 436414 506737 5183500 529 1900 272450)
    (join 565
     (cell 436274 507496 5181746 529 1915 272312)
     (cell 436134 508254 5179991 529 1931 272174)))
   (join 1131
    (cell 435993 509012 5178237 529 1947 272035)
    (join 1535
     (cell 435793 510095 5176482 529 1971 271822)
     (cell 435593 511177 5173977 529 1994 271625))))
  (join 3151
   (join 2343
    (cell 435392 512260 5171472 529 2018 271427)
    (join 2747
     (cell 435192 513342 5168968 529 2041 271230)
     (cell 434992 514425 5166463 529 2066 271033)))
   (join 3555
    (cell 434791 515507 5163958 528 2090 270835)
    (join 3959
     (cell 434591 516590 5161453 528 2114 270638)
     (cell 434391 517672 5158948 528 2139 270441))))
private theorem window3_0_1:Window 4512000 51835 62 8000 4364 11114:=
 join 7652
  (join 5921
   (join 4767
    (cell 434190 518754 5156444 528 2164 270243)
    (join 5344
     (cell 433904 520300 5153939 528 2201 269939)
     (cell 433618 521846 5150361 528 2237 269658)))
   (join 6498
    (cell 433332 523392 5146784 528 2275 269377)
    (join 7075
     (cell 433046 524938 5143207 528 2312 269095)
     (cell 432760 526484 5139629 528 2351 268814))))
  (join 9383
   (join 8229
    (cell 432474 528030 5136052 527 2389 268533)
    (join 8806
     (cell 432187 529576 5132474 527 2429 268251)
     (cell 431901 531122 5128897 527 2469 267970)))
   (join 9960
    (cell 431615 532668 5125320 527 2509 267689)
    (join 10537
     (cell 431329 534214 5121742 527 2550 267408)
     (cell 431043 535760 5118165 527 2592 267128))))
private theorem window3_0_2:Window 4512000 51835 62 8000 11115 18038:=
 join 14576
  (join 12845
   (join 11691
    (cell 430757 537306 5114587 527 2634 266847)
    (join 12268
     (cell 430471 538852 5111010 527 2677 266567)
     (cell 430184 540398 5107433 527 2720 266285)))
   (join 13422
    (cell 429898 541944 5103855 526 2764 266005)
    (join 13999
     (cell 429612 543490 5100278 526 2809 265724)
     (cell 429326 545036 5096700 526 2854 265444))))
  (join 16307
   (join 15153
    (cell 429040 546582 5093123 526 2900 265164)
    (join 15730
     (cell 428754 548128 5089546 526 2946 264884)
     (cell 428468 549674 5085968 526 2993 264604)))
   (join 16884
    (cell 428182 551221 5082391 526 3041 264324)
    (join 17461
     (cell 427895 552767 5078813 526 3089 264043)
     (cell 427609 554313 5075236 526 3138 263764))))
private theorem window3_0_3:Window 4512000 51835 62 8000 18039 24100:=
 join 21500
  (join 19769
   (join 18615
    (cell 427323 555859 5071659 526 3188 263484)
    (join 19192
     (cell 427037 557405 5068081 526 3238 263205)
     (cell 426751 558951 5064504 526 3289 262925)))
   (join 20346
    (cell 426465 560497 5060926 525 3341 262646)
    (join 20923
     (cell 426179 562043 5057349 525 3393 262366)
     (cell 425892 563589 5053772 525 3446 262086))))
  (join 23058
   (join 22077
    (cell 425606 565135 5050194 525 3500 261807)
    (join 22654
     (cell 425320 566681 5046617 525 3555 261528)
     (cell 425120 567763 5043039 525 3593 261355)))
   (join 23462
    (cell 424920 568845 5040535 525 3632 261160)
    (join 23866
     (cell 424719 569928 5038030 525 3671 260963)
     (cell 424603 570555 5035525 525 3694 260872))))
theorem tier3_0:Window 4512000 51835 62 8000 0 24100:=
 (join 11114 (join 4363 window3_0_0 window3_0_1) (join 18038 window3_0_2 window3_0_3))
private theorem window3_1_0:Window 4505000 51862 62 8000 0 4121:=
 join 1697
  (join 848
   (join 282
    (cell 436414 499738 5186200 529 1771 272450)
    (join 565
     (cell 436274 500496 5184446 529 1786 272312)
     (cell 436134 501254 5182691 529 1801 272174)))
   (join 1131
    (cell 435993 502012 5180937 529 1816 272035)
    (join 1414
     (cell 435853 502771 5179182 528 1832 271897)
     (cell 435713 503529 5177427 528 1847 271759))))
  (join 2909
   (join 2101
    (cell 435512 504611 5175673 528 1869 271545)
    (join 2505
     (cell 435312 505694 5173168 528 1892 271348)
     (cell 435112 506776 5170663 528 1914 271151)))
   (join 3313
    (cell 434911 507859 5168158 528 1937 270953)
    (join 3717
     (cell 434711 508941 5165654 528 1960 270756)
     (cell 434511 510024 5163149 528 1983 270559))))
private theorem window3_1_1:Window 4505000 51862 62 8000 4122 10699:=
 join 7237
  (join 5506
   (join 4525
    (cell 434310 511106 5160644 528 2007 270361)
    (join 4929
     (cell 434110 512189 5158139 528 2031 270164)
     (cell 433824 513735 5155634 527 2065 269861)))
   (join 6083
    (cell 433538 515281 5152057 527 2100 269579)
    (join 6660
     (cell 433252 516827 5148480 527 2135 269298)
     (cell 432965 518373 5144902 527 2171 269016))))
  (join 8968
   (join 7814
    (cell 432679 519919 5141325 527 2207 268734)
    (join 8391
     (cell 432393 521465 5137747 527 2244 268453)
     (cell 432107 523011 5134170 527 2282 268172)))
   (join 9545
    (cell 431821 524557 5130593 527 2320 267892)
    (join 10122
     (cell 431535 526103 5127015 526 2358 267611)
     (cell 431249 527649 5123438 526 2397 267330))))
private theorem window3_1_2:Window 4505000 51862 62 8000 10700 19846:=
 join 15149
  (join 12677
   (join 11276
    (cell 430963 529195 5119860 526 2437 267049)
    (join 11853
     (cell 430676 530741 5116283 526 2477 266768)
     (cell 430268 532949 5112706 526 2535 266336)))
   (join 13501
    (cell 429859 535156 5107597 526 2595 265935)
    (join 14325
     (cell 429451 537364 5102488 526 2655 265535)
     (cell 429042 539572 5097379 525 2717 265135))))
  (join 17621
   (join 15973
    (cell 428633 541780 5092270 525 2780 264734)
    (join 16797
     (cell 428225 543988 5087162 525 2844 264335)
     (cell 427816 546195 5082053 525 2910 263935)))
   (join 18445
    (cell 427407 548403 5076944 525 2977 263535)
    (join 19269
     (cell 426999 550611 5071835 525 3045 263136)
     (cell 426713 552157 5066726 525 3093 262888))))
private theorem window3_1_3:Window 4505000 51862 62 8000 19847 24100:=
 join 22154
  (join 21000
   (join 20423
    (cell 426427 553703 5063149 525 3142 262609)
    (cell 426140 555249 5059572 525 3192 262328))
   (join 21577
    (cell 425854 556795 5055994 525 3242 262049)
    (cell 425568 558341 5052417 524 3293 261770)))
  (join 23308
   (join 22731
    (cell 425282 559887 5048839 524 3345 261491)
    (cell 424996 561433 5045262 524 3398 261212))
   (join 23885
    (cell 424710 562979 5041685 524 3451 260933)
    (cell 424603 563555 5038107 524 3470 260874)))
theorem tier3_1:Window 4505000 51862 62 8000 0 24100:=
 (join 10699 (join 4121 window3_1_0 window3_1_1) (join 19846 window3_1_2 window3_1_3))
private theorem window3_6_0:Window 4505000 51862 62 0 0 4121:=
 join 1697
  (join 848
   (join 282
    (cell 436414 499738 5186200 529 1771 272450)
    (join 565
     (cell 436274 500496 5184446 529 1786 272312)
     (cell 436133 501254 5182691 529 1801 272173)))
   (join 1131
    (cell 435992 502012 5180937 529 1816 272034)
    (join 1414
     (cell 435852 502771 5179182 528 1832 271896)
     (cell 435711 503529 5177427 528 1847 271757))))
  (join 2909
   (join 2101
    (cell 435510 504611 5175673 528 1869 271543)
    (join 2505
     (cell 435309 505694 5173168 528 1892 271344)
     (cell 435109 506776 5170663 528 1914 271147)))
   (join 3313
    (cell 434908 507859 5168158 528 1937 270949)
    (join 3717
     (cell 434707 508941 5165654 528 1960 270751)
     (cell 434506 510024 5163149 528 1983 270553))))
private theorem window3_6_1:Window 4505000 51862 62 0 4122 10699:=
 join 7237
  (join 5506
   (join 4525
    (cell 434305 511106 5160644 528 2007 270355)
    (join 4929
     (cell 434105 512189 5158139 528 2031 270158)
     (cell 433818 513735 5155634 527 2065 269853)))
   (join 6083
    (cell 433531 515281 5152057 527 2100 269571)
    (join 6660
     (cell 433244 516827 5148480 527 2135 269288)
     (cell 432958 518373 5144902 527 2171 269007))))
  (join 8968
   (join 7814
    (cell 432671 519919 5141325 527 2208 268724)
    (join 8391
     (cell 432384 521465 5137747 527 2244 268442)
     (cell 432097 523011 5134170 527 2282 268160)))
   (join 9545
    (cell 431810 524557 5130593 527 2320 267878)
    (join 10122
     (cell 431524 526103 5127015 526 2358 267597)
     (cell 431237 527649 5123438 526 2397 267315))))
private theorem window3_6_2:Window 4505000 51862 62 0 10700 18611:=
 join 14161
  (join 12430
   (join 11276
    (cell 430950 529195 5119860 526 2437 267033)
    (join 11853
     (cell 430663 530741 5116283 526 2477 266751)
     (cell 430376 532287 5112706 526 2517 266470)))
   (join 13007
    (cell 430090 533833 5109128 526 2559 266189)
    (join 13584
     (cell 429803 535379 5105551 526 2600 265908)
     (cell 429516 536925 5101973 526 2643 265626))))
  (join 16633
   (join 14985
    (cell 429107 539133 5098396 525 2705 265194)
    (join 15809
     (cell 428697 541340 5093287 525 2768 264792)
     (cell 428287 543548 5088178 525 2832 264391)))
   (join 17457
    (cell 427878 545756 5083070 525 2897 263991)
    (join 18034
     (cell 427591 547302 5077961 525 2943 263741)
     (cell 427304 548848 5074383 525 2990 263460))))
private theorem window3_6_3:Window 4505000 51862 62 0 18612 24100:=
 join 21496
  (join 19765
   (join 19188
    (cell 427018 550394 5070806 525 3038 263181)
    (cell 426731 551940 5067229 525 3086 262900))
   (join 20342
    (cell 426444 553486 5063651 525 3135 262619)
    (join 20919
     (cell 426157 555032 5060074 525 3185 262339)
     (cell 425870 556578 5056496 525 3235 262058))))
  (join 22650
   (join 22073
    (cell 425584 558124 5052919 524 3286 261779)
    (cell 425297 559670 5049342 524 3338 261499))
   (join 23227
    (cell 425010 561216 5045764 524 3391 261219)
    (join 23804
     (cell 424723 562762 5042187 524 3444 260939)
     (cell 424576 563555 5038609 524 3471 260831))))
theorem tier3_6:Window 4505000 51862 62 0 0 24100:=
 (join 10699 (join 4121 window3_6_0 window3_6_1) (join 18611 window3_6_2 window3_6_3))
open ube.ubf
/-- The extra 256 is charged only on a positive site. At the first
    positive multiple the even contribution is zero. -/
theorem smoothSite128 {G c e:ℤ} (hg:128 ∣ G) (hc:c=G-128*((G/128)%2))
 (caseG:G=0/\e=0\/128<=G/\e<=1):0<=2*G-c-256*e:=by
 rcases caseG with ⟨rfl,rfl⟩ | ⟨g,e1⟩
 ·norm_num at hc ⊢
  omega
 by_cases h:G=128
 ·subst G
  norm_num at hc
  omega
 have large:256<=G:=by omega
 omega
private def d_g3smooth128_1:Line53:=⟨0,0,0,0,0,0,0,0,-1,-256,0,0,2,0,0,0,0⟩
private theorem rules_g3smooth128_1:ub6 .g 128 d_g3smooth128_1:=by
 refine ⟨le_rfl,le_rfl,le_rfl,?_⟩
 rw [if_neg (by decide:Mode53.g ≠ .even)]
 have wet {k r e w a H G c b v i p T u z L xx S:ℤ}
  (h:uba k r e w a H G c b v i p T u z L xx) (lev:ubJ 128 H) (hg:H<=G) :
  0<=d_g3smooth128_1.price k r e w a G c b v i p T u z L xx S e:=by
  have hh:H=128:=lev
  subst H
  simpa [d_g3smooth128_1,Line53.price,Line53.val,sub_eq_add_neg,add_comm,add_assoc,add_left_comm]
   using smoothSite128 h.hg h.hc (.inr ⟨hg,h.q.he.2⟩)
 constructor
 ·intro k r e w a H c b v i p T u z L xx S h lev _ _ _
  have hh:H=128:=lev
  subst H
  have cz:c=0:=by simpa using h.hc
  simp [d_g3smooth128_1,Line53.price,Line53.val,cz]
 ·intro k r e w a H G c b v i p T u z L xx S h lev _ hg _ _ _ _ _
  exact wet h lev hg
 ·intro k r e w a H G c b v i p T u z L xx S h lev hg _ _ _ _ _ _ _
  exact wet h lev hg
 ·intro k r e w a H G c b v i p T u z L xx S h lev _ high _
  exact wet h lev high.hi
theorem g3smooth128_1 {x:ℕ->ℚ} {db dt du back z joint cr xr sr:ℚ}
 (prices : ∀ d:Line53,ub6 .g 128 d->
  0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr) :
 -1048576+1*cr+256*joint-1*(x 18)+1*(x 19)<=0:=by
 have h:=prices _ rules_g3smooth128_1
 norm_num [d_g3smooth128_1,Line53.total,Line53.offset] at h
 linear_combination h
section
/-! These projections expose the precise local license still required by each
    joint cut. They preserve the caller's choice of trial, branch and totals. -/
variable {x : ℕ → ℚ} {db dt du back z joint cr xr sr boost mix JB : ℚ}
def book_g3joint128_0:Line53:=⟨932945,0,0,-67055,1000000,0,-67055,0,39359,0,49757,0,-522449,0,49709,0,35957⟩
theorem g3joint128_0 (paid : ∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E->
 0<=d.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 618152471808-99514*back-99514*boost-78718*cr+1865890*db+5597670*dt+1865890*du-71914*sr+67055*(x 10)-134110*(x 14)-2000000*(x 15)-2000000*(x 17)+589504*(x 18)+1410496*(x 19)-1865890*(x 4)<=0\/
 ¬ JRulesB72 .e .psi 128 book_g3joint128_0 0 0:=by
 by_cases site:JRulesB72 .e .psi 128 book_g3joint128_0 0 0
 ·left
  have h:=paid book_g3joint128_0 0 0 ⟨by decide,by decide,by decide,site⟩
  norm_num [book_g3joint128_0,Line53.total,Line53.offset] at h
  linear_combination 2*h
 exact .inr site
def book_g3joint64_2:Line53:=⟨11232,0,0,5022,37570,-42592,-6210,0,1405,11232,1568,0,-19174,0,1819,0,1322⟩
theorem g3joint64_2 (paid : ∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E->
 0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 13308643008-1568*back-1568*boost-1405*cr+53824*db+116544*dt+42592*du-11232*joint-1322*sr-2511*(x 10)-6210*(x 14)+5022*(x 15)-37570*(x 17)+12692*(x 18)-60306*(x 19)-11232*(x 4)<=0\/
 ¬ JRulesB72 .e .psi 64 book_g3joint64_2 0 0:=by
 by_cases site:JRulesB72 .e .psi 64 book_g3joint64_2 0 0
 ·left
  have h:=paid book_g3joint64_2 0 0 ⟨by decide,by decide,by decide,site⟩
  norm_num [book_g3joint64_2,Line53.total,Line53.offset] at h
  linear_combination 1*h
 exact .inr site
def book_g3joint64_3:Line53:=⟨0,0,0,-40708,248836,-208128,-40708,5280,25653,0,22464,0,-91615,0,588,0,9831⟩
theorem g3joint64_3 (paid : ∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E->
 0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 138750797312-392*JB-44928*back-44928*boost-51306*cr+416256*db+1248768*dt+416256*du-19662*sr+40708*(x 10)-81416*(x 14)-81416*(x 15)-497672*(x 17)+132323*(x 18)-467163*(x 19)+10560*z-10560*(x 8)<=0\/
 ¬ JRulesB72 .e .psi 64 book_g3joint64_3 0 196:=by
 by_cases site:JRulesB72 .e .psi 64 book_g3joint64_3 0 196
 ·left
  have h:=paid book_g3joint64_3 0 196 ⟨by decide,by decide,by decide,site⟩
  norm_num [book_g3joint64_3,Line53.total,Line53.offset] at h
  linear_combination 2*h
 exact .inr site
end
private def book_g3smooth64_6:Line53:=⟨24320,0,-62848,14892,16532,-31424,-9428,0,1387,62848,0,0,-8600,0,681,0,552⟩
private theorem rules_g3smooth64_6:ule .e .psi 64 book_g3smooth64_6 0 227:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 constructor
 ·intro k r e w a H c b v i p T u z L xx S W J h lev q zs cost _ jet _ _ _
  have hh:H=64:=lev
  subst H
  rcases h with ⟨⟨_,cn,l0,_,⟨e0,e1⟩,i0,⟨v0,v1⟩,r0,a0,k0,sh,vs,cs,ep⟩,b0,bi,so,_,hg,cg,_,pay,_⟩
  have pu:=pay.pole.2.2.2.1
  have u1:u<=1:=by clear * - pu;omega
  simp only [book_g3smooth64_6,Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨src,hw,gap,neg,hv⟩:=zs
  have cz:c=0:=by simpa using cg
  subst c
  simp only [Mode53.zero,Zero45] at cost
  simp only [urn,eSpec,ube.ubf.Zero] at jet
  have js : -256<=J/\(k-r+w=0->0<=J)/\(4*(k-r+w)=64->-128<=J):=by
   clear * - jet
   omega
  clear * - src hw gap neg hv js cost bi i0 v0 v1 r0 vs cs e0 e1 so pu u1 l0 k0
  rcases cost with m|m|m|m|m
  ·have jj:=js.2.1 m.1
   by_cases vv:v=1
   ·have:=hv vv;have:=vs vv;omega
   by_cases ii:i=0
   ·omega
   by_cases sw:w<=0
   ·omega
   by_cases sb:b<=0
   ·omega
   by_cases sr:r<=0
   ·omega
   by_cases sk:k<=-1 <;> omega
  ·have jj:=js.2.2 m.1
   omega
  ·omega
  ·omega
  ·omega
 ·intro k r e w a H G c b v i p T u z L xx S W J h lev q gg ie wr ga qb cost _ jet
  have hh:H=64:=lev
  subst H
  rcases h with ⟨⟨_,cn,l0,_,⟨e0,e1⟩,i0,⟨v0,v1⟩,r0,a0,k0,sh,vs,cs,ep⟩,b0,bi,so,_,hg,cg,_,pay,_⟩
  have pu:=pay.pole.2.2.2.1
  have u1:u<=1:=by clear * - pu;omega
  simp only [book_g3smooth64_6,Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  simp only [Mode53.far,Far45] at cost
  obtain ⟨s,_,gap⟩:=cost
  simp only [urn,eSpec] at jet
  have cl:G-64<=c:=by clear * - cg;omega
  have multi:G=64\/128<=G:=by clear * - gg hg;omega
  clear * - i0 e1 v0 v1 a0 bi so gg ie wr ga qb u1 s l0 cl jet vs ep k0 pu b0 multi
  rcases s with s|s|s|s|s
  ·clear vs ep v1 qb wr b0 multi
   omega
  ·clear qb wr
   by_cases vv:v=1
   ·have:=vs vv
    omega
   rcases multi with gm|gm
   ·by_cases re:(r-e)/2<=35
    ·by_cases bb:b=0 <;> by_cases ee:e=0 <;> by_cases sw:w<=58 <;> omega
    ·by_cases ee:e=0 <;> by_cases re:(r-e)/2<=36 <;> by_cases sw:w<=58 <;> omega
   ·omega
  ·clear vs ep v1 k0 b0 multi
   omega
  ·clear vs ep v1 k0 b0 multi qb pu;omega
  ·clear vs ep v1 k0 b0 multi qb pu;omega
 ·intro k r e w a H G c b v i p T u z L xx S W J h lev gg ie kr wr va lp _ cost _ jet _
  have hh:H=64:=lev
  subst H
  rcases h with ⟨⟨_,cn,l0,_,⟨e0,e1⟩,i0,⟨v0,v1⟩,r0,a0,k0,sh,vs,cs,ep⟩,b0,bi,so,_,hg,cg,_,pay,_⟩
  have pu:=pay.pole.2.2.2.1
  have u1:u<=1:=by clear * - pu;omega
  simp only [book_g3smooth64_6,Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨M,miss,ml,_,_,m0,m1⟩:=cost
  obtain ⟨N,may,_,_,_,j0,j1⟩:=jet
  simp only [Mode53.spec,ubL,urn,eSpec] at m0 m1 j0 j1
  by_cases g:G=64
  ·have h:=m1 g
   have j:=j1 g
   have js : -256<=J:=by clear * - j;omega
   clear * - i0 e0 v0 v1 a0 bi so u1 ie kr miss may j js h g cn r0 pu lp
   rcases h with m|m|m|m
   ·clear may j pu;omega
   ·clear may j pu;omega
   ·clear pu;omega
   ·clear miss v1;omega
  ·have gm:128<=G:=by clear * - hg gg g;omega
   have ch:128<=c/\2*G<=3*c:=by clear * - gm cg hg;omega
   have h:=m0 g
   have j:=j0 g
   clear * - i0 e0 v0 a0 bi so u1 ie kr miss ml h ch j l0 r0 lp gm
   omega
 ·intro k r e w a H G c b v i p T u z L xx S W J h lev q high cost _ _ jrest jmain _ _
  have hh:H=64:=lev
  subst H
  rcases h with ⟨⟨_,cn,l0,_,⟨e0,e1⟩,i0,⟨v0,v1⟩,r0,a0,k0,sh,vs,cs,ep⟩,b0,bi,so,_,hg,cg,_,pay,_⟩
  have pu:=pay.pole.2.2.2.1
  have u1:u<=1:=by clear * - pu;omega
  simp only [book_g3smooth64_6,Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨gg,ie,rw0,we,w2,w5⟩:=high
  obtain ⟨rest,two,three,main,last⟩:=cost
  simp only [Mode53.spec,ubL] at rest main
  simp only [urn,eSpec] at jrest jmain
  have cl:G-64<=c:=by clear * - cg;omega
  by_cases g:G=64
  ·have m:=main g
   have j:=jmain g
   simp only [Main,ubL,eSpec] at m j
   have l:7*64<=4*(k-r+w)->(4*(k-r+w)=7*64/\-(8:ℤ)*64<=S)\/8*64<=4*(k-r+w):=last g
   have js : -256<=J/\(4*(k-r+w)=192->-128<=J)/\(4*(k-r+w)=320->0<=J)/\(4*(k-r+w)=384->-128<=J):=by
    clear * - j;omega
   have au:3*u<=a:=by clear * - pu a0;omega
   have vv:1<=v->a=1:=by clear * - i0 v1 vs;omega
   clear * - i0 e0 e1 v0 v1 a0 b0 bi so au u1 ie we rw0 vv ep w2 w5 m g cn js l l0
   rcases m with m|m|m|m|m|m|m|m
   ·omega
   ·omega
   ·omega
   ·by_cases rr:(r-e)/2<=29 <;> by_cases ev:e=0 <;> by_cases av:a=0 <;> omega
   ·rcases (show r<=50\/r=51\/r=52\/r=53\/54<=r by omega) with rr|rr|rr|rr|rr <;> first | omega | (by_cases up:u<=0 <;> by_cases bb:b=0 <;> omega)
   ·rcases (show r<=44\/r=45\/r=46\/r=47\/r=48\/49<=r by omega) with rr|rr|rr|rr|rr|rr <;> first | omega | (by_cases up:u<=0 <;> by_cases bb:b=0 <;> omega)
   ·rcases (show r<=41\/r=42\/r=43\/r=44\/r=45\/46<=r by omega) with rr|rr|rr|rr|rr|rr <;> first | omega | (by_cases up:u<=0 <;> by_cases bb:b=0 <;> omega)
   ·rcases (show r<=41\/r=42\/r=43\/r=44\/r=45\/46<=r by omega) with rr|rr|rr|rr|rr|rr <;> first | omega | (by_cases up:u<=0 <;> by_cases bb:b=0 <;> omega)
  ·have lb:128<=G:=by clear * - hg gg g;omega
   have m:=rest lb
   have j:=jrest lb
   have ch:128<=c:=by clear * - lb cg;omega
   clear * - i0 e0 e1 v0 v1 a0 b0 bi so pu u1 ie we rw0 w2 w5 vs ep m lb cl j l0 two three hg ch
   rcases lt_or_ge G 192 with gm|gm
   ·have gh:G=128:=by clear * - gm hg lb;omega
    rcases two gh with ht|ht|ht <;> omega
   rcases lt_or_ge G 256 with gn|gn
   ·have gh:G=192:=by clear * - gm gn hg;omega
    rcases three gh with ht|ht|ht <;> omega
   omega
theorem g3smooth64_6 {x:ℕ->ℚ} {db dt du back z joint cr xr sr boost mix JB:ℚ}
 (jetPay : ∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E->
  0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 9451907648-227*JB-1387*cr+55744*db+69952*dt+31424*du-62848*joint-552*sr-7446*(x 10)-9428*(x 14)+14892*(x 15)-16532*(x 17)+9014*(x 18)-55330*(x 19)-24320*(x 4)+62848*(x 6)<=0:=by
 have h:=jetPay _ _ _ rules_g3smooth64_6
 norm_num [book_g3smooth64_6,Line53.total,Line53.offset] at h
 linear_combination h
end ProximityPrize.SubmissionBinaryLower.Ledger77
end
