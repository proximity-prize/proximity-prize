import ProximityPrize.SubmissionBinaryLower.BetaKOne42
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalNormalized6407
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section UnitGroupOfNativeAlphaTerminalTransportBonuses6407
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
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
theorem uw0 (k:ℕ) (p:F[X]) :
 hasseDeriv (2*k) (p ^ 2)=(hasseDeriv k p) ^ 2:=by
 rw[sq,hasseDeriv_mul]
 have h:=uAPs (2*k) (fun i => hasseDeriv i p)
 rw[h]
 have hev:(2*k) % 2=0:=by omega
 rw[ite_eq_left hev,Nat.mul_div_cancel_left k (by decide:0<2)]
theorem uAFm (k:ℕ) (p:F[X]) :
 hasseDeriv (2*k+1) (p ^ 2)=0:=by
 rw[sq,hasseDeriv_mul]
 have h:=uAPs (2*k+1) (fun i => hasseDeriv i p)
 rw[h]
 have hodd:(2*k+1) % 2≠0:=by omega
 rw[ite_eq_right hodd]
theorem uyv (m k:ℕ) (p:F[X]) :
 hasseDeriv (k*2 ^ m) (p ^ (2 ^ m))=(hasseDeriv k p) ^ (2 ^ m):=by
 induction m generalizing k with
 | zero => simp
 | succ m ih =>
  have hpow:2 ^ (m+1)=2*2 ^ m:=by ring
  have hpow':p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[<- pow_mul,mul_comm,hpow]
  have hidx:k*2 ^ (m+1)=2*(k*2 ^ m):=by ring
  rw[hpow',hidx,uw0,ih k,<- pow_mul,mul_comm (2 ^ m) 2,<- hpow]
theorem unl (m n:ℕ) (h:¬ (2 ^ m∣n)) (p:F[X]) :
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
theorem uAGd (k:ℕ) (p:F[X]) :
 (hasseDeriv k p).natDegree<=p.natDegree-k:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[hasseDeriv_coeff]
 have hgt:p.natDegree<n+k:=by omega
 rw[coeff_eq_zero_of_natDegree_lt hgt,mul_zero]
omit [CharP F 2] in
theorem natDegree_hasseDeriv_le (k:ℕ) (p:F[X]) :
 (hasseDeriv k p).natDegree<=p.natDegree:=
 (uAGd k p).trans (Nat.sub_le _ _)
theorem uAhA (r m:ℕ) (hm:0 < m) :
 hasseDeriv m ((X:F[X]) ^ (2 ^ r))=if m=2 ^ r then 1 else 0:=by
 by_cases heq:m=2 ^ r
 ·subst heq
  rw[ite_eq_left rfl]
  have h1:=uyv r 1 (X:F[X])
  rw[one_mul,hasseDeriv_one,derivative_X,one_pow] at h1
  exact h1
 ·rw[ite_eq_right heq]
  by_cases hlt:m<2 ^ r
  ·apply unl r m _ (X:F[X])
   intro hd
   have hle:=Nat.le_of_dvd hm hd
   omega
  ·have hgt:((X:F[X]) ^ (2 ^ r)).natDegree < m:=by
    rw[natDegree_X_pow]
    omega
   exact hasseDeriv_eq_zero_of_lt_natDegree _ _ hgt
theorem u7Q (M:F[X])
 (hlin:∀ n:ℕ,M.coeff n≠0->∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0 < m) :
 hasseDeriv m M=C (M.coeff m):=by
 conv_lhs => rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum]
 have hterm:∀ n∈M.support,
  hasseDeriv m (C (M.coeff n)*(X:F[X]) ^ n)=if m=n then C (M.coeff n) else 0:=by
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
theorem u2G (M:F[X])
 (hlin:∀ n:ℕ,M.coeff n≠0->∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0 < m) :
 (hasseDeriv m M).natDegree<=0:=by
 rw[u7Q M hlin m hm,natDegree_C]
noncomputable def hasseD (i:ℕ) (J E:F[X]):F[X]:=
 E*hasseDeriv i J+J*hasseDeriv i E
theorem uAAy (M J E source:F[X]) (m i:ℕ) :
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
theorem uAg8 (M J E source:F[X]) (j i:ℕ)
 (hlin:∀ n:ℕ,M.coeff n≠0->∃ r:ℕ,n=2 ^ r)
 (hloc:J ^ (2 ^ (j+2))=M*E ^ (2 ^ (j+2))+source) :
 4*(2 ^ j*(hasseD i J E).natDegree)<=8*(2 ^ j*E.natDegree)+source.natDegree:=by
 let ℓ:=2 ^ (j+2)
 have hℓ:ℓ=4*2 ^ j:=by unfold ℓ;rw[pow_add];ring
 have hid:=uAAy M J E source (j+2) i hloc
 change (hasseD i J E) ^ ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E) ^ ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have hdeg1:(E ^ ℓ*hasseDeriv (i*ℓ) source).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  calc
   (E ^ ℓ*hasseDeriv (i*ℓ) source).natDegree
    <=(E ^ ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _<=ℓ*E.natDegree+source.natDegree:=by
    rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i E) ^ ℓ*source).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E) ^ ℓ*source).natDegree
    <=((hasseDeriv i E) ^ ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _<=ℓ*E.natDegree+source.natDegree:=
    Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have hdeg_sum :
  (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree<=
   ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1<=k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree
    <=(hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E) ^ ℓ).natDegree:=natDegree_mul_le
   _<=0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
    rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _<=ℓ*E.natDegree:=by
    rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3 :
  (E ^ ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree<=
   2*(ℓ*E.natDegree):=by
  calc
   _<=(E ^ ℓ).natDegree +
    (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree:=
    natDegree_mul_le
   _<=ℓ*E.natDegree+ℓ*E.natDegree:=by
    rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E) ^ ℓ).natDegree<=2*(ℓ*E.natDegree)+source.natDegree:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E ^ ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E) ^ ℓ*source)).trans (max_le hdeg1 hdeg2)
  exact max_le (ha.trans (by omega)) (hdeg3.trans (by omega))
 rw[hdeg_lhs,hℓ] at htot
 have hl1:4*(2 ^ j*(hasseD i J E).natDegree)=4*2 ^ j*(hasseD i J E).natDegree:=by ring
 have hl2:8*(2 ^ j*E.natDegree)=2*(4*2 ^ j*E.natDegree):=by ring
 omega
private lemma uvl (x:F) (k:ℕ) (u:F[X]) :
 ((X-C x) ^ (4*k)*u).derivative=(X-C x) ^ (4*k)*u.derivative:=by
 rw[derivative_mul,derivative_pow]
 have h4:((4*k:ℕ):F[X])=0:=by
  rw[CharP.cast_eq_zero_iff F[X] 2]
  exact ⟨2*k,by ring⟩
 rw[map_natCast,h4,zero_mul,zero_mul,zero_mul,zero_add]
private lemma uyw (x:F) (k:ℕ) (u:F[X]) :
 hasseDeriv 2 ((X-C x) ^ (4*k)*u)=(X-C x) ^ (4*k)*hasseDeriv 2 u:=by
 have h4:(X-C x) ^ (4*k)=((X-C x) ^ k) ^ (2 ^ 2):=by
  rw[<- pow_mul];congr 1;ring
 rw[hasseDeriv_mul]
 have hanti:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[hanti]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply]
 have hz1:hasseDeriv 1 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 1 (by decide) _
 have hz2:hasseDeriv 2 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 2 (by decide) _
 rw[hz1,hz2,zero_mul,zero_mul,add_zero,add_zero]
omit [CharP F 2] in
private lemma uAhB (x:F):hasseDeriv 2 (X-C x:F[X])=0:=by
 apply hasseDeriv_eq_zero_of_lt_natDegree
 rw[natDegree_X_sub_C]
 decide
omit [CharP F 2] in
private lemma uAFn (x:F) (u:F[X]) :
 hasseDeriv 2 ((X-C x)*u)=u.derivative+(X-C x)*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have hanti:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[hanti]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,
  uAhB,zero_mul,zero_add,add_comm]
private lemma uAhD (x:F):hasseDeriv 2 ((X-C x:F[X]) ^ 2)=1:=by
 have h:=uw0 1 (X-C x:F[X])
 simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using h
private lemma uAUH (x:F) (u:F[X]) :
 hasseDeriv 2 ((X-C x) ^ 2*u)=u+(X-C x) ^ 2*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have hanti:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[hanti]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,uAhD,one_mul]
 have hd:((X-C x:F[X]) ^ 2).derivative=0:=by
  rw[derivative_pow,derivative_X_sub_C,mul_one,map_natCast]
  have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
  rw[h2,zero_mul]
 rw[hd,zero_mul,zero_add,add_comm]
private lemma uAhC (x:F) (u:F[X]) :
 hasseDeriv 2 ((X-C x) ^ 3*u)=
  (X-C x)*u+(X-C x) ^ 2*u.derivative+(X-C x) ^ 3*hasseDeriv 2 u:=by
 have h3:(X-C x) ^ 3*u=(X-C x) ^ 2*((X-C x)*u):=by ring
 rw[h3,uAUH,uAFn]
 ring
omit [CharP F 2] in
private lemma u6o (x:F) (m:ℕ) (p:F[X])
 (h:(X-C x) ^ m∣p):(X-C x) ^ (m-1)∣p.derivative:=by
 rcases h with ⟨u,rfl⟩
 rw[derivative_mul,derivative_pow,derivative_X_sub_C,mul_one]
 refine dvd_add ?_ ?_
 ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
 ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
omit [CharP F 2] in
private lemma uAdv (x:F) (m:ℕ) (p:F[X])
 (h:(X-C x) ^ m∣p):(X-C x) ^ (m-2)∣hasseDeriv 2 p:=by
 induction m generalizing p with
 | zero => simp
 | succ m ih =>
  rcases m with _ | m
  ·simp
  ·rcases h with ⟨u,rfl⟩
   have hfac:(X-C x) ^ (m+2)*u=(X-C x)*((X-C x) ^ (m+1)*u):=by ring
   rw[hfac,uAFn]
   refine dvd_add ?_ ?_
   ·have hd:=u6o x (m+1) ((X-C x) ^ (m+1)*u) (dvd_mul_right _ _)
    exact (pow_dvd_pow _ (by omega)).trans hd
   ·have hih:=ih ((X-C x) ^ (m+1)*u) (dvd_mul_right _ _)
    have hstep:=mul_dvd_mul_left (X-C x) hih
    have hpow:(X-C x) ^ (m+2-2)∣(X-C x)*(X-C x) ^ (m+1-2):=by
     rw[<- pow_succ']
     exact pow_dvd_pow _ (by omega)
    exact hpow.trans hstep
noncomputable def hasseW (P Q:F[X]):F[X]:=(P*Q).derivative
noncomputable def hasseT (P Q:F[X]):F[X]:=hasseDeriv 2 P*Q+P*hasseDeriv 2 Q
noncomputable def hasseRNum (J E P Q:F[X]):F[X]:=
 hasseD 1 J E*(hasseT P Q*J*P+hasseW P Q*(J.derivative*P+J*P.derivative)) +
  hasseD 2 J E*hasseW P Q*J*P
noncomputable def hasseR (J E P Q:F[X]):FractionRing F[X]:=
 algebraMap F[X] (FractionRing F[X]) (hasseRNum J E P Q) /
  (algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P)
omit [CharP F 2] in
private lemma ι_ne_zero {p:F[X]} (hp:p≠0) :
 (algebraMap F[X] (FractionRing F[X]) p)≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr hp
omit [CharP F 2] in
theorem uw1 (J E P Q:F[X]) (Jn:J≠0) (Pn:P≠0) :
 hasseR J E P Q≠0↔hasseRNum J E P Q≠0:=by
 unfold hasseR
 have hden:algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P≠0:=
  mul_ne_zero (ι_ne_zero Jn) (ι_ne_zero Pn)
 rw[div_ne_zero_iff]
 constructor
 ·intro ⟨h,_⟩ hz
  exact h (by rw[hz,map_zero])
 ·intro h
  exact ⟨ι_ne_zero h,hden⟩
theorem uAFo (x:F) (P Q:F[X]) (Wn:hasseW P Q≠0) :
 (hasseW P Q).rootMultiplicity x % 2=0:=by
 have hd:(hasseW P Q).derivative=0:=by
  unfold hasseW
  ext n
  simp only[coeff_derivative,coeff_zero]
  have h2:2∣(n+1)*(n+2):=(Nat.even_mul_succ_self (n+1)).two_dvd
  have hz:(((n+1)*(n+2):ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr h2
  have hmul:((n+1:ℕ):F)*((n+2:ℕ):F)=0:=by
   simpa only [Nat.cast_mul] using hz
  have hcast1:((n+1:ℕ):F)+1=((n+2:ℕ):F):=by push_cast;ring
  have hcast2:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
  rw[hcast1,hcast2,mul_assoc,mul_comm ((n+2:ℕ):F),hmul,mul_zero]
 by_contra hne
 have hodd:(hasseW P Q).rootMultiplicity x % 2=1:=by omega
 exact ((u4G x (hasseW P Q) Wn).1 hodd).1 hd
omit [CharP F 2] in
private lemma uxa (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
 (cop:IsCoprime P Q) :
 P.rootMultiplicity x=0\/Q.rootMultiplicity x=0:=by
 by_contra h
 push Not at h
 have hP:X-C x∣P:=by
  rw[<- pow_one (X-C x),<- le_rootMultiplicity_iff Pn];omega
 have hQ:X-C x∣Q:=by
  rw[<- pow_one (X-C x),<- le_rootMultiplicity_iff Qn];omega
 exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
omit [CharP F 2] in
private lemma u1c (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
 (cop:IsCoprime P Q) :
 |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|=
  (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=by
 rcases uxa x Pn Qn cop with h | h
 ·rw[h];simp
 ·rw[h];simp
theorem uAUJ (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
 (cop:IsCoprime P Q) (Wn:hasseW P Q≠0) :
 let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
 ((-1:ℤ)<=((hasseW P Q).rootMultiplicity x:ℤ) - |b|)/\
 (b % 2=0->0<=((hasseW P Q).rootMultiplicity x:ℤ) - |b|):=by
 intro b
 have habs:=u1c x Pn Qn cop
 have hPQ:=uAc0 x (P*Q) (mul_ne_zero Pn Qn) Wn
 rw[rootMultiplicity_mul (mul_ne_zero Pn Qn)] at hPQ
 have h1:((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) -
  ((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) % 2<=
  ((hasseW P Q).rootMultiplicity x:ℤ):=hPQ.1
 push_cast at h1
 dsimp only[b]
 rw[habs]
 refine ⟨by omega,?_⟩
 intro hev
 have hev2:((P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ)) % 2=0:=by omega
 omega
theorem uAUK (x:F) {P Q:F[X]} (Wn:hasseW P Q≠0) :
 let ν:ℤ:=((P+Q).rootMultiplicity x:ℤ)
 ν-ν % 2<=((hasseW P Q).rootMultiplicity x:ℤ):=by
 intro ν
 have hW_eq:hasseW P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold hasseW
  rw[derivative_mul,derivative_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have hdvd:(X-C x) ^ ((P+Q).rootMultiplicity x-1)∣hasseW P Q:=by
  rw[hW_eq]
  refine dvd_add ?_ ?_
  ·exact dvd_mul_of_dvd_left (u6o x _ _ (pow_rootMultiplicity_dvd _ x)) _
  ·exact dvd_mul_of_dvd_left
    ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd _ x)) _
 have hle:(P+Q).rootMultiplicity x-1<=(hasseW P Q).rootMultiplicity x:=
  (le_rootMultiplicity_iff Wn).mpr hdvd
 have hev:=uAFo x P Q Wn
 dsimp only[ν]
 omega
def loss77 (n:ℕ):ℕ:=min 2 (n % 4)
private lemma h2dvd77 (x:F) (A:F[X]) :
 let n:=A.rootMultiplicity x
 (X-C x)^(n-loss77 n) ∣ hasseDeriv 2 A:=by
 intro n
 have ha:(X-C x)^n ∣ A:=pow_rootMultiplicity_dvd _ _
 by_cases r:n%4>=2
 ·rw [loss77,min_eq_left r]
  exact uAdv x n A ha
 have e:n-loss77 n=4*(n/4):=by unfold loss77;omega
 rw [e]
 obtain ⟨U,hu⟩:=(pow_dvd_pow (X-C x) (show 4*(n/4)<=n by omega)).trans ha
 rw [hu,uyw]
 exact dvd_mul_right _ _
private lemma hdvd77 (x:F) {A:F[X]} (an:A ≠ 0) :
 let n:=A.rootMultiplicity x
 (X-C x)^(n-n%2) ∣ A.derivative:=by
 intro n
 by_cases r:n%2=0
 ·rw [r,Nat.sub_zero]
  exact (u4G x A an).2 r
 rw [show n%2=1 by omega]
 exact u6o x n A (pow_rootMultiplicity_dvd _ _)
private lemma hTdvd77 (x:F) {A B:F[X]} (an:A ≠ 0) (bn:B ≠ 0)
 (cop:IsCoprime A B) :
 let n:=A.rootMultiplicity x+B.rootMultiplicity x
 (X-C x)^(n-loss77 n) ∣ hasseT A B:=by
 intro n
 have u:=mul_dvd_mul (h2dvd77 x A) (pow_rootMultiplicity_dvd B x)
 have v:=mul_dvd_mul (pow_rootMultiplicity_dvd A x) (h2dvd77 x B)
 rw [<- pow_add] at u v
 refine dvd_add ((pow_dvd_pow _ ?_).trans u) ((pow_dvd_pow _ ?_).trans v) <;>
  dsimp only [n] <;> rcases uxa x an bn cop with h | h <;> simp [h,loss77] <;> omega
/-- Local third-Hasse bound for the nonzero auxiliary. W and the rational
function must be nonzero. The three individual numerator terms may vanish. -/
theorem hasseBound77 (x:F) {J E P Q:F[X]} (Jn:J ≠ 0) (En:E ≠ 0)
 (Pn:P ≠ 0) (Qn:Q ≠ 0) (je:IsCoprime J E) (pq:IsCoprime P Q)
 (Wn:hasseW P Q ≠ 0) (Rn:hasseR J E P Q ≠ 0) :
 let σ : ℤ:=J.rootMultiplicity x+(E.rootMultiplicity x:ℤ)
 let w:ℤ:=P.rootMultiplicity x+(Q.rootMultiplicity x:ℤ)
 let l:ℤ:=J.rootMultiplicity x+(P.rootMultiplicity x:ℤ)
 let D:ℤ:=(hasseW P Q).rootMultiplicity x-w
 let ht:=ord x (hasseR J E P Q)-w
 σ-3<=ht/\
  min (σ-σ%2-min 2 (w%4))
   (min (σ-σ%2+D-l%2) (max 0 (σ-(if σ%4>=2 then 2 else 1))+D))<=ht:=by
 intro σ w l D ht
 have hn:=(uw1 J E P Q Jn Pn).mp Rn
 have ho:ord x (hasseR J E P Q)=((hasseRNum J E P Q).rootMultiplicity x:ℤ)-l:=by
  unfold hasseR
  rw [<- map_mul,uo4 x hn (mul_ne_zero Jn Pn),rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  simp only [l,Nat.cast_add]
 have h₁:=hdvd77 x (mul_ne_zero Jn En)
 have h₂:=hTdvd77 x Jn En je
 have hp:=hdvd77 x (mul_ne_zero Jn Pn)
 have hj:=pow_rootMultiplicity_dvd (J*P) x
 have hw:=pow_rootMultiplicity_dvd (hasseW P Q) x
 have hT:=hTdvd77 x Pn Qn pq
 rw [rootMultiplicity_mul (mul_ne_zero Jn En)] at h₁
 rw [rootMultiplicity_mul (mul_ne_zero Jn Pn)] at hp hj
 have hD₁ : hasseD 1 J E=(J*E).derivative:=by
  rw [hasseD,hasseDeriv_one,derivative_mul,mul_comm E]
 have hD₂ : hasseD 2 J E=hasseT J E:=by rw [hasseD,hasseT,mul_comm E]
 have a:=mul_dvd_mul h₁ (mul_dvd_mul hT hj)
 have b:=mul_dvd_mul h₁ (mul_dvd_mul hw hp)
 have c:=mul_dvd_mul (mul_dvd_mul h₂ hw) hj
 simp only [<- pow_add] at a b c
 have combine {i j k:ℕ} {u v z:F[X]}
  (au:(X-C x)^i ∣ u) (bv:(X-C x)^j ∣ v) (cz:(X-C x)^k ∣ z)
  (eq:hasseRNum J E P Q=u+v+z) :
  min i (min j k)<=(hasseRNum J E P Q).rootMultiplicity x:=by
  apply (le_rootMultiplicity_iff hn).mpr
  rw [eq]
  exact dvd_add (dvd_add ((pow_dvd_pow _ (by omega)).trans au)
   ((pow_dvd_pow _ (by omega)).trans bv)) ((pow_dvd_pow _ (by omega)).trans cz)
 have low:=combine a b c (by rw [hasseRNum,hD₁,hD₂,<- derivative_mul];ring)
 have hd:=(uAc0 x (P*Q) (mul_ne_zero Pn Qn) Wn).1
 rw [rootMultiplicity_mul (mul_ne_zero Pn Qn)] at hd
 change (_:ℤ)<=((hasseW P Q).rootMultiplicity x:ℤ) at hd
 dsimp only [ht,D,l,σ,w] at *
 rw [ho]
 unfold loss77 at low
 rcases min_le_iff.mp low with v|v
 ·exact ⟨by omega,le_trans (min_le_left _ _) (by omega)⟩
 rcases min_le_iff.mp v with u|u
 ·exact ⟨by omega,le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by omega))⟩
 refine ⟨by omega,le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)⟩
 split_ifs <;> omega
omit [CharP F 2] in
theorem uAFp (x:F) {J E P Q:F[X]}
 (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
 (Rn:hasseR J E P Q≠0) :
 let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
 ((-2:ℤ)<=ord x (hasseR J E P Q) - |b|):=by
 intro b
 have hnum_ne:hasseRNum J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have hord:ord x (hasseR J E P Q)=
  ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
   ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[<- map_mul,uo4 x hnum_ne (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have habs:=u1c x Pn Qn cop
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have hP:(X-C x) ^ p∣P:=pow_rootMultiplicity_dvd P x
 have hQ:(X-C x) ^ q∣Q:=pow_rootMultiplicity_dvd Q x
 have hPQ:(X-C x) ^ (p+q)∣P*Q:=by rw[pow_add];exact mul_dvd_mul hP hQ
 have hW:(X-C x) ^ (p+q-1)∣hasseW P Q:=u6o x _ _ hPQ
 have hT:(X-C x) ^ (p+q-2)∣hasseT P Q:=by
  unfold hasseT
  refine dvd_add ?_ ?_
  ·have h1:=mul_dvd_mul (uAdv x p P hP) hQ
   rw[<- pow_add] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hP (uAdv x q Q hQ)
   rw[<- pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
 have hJP:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul hJ hP
 have hJP':(X-C x) ^ (μ+p-1)∣J.derivative*P+J*P.derivative:=by
  rw[<- derivative_mul]
  exact u6o x _ _ hJP
 have hdvd_num:(X-C x) ^ (μ+2*p+q-2)∣hasseRNum J E P Q:=by
  unfold hasseRNum
  refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  ·have h1:=mul_dvd_mul hT hJP
   rw[<- pow_add,<- mul_assoc] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hW hJP'
   rw[<- pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
  ·have h3:(X-C x) ^ ((p+q-1)+(μ+p))∣hasseW P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul hW hJP
   have h4:(X-C x) ^ ((p+q-1)+(μ+p))∣hasseD 2 J E*hasseW P Q*J*P:=by
    have:=dvd_mul_of_dvd_right h3 (hasseD 2 J E)
    simpa only [mul_assoc] using this
   exact (pow_dvd_pow _ (by omega)).trans h4
 have hle:=(le_rootMultiplicity_iff hnum_ne).mpr hdvd_num
 dsimp only[b]
 rw[hord,habs]
 dsimp only[μ,p,q] at hle
 omega
theorem u0Q (x:F) {J E P Q:F[X]}
 (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
 (Rn:hasseR J E P Q≠0)
 (h4:4∣((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))) :
 let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
 ((-1:ℤ)<=ord x (hasseR J E P Q) - |b|)/\
 (J.rootMultiplicity x=0->0<=ord x (hasseR J E P Q) - |b|):=by
 intro b
 have hnum_ne:hasseRNum J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have hord:ord x (hasseR J E P Q)=
  ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
   ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[<- map_mul,uo4 x hnum_ne (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have habs:=u1c x Pn Qn cop
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have h4p:4∣p/\4∣q:=by
  rcases uxa x Pn Qn cop with hp0 | hq0
  ·refine ⟨by dsimp only[p];rw[hp0];exact dvd_zero 4,?_⟩
   dsimp only[p,q] at hp0 ⊢
   omega
  ·refine ⟨?_,by dsimp only[q];rw[hq0];exact dvd_zero 4⟩
   dsimp only[p,q] at hq0 ⊢
   omega
 obtain ⟨kp,hkp⟩:=h4p.1
 obtain ⟨kq,hkq⟩:=h4p.2
 obtain ⟨U,hPU⟩:(X-C x) ^ p∣P:=pow_rootMultiplicity_dvd P x
 obtain ⟨V,hQV⟩:(X-C x) ^ q∣Q:=pow_rootMultiplicity_dvd Q x
 have hP':(X-C x) ^ p∣P.derivative:=by
  rw[hPU,hkp,uvl];exact dvd_mul_right _ _
 have hQ':(X-C x) ^ q∣Q.derivative:=by
  rw[hQV,hkq,uvl];exact dvd_mul_right _ _
 have hP2:(X-C x) ^ p∣hasseDeriv 2 P:=by
  rw[hPU,hkp,uyw];exact dvd_mul_right _ _
 have hQ2:(X-C x) ^ q∣hasseDeriv 2 Q:=by
  rw[hQV,hkq,uyw];exact dvd_mul_right _ _
 have hP:(X-C x) ^ p∣P:=⟨U,hPU⟩
 have hQ:(X-C x) ^ q∣Q:=⟨V,hQV⟩
 have hW:(X-C x) ^ (p+q)∣hasseW P Q:=by
  unfold hasseW;rw[derivative_mul,pow_add]
  exact dvd_add (mul_dvd_mul hP' hQ) (mul_dvd_mul hP hQ')
 have hT:(X-C x) ^ (p+q)∣hasseT P Q:=by
  unfold hasseT;rw[pow_add]
  exact dvd_add (mul_dvd_mul hP2 hQ) (mul_dvd_mul hP hQ2)
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have hJP:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul hJ hP
 have hJ'P:(X-C x) ^ (μ-1+p)∣J.derivative*P:=by
  rw[pow_add];exact mul_dvd_mul (u6o x μ J hJ) hP
 have hJP':(X-C x) ^ (μ+p)∣J*P.derivative:=by
  rw[pow_add];exact mul_dvd_mul hJ hP'
 have hdvd_gen:(X-C x) ^ (μ-1+2*p+q)∣hasseRNum J E P Q:=by
  unfold hasseRNum
  refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  ·have h1:=mul_dvd_mul hT hJP
   rw[<- pow_add,<- mul_assoc] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hW (dvd_add hJ'P ((pow_dvd_pow _ (by omega)).trans hJP'))
   rw[<- pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
  ·have h3:(X-C x) ^ ((p+q)+(μ+p))∣hasseW P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul hW hJP
   have h4':(X-C x) ^ ((p+q)+(μ+p))∣hasseD 2 J E*hasseW P Q*J*P:=by
    have:=dvd_mul_of_dvd_right h3 (hasseD 2 J E)
    simpa only [mul_assoc] using this
   exact (pow_dvd_pow _ (by omega)).trans h4'
 have hle_gen:=(le_rootMultiplicity_iff hnum_ne).mpr hdvd_gen
 dsimp only[b]
 refine ⟨?_,?_⟩
 ·rw[hord,habs];dsimp only[μ,p,q] at hle_gen;omega
 ·intro hμ0
  have hdvd0:(X-C x) ^ (2*p+q)∣hasseRNum J E P Q:=by
   unfold hasseRNum
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have h1:=mul_dvd_mul hT hP
    rw[<- pow_add] at h1
    have h1':(X-C x) ^ (p+q+p)∣hasseT P Q*J*P:=by
     rw[mul_right_comm];exact dvd_mul_of_dvd_left h1 J
    exact (pow_dvd_pow _ (by omega)).trans h1'
   ·have h2:(X-C x) ^ p∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_right hP' _)
    have h2':=mul_dvd_mul hW h2
    rw[<- pow_add] at h2'
    exact (pow_dvd_pow _ (by omega)).trans h2'
   ·have h3:(X-C x) ^ (p+q+p)∣hasseD 2 J E*hasseW P Q*J*P:=by
     have:=mul_dvd_mul hW hP
     rw[<- pow_add] at this
     have h3':=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left this J) (hasseD 2 J E)
     simpa only [mul_assoc,mul_left_comm,mul_comm] using h3'
    exact (pow_dvd_pow _ (by omega)).trans h3
  have hle0:=(le_rootMultiplicity_iff hnum_ne).mpr hdvd0
  rw[hord,habs]
  dsimp only[μ,p,q] at hle0 hμ0 ⊢
  omega
theorem uAFq (x:F) {J E P Q:F[X]}
 (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
 (Rn:hasseR J E P Q≠0)
 (hJ1:J.rootMultiplicity x=1)
 (hb_pos:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))
 (hb_mod1:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=1) :
 0<=ord x (hasseR J E P Q) -
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have hnum_ne:hasseRNum J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have hq0:Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn cop with hp0 | hq0
  ·omega
  ·exact hq0
 have hp_mod:P.rootMultiplicity x % 4=1:=by omega
 let k:=P.rootMultiplicity x/4
 have hp_eq:P.rootMultiplicity x=4*k+1:=by omega
 set π:F[X]:=X-C x
 have hπ_d:π.derivative=1:=derivative_X_sub_C x
 have hπ_4d:∀ u:F[X],(π ^ (4*k)*u).derivative=π ^ (4*k)*u.derivative:=
  uvl x k
 have hπ_4h:∀ u:F[X],hasseDeriv 2 (π ^ (4*k)*u)=π ^ (4*k)*hasseDeriv 2 u:=
  uyw x k
 have hπ_1h:∀ u:F[X],hasseDeriv 2 (π*u)=u.derivative+π*hasseDeriv 2 u:=
  uAFn x
 obtain ⟨J₀,hJ_eq⟩:π∣J:=by
  have:=pow_rootMultiplicity_dvd J x;rwa [hJ1,pow_one] at this
 obtain ⟨P₀,hP_eq⟩:π ^ (4*k+1)∣P:=by
  have:=pow_rootMultiplicity_dvd P x;rwa [hp_eq] at this
 have hP_fact:P=π ^ (4*k)*(π*P₀):=by rw[hP_eq];ring
 have hJ':J.derivative=J₀+π*J₀.derivative:=by
  rw[hJ_eq,derivative_mul,hπ_d,one_mul]
 have hJ2:hasseDeriv 2 J=J₀.derivative+π*hasseDeriv 2 J₀:=by
  rw[hJ_eq,hπ_1h]
 have hP':P.derivative=π ^ (4*k)*(P₀+π*P₀.derivative):=by
  rw[hP_fact,hπ_4d,derivative_mul,hπ_d,one_mul]
 have hP2:hasseDeriv 2 P=π ^ (4*k)*(P₀.derivative+π*hasseDeriv 2 P₀):=by
  rw[hP_fact,hπ_4h,hπ_1h]
 have hD1:hasseD 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold hasseD;rw[hasseDeriv_one,hJ',hJ_eq];ring
 have hD2:hasseD 2 J E=E*J₀.derivative+π*(E*hasseDeriv 2 J₀+J₀*hasseDeriv 2 E):=by
  unfold hasseD;rw[hJ2,hJ_eq];ring
 have hW:hasseW P Q=π ^ (4*k)*(P₀*Q+π*(P₀.derivative*Q+P₀*Q.derivative)):=by
  unfold hasseW;rw[derivative_mul,hP',hP_fact];ring
 have hT:hasseT P Q=π ^ (4*k)*(P₀.derivative*Q+π*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q)):=by
  unfold hasseT;rw[hP2,hP_fact];ring
 have hJP_sum:J.derivative*P+J*P.derivative=
  π ^ (4*k+2)*(J₀.derivative*P₀+J₀*P₀.derivative):=by
  rw[hJ',hP',hJ_eq,hP_fact]
  linear_combination CharTwo.two_eq_zero (R:=F[X])*(π ^ (4*k+1)*J₀*P₀)
 have hJP:J*P=π ^ (4*k+2)*(J₀*P₀):=by
  rw[hJ_eq,hP_fact];ring
 let A1:=E*J₀.derivative+J₀*E.derivative
 let A2:=E*hasseDeriv 2 J₀+J₀*hasseDeriv 2 E
 let Bw:=P₀.derivative*Q+P₀*Q.derivative
 let Bt:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q
 let Cjp:=J₀.derivative*P₀+J₀*P₀.derivative
 have hR_factor:hasseRNum J E P Q=
  π ^ (8*k+3)*(
   (E*J₀)*(Bt*(J₀*P₀)+Bw*Cjp) +
   A1*((P₀.derivative*Q+π*Bt)*(J₀*P₀)+(P₀*Q+π*Bw)*Cjp) +
   (E*J₀.derivative)*(Bw*(J₀*P₀)) +
   A2*((P₀*Q+π*Bw)*(J₀*P₀))):=by
  unfold hasseRNum
  rw[mul_assoc (hasseT P Q) J P,mul_assoc (hasseD 2 J E*hasseW P Q) J P,
   hD1,hD2,hW,hT,hJP_sum,hJP]
  dsimp only[A1,A2,Bw,Bt,Cjp]
  linear_combination
   CharTwo.two_eq_zero (R:=F[X]) *
    (π ^ (8*k+2)*(E*J₀ ^ 2*P₀*P₀.derivative*Q +
     E*J₀*J₀.derivative*P₀ ^ 2*Q))
 have hdvd:π ^ (8*k+3)∣hasseRNum J E P Q:=⟨_,hR_factor⟩
 have hle:8*k+3<=(hasseRNum J E P Q).rootMultiplicity x:=
  (le_rootMultiplicity_iff hnum_ne).mpr hdvd
 have hord:ord x (hasseR J E P Q)=
  ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
   ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[<- map_mul,uo4 x hnum_ne (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have habs:=u1c x Pn Qn cop
 rw[hord,habs,hJ1,hq0,hp_eq]
 omega
theorem uAzl (x:F) {J E P Q:F[X]}
 (Jn:J≠0) (En:E≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
 (hJ1:J.rootMultiplicity x=1) (hE0:E.rootMultiplicity x=0)
 (hb_pos:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))
 (hb_mod:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=2\/
  ((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=3) :
 hasseR J E P Q≠0:=by
 rw[uw1 J E P Q Jn Pn]
 have hq0:Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn cop with hp0 | hq0
  ·omega
  ·exact hq0
 set π:F[X]:=X-C x
 have hπ_ne:π≠0:=X_sub_C_ne_zero x
 have hπ_d:π.derivative=1:=derivative_X_sub_C x
 have hπ_eval:π.eval x=0:=by simp[π]
 obtain ⟨J₀,hJ_eq,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
 rw[hJ1,pow_one] at hJ_eq
 have hJ₀_eval:J₀.eval x≠0:=fun h => hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have hE_eval:E.eval x≠0:=fun h => by
  have:1<=E.rootMultiplicity x:=
   (le_rootMultiplicity_iff En).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have hQ_eval:Q.eval x≠0:=fun h => by
  have:1<=Q.rootMultiplicity x:=
   (le_rootMultiplicity_iff Qn).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain ⟨P₀,hP_eq,hP₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 have hP₀_eval:P₀.eval x≠0:=fun h => hP₀_ndvd (dvd_iff_isRoot.mpr h)
 have hlead_ne:(E*J₀ ^ 2*P₀ ^ 2*Q).eval x≠0:=by
  simp only[eval_mul,eval_pow]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hE_eval (pow_ne_zero 2 hJ₀_eval))
   (pow_ne_zero 2 hP₀_eval)) hQ_eval
 have hJ':J.derivative=J₀+π*J₀.derivative:=by
  rw[hJ_eq,derivative_mul,hπ_d,one_mul]
 have hD1:hasseD 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold hasseD;rw[hasseDeriv_one,hJ',hJ_eq];ring
 let k:=P.rootMultiplicity x/4
 have hπ_4d:∀ u:F[X],(π ^ (4*k)*u).derivative=π ^ (4*k)*u.derivative:=
  uvl x k
 have hπ_4h:∀ u:F[X],hasseDeriv 2 (π ^ (4*k)*u)=π ^ (4*k)*hasseDeriv 2 u:=
  uyw x k
 rcases hb_mod with hmod2 | hmod3
 ·have hp_eq:P.rootMultiplicity x=4*k+2:=by omega
  rw[hp_eq] at hP_eq
  have hP_fact:P=π ^ (4*k)*(π ^ 2*P₀):=by rw[hP_eq];ring
  have hP':P.derivative=π ^ (4*k+2)*P₀.derivative:=by
   rw[hP_fact,hπ_4d,derivative_mul,derivative_pow,hπ_d,mul_one,map_natCast]
   have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
   rw[h2,zero_mul,zero_mul,zero_add]
   ring
  have hP2:hasseDeriv 2 P=π ^ (4*k)*(P₀+π ^ 2*hasseDeriv 2 P₀):=by
   rw[hP_fact,hπ_4h,uAUH]
  have hW:hasseW P Q=π ^ (4*k+2)*(P₀.derivative*Q+P₀*Q.derivative):=by
   unfold hasseW;rw[derivative_mul,hP',hP_fact];ring
  have hT:hasseT P Q=π ^ (4*k)*(P₀*Q+π ^ 2*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q)):=by
   unfold hasseT;rw[hP2,hP_fact];ring
  have hJP:J*P=π ^ (4*k+3)*(J₀*P₀):=by rw[hJ_eq,hP_fact];ring
  have hJP_sum:J.derivative*P+J*P.derivative=
   π ^ (4*k+2)*(J₀*P₀+π*(J₀.derivative*P₀+J₀*P₀.derivative)):=by
   rw[hJ',hP',hJ_eq,hP_fact];ring
  let A1:=E*J₀.derivative+J₀*E.derivative
  let Bw:=P₀.derivative*Q+P₀*Q.derivative
  let Bt:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q
  let Cjp:=J₀.derivative*P₀+J₀*P₀.derivative
  let rest:=
   (E*J₀)*(π*Bt*(J₀*P₀)) +
   A1*((P₀*Q+π ^ 2*Bt)*(J₀*P₀)) +
   (E*J₀+π*A1)*(Bw*(J₀*P₀+π*Cjp)) +
   π*(hasseD 2 J E*Bw*(J₀*P₀))
  have hR:hasseRNum J E P Q=π ^ (8*k+3)*(E*J₀ ^ 2*P₀ ^ 2*Q+π*rest):=by
   unfold hasseRNum
   rw[hD1,hT,hW,hJP_sum,mul_assoc (π ^ (4*k)*_),mul_assoc (hasseD 2 J E*_),hJP]
   dsimp only[rest,A1,Bw,Bt,Cjp]
   ring
  intro hzero
  rw[hR] at hzero
  have hfac:=(mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hπ_ne)
  have hev:=congrArg (Polynomial.eval x) hfac
  rw[eval_add,eval_mul (p:=π),hπ_eval,zero_mul,add_zero,eval_zero] at hev
  exact hlead_ne hev
 ·have hp_eq:P.rootMultiplicity x=4*k+3:=by omega
  rw[hp_eq] at hP_eq
  have hP_fact:P=π ^ (4*k)*(π ^ 3*P₀):=by rw[hP_eq];ring
  have hP':P.derivative=π ^ (4*k+2)*(P₀+π*P₀.derivative):=by
   rw[hP_fact,hπ_4d,derivative_mul,derivative_pow,hπ_d,mul_one,map_natCast]
   have h3:((3:ℕ):F[X])=1:=by
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero
    push_cast;linear_combination h2
   rw[h3,one_mul]
   ring
  have hP2:hasseDeriv 2 P=π ^ (4*k+1)*(P₀+π*P₀.derivative+π ^ 2*hasseDeriv 2 P₀):=by
   rw[hP_fact,hπ_4h,uAhC]
   ring
  have hW:hasseW P Q=π ^ (4*k+2)*(P₀*Q+π*(P₀.derivative*Q+P₀*Q.derivative)):=by
   unfold hasseW;rw[derivative_mul,hP',hP_fact];ring
  have hT:hasseT P Q=π ^ (4*k+1) *
   (P₀*Q+π*(P₀.derivative*Q+π*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q))):=by
   unfold hasseT;rw[hP2,hP_fact];ring
  have hJP:J*P=π ^ (4*k+4)*(J₀*P₀):=by rw[hJ_eq,hP_fact];ring
  have hJP_sum:J.derivative*P+J*P.derivative=
   π ^ (4*k+4)*(J₀.derivative*P₀+J₀*P₀.derivative):=by
   rw[hJ',hP',hJ_eq,hP_fact]
   linear_combination CharTwo.two_eq_zero (R:=F[X])*(π ^ (4*k+3)*J₀*P₀)
  let A1:=E*J₀.derivative+J₀*E.derivative
  let Bw:=P₀.derivative*Q+P₀*Q.derivative
  let Bt:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q
  let Cjp:=J₀.derivative*P₀+J₀*P₀.derivative
  let rest:=
   (E*J₀)*((P₀.derivative*Q+π*Bt)*(J₀*P₀)) +
   A1*((P₀*Q+π*(P₀.derivative*Q+π*Bt))*(J₀*P₀)) +
   (E*J₀+π*A1)*((P₀*Q+π*Bw)*Cjp) +
   hasseD 2 J E*(P₀*Q+π*Bw)*(J₀*P₀)
  have hR:hasseRNum J E P Q=π ^ (8*k+5)*(E*J₀ ^ 2*P₀ ^ 2*Q+π*rest):=by
   unfold hasseRNum
   rw[hD1,hT,hW,hJP_sum,mul_assoc (π ^ (4*k+1)*_),mul_assoc (hasseD 2 J E*_),hJP]
   dsimp only[rest,A1,Bw,Bt,Cjp]
   ring
  intro hzero
  rw[hR] at hzero
  have hfac:=(mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hπ_ne)
  have hev:=congrArg (Polynomial.eval x) hfac
  rw[eval_add,eval_mul (p:=π),hπ_eval,zero_mul,add_zero,eval_zero] at hev
  exact hlead_ne hev
theorem u2H (x:F) {J E P Q:F[X]}
 (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
 (Rn:hasseR J E P Q≠0)
 (hb0:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0) :
 let ν:=(P+Q).rootMultiplicity x
 (1<=ν->(ν:ℤ)-2<=ord x (hasseR J E P Q))/\
 (4<=ν->3<=ord x (hasseR J E P Q)):=by
 intro ν
 have hnum_ne:hasseRNum J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have hpq0:P.rootMultiplicity x=0/\Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn cop with hp0 | hq0<;>exact ⟨by omega,by omega⟩
 have hord:ord x (hasseR J E P Q)=
  ((hasseRNum J E P Q).rootMultiplicity x:ℤ)-(J.rootMultiplicity x:ℤ):=by
  unfold hasseR
  rw[<- map_mul,uo4 x hnum_ne (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn),hpq0.1]
  push_cast;ring
 have hW_eq:hasseW P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold hasseW;rw[derivative_mul,derivative_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have hT_eq:hasseT P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
  unfold hasseT;rw[map_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
 let μ:=J.rootMultiplicity x
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have hJ':(X-C x) ^ (μ-1)∣J.derivative:=u6o x μ J hJ
 have hS:(X-C x) ^ ν∣P+Q:=pow_rootMultiplicity_dvd (P+Q) x
 constructor
 ·intro hν1
  have hW:(X-C x) ^ (ν-1)∣hasseW P Q:=by
   rw[hW_eq]
   exact dvd_add
    (dvd_mul_of_dvd_left (u6o x ν (P+Q) hS) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hS) _)
  have hT:(X-C x) ^ (ν-2)∣hasseT P Q:=by
   rw[hT_eq]
   exact dvd_add
    (dvd_mul_of_dvd_left (uAdv x ν (P+Q) hS) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 2)).trans hS) _)
  have hdvd:(X-C x) ^ (μ+ν-2)∣hasseRNum J E P Q:=by
   unfold hasseRNum
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have h1:=dvd_mul_of_dvd_left (mul_dvd_mul hT hJ) P
    rw[<- pow_add] at h1
    exact (pow_dvd_pow _ (by omega)).trans h1
   ·have h2:(X-C x) ^ (μ-1)∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_left hJ' _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hJ) _)
    have h2':=mul_dvd_mul hW h2
    rw[<- pow_add] at h2'
    exact (pow_dvd_pow _ (by omega)).trans h2'
   ·have h3:(X-C x) ^ ((ν-1)+μ)∣hasseW P Q*J:=by
     rw[pow_add];exact mul_dvd_mul hW hJ
    have h4:(X-C x) ^ ((ν-1)+μ)∣hasseD 2 J E*hasseW P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (hasseD 2 J E)) P
     simpa only [mul_assoc] using this
    exact (pow_dvd_pow _ (by omega)).trans h4
  have hle:=(le_rootMultiplicity_iff hnum_ne).mpr hdvd
  rw[hord];dsimp only[μ,ν] at hle ⊢;omega
 ·intro hν4
  obtain ⟨U,hU⟩:(X-C x) ^ 4∣P+Q:=(pow_dvd_pow _ hν4).trans hS
  have hS':(X-C x) ^ 4∣(P+Q).derivative:=by
   rw[hU,show (4:ℕ)=4*1 by decide,uvl]
   exact dvd_mul_right _ _
  have hS2:(X-C x) ^ 4∣hasseDeriv 2 (P+Q):=by
   rw[hU,show (4:ℕ)=4*1 by decide,uyw]
   exact dvd_mul_right _ _
  have hW4:(X-C x) ^ 4∣hasseW P Q:=by
   rw[hW_eq]
   exact dvd_add (dvd_mul_of_dvd_left hS' _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have hT4:(X-C x) ^ 4∣hasseT P Q:=by
   rw[hT_eq]
   exact dvd_add (dvd_mul_of_dvd_left hS2 _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have hdvd:(X-C x) ^ (μ+3)∣hasseRNum J E P Q:=by
   unfold hasseRNum
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have h1:=dvd_mul_of_dvd_left (mul_dvd_mul hT4 hJ) P
    rw[<- pow_add] at h1
    exact (pow_dvd_pow _ (by omega)).trans h1
   ·have h2:(X-C x) ^ (μ-1)∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_left hJ' _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hJ) _)
    have h2':=mul_dvd_mul hW4 h2
    rw[<- pow_add] at h2'
    exact (pow_dvd_pow _ (by omega)).trans h2'
   ·have h3:(X-C x) ^ (4+μ)∣hasseW P Q*J:=by
     rw[pow_add];exact mul_dvd_mul hW4 hJ
    have h4:(X-C x) ^ (4+μ)∣hasseD 2 J E*hasseW P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (hasseD 2 J E)) P
     simpa only [mul_assoc] using this
    exact (pow_dvd_pow _ (by omega)).trans h4
  have hle:=(le_rootMultiplicity_iff hnum_ne).mpr hdvd
  rw[hord];dsimp only[μ] at hle ⊢;omega
theorem uAzn (x:F) {J E P Q:F[X]}
 (Jn:J≠0) (En:E≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
 (Wn:hasseW P Q≠0) (Rz:hasseR J E P Q=0)
 (hJ1:J.rootMultiplicity x=1) (hE0:E.rootMultiplicity x=0)
 (hb0:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0) :
 let ν:=(P+Q).rootMultiplicity x
 (1<=ν->2<=((hasseW P Q).rootMultiplicity x:ℤ))/\
 (4<=ν->6<=((hasseW P Q).rootMultiplicity x:ℤ)):=by
 intro ν
 have hnum_zero:hasseRNum J E P Q=0:=by
  by_contra hne
  exact (uw1 J E P Q Jn Pn).mpr hne Rz
 have hpq0:P.rootMultiplicity x=0/\Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn cop with hp0 | hq0<;>exact ⟨by omega,by omega⟩
 set π:F[X]:=X-C x
 have hπ_ne:π≠0:=X_sub_C_ne_zero x
 have hπ_d:π.derivative=1:=derivative_X_sub_C x
 have hπ_eval:π.eval x=0:=by simp[π]
 obtain ⟨J₀,hJ_eq,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
 rw[hJ1,pow_one] at hJ_eq
 have hJ₀_eval:J₀.eval x≠0:=fun h => hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have hE_eval:E.eval x≠0:=fun h => by
  have:1<=E.rootMultiplicity x:=
   (le_rootMultiplicity_iff En).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have hP_eval:P.eval x≠0:=fun h => by
  have:1<=P.rootMultiplicity x:=
   (le_rootMultiplicity_iff Pn).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have hJ':J.derivative=J₀+π*J₀.derivative:=by
  rw[hJ_eq,derivative_mul,hπ_d,one_mul]
 have hD1:hasseD 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold hasseD;rw[hasseDeriv_one,hJ',hJ_eq];ring
 let A1:=E*J₀.derivative+J₀*E.derivative
 have hstep:∀ m:ℕ,π ^ m∣hasseT P Q->π ^ m∣hasseW P Q->π ^ (m+1)∣hasseW P Q:=by
  intro m hTm hWm
  obtain ⟨W₀,hW_eq⟩:=hWm
  obtain ⟨T₀,hT_eq⟩:=hTm
  have hsplit:hasseRNum J E P Q=
   π ^ m*(E*J₀ ^ 2*P*W₀ +
    π*((E*J₀+π*A1)*(T₀*J₀*P+W₀*(J₀.derivative*P+J₀*P.derivative)) +
     A1*(W₀*J₀*P)+hasseD 2 J E*W₀*J₀*P)):=by
   unfold hasseRNum
   rw[hD1,hW_eq,hT_eq,hJ']
   conv_lhs =>
    arg 1;arg 2;arg 1;arg 1;arg 2
    rw[hJ_eq]
   conv_lhs =>
    arg 1;arg 2;arg 2;arg 2;arg 2;arg 1
    rw[hJ_eq]
   conv_lhs =>
    arg 2;arg 1;arg 2
    rw[hJ_eq]
   dsimp only[A1]
   ring
  rw[hnum_zero] at hsplit
  have hfac:=(mul_eq_zero.mp hsplit.symm).resolve_left (pow_ne_zero m hπ_ne)
  have hev:=congrArg (Polynomial.eval x) hfac
  rw[eval_add,eval_mul (p:=π),hπ_eval,zero_mul,add_zero,eval_zero] at hev
  have hW₀_eval:W₀.eval x=0:=by
   rw[eval_mul] at hev
   rcases mul_eq_zero.mp hev with h1 | h2
   ·exfalso
    simp only[eval_mul,eval_pow] at h1
    exact mul_ne_zero (mul_ne_zero hE_eval (pow_ne_zero 2 hJ₀_eval)) hP_eval h1
   ·exact h2
  obtain ⟨W₁,hW₁⟩:=dvd_iff_isRoot.mpr hW₀_eval
  refine ⟨W₁,?_⟩
  rw[hW_eq,hW₁];ring
 have hevW:=uAFo x P Q Wn
 constructor
 ·intro _
  have h1:π ^ 1∣hasseW P Q:=hstep 0 (by simp) (by simp)
  have hle:1<=(hasseW P Q).rootMultiplicity x:=(le_rootMultiplicity_iff Wn).mpr h1
  omega
 ·intro hν4
  have hS:π ^ 4∣P+Q:=(pow_dvd_pow _ hν4).trans (pow_rootMultiplicity_dvd (P+Q) x)
  obtain ⟨U,hU⟩:=hS
  have hS':π ^ 4∣(P+Q).derivative:=by
   rw[hU,show (4:ℕ)=4*1 by decide,uvl]
   exact dvd_mul_right _ _
  have hS2:π ^ 4∣hasseDeriv 2 (P+Q):=by
   rw[hU,show (4:ℕ)=4*1 by decide,uyw]
   exact dvd_mul_right _ _
  have hW4:π ^ 4∣hasseW P Q:=by
   have hW_eq:hasseW P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
    unfold hasseW;rw[derivative_mul,derivative_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
   rw[hW_eq]
   exact dvd_add (dvd_mul_of_dvd_left hS' _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have hT4:π ^ 4∣hasseT P Q:=by
   have hT_eq:hasseT P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
    unfold hasseT;rw[map_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
   rw[hT_eq]
   exact dvd_add (dvd_mul_of_dvd_left hS2 _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have h5:π ^ 5∣hasseW P Q:=hstep 4 hT4 hW4
  have hle:5<=(hasseW P Q).rootMultiplicity x:=(le_rootMultiplicity_iff Wn).mpr h5
  omega
omit [CharP F 2] in
theorem uDcx (J E P Q:F[X])
 (Jn:J≠0) (Pn:P≠0) (Rn:hasseR J E P Q≠0) :
 spatialDegree (hasseR J E P Q)<=
  max ((hasseD 1 J E).natDegree:ℤ) ((hasseD 2 J E).natDegree:ℤ) +
   (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
 have hnum_ne:hasseRNum J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have hdeg:spatialDegree (hasseR J E P Q)=
  ((hasseRNum J E P Q).natDegree:ℤ)-((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  unfold hasseR
  rw[<- map_mul,ufz (ι_ne_zero hnum_ne) (ι_ne_zero (mul_ne_zero Jn Pn)),
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul Jn Pn]
  push_cast;ring
 rw[hdeg]
 let dD:=max (hasseD 1 J E).natDegree (hasseD 2 J E).natDegree
 have hT_deg:(hasseT P Q).natDegree<=P.natDegree+Q.natDegree:=by
  unfold hasseT
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·exact natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_hasseDeriv_le 2 P) _)
  ·exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_hasseDeriv_le 2 Q) _)
 have hW_deg:(hasseW P Q).natDegree<=P.natDegree+Q.natDegree:=by
  unfold hasseW
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have hJP_deg:(J*P).natDegree<=J.natDegree+P.natDegree:=natDegree_mul_le
 have hJP'_deg:(J.derivative*P+J*P.derivative).natDegree<=J.natDegree+P.natDegree:=by
  rw[<- derivative_mul]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have hnum_deg:(hasseRNum J E P Q).natDegree<=dD+(P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
  unfold hasseRNum
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·refine natDegree_mul_le.trans ?_
   have h1:(hasseD 1 J E).natDegree<=dD:=le_max_left _ _
   have h2:(hasseT P Q*J*P+hasseW P Q*(J.derivative*P+J*P.derivative)).natDegree<=
    (P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·rw[mul_assoc]
     exact natDegree_mul_le.trans (Nat.add_le_add hT_deg hJP_deg)
    ·exact natDegree_mul_le.trans (Nat.add_le_add hW_deg hJP'_deg)
   omega
  ·have h1:(hasseD 2 J E).natDegree<=dD:=le_max_right _ _
   have h2:(hasseD 2 J E*hasseW P Q*J*P).natDegree<=
    (hasseD 2 J E).natDegree+(hasseW P Q).natDegree+(J*P).natDegree:=by
    rw[mul_assoc (hasseD 2 J E*hasseW P Q)]
    exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
   omega
 have hcast:((hasseRNum J E P Q).natDegree:ℤ)<=
  (dD:ℤ)+((P.natDegree:ℤ)+(Q.natDegree:ℤ))+((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  exact_mod_cast hnum_deg
 have hdD_cast:(dD:ℤ)=max ((hasseD 1 J E).natDegree:ℤ) ((hasseD 2 J E).natDegree:ℤ):=by
  dsimp only[dD];push_cast;rfl
 linarith only[hcast,hdD_cast]
omit [CharP F 2] in
theorem uCNW [IsAlgClosed F] (J E P Q:F[X])
 (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
 (Rn:hasseR J E P Q≠0) (S:Finset F)
 (hR_sub:terminalSupport (hasseR J E P Q) ⊆ S)
 (hP_sub:P.roots.toFinset ⊆ S) (hQ_sub:Q.roots.toFinset ⊆ S) :
 (∑ x∈S,(ord x (hasseR J E P Q) -
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|))<=
  max ((hasseD 1 J E).natDegree:ℤ) ((hasseD 2 J E).natDegree:ℤ):=by
 rw[Finset.sum_sub_distrib,ucW _ S hR_sub]
 have hsum_abs :
  (∑ x∈S,|(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|)=
   (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
  have hcongr:∀ x∈S,
   |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|=
    (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=
   fun x _ => u1c x Pn Qn cop
  rw[Finset.sum_congr rfl hcongr,Finset.sum_add_distrib,<- Nat.cast_sum,<- Nat.cast_sum,
   ujo P S hP_sub,ujo Q S hQ_sub]
 rw[hsum_abs]
 have hdeg:=uDcx J E P Q Jn Pn Rn
 linarith only[hdeg]
theorem utr [PerfectRing F 2] (root:FractionRing F[X]) (rn:root≠0) :
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 P≠0/\Q≠0/\IsCoprime P Q/\
 (∀ x:F,ord x root=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))/\
 (rationalDerivative root≠0->
  hasseW P Q≠0/\
  ∀ x:F,ord x (rationalDerivative root/root)=
   ((hasseW P Q).rootMultiplicity x:ℤ) - |ord x root|)/\
 (rationalDerivative root=0->∀ x:F,ord x root % 2=0)/\
 (root+1≠0->∀ x:F,ord x root=0->
  ord x (root+1)=((P+Q).rootMultiplicity x:ℤ)):=by
 intro P Q
 have hR_ne:ratModel root≠0:=(_root_.map_ne_zero ratModel).mpr rn
 have hP:P≠0:=RatFunc.num_ne_zero hR_ne
 have hQ:Q≠0:=(ratModel root).denom_ne_zero
 have hcop:IsCoprime P Q:=(ratModel root).isCoprime_num_denom
 have hroot_eq:root=algebraMap F[X] (FractionRing F[X]) P /
  algebraMap F[X] (FractionRing F[X]) Q:=by
  apply ratModel.injective
  rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
  exact (ratModel root).num_div_denom.symm
 have hord:∀ x:F,ord x root=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ):=
  fun _ => rfl
 refine ⟨hP,hQ,hcop,hord,?_,?_,?_⟩
 ·intro hdr
  have hd_eq:rationalDerivative root=
   algebraMap F[X] (FractionRing F[X]) (hasseW P Q) /
    (algebraMap F[X] (FractionRing F[X]) Q) ^ 2:=by
   rw[hroot_eq,uv8 P Q (ι_ne_zero hQ)]
   rfl
  have hWn:hasseW P Q≠0:=by
   intro hz
   apply hdr
   rw[hd_eq,hz,map_zero,zero_div]
  refine ⟨hWn,fun x => ?_⟩
  have hlog_eq:rationalDerivative root/root=
   algebraMap F[X] (FractionRing F[X]) (hasseW P Q) /
    algebraMap F[X] (FractionRing F[X]) (P*Q):=by
   rw[hd_eq,hroot_eq,map_mul]
   field_simp[ι_ne_zero hP,ι_ne_zero hQ]
  rw[hlog_eq,uo4 x hWn (mul_ne_zero hP hQ),
   rootMultiplicity_mul (mul_ne_zero hP hQ),hord x,u1c x hP hQ hcop]
  push_cast;ring
 ·intro hdr0 x
  have hd_eq:rationalDerivative root=
   algebraMap F[X] (FractionRing F[X]) (hasseW P Q) /
    (algebraMap F[X] (FractionRing F[X]) Q) ^ 2:=by
   rw[hroot_eq,uv8 P Q (ι_ne_zero hQ)]
   rfl
  have hW0:(P*Q).derivative=0:=by
   rw[hdr0] at hd_eq
   have h0:algebraMap F[X] (FractionRing F[X]) (hasseW P Q)=0:=
    (div_eq_zero_iff.mp hd_eq.symm).resolve_right (pow_ne_zero 2 (ι_ne_zero hQ))
   have hW0':hasseW P Q=0:=
    (IsFractionRing.injective F[X] (FractionRing F[X])) (by rw[h0,map_zero])
   exact hW0'
  by_contra hodd
  have hodd':(P*Q).rootMultiplicity x % 2=1:=by
   rw[rootMultiplicity_mul (mul_ne_zero hP hQ)]
   rw[hord x] at hodd
   omega
  exact ((u4G x (P*Q) (mul_ne_zero hP hQ)).1 hodd').1 hW0
 ·intro hr1 x h0
  have hadd_eq:root+1=
   algebraMap F[X] (FractionRing F[X]) (P+Q) /
    algebraMap F[X] (FractionRing F[X]) Q:=by
   rw[hroot_eq,map_add]
   field_simp[ι_ne_zero hQ]
  have hPQ_ne:P+Q≠0:=by
   intro hz;apply hr1;rw[hadd_eq,hz,map_zero,zero_div]
  have hq0:Q.rootMultiplicity x=0:=by
   rcases uxa x hP hQ hcop with hp0 | hq0
   ·rw[hord x] at h0;omega
   ·exact hq0
  rw[hadd_eq,uo4 x hPQ_ne hQ,hq0,Nat.cast_zero,sub_zero]
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uBFh (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
 (i:ℕ) :
 4*(2 ^ j*(hasseD i J e).natDegree)<=
  8*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ) ^ (j+2)=2 ^ j*4:=by rw[pow_add];rfl
 have hloc:J ^ (2 ^ (j+2))=Ndom*e ^ (2 ^ (j+2))+source:=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,<- pow_mul,<- pow_mul,<- hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin:∀ n:ℕ,Ndom.coeff n≠0->∃ r:ℕ,n=2 ^ r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have hcap:=uAg8 Ndom J e source j i hlin hloc
 have hden:B.den.natDegree=2 ^ j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[hden,<- sd]
 exact hcap
theorem u09 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
 (sites:Finset L) :
 4*(∑ x∈sites,uf0 j J x)<=
  4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have powEq:(2:ℕ) ^ (j+2)=H*4:=by unfold H;rw[pow_add];rfl
 have eq:source=Ndom*e ^ (2 ^ (j+2))+J ^ (2 ^ (j+2)):=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,<- pow_mul,<- pow_mul,<- powEq] at loc
  linear_combination -loc-(J ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨low,high,lo,hi,lin,split⟩:=usP (j+2) (by omega)
 have cap:=uASE (j+2) Ndom low high J e source ⟨lo,hi⟩ en lin split eq
 have hden:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have h4cap:4*(H*(J*e).derivative.natDegree)<=4*B.den.natDegree+Y₁.natDegree:=by
  have hmul:4*H*(source.natDegree/(2 ^ (j+2)))<=source.natDegree:=by
   have hsc:4*H=2 ^ (j+2):=by rw[powEq,mul_comm]
   rw[hsc]
   exact Nat.mul_div_le _ _
  have hmul2:=Nat.mul_le_mul_left (4*H) cap
  rw[Nat.mul_add] at hmul2
  have h1:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have h2:4*H*e.natDegree=4*B.den.natDegree:=by rw[hden];ring
  rw[h1,h2] at hmul2
  omega
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have J0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have e0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[<- Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[diff];exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have hmass:=uAd5 (J.map jK) (e.map jK) J0 e0 nz sites
 rw[diff,natDegree_map_eq_of_injective hjK] at hmass
 have hsum_eq :
  (∑ x∈sites,uf0 j J x)=
   ((H:ℤ)*(∑ x∈sites,(((J.map jK).rootMultiplicity x:ℤ) -
    ((J.map jK).rootMultiplicity x:ℤ) % 2))):=by
  unfold uf0
  rw[<- Finset.mul_sum]
 rw[hsum_eq]
 have h4capZ:4*((H:ℤ)*((J*e).derivative.natDegree:ℤ))<=
  4*(B.den.natDegree:ℤ)+(Y₁.natDegree:ℤ):=by
  exact_mod_cast h4cap
 have hstep:4*((H:ℤ)*(∑ x∈sites,(((J.map jK).rootMultiplicity x:ℤ) -
  ((J.map jK).rootMultiplicity x:ℤ) % 2)))<=
  4*((H:ℤ)*((J*e).derivative.natDegree:ℤ)):=by
  have h4H:(0:ℤ)<=4*(H:ℤ):=by positivity
  have h:=mul_le_mul_of_nonneg_left hmass h4H
  linarith only[h]
 exact hstep.trans h4capZ
theorem hasseD_map (i:ℕ) (J e:K[X]) :
 hasseD i (J.map jK) (e.map jK)=(hasseD i J e).map jK:=by
 unfold hasseD
 rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hasseDeriv_map,hasseDeriv_map]
theorem uAGf (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (Jn:J≠0)
 (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
 (root:EL) (rn:root≠0)
 (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
 (sites:Finset L)
 (hR_sub:terminalSupport (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) ⊆ sites)
 (hroot_sub:terminalSupport root ⊆ sites) :
 4*((2 ^ j:ℕ):ℤ) *
  (∑ x∈sites,(ord x (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) -
   |ord x root|))<=
  8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJn:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have hrel:=utr root rn
 obtain ⟨hPn,hQn,hcop,hord,_,_,_⟩:=hrel
 have hP_sub:P.roots.toFinset ⊆ sites:=Finset.subset_union_left.trans hroot_sub
 have hQ_sub:Q.roots.toFinset ⊆ sites:=Finset.subset_union_right.trans hroot_sub
 have hsum:=uCNW JL eL P Q hJn hPn hQn hcop hRn sites hR_sub hP_sub hQ_sub
 have hcongr:(∑ x∈sites,(ord x (hasseR JL eL P Q) - |ord x root|))=
  ∑ x∈sites,(ord x (hasseR JL eL P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|):=by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw[hord x]
 rw[hcongr]
 have hcap1:=uBFh A B j J e gd ed 1
 have hcap2:=uBFh A B j J e gd ed 2
 have hd1:(hasseD 1 JL eL).natDegree=(hasseD 1 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
 have hd2:(hasseD 2 JL eL).natDegree=(hasseD 2 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
 rw[hd1,hd2] at hsum
 have h4H:(0:ℤ)<=4*((2 ^ j:ℕ):ℤ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left hsum h4H
 have hmax:4*((2 ^ j:ℕ):ℤ) *
  max ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ)<=
  8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rcases le_total ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ) with h | h
  ·rw[max_eq_right h,mul_assoc];exact_mod_cast hcap2
  ·rw[max_eq_left h,mul_assoc];exact_mod_cast hcap1
 exact hmul.trans hmax
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.ufC
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubl ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
private theorem one_card (D:ubN) :
 (@Finset.filter I (fun i:I => D.k i=1) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n1:=by
 unfold ubN.n1
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter]
private theorem zero_card (D:ubN) :
 (@Finset.filter I (fun i:I => D.k i=0) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n0:=by
 unfold ubN.n0
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter]
noncomputable def uACS (D:ubN) (x:L):ℤ:=
 -13*udQ D x+28*u5m (fun i => D.k i=1) x+
  30*u5m (fun i => D.k i=0) x
theorem uDh7 (D:ubN) (cap:∀ i,D.k i<=3) (s:Finset L)
 (ht:uil D⊆s)
 (ho:uwH (fun i => D.k i=1)⊆s)
 (hz:uwH (fun i => D.k i=0)⊆s) :
 (∑ x∈s,uACS D x)=
  -13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ):=by
 unfold uACS
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum]
 rw[uo9 D cap s ht,uBOn _ _ ho,uBOn _ _ hz,one_card,zero_card]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
end UnitGroupOfNativeAlphaTerminalTransportBonuses6407
section UnitTDich60
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
section
private lemma uDzI (j:ℕ):((2^j:ℕ):ℤ) % 3≠0:=by
 induction j with
 | zero=> decide
 | succ j ih=>
  rw[pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  omega
lemma uBOg (r H:ℤ) (hH3:H % 3≠0):
 (3*r-2*H) % 3≠0:=by omega
lemma H_properties (j:ℕ) (hj:4<=j):
 let H:ℤ:=((2^j:ℕ):ℤ)
 16<=H/\16∣H/\H % 3≠0/\(H=16\/H=32\/64<=H):=by
 intro H
 have h16:(16:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) hj
 have hdvd:(16:ℕ)∣2^j:=by
  have:2^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,<- pow_add,Nat.add_sub_of_le hj]
  exact ⟨2^(j-4),this⟩
 have hcases:j=4\/j=5\/6<=j:=by omega
 refine ⟨by dsimp only[H];exact_mod_cast h16,by dsimp only[H];exact_mod_cast hdvd,
  uDzI j,?_⟩
 rcases hcases with rfl | rfl | h6
 ·left;decide
 ·right;left;decide
 ·right;right
  have h64:(64:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) h6
  dsimp only[H];exact_mod_cast h64
lemma unj (H G c:ℤ) (hH:16<=H) (hG0:0<=G)
 (hGdiv:H∣G) (hc:c=G-H*((G/H) % 2)):
 0<=c/\(G=0\/G=H\/2*H<=G)/\
 (2*H<=G->2*G<=3*c/\15*G+12*H<=30*c):=by
 obtain ⟨q,rfl⟩:=hGdiv
 have hHpos:0<H:=by linarith only[hH]
 have hq0:0<=q:=by nlinarith only[hHpos,hG0]
 have hdiv:H*q/H=q:=Int.mul_ediv_cancel_left q (ne_of_gt hHpos)
 rw[hdiv] at hc
 have hqmod:q % 2=0\/q % 2=1:=by omega
 refine ⟨?_,?_,?_⟩
 ·rcases hqmod with h | h
  ·rw[hc,h];nlinarith only[hHpos,hq0]
  ·have hq1:1<=q:=by omega
   rw[hc,h];nlinarith only[hHpos,hq1]
 ·have hq3:q=0\/q=1\/2<=q:=by omega
  rcases hq3 with rfl | rfl | h2
  ·left;ring
  ·right;left;ring
  ·right;right;nlinarith only[hHpos,h2]
 ·intro h2H
  have hq2:2<=q:=by nlinarith only[hHpos,h2H]
  have hcases:q=2\/q=3\/4<=q:=by omega
  rcases hcases with rfl | rfl | h4
  ·rw[hc];norm_num;constructor<;>linarith only[hHpos]
  ·rw[hc];norm_num;constructor<;>linarith only[hHpos]
  ·rcases hqmod with h | h<;>rw[hc,h]<;>constructor<;>nlinarith only[hHpos,h4]
lemma uod {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (pr:TerminalPointRows kind n):
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let δ:=kind.lowAllowance
 let v:=kind.threeCredit
 r=n.firstCoefficient+2*n.crossPolynomial/\
 0<=n.wronskianOrder/\
 -δ<=n.determinantRoot/\
 2*w-r-6*δ<=4*n.determinantRoot/\
 (2*w>r+2*δ->2*w-r+n.wronskianOrder-6*δ<=4*n.determinantRoot)/\
 (δ=0->n.finalSource=1->1<=r)/\
 (δ=0\/δ=1)/\
 (v=0\/v=1)/\
 (v=1->δ=0/\n.leading=1/\w+4<=2*n.determinantRoot/\
  1<=r/\n.effectivePole+4<=2*n.wronskianOrder)/\
 (0<n.secondNumerator->δ=1->n.finalSource=1):=by
 intro r w δ v
 have hr:r=n.firstCoefficient+2*n.crossPolynomial:=by
  have hD:=pr.D_eq;have hf:=pr.second_factor;dsimp only[r];omega
 have hθ0:0<=n.wronskianOrder:=by
  have h1:=pr.effective_pole_nonneg;have h2:=pr.effective_pole_cap;omega
 have hhp:n.effectivePole<=2*n.halfPole:=by
  unfold TerminalPointNumbers.halfPole;omega
 have hK_m:n.effectivePole-2*δ<=2*n.determinantRoot:=by
  have h1:=pr.determinant_lower;have h2:=pr.det_eq;dsimp only[δ];omega
 have hK_lo: -δ<=n.determinantRoot:=by
  have:=pr.effective_pole_nonneg;omega
 have hloss:n.shiftedLoss=2*w-r:=by
  have h1:=pr.loss;have h2:=pr.phi_eq;dsimp only[w,r];omega
 have hshift_gt:2*w>r+2*δ->
  2*w-r+n.wronskianOrder-6*δ<=4*n.determinantRoot:=by
  intro hgt
  have hsc:=pr.shift_cap
  rw[hloss] at hsc
  dsimp only[δ] at hgt ⊢
  have:2*w-r-2*kind.lowAllowance<=2*n.effectivePole-n.wronskianOrder:=by
   omega
  omega
 have hshift:2*w-r-6*δ<=4*n.determinantRoot:=by
  by_cases hgt:2*w>r+2*δ
  ·have:=hshift_gt hgt;omega
  ·omega
 have hδ01:δ=0\/δ=1:=by cases kind<;>simp[δ,TerminalSiteKind.lowAllowance]
 have hv01:v=0\/v=1:=by cases kind<;>simp[v,TerminalSiteKind.threeCredit]
 have he1:δ=0->n.finalSource=1->1<=r:=by
  intro hδ0 he1
  have ho:=pr.uiX
  have hf:=pr.second_factor
  have hC:=pr.cross_polynomial_nonneg
  dsimp only[δ] at hδ0
  omega
 have hv1:v=1->δ=0/\n.leading=1/\w+4<=2*n.determinantRoot/\
  1<=r/\n.effectivePole+4<=2*n.wronskianOrder:=by
  intro hv1
  have hkind:kind=.three:=by cases kind<;>simp_all [v,TerminalSiteKind.threeCredit]
  have hδ0:δ=0:=by subst hkind;rfl
  have ha1:=pr.three_leading hkind
  have hm2:=pr.three_middle hkind
  have hres:=pr.three_resultant hkind
  have hS:=pr.S_eq
  have hdet:=pr.det_eq
  have he:=pr.second_source_simple
  have hff:=pr.first_factor
  have hy:=pr.first_source_simple
  have hC:=pr.cross_polynomial_nonneg
  have hcap:=pr.three_effective_pole_cap hkind
  dsimp only[w]
  refine ⟨hδ0,ha1,?_,?_,hcap⟩
  ·omega
  ·omega
 have hGpos_δ1:0<n.secondNumerator->δ=1->n.finalSource=1:=by
  intro hGpos hδ1
  have hnode:kind.isNode=1:=by
   cases kind<;>simp_all [δ,TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode]
  have hy1:=pr.originY1 hnode
  rw[ite_eq_left hGpos] at hy1
  exact hy1
 exact ⟨hr,hθ0,hK_lo,hshift,hshift_gt,he1,hδ01,hv01,hv1,hGpos_δ1⟩
lemma ul6 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (pr:TerminalPointRows kind n) (hG:n.secondNumerator=0):
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let δ:=kind.lowAllowance
 let v:=kind.threeCredit
 0<=n.firstCoefficient/\
 0<=r/\
 (δ=1->n.finalSource=0)/\
 w<=r+δ/\
 (w<0->-w<=n.determinantRoot)/\
 (v=1->2<=r/\w<=0/\(w<0->1-w<=n.determinantRoot)):=by
 intro r w δ v
 obtain ⟨hr,_,hK_lo,_,_,_,hδ01,_,hv1,_⟩:=uod pr
 have hδ1_node:δ=1->kind.isNode=1:=by
  cases kind<;>simp[δ,TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode]
 have hδ1_e0:δ=1->n.finalSource=0:=by
  intro hδ1
  have hy1:=pr.originY1 (hδ1_node hδ1)
  rw[hG] at hy1
  simpa using hy1
 have ho0:0<=n.firstCoefficient:=by
  have hso:=pr.uiX
  have hsf:=pr.second_factor
  rcases hδ01 with hδ0 | hδ1
  ·omega
  ·have he0:=hδ1_e0 hδ1
   omega
 have hC0:=pr.cross_polynomial_nonneg
 have hu0:=pr.first_numerator_nonneg
 have ha0:=pr.leading_nonneg
 have hm0:=pr.middle_lower
 have hff:=pr.first_factor
 have hy:=pr.first_source_simple
 have he:=pr.second_source_simple
 have htri_p:=pr.polar_triangle
 have htri_r:=pr.root_triangle
 have hpol:=pr.polar_eq
 have hw_eq:=pr.w_eq
 have hphi:=pr.phi_eq
 have hsh:n.shiftedRoot=n.firstCoefficient+n.firstNumerator+n.crossPolynomial-w:=by
  dsimp only[w];omega
 have hpol':n.polarOrder=n.leading-2*w:=by
  rw[hpol];dsimp only[w];omega
 have hr0:0<=r:=by omega
 have hw_le:w<=r+δ:=by
  by_contra hgt
  push Not at hgt
  rcases hδ01 with hδ0 | hδ1
  ·have hK0:0<=n.determinantRoot:=by omega
   have hpol_lt_K:n.polarOrder<n.determinantRoot:=by omega
   have hsh_le_pol:n.shiftedRoot<=n.polarOrder:=by
    have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=htri_p
    omega
   have hforce:n.firstNumerator=0/\n.crossPolynomial=0/\n.middle=0/\
    n.initialSource=1/\w=r+1:=by omega
   have hmp:=pr.middle_plane
   have hcf:=pr.umD
   have hsf:=pr.second_factor
   have hD:=pr.D_eq
   have hwr:=pr.wronskian
   have hm_nn:=pr.effective_pole_nonneg
   have hhp0:0<=n.halfPole:=by unfold TerminalPointNumbers.halfPole;omega
   have hpb_le:2*n.middlePayment δ<=r+1:=by
    unfold TerminalPointNumbers.middlePayment
    dsimp only[δ] at hδ0 ⊢
    rw[hδ0,hforce.2.2.1,hwr,hforce.1]
    have:n.firstCoefficient=r:=by omega
    omega
   dsimp only[w,δ] at hforce hδ0 hpb_le ⊢
   rw[hδ0] at hmp hpb_le
   omega
  ·have hK1: -1<=n.determinantRoot:=by omega
   have ha_cap:n.leading<=2*n.firstCoefficient+1+(if 0<n.firstNumerator then 1 else 0):=by
    have hy0:=pr.originY (hδ1_node hδ1)
    split_ifs at hy0 ⊢<;>omega
   have hpol_lt_K:n.polarOrder<n.determinantRoot:=by
    split_ifs at ha_cap<;>omega
   have hpol_lt_sh:n.polarOrder<n.shiftedRoot:=by
    split_ifs at ha_cap<;>omega
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=htri_p
   omega
 have hw_neg:w<0->-w<=n.determinantRoot:=by
  intro hneg
  have:min n.polarOrder n.shiftedRoot<=n.determinantRoot:=htri_r
  omega
 have hv1_A:v=1->2<=r/\w<=0/\(w<0->1-w<=n.determinantRoot):=by
  intro hv
  have hkind:kind=.three:=by cases kind<;>simp_all [v,TerminalSiteKind.threeCredit]
  have hnode:kind.isNode=1:=by subst hkind;rfl
  have hδ0:δ=0:=by subst hkind;rfl
  have he0:n.finalSource=0:=by
   have hy1:=pr.originY1 hnode;rw[hG] at hy1;simpa using hy1
  have ha1:=pr.three_leading hkind
  have hm2:=pr.three_middle hkind
  have hsf:=pr.second_factor
  have ho2:2<=n.firstCoefficient:=by omega
  have hr2:2<=r:=by omega
  have hm_zero:n.effectivePole=0:=by
   by_contra hne
   have hmpos:0<n.effectivePole:=by have:=pr.effective_pole_nonneg;omega
   have hqf:=pr.quartic_first hmpos
   have hql:=pr.quartic_limit
   rw[hnode,hG] at hqf hql
   dsimp only[δ] at hδ0
   rw[hδ0] at hqf hql
   omega
  have hw0:w<=0:=by
   have hpl:=pr.polar_lower
   have hhp0:n.halfPole=0:=by unfold TerminalPointNumbers.halfPole;rw[hm_zero];decide
   have hwr:=pr.wronskian
   dsimp only[δ] at hδ0
   rw[hhp0,hm_zero,hδ0,ha1] at hpl
   dsimp only[w]
   omega
  have hw_neg3:w<0->1-w<=n.determinantRoot:=by
   intro hneg
   have:min n.polarOrder n.shiftedRoot<=n.determinantRoot:=htri_r
   omega
  exact ⟨hr2,hw0,hw_neg3⟩
 exact ⟨ho0,hr0,hδ1_e0,hw_le,hw_neg,hv1_A⟩
lemma unb {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (pr:TerminalPointRows kind n) (hG:0<n.secondNumerator)
 (hC:n.secondNumerator<=n.crossPolynomial):
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let δ:=kind.lowAllowance
 n.secondNumerator<=n.firstNumerator/\
 2*n.secondNumerator-δ<=r/\
 w<=r:=by
 intro r w δ
 obtain ⟨hr,_,hK_lo,_,_,_,hδ01,_,_,_⟩:=uod pr
 have hz0:n.secondDenominator=0:=by
  rcases pr.coprime_second with h | h<;>omega
 have huf:=pr.cross_upper_first
 have hyd:=pr.first_denominator_nonneg
 have huG:n.secondNumerator<=n.firstNumerator:=by omega
 have ho:=pr.uiX
 have hr2G:2*n.secondNumerator-δ<=r:=by dsimp only[δ];omega
 have hw_le:w<=r:=by
  by_contra hgt
  push Not at hgt
  have hpol:=pr.polar_eq
  have hw_eq:=pr.w_eq
  have hphi:=pr.phi_eq
  have hff:=pr.first_factor
  have hy:=pr.first_source_simple
  have hm:=pr.middle_lower
  have htri_p:=pr.polar_triangle
  have hpol':n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
   rw[hpol];dsimp only[w];omega
  have hsh:n.shiftedRoot=n.firstCoefficient+n.firstNumerator+n.crossPolynomial-w:=by
   dsimp only[w];omega
  have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=htri_p
  dsimp only[δ] at hδ01 hK_lo hr2G ⊢
  omega
 exact ⟨huG,hr2G,hw_le⟩
lemma ukb {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (pr:TerminalPointRows kind n) (hG:0<n.secondNumerator)
 (hC:n.crossPolynomial<n.secondNumerator):
 let r:=2*n.terminalDenominator+n.finalSource
 let v:=kind.threeCredit
 n.firstNumerator=n.crossPolynomial/\
 n.wronskianOrder=r/\
 0<=r/\
 0<n.secondNumerator+n.firstDenominator-n.crossPolynomial/\
 (v=1->2<=r):=by
 intro r v
 obtain ⟨hr,hθ0,_,_,_,_,_,_,hv1,_⟩:=uod pr
 have hz0:n.secondDenominator=0:=by
  rcases pr.coprime_second with h | h<;>omega
 have hcl:=pr.cross_low
 have huf:=pr.cross_upper_first
 have hyd:=pr.first_denominator_nonneg
 have huC:n.firstNumerator=n.crossPolynomial:=by omega
 have hθr:n.wronskianOrder=r:=by have:=pr.wronskian;omega
 have hv2:v=1->2<=r:=by
  intro hv
  have hcap:=(hv1 hv).2.2.2.2
  have hm0:=pr.effective_pole_nonneg
  omega
 exact ⟨huC,hθr,by omega,by omega,hv2⟩
lemma uwK {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (pr:TerminalPointRows kind n) (hG8:8<=n.secondNumerator)
 (hwr:2*n.terminalDenominator+n.finalSource<n.secondNumerator-n.firstDirection):
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let δ:=kind.lowAllowance
 let v:=kind.threeCredit
 n.crossPolynomial<n.secondNumerator/\
 n.firstNumerator=n.crossPolynomial/\
 n.wronskianOrder=r/\
 0<=r/\
 ((w=2*n.secondNumerator+n.leading-r/\
  n.effectivePole=w-δ/\
  w<=2*r+δ-4*v/\
  w-3*δ<=2*n.determinantRoot/\
  5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2/\
  (δ=0->w % 2=1->w+1<=2*n.determinantRoot))\/
  (δ=1/\v=0/\w=r+1/\n.determinantRoot=-1/\r<=1/\
  0<n.leading+2*n.secondNumerator-w-r/\
  0<n.secondNumerator+n.firstDenominator-n.crossPolynomial)):=by
 intro r w δ v
 have hG:0<n.secondNumerator:=by omega
 have hC:n.crossPolynomial<n.secondNumerator:=by
  by_contra hge
  push Not at hge
  have hwle:=(unb pr hG hge).2.2
  omega
 obtain ⟨huC,hθr,hr0,hLS,_⟩:=ukb pr hG hC
 obtain ⟨hr,_,hK_lo,_,_,_,hδ01,hv01,hv1,_⟩:=uod pr
 have hpol:=pr.polar_eq
 have hw_eq:=pr.w_eq
 have hphi:=pr.phi_eq
 have hpol':n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  rw[hpol];dsimp only[w];omega
 have hsh:n.shiftedRoot=r-w:=by dsimp only[w];omega
 have htri_p:=pr.polar_triangle
 have htri_s:=pr.shift_triangle
 refine ⟨hC,huC,hθr,hr0,?_⟩
 by_cases hmain:w=2*n.secondNumerator+n.leading-r
 ·left
  have ha0:=pr.leading_nonneg
  have hw9:9<=w:=by omega
  have hloss:n.shiftedLoss=2*w-r:=by
   have h1:=pr.loss;dsimp only[w];omega
  have hm_ge:w-δ<=n.effectivePole:=by
   have hsc:=pr.shift_cap
   rw[hloss,hθr] at hsc
   dsimp only[δ] at hδ01 ⊢
   omega
  have hhp_gt:n.halfPole>n.wronskianOrder-n.effectivePole:=by
   unfold TerminalPointNumbers.halfPole
   dsimp only[δ] at hδ01 hm_ge ⊢
   omega
  have hpe:=pr.polar_exact hhp_gt
  have hm_eq:n.effectivePole=w-δ:=by
   dsimp only[w,δ] at hmain hm_ge hδ01 ⊢
   omega
  have hw_2r:w<=2*r+δ-4*v:=by
   have hcap:=pr.effective_pole_cap
   rcases hv01 with hv0 | hv1'
   ·omega
   ·have ⟨hδ0,_,_,_,h3cap⟩:=hv1 hv1'
    omega
  have h2K:w-3*δ<=2*n.determinantRoot:=by
   have hdl:=pr.determinant_lower
   have hdet:=pr.det_eq
   unfold TerminalPointNumbers.halfPole at hdl
   dsimp only[δ] at hm_eq ⊢
   omega
  have h2K_odd:δ=0->w % 2=1->w+1<=2*n.determinantRoot:=by
   intro hδ0 hodd
   have hdl:=pr.determinant_lower
   have hdet:=pr.det_eq
   unfold TerminalPointNumbers.halfPole at hdl
   dsimp only[δ] at hδ0 hm_eq
   rw[hδ0,hm_eq] at hdl
   omega
  have h5w:5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2:=by
   have hmp:=pr.middle_plane
   have hcf:=pr.umD
   have hD:=pr.D_eq
   have hsf:=pr.second_factor
   have hml:=pr.middle_lower
   have hcap:=pr.effective_pole_cap
   have h4pb:4*n.middlePayment δ<=2*r-n.effectivePole+2:=by
    unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
    dsimp only[δ] at hml ⊢
    omega
   dsimp only[w,r,δ] at hmp h4pb hm_eq ⊢
   omega
  exact ⟨hmain,hm_eq,hw_2r,h2K,h5w,h2K_odd⟩
 ·right
  have hK_eq_sh:n.determinantRoot=r-w:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=htri_p
   have:min n.determinantRoot n.polarOrder<=n.shiftedRoot:=htri_s
   omega
  have hδ1:δ=1:=by omega
  have hw_r1:w=r+1:=by omega
  have hK_m1:n.determinantRoot=-1:=by omega
  have hv0:v=0:=by
   rcases hv01 with h | h
   ·exact h
   ·have:=(hv1 h).1;omega
  have hLF_pos:0<n.leading+2*n.secondNumerator-w-r:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=htri_p
   omega
  have hr_le1:r<=1:=by
   have hkind_oz:kind=.one\/kind=.zero:=by
    cases kind<;>simp_all [δ,TerminalSiteKind.lowAllowance]
   have hres:0<=11+n.leading+n.finalSource+4*n.resultantDirection:=by
    rcases hkind_oz with hk | hk
    ·have:=pr.one_resultant hk;omega
    ·exact pr.zero_resultant hk
   have hS:=pr.S_eq
   have hdet:=pr.det_eq
   have hff:=pr.first_factor
   have hy:=pr.first_source_simple
   have hml:=pr.middle_lower
   have he:=pr.second_source_simple
   have hC0:=pr.cross_polynomial_nonneg
   dsimp only[δ] at hδ1
   omega
  exact ⟨hδ1,hv0,hw_r1,hK_m1,hr_le1,hLF_pos,hLS⟩
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
noncomputable def upA (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (e:K[X]) (C₄:EL):EL:=
 (ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))/C₄
lemma uAX3
 (data:A.TerminalData B r)
 (j:ℕ) (level:4<=j) (e:K[X]) (en:e≠0)
 (dPow:B.den=e^(2^j))
 (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
 (ratioPow:upA A B j e C₄=root^(2^(j-4)))
 (rn:root≠0) (hr1:root+1≠0) (x:L)
 (m:ℤ)
 (hz0:(data.pointNumbers x m).secondDenominator=0)
 (hLF:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
  ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
  (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
 (hLS:0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
  (data.pointNumbers x m).crossPolynomial):
 ord x root=0/\
 0<((ratModel root).num+(ratModel root).denom).rootMultiplicity x/\
 4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
  ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
  (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
  ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
   (data.pointNumbers x m).crossPolynomial)<=
  ((2^j:ℕ):ℤ)*(((ratModel root).num+(ratModel root).denom).rootMultiplicity x:ℤ):=by
 let u:=upA A B j e C₄
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.den_ne
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (nzK _ en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<- cPow,z,zero_pow (by decide)])
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
 have zEq:((ext (planeMap e))^(2^(j-2)))^4=ext (planeMap B.den):=by
  rw[<- pow_mul,pw,dPow,map_pow,map_pow]
 have clearance:ext (A.terminalD B)=ext B.next*ext (A.terminalCross B):=by
  unfold NativeAlphaData.terminalD;rw[map_mul]
 let errA:E:=planeMap B.den*((planeMap (C A.gamma))^2*planeMap (D.gj 2)) *
  (A.terminalZ B)^2*data.S/((A.terminalV B)^2*A.terminalY B)
 let errB:E:=planeMap (A.secondG B)*planeMap A.layer.den/(A.terminalCross B)
 have hid:(u+1)^4=ext errA+ext errB:=by
  have core:=congrArg ext data.fourth_error_identity
  simp only[map_mul,map_add,map_pow] at core
  have val:=uDiF (ext (A.terminalD B)) (ext (A.terminalV B))
   (ext data.S) (ext (A.terminalY B)) (ext (planeMap B.den))
   ((ext (planeMap e))^(2^(j-2)))
   (ext ((planeMap (C A.gamma))^2*planeMap (D.gj 2))) (ext (A.terminalZ B))
   (ext (planeMap (A.secondG B))) (ext (planeMap A.layer.den))
   (ext B.next) (ext (A.terminalCross B)) C₄
   Vn Sn Yn (lift _ B.next_ne) (lift _ data.terminalCross_ne) zEq cPow clearance
   (by simpa only [NativeAlphaData.TerminalData.fourthErrA,
    NativeAlphaData.TerminalData.fourthErrB,map_mul,map_pow,map_div₀] using core)
  simpa only [u,upA,errA,errB,map_mul,map_pow,map_div₀] using val
 have hu1:u+1=(root+1)^(2^(j-4)):=by
  dsimp only[u];rw[ratioPow,add_pow_char_pow _ _ 2 (j-4),one_pow]
 have hu1_ne:u+1≠0:=by rw[hu1];exact pow_ne_zero _ hr1
 have herrA_ne:errA≠0:=
  div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nzK _ B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (nzK _ (C_ne_zero.mpr A.gamma_ne))) (nzK _ D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B))
 have herrB_ne:errB≠0:=
  div_ne_zero (mul_ne_zero (nzK _ data.secondG_ne) (nzK _ A.layer.den_ne)) data.terminalCross_ne
 have hsum_ne:ext errA+ext errB≠0:=by rw[<- hid];exact pow_ne_zero 4 hu1_ne
 have hordA:ord x (ext errA)=
  (data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
  ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
  (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource):=by
  have heq:errA=data.fourthErrA/(A.terminalV B*data.S*A.terminalY B):=by
   dsimp only[errA];unfold NativeAlphaData.TerminalData.fourthErrA;field_simp
  have h4:=(data.fourth_error_orders x).1
  have hV:ord x (ext (A.terminalV B))=
   ord x (ext A.terminalK)-2*ord x (ext (A.terminalD B)):=by
   unfold NativeAlphaData.terminalV
   rw[map_div₀,map_pow,ord_div x (lift _ data.root_ne) (pow_ne_zero 2 Dn),ord_pow x Dn]
   push_cast;ring
  have hS:ord x (ext data.S)=
   2*ord x (ext A.terminalK)+ord x (ext R)-ord x (ext (planeMap (A.secondG B))):=by
   have h1:=congrArg (ord x) (congrArg ext data.R_eq)
   have h2:=congrArg (ord x) (congrArg ext data.det)
   have hSdef:ext data.S=ext (udG p q r)*ext data.direction:=by
    unfold NativeAlphaData.TerminalData.S;rw[map_mul]
   have h3:=congrArg (ord x) hSdef
   rw[map_mul,ord_mul x (lift _ (nzK _ data.secondG_ne)) (lift _ data.direction_ne)] at h1
   rw[map_pow,ord_pow x (lift _ data.root_ne)] at h2
   rw[ord_mul x (lift _ data.det_ne) (lift _ data.direction_ne)] at h3
   push_cast at h2
   linarith only[h1,h2,h3]
  rw[heq,map_div₀,map_mul,map_mul,
   ord_div x (lift _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero Vn Sn) Yn),
   ord_mul x (mul_ne_zero Vn Sn) Yn,ord_mul x Vn Sn]
  dsimp only[NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY] at hz0 ⊢
  linarith only[h4,hV,hS,hz0]
 have hordB:ord x (ext errB)=
  (data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
  (data.pointNumbers x m).crossPolynomial:=by
  dsimp only[errB]
  rw[map_div₀,map_mul,
   ord_div x (mul_ne_zero (lift _ (nzK _ data.secondG_ne)) (lift _ (nzK _ A.layer.den_ne)))
    (lift _ data.terminalCross_ne),
   ord_mul x (lift _ (nzK _ data.secondG_ne)) (lift _ (nzK _ A.layer.den_ne))]
  rfl
 have hmin_le:min (ord x (ext errA)) (ord x (ext errB))<=ord x ((u+1)^4):=by
  rw[hid];exact ulG x (lift _ herrA_ne) (lift _ herrB_ne) hsum_ne
 have hord_u4:4*ord x ((u+1)^4)=((2^j:ℕ):ℤ)*ord x (root+1):=by
  rw[ord_pow x hu1_ne,hu1,ord_pow x hr1]
  have hpow:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,<- pow_add,Nat.add_sub_of_le level]
  have hpowZ:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast hpow
  rw[hpowZ];ring
 have hpos_r1:0<ord x (root+1):=by
  have hpos_min:0 < min (ord x (ext errA)) (ord x (ext errB)):=by
   rw[lt_min_iff,hordA,hordB];exact ⟨hLF,hLS⟩
  have hHpos:(0:ℤ)<((2^j:ℕ):ℤ):=by positivity
  nlinarith only[hpos_min,hmin_le,hord_u4,hHpos]
 have hb0:ord x root=0:=by
  have heq:(1:EL)+(root+1)=root:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have ha:=uiJ x (one_ne_zero:(1:EL)≠0) hr1 (by simpa only [ord_one] using hpos_r1)
  rw[heq,ord_one] at ha
  exact ha.2
 have hν_eq:ord x (root+1)=(((ratModel root).num+(ratModel root).denom).rootMultiplicity x:ℤ):=
  (utr root rn).2.2.2.2.2.2 hr1 x hb0
 rw[hν_eq] at hord_u4 hpos_r1
 rw[hordA,hordB] at hmin_le
 exact ⟨hb0,by omega,by linarith only[hmin_le,hord_u4]⟩
lemma utx (data:A.TerminalData B r)
 (bn:D.gj 1≠0) (qn:q≠0)
 (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399):
 spatialDegree (ext (planeMap (A.secondG B)))=524288+(B.den.natDegree:ℤ)/\
 2*spatialDegree (ext A.terminalK)=spatialDegree (udG p q r)/\
 spatialDegree (ext (A.terminalY B))=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)/\
 spatialDegree (ext R)=spatialDegree R/\
 2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=by
 have hG:spatialDegree (ext (planeMap (A.secondG B)))=524288+(B.den.natDegree:ℤ):=by
  rw[uec _ _ (nzK _ data.secondG_ne),spatialDegree_algebraMap,
   (A.uln B bn width).2]
  push_cast;ring
 obtain ⟨_,hD,hK⟩:=data.signed_degree_rows bn qn q2 width
 have hK':2*spatialDegree (ext A.terminalK)=spatialDegree (udG p q r):=by
  rw[uec _ _ data.root_ne];omega
 have hY:spatialDegree (ext (A.terminalY B))=((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[uec _ _ (A.ulL B)]
  unfold NativeAlphaData.terminalY
  exact spatialDegree_algebraMap _
 have hR:spatialDegree (ext R)=spatialDegree R:=
  uec _ _ data.R_ne
 have hD':2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=by
  rw[uec _ _ data.den_ne];exact hD
 exact ⟨hG,hK',hY,hR,hD'⟩
lemma u1K
 (data:A.TerminalData B r)
 (j:ℕ) (level:4<=j) (e:K[X]) (en:e≠0)
 (dPow:B.den=e^(2^j))
 (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
 (ratioPow:upA A B j e C₄=root^(2^(j-4)))
 (rn:root≠0) {kind:TerminalSiteKind} (x:L) (m:ℤ)
 (pr:TerminalPointRows kind (data.pointNumbers x m)):
 ((2^j:ℕ):ℤ)*ord x root=
  4*((data.pointNumbers x m).secondDenominator+(data.pointNumbers x m).determinantRoot -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) +
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection)):=by
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.den_ne
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (nzK _ en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<- cPow,z,zero_pow (by decide)])
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
 have zEq:((ext (planeMap e))^(2^(j-2)))^4=ext (planeMap B.den):=by
  rw[<- pow_mul,pw,dPow,map_pow,map_pow]
 have hno:=uBPB x (ext (A.terminalD B)) (ext (A.terminalV B)) (ext data.S)
  (ext (A.terminalY B)) (ext (planeMap B.den)) ((ext (planeMap e))^(2^(j-2))) C₄
  Dn Vn Sn Yn zn cn zEq cPow
 have hord_rat:ord x (upA A B j e C₄)=((2^(j-4):ℕ):ℤ)*ord x root:=by
  rw[ratioPow,ord_pow x rn]
 have hpow16:((2^j:ℕ):ℤ)*ord x root=4*(4*(((2^(j-4):ℕ):ℤ)*ord x root)):=by
  have:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,<- pow_add,Nat.add_sub_of_le level]
  have hZ:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast this
  rw[hZ];ring
 have hV:=pr.V_eq;have hS:=pr.S_eq;have hdet:=pr.det_eq
 change 4*ord x (upA A B j e C₄)=_ at hno
 rw[hord_rat] at hno
 dsimp only[NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY] at hno hV hS hdet ⊢
 linarith only[hpow16,hno,hV,hS,hdet]
end GlobalBridge
end
section
lemma uAnQ {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (pr:TerminalPointRows kind n) (hG8:4<=n.secondNumerator)
 (hwr:2*n.terminalDenominator+n.finalSource<n.secondNumerator-n.firstDirection):
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let δ:=kind.lowAllowance
 let v:=kind.threeCredit
 n.crossPolynomial<n.secondNumerator/\
 n.firstNumerator=n.crossPolynomial/\
 n.wronskianOrder=r/\
 0<=r/\
 ((w=2*n.secondNumerator+n.leading-r/\
  n.effectivePole=w-δ/\
  w<=2*r+δ-4*v/\
  w-3*δ<=2*n.determinantRoot/\
  5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2/\
  (δ=0->w % 2=1->w+1<=2*n.determinantRoot))\/
  (δ=1/\v=0/\w=r+1/\n.determinantRoot=-1/\r<=1/\
  0<n.leading+2*n.secondNumerator-w-r/\
  0<n.secondNumerator+n.firstDenominator-n.crossPolynomial)):=by
 intro r w δ v
 have hG:0<n.secondNumerator:=by omega
 have hC:n.crossPolynomial<n.secondNumerator:=by
  by_contra hge
  push Not at hge
  have hwle:=(unb pr hG hge).2.2
  omega
 obtain ⟨huC,hθr,hr0,hLS,_⟩:=ukb pr hG hC
 obtain ⟨hr,_,hK_lo,_,_,_,hδ01,hv01,hv1,_⟩:=uod pr
 have hpol:=pr.polar_eq
 have hw_eq:=pr.w_eq
 have hphi:=pr.phi_eq
 have hpol':n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  rw[hpol];dsimp only[w];omega
 have hsh:n.shiftedRoot=r-w:=by dsimp only[w];omega
 have htri_p:=pr.polar_triangle
 have htri_s:=pr.shift_triangle
 refine ⟨hC,huC,hθr,hr0,?_⟩
 by_cases hmain:w=2*n.secondNumerator+n.leading-r
 ·left
  have ha0:=pr.leading_nonneg
  have hw9:5<=w:=by omega
  have hloss:n.shiftedLoss=2*w-r:=by
   have h1:=pr.loss;dsimp only[w];omega
  have hm_ge:w-δ<=n.effectivePole:=by
   have hsc:=pr.shift_cap
   rw[hloss,hθr] at hsc
   dsimp only[δ] at hδ01 ⊢
   omega
  have hhp_gt:n.halfPole>n.wronskianOrder-n.effectivePole:=by
   unfold TerminalPointNumbers.halfPole
   dsimp only[δ] at hδ01 hm_ge ⊢
   omega
  have hpe:=pr.polar_exact hhp_gt
  have hm_eq:n.effectivePole=w-δ:=by
   dsimp only[w,δ] at hmain hm_ge hδ01 ⊢
   omega
  have hw_2r:w<=2*r+δ-4*v:=by
   have hcap:=pr.effective_pole_cap
   rcases hv01 with hv0 | hv1'
   ·omega
   ·have ⟨hδ0,_,_,_,h3cap⟩:=hv1 hv1'
    omega
  have h2K:w-3*δ<=2*n.determinantRoot:=by
   have hdl:=pr.determinant_lower
   have hdet:=pr.det_eq
   unfold TerminalPointNumbers.halfPole at hdl
   dsimp only[δ] at hm_eq ⊢
   omega
  have h2K_odd:δ=0->w % 2=1->w+1<=2*n.determinantRoot:=by
   intro hδ0 hodd
   have hdl:=pr.determinant_lower
   have hdet:=pr.det_eq
   unfold TerminalPointNumbers.halfPole at hdl
   dsimp only[δ] at hδ0 hm_eq
   rw[hδ0,hm_eq] at hdl
   omega
  have h5w:5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2:=by
   have hmp:=pr.middle_plane
   have hcf:=pr.umD
   have hD:=pr.D_eq
   have hsf:=pr.second_factor
   have hml:=pr.middle_lower
   have hcap:=pr.effective_pole_cap
   have h4pb:4*n.middlePayment δ<=2*r-n.effectivePole+2:=by
    unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
    dsimp only[δ] at hml ⊢
    omega
   dsimp only[w,r,δ] at hmp h4pb hm_eq ⊢
   omega
  exact ⟨hmain,hm_eq,hw_2r,h2K,h5w,h2K_odd⟩
 ·right
  have hK_eq_sh:n.determinantRoot=r-w:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=htri_p
   have:min n.determinantRoot n.polarOrder<=n.shiftedRoot:=htri_s
   omega
  have hδ1:δ=1:=by omega
  have hw_r1:w=r+1:=by omega
  have hK_m1:n.determinantRoot=-1:=by omega
  have hv0:v=0:=by
   rcases hv01 with h | h
   ·exact h
   ·have:=(hv1 h).1;omega
  have hLF_pos:0<n.leading+2*n.secondNumerator-w-r:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=htri_p
   omega
  have hr_le1:r<=1:=by
   have hkind_oz:kind=.one\/kind=.zero:=by
    cases kind<;>simp_all [δ,TerminalSiteKind.lowAllowance]
   have hres:0<=11+n.leading+n.finalSource+4*n.resultantDirection:=by
    rcases hkind_oz with hk | hk
    ·have:=pr.one_resultant hk;omega
    ·exact pr.zero_resultant hk
   have hS:=pr.S_eq
   have hdet:=pr.det_eq
   have hff:=pr.first_factor
   have hy:=pr.first_source_simple
   have hml:=pr.middle_lower
   have he:=pr.second_source_simple
   have hC0:=pr.cross_polynomial_nonneg
   dsimp only[δ] at hδ1
   omega
  exact ⟨hδ1,hv0,hw_r1,hK_m1,hr_le1,hLF_pos,hLS⟩
end
end ProximityPrize.SubmissionBinaryLower.ube
end UnitTDich60
end
section
section UnitCpIdentity60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
namespace Jet60
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
def At (x:F) (f:Q) (i:ℤ):Prop:=f≠0/\ord x f=i
def Ge (x:F) (f:Q) (i:ℤ):Prop:=f=0\/i<=ord x f
theorem At.ge (v:At x f i):Ge x f i:=Or.inr v.2.ge
theorem Ge.low (v:Ge x f i) (a:f≠0):i<=ord x f:=v.resolve_left a
theorem Ge.weak (v:Ge x f i) (ij:j<=i):Ge x f j:=v.imp_right (le_trans ij)
theorem At.lo (v:At x f i) (ij:j<=i):Ge x f j:=v.ge.weak ij
theorem At.up (v:At x f i) (a:Ge x f j):j<=i:=by rw[<-v.2];exact a.low v.1
theorem At.prod (v:At x f i) (w:At x g j):At x (f*g) (i+j):=
 ⟨mul_ne_zero v.1 w.1,by rw[ord_mul _ v.1 w.1,v.2,w.2]⟩
theorem At.quot (v:At x f i) (w:At x g j):At x (f/g) (i-j):=
 ⟨div_ne_zero v.1 w.1,by rw[ord_div _ v.1 w.1,v.2,w.2]⟩
theorem At.power (v:At x f i) (n:ℕ):At x (f^n) (n*i):=
 ⟨pow_ne_zero _ v.1,by rw[ord_pow _ v.1,v.2]⟩
theorem At.root (n:ℕ) (v:At x (f^n) i) (hn:0<n):n*ord x f=i/\f≠0:=by
 have ne:f≠0:=by intro h;exact v.1 (by rw[h,zero_pow (by omega)])
 exact ⟨(ord_pow x ne n).symm.trans v.2,ne⟩
theorem Ge.prod (v:Ge x f i) (w:Ge x g j):Ge x (f*g) (i+j):=by
 by_cases a:f*g=0
 ·exact Or.inl a
 have u:=left_ne_zero_of_mul a
 have t:=right_ne_zero_of_mul a
 right
 rw[ord_mul _ u t]
 exact add_le_add (v.low u) (w.low t)
theorem Ge.add (v:Ge x f i) (w:Ge x g i):Ge x (f+g) i:=by
 by_cases a:f+g=0
 ·exact Or.inl a
 exact Or.inr (by simpa using uhn x a v w)
theorem At.plus (v:At x f i) (w:Ge x g j) (lt:i< j):At x (f+g) i:=by
 by_cases z:g=0
 ·rwa [z,add_zero]
 have a:=uiJ x v.1 z ((v.2.trans_lt lt).trans_le (w.low z))
 exact ⟨a.1,a.2.trans v.2⟩
theorem Ge.raise (n:ℕ) (v:Ge x (f^n) i)
 (cond:∀ b:ℤ,i<=n*b->j<=b):Ge x f j:=by
 by_cases a:f=0
 ·exact Or.inl a
 exact Or.inr (cond _ (by rw[<-ord_pow _ a];exact v.low (pow_ne_zero _ a)))
theorem Ge.diff (v:Ge x f i) (m:j<=i-1\/j<=0/\0<=i):Ge x (∂ f) j:=by
 by_cases a:∂ f=0
 ·exact Or.inl a
 have n:f≠0:=by intro z;rw[z] at a;exact a (by simpa using (uhJ (0:Q)))
 have d:=ugV x n a
 have t:=v.low n
 right
 omega
theorem At.even (v:At x f i) (d:Ge x (∂ f) i):i%2=0:=by
 by_contra bad
 have p:=uq2 x v.1 (by have:=v.2;omega)
 have l:=d.low p.1
 rw[p.2,v.2] at l
 omega
theorem Ge.cancel (v:Ge x (f+g) i) (w:Ge x g i):Ge x f i:=by
 simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using v.add w
theorem Ge.left (v:Ge x (f*g) i) (w:At x g j):Ge x f (i-j):=by
 by_cases n:f=0
 ·exact Or.inl n
 have h:=v.low (mul_ne_zero n w.1)
 rw[ord_mul _ n w.1,w.2] at h
 exact Or.inr (by omega)
/-- The order bounds of the two differentiated shifted products exclude
an odd pole. The middle product is measured relative to twice the shift. -/
theorem derivative77 {A B V:Q} {a h e i m:ℤ}
 (va:At x A a) (vb:At x B (h+e)) (vv:At x V (e-i-m))
 (da:Ge x (∂ (A*V)) 0) (db:Ge x (∂ (B*V)) (2*(e-i))) :
 (a+(e-i)>=m\/(a+(e-i)-m)%2=0)/\
 (h+i>=m\/(h+i-m)%2=0):=by
 constructor
 ·by_cases s:a+(e-i)>=m
  ·exact .inl s
  have p:=(va.prod vv).even (da.weak (by omega))
  exact .inr (by omega)
 ·by_cases s:h+i>=m
  ·exact .inl s
  have p:=(vb.prod vv).even (db.weak (by omega))
  exact .inr (by omega)
/-- Isolate the middle term in the quartic identity. The shifted constant
is allowed to vanish, as is the quartic sum in a lower-order estimate. -/
theorem reverseQuartic77 {A B V C₀ F₀ : Q} {a h e i m f g r:ℤ}
 (va:At x A a) (vb:At x B (h+e)) (vv:At x V (e-i-m))
 (vc:Ge x C₀ (3*(e-i))) (vf:Ge x F₀ (a+3*e+f-4*(g-r)))
 (eq:F₀=A*V^4+B*V^2+C₀) :
 min (3*(e-i)) (min (a+4*(e-i-m)) (a+3*e+f-4*(g-r)))<=h+e+2*(e-i-m):=by
 let n:=min (3*(e-i)) (min (a+4*(e-i-m)) (a+3*e+f-4*(g-r)))
 have z:Ge x F₀ n:=vf.weak (by unfold n;omega)
 rw [eq] at z
 have w:=z.cancel (vc.weak (by unfold n;omega))
 rw [add_comm] at w
 have av:Ge x (A*V^4) n:=(va.prod (vv.power 4)).lo (by unfold n;norm_num)
 have l:=(vb.prod (vv.power 2)).up (w.cancel av)
 norm_num at l
 exact l
end Jet60
end
section
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
noncomputable def dl (v:Q):Q:=∂ v/v
theorem dd (v:Q):∂ (∂ v)=0:=uhJ (rationalOdd v)
theorem dlprod {v w:Q} (a:v≠0) (b:w≠0):dl (v*w)=dl v+dl w:=by
 unfold dl
 rw[ugO]
 field_simp
theorem dld {v:Q} (a:v≠0):∂ (dl v)=dl v^2:=by
 unfold dl
 rw[uv7 _ _ a,dd,zero_mul,zero_add,div_pow,pow_two,pow_two]
theorem dlzero {v:Q} (a:v≠0):dl v=0↔∂ v=0:=by
 unfold dl;rw[div_eq_zero_iff];exact or_iff_left a
theorem d1:∂ (1:Q)=0:=(uh9 _).mpr ⟨1,by simp⟩
theorem dlextra {v w:Q} (h:v+w=1):∂ v=∂ w:=by
 have t:=congrArg rationalDerivative h
 rw[ufR,d1] at t
 exact (eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _)
structure Quad (g h x y u z:Q):Prop where
 gn:g≠0
 hn:h≠0
 xn:x≠0
 yn:y≠0
 un:u≠0
 zn:z≠0
 base:x+y=1
 link:u+z=y
 ratio:z*g=u*h
namespace Quad
variable {g h x y u z:FractionRing F[X]} (r:Quad g h x y u z)
include r
theorem line:y*g=u*(g+h):=by rw[<-r.link,add_mul,r.ratio,mul_add]
theorem fn:g+h≠0:=by
 have hh:=mul_ne_zero r.yn r.gn
 rw[r.line] at hh
 exact right_ne_zero_of_mul hh
theorem hm:z*(g+h)=h*y:=by
 rw[mul_add,r.ratio,<-r.link]
 ring
theorem xy:dl (x*y)=dl x/y:=by
 rw[dlprod r.xn r.yn]
 have a:=r.xn
 have b:=r.yn
 unfold dl
 rw[dlextra r.base]
 field_simp
 linear_combination ∂ y*r.base
theorem yx:dl (x*y)=dl y/x:=by
 rw[r.xy]
 unfold dl
 rw[dlextra r.base,div_right_comm]
theorem lu:dl u+dl (g+h)=dl y+dl g:=by
 rw[<-dlprod r.un r.fn,<-dlprod r.yn r.gn,r.line]
omit r in
noncomputable def mix (g h x u:Q):Q:=dl (x*u)+∂ h/(g+h)
theorem mix₂:mix g h x u=dl (x*y)+dl g*(h/(g+h)):=by
 rw[mix,dlprod r.xn r.un,dlprod r.xn r.yn,add_assoc,add_assoc]
 congr 1
 have t:dl (g+h)=∂ g/(g+h)+∂ h/(g+h):=by unfold dl;rw[ufR,add_div]
 have e:=r.lu
 rw[t] at e
 have q:dl g=dl g*(h/(g+h))+∂ g/(g+h):=by
  have gn:=r.gn
  have fn:=r.fn
  unfold dl
  field_simp
  <;> ring
 linear_combination e+q
theorem mix₃:mix g h x u=dl (x*u*h)+dl h*(g/(g+h)):=by
 rw[mix,dlprod (mul_ne_zero r.xn r.un) r.hn,add_assoc]
 congr 1
 have hn:=r.hn
 have fn:=r.fn
 unfold dl
 field_simp
 linear_combination -CharTwo.two_eq_zero (R:=Q)*∂ h*g
theorem mix₄:mix g h x u=dl (x*y*g)+∂ g/(g+h):=by
 rw[r.mix₂,dlprod (mul_ne_zero r.xn r.yn) r.gn,add_assoc]
 congr 1
 have gn:=r.gn
 have fn:=r.fn
 unfold dl
 field_simp
 linear_combination -CharTwo.two_eq_zero (R:=Q)*∂ g*g
theorem vanish (f:mix g h x u=0):
 (∂ h=0/\∂ (x*u)=0)\/(∂ g=0/\∂ x=0/\∂ y=0):=by
 have s:dl (x*u)=∂ h/(g+h):=(eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _)
 by_cases b:∂ h=0
 ·left
  rw[b,zero_div] at s
  exact ⟨b,(dlzero (mul_ne_zero r.xn r.un)).mp s⟩
 have dg:∂ g=0:=by
  have a:=congrArg rationalDerivative s
  rw[dld (mul_ne_zero r.xn r.un),s,div_pow,uv7 _ _ r.fn,dd,zero_mul,
   zero_add,ufR] at a
  have c:=(div_left_inj' (pow_ne_zero 2 r.fn)).mp a
  rw[pow_two] at c
  exact add_right_cancel (show ∂ g+∂ h=0+∂ h by rw[zero_add];exact (mul_left_cancel₀ b c).symm)
 right
 rw[r.mix₂,r.xy,(dlzero r.gn).mpr dg,zero_mul,add_zero] at f
 have dx:∂ x=0:=(dlzero r.xn).mp ((div_eq_zero_iff.mp f).resolve_right r.yn)
 exact ⟨dg,dx,(dlextra r.base).symm.trans dx⟩
end Quad
end Cp60
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpIdentity60
section UnitCpOrder60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
variable {q:F} {a b c:FractionRing F[X]} {i j:ℤ}
theorem lowD (h:At q a i):Ge q (∂ a) (i-i%2):=by
 by_cases v:∂ a=0
 ·exact Or.inl v
 right
 rw[<-h.2]
 exact ugV _ h.1 v
theorem gdiv (v:Ge q a i) (w:At q b j):Ge q (a/b) (i-j):=by
 by_cases u:a=0
 ·left;rw[u,zero_div]
 right;rw[ord_div _ u w.1,w.2];exact sub_le_sub (v.low u) le_rfl
theorem lowL (v:At q a i):Ge q (dl a) (-(i%2)):=
 (gdiv (lowD v) v).weak (by omega)
theorem lowSum (v:Ge q a i) (w:Ge q b j) (h:c=a+b) (cn:c≠0):
 i<=ord q c\/j<=ord q c:=by
 have l:=uhn q (show a+b≠0 by rwa [<-h]) v w
 rw[<-h] at l
 exact min_le_iff.mp l
structure MixOrd (g h x y u z t:ℤ):Prop where
 u₀: -((x+u)%2)<=t\/z-y-h%2<=t
 x₀: -(x%2)-y<=t\/z-y-g%2<=t
 y₀: -(y%2)-x<=t\/z-y-g%2<=t
 u₁: -((x+u+h)%2)<=t\/u-y-h%2<=t
 g₀: -((x+y+g)%2)<=t\/u-y-g%2<=t
structure Orders (q:F) (g h x y u z:Q) (m n i j k l:ℤ):Prop where
 ag:At q g m
 ah:At q h n
 ax:At q x i
 ay:At q y j
 au:At q u k
 az:At q z l
namespace Quad
variable {g h x y u z:FractionRing F[X]} {m n k l:ℤ}
variable (r:Quad g h x y u z) (v:Orders q g h x y u z m n i j k l)
include r v
theorem sOrders:At q (g+h) (m+j-k)/\At q (g+h) (n+j-l):=by
 have lh:=(v.ay.prod v.ag).2
 have hz:=(v.ah.prod v.ay).2
 rw[r.line,ord_mul q r.un r.fn,v.au.2] at lh
 rw[<-r.hm,ord_mul q r.zn r.fn,v.az.2] at hz
 exact ⟨⟨r.fn,by omega⟩,⟨r.fn,by omega⟩⟩
theorem xyLow:Ge q (dl (x*y)) (-(i%2)-j)/\Ge q (dl (x*y)) (-(j%2)-i):=by
 constructor
 ·rw[r.xy];exact gdiv (lowL v.ax) v.ay
 ·rw[r.yx];exact gdiv (lowL v.ay) v.ax
theorem mixLow (cn:mix g h x u≠0):MixOrd m n i j k l (ord q (mix g h x u)):=by
 obtain ⟨gf,hf⟩:=r.sOrders v
 obtain ⟨a,b⟩:=r.xyLow v
 have hq:Ge q (dl g*(h/(g+h))) (l-j-m%2):=
  ((lowL v.ag).prod (v.ah.quot hf).ge).weak (by omega)
 refine ⟨?_,lowSum a hq r.mix₂ cn,lowSum b hq r.mix₂ cn,?_,?_⟩
 ·exact lowSum (lowL (v.ax.prod v.au)) ((gdiv (lowD v.ah) hf).weak (by omega)) rfl cn
 ·exact lowSum (lowL ((v.ax.prod v.au).prod v.ah))
   (((lowL v.ah).prod (v.ag.quot gf).ge).weak (by omega)) r.mix₃ cn
 ·exact lowSum (lowL ((v.ax.prod v.ay).prod v.ag))
   ((gdiv (lowD v.ag) gf).weak (by omega)) r.mix₄ cn
theorem mixG (f:mix g h x u=0) (t:∂ g≠0):
 m-l-i%2<=ord q (∂ g)/\m-l+j-i-j%2<=ord q (∂ g):=by
 have ss:=(r.sOrders v).2
 have b:At q (dl g*(h/(g+h))) (ord q (∂ g)-m+(n-(n+j-l))):=
  ((show At q (∂ g) (ord q (∂ g)) from ⟨t,rfl⟩).quot v.ag).prod (v.ah.quot ss)
 rw[r.mix₂] at f
 have e:dl (x*y)=dl g*(h/(g+h)):=(eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _)
 have la:=r.xyLow v
 rw[e] at la
 have a:=b.up la.1
 have c:=b.up la.2
 omega
theorem uLow (un:∂ u≠0):
 let t:=ord q (dl u);
 -(k%2)<=t/\(i-i%2<=t+k\/l-l%2<=t+k)/\(j-j%2<=t+k\/l-l%2<=t+k):=by
 have ueq:∂ u=∂ y+∂ z:=by rw[<-r.link,ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have q1:=lowSum (lowD v.ay) (lowD v.az) ueq un
 rw[<-dlextra r.base] at ueq
 have q0:=lowSum (lowD v.ax) (lowD v.az) ueq un
 refine ⟨(lowL v.au).low (div_ne_zero un r.un),?_⟩
 unfold dl
 rw[ord_div q un r.un,v.au.2,sub_add_cancel]
 exact ⟨q0,q1⟩
theorem yLow (yn:∂ y≠0):
 let t:=ord q (dl y);
 -(j%2)<=t/\i-i%2-j<=t:=by
 refine ⟨(lowL v.ay).low (div_ne_zero yn r.yn),?_⟩
 unfold dl
 rw[ord_div q yn r.yn,v.ay.2]
 have lo:=lowD v.ax
 rw[dlextra r.base] at lo
 exact sub_le_sub (lo.low yn) le_rfl
end Quad
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpOrder60
section UnitCpLift60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
private theorem sqinj {a b:Q} (e:a^2=b^2):a=b:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h=>h.trans (CharTwo.neg_eq b))
private theorem snz {a b:Q} (e:a=b^2) (hn:a≠0):b≠0:=by
 intro h;rw[h,zero_pow (by decide)] at e;exact hn e
theorem ds (v w:Q):∂ (v*w^2)=∂ v*w^2:=by
 rw[ugO,uhJ,mul_zero,add_zero]
theorem dlmax (v:Q) (nz:v≠0) (nd:∂ v≠0):deg (dl v)<=0:=by
 unfold dl
 rw[ufz nd nz]
 have l:=ujh _ nd
 omega
namespace Quad
variable {g h x y u z:FractionRing F[X]} {m n i j k l:ℤ}
variable (r:Quad g h x y u z)
include r
theorem hf (flat:∂ h=0):mix g h x u=dl (x*u):=by rw[mix,flat,zero_div,add_zero]
theorem both (dg:∂ g=0) (dh:∂ h=0):dl u=dl y:=by
 have e:=r.lu
 have a:∂ (g+h)=0:=by rw[ufR,dg,dh,zero_add]
 rwa [(dlzero r.fn).mpr a,(dlzero r.gn).mpr dg,add_zero,add_zero] at e
theorem lift (dg:∂ g=0) (dh:∂ h=0) (dx:∂ x=0):
 ∃ g₁ h₁ x₁ y₁ u₁ z₁:Q,Quad g₁ h₁ x₁ y₁ u₁ z₁/\
  g=g₁^2/\h=h₁^2/\x=x₁^2/\y=y₁^2/\u=u₁^2/\z=z₁^2:=by
 have dy:∂ y=0:=(dlextra r.base).symm.trans dx
 have du:∂ u=0:=(dlzero r.un).mp ((r.both dg dh).trans ((dlzero r.yn).mpr dy))
 have dz:∂ z=0:=by rw[<-r.link,ufR,du,zero_add] at dy;exact dy
 obtain ⟨g₁,ag⟩:=(uh9 g).mp dg
 obtain ⟨h₁,ah⟩:=(uh9 h).mp dh
 obtain ⟨x₁,ax⟩:=(uh9 x).mp dx
 obtain ⟨y₁,ay⟩:=(uh9 y).mp dy
 obtain ⟨u₁,au⟩:=(uh9 u).mp du
 obtain ⟨z₁,az⟩:=(uh9 z).mp dz
 refine ⟨g₁,h₁,x₁,y₁,u₁,z₁,⟨snz ag r.gn,snz ah r.hn,snz ax r.xn,snz ay r.yn,
  snz au r.un,snz az r.zn,sqinj ?_,sqinj ?_,sqinj ?_⟩,ag,ah,ax,ay,au,az⟩
 ·rw[add_pow_char _ _ 2,<-ax,<-ay,one_pow,r.base]
 ·rw[add_pow_char _ _ 2,<-au,<-az,<-ay,r.link]
 ·rw[mul_pow,mul_pow,<-az,<-ag,<-au,<-ah,r.ratio]
theorem qdeg (rG:deg g=524288) (dY dU:ℤ)
 (yr:deg y=dY) (ur:deg u=dU):
 deg (g+h)=dY+524288-dU:=by
 have p:=congrArg spatialDegree r.line
 rw[uc8 r.yn r.gn,uc8 r.un r.fn,rG,yr,ur] at p
 omega
theorem mix_cap (m d:ℤ)
 (df:2*deg (g+h)<=m) (ch:∂ h≠0->2*deg (∂ h)<=m)
 (s:2*deg (g+h)=d) (mn:mix g h x u≠0):2*deg (mix g h x u)<=m-d:=by
 have ab:=mul_ne_zero r.xn r.un
 have low₁:dl (x*u)≠0->deg (dl (x*u))<=(m-d)/2:=by
  intro n
  have k:=dlmax _ ab (mt (dlzero ab).mpr n)
  omega
 have low₂:∂ h/(g+h)≠0->deg (∂ h/(g+h))<=(m-d)/2:=by
  intro n
  have a:∂ h≠0:=fun he=>n (by rw[he,zero_div])
  rw[ufz a r.fn]
  have h:=ch a
  omega
 have cap:=ucs.cap_add low₁ low₂ mn
 change deg (mix g h x u)<=(m-d)/2 at cap
 omega
end Quad
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpLift60
section UnitCpSignal60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
inductive Tag where
 | pa | pb | qa | qb | lg | ea | eb | tilt | ha | hb | four | eight
 | np | nq | nr | ns
def Tag.route:Tag->Route
 | .pa|.pb|.np => .product
 | .qa|.qb|.nr => .quotient
 | .ea|.eb => .even
 | .ha|.hb => .root41
 | .tilt => .tilt41
 | .four => .fourth
 | .eight => .eighth52
 | _ => .logarithm
def Tag.zero:Tag->Bool
 | .np|.nq|.nr|.ns=>false
 | _=>true
noncomputable def Tag.limit (c:Tag) (b d m:ℤ):ℤ:=match c with
 | .ea => (m+b/4-d)/2
 | .eight => m+7
 | _ => 0
structure ULow (x y u z l:ℤ):Prop where
 a: -(u%2)<=l
 b:x-x%2<=l+u\/z-z%2<=l+u
 c:y-y%2<=l+u\/z-z%2<=l+u
structure GPay (g x y z v:ℤ):Prop where
 a:g-z-x%2<=v
 b:g-z+y-x-y%2<=v
structure Half (g h x y u z:ℤ):Prop where
 a:g%2=0
 b:h%2=0
 c:x%2=0
 d:y%2=0
 e:u%2=0
 f:z%2=0
def Tag.extra (c:Tag) (g h x y u z v l:ℤ):Prop:=match c with
 | .pa=>ULow x y u z l
 | .pb=>u%2=0/\(z=1->x<=1)
 | .qa|.nq=>h%2=0/\-((x+u)%2)<=l/\MixOrd g h x y u z l
 | .qb|.nr=>h%2=0/\(x+u)%2=0/\GPay g x y z v
 | .ea=>Half g h x y u z/\MixOrd (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l
 | .eb=>Half g h x y u z/\g%4=0/\x%4=0/\y%4=0
 | .ha=>Half g h x y u z/\MixOrd (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l/\
  -((x/2+u/2)%2)<=l
 | .hb=>Half g h x y u z/\(x+u)%4=0/\GPay (g/2) (x/2) (y/2) (z/2) (v/2)
 | .tilt=>Half g h x y u z/\g%4=0/\h%4=0/\-((y/2)%2)<=l/\x/2-x/2%2-y/2<=l/\-((u/2)%2)<=l
 | .four|.eight=>u%2=0
 | .ns=>Half g h x y u z
 | _=>True
structure Pick (c:Tag) (g h x y u z R T v l:ℤ):Prop where
 old:c.zero=true->c.route.point g (y-g+2*R) (x+2*R) R T v
 new:c.extra g h x y u z v l
 prod:c=.np->R+T-(R+T)%2<=v
 quo:c=.nr->g-g%2<=v
@[simp] def slit72 (c:Tag) (base left right:ℤ):ℤ:=
 match c with
 | .qa => min base (max left right)
 | _ => base
theorem uDaz (c:Tag) (base left right:ℤ):slit72 c base left right<=base:=by
 cases c <;> simp only[slit72] <;> first | exact min_le_left _ _ | exact le_rfl
structure Choice (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ) (c:Tag) (v l:Q):Prop where
 same:c.zero=enabled
 vn:v≠0
 ln:l≠0
 vc:deg v<=c.route.cap (n/2+2*deg T) m (deg R)
 lc:deg l<=slit72 c (c.limit (n+2097152) d m) (-deg x) (m-deg g+deg h-deg (g+h))
 point:∀ t:F,Pick c (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z)
  (ord t R) (ord t T) (ord t v) (ord t l)
 pb:c=.pb->deg v<=2*deg T+max (deg x+deg g-deg u) (m+deg h-deg g)
def cap63 (c:Tag) (flag:Bool) (b d:ℤ):ℤ:=match c with
 | .pa => if flag then max 0 ((b-4*d)/4) else 0
 | .four => if flag then max 0 ((b-4*d+28)/16) else 0
 | _ => 0
def ujk (c:Tag) (flag:Bool) (g h x y u z v w:ℤ):Prop:=match c with
 | .pa => if flag then MixOrd g h x y u z w else g%2=0/\x%2=0/\y%2=0
 | .eight => u%4=0/\z%4=0
 | .four => u%4=0/\z%4=0/\
  (if flag then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
   else g%8=0/\x%8=0/\y%8=0/\ULow (x/4) (y/4) (u/4) (z/4) w)
 | .ha => if flag then ULow (x/2) (y/2) (u/2) (z/2) w
  else u%4=0/\g-z+x-2*((x/2)%2)<=v/\g-z+y-2*((y/2)%2)<=v/\g-2*((z/2)%2)<=v
 | _ => True
def unC (c:Tag) (flag active:Bool) (g h x y u z v l w:ℤ):Prop:=match c with
 | .eight => u%4=0/\z%4=0/\
  (if active then g-g%8<=l/\
   (if flag then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
    else (x+u)%8=0/\g-z-4*((x/4)%2)<=l/\g-z+y-x-4*((y/4)%2)<=l)
   else g%8=0)
 | _ => ujk c flag g h x y u z v w
def uAYH (c:Tag) (g h x y u z v l:Q) (n d:ℤ):Prop:=
 ∃ (flag active:Bool) (w:Q),w≠0/\deg w<=cap63 c flag (n+2097152) d/\
  ∀ t:F,unC c flag active (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t v) (ord t l) (ord t w)
theorem uv2 {c:Tag} {g h x y u z v l:Q} {n d:ℤ}
 (ne:c≠.four/\c≠.eight/\c≠.ha/\c≠.pa):uAYH c g h x y u z v l n d:=by
 refine ⟨false,false,1,one_ne_zero,?_,?_⟩<;>cases c<;>simp_all [cap63,unC,ujk,spatialDegree]
def Chosen (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ):Prop:=
 ∃ c v l,uAYH c g h x y u z v l n d/\Choice enabled g h x y u z R T n d m c v l
variable {g h x y u z:FractionRing F[X]}
theorem Quad.here (r:Quad g h x y u z) (t:F):
 Orders t g h x y u z (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z):=
 ⟨⟨r.gn,rfl⟩,⟨r.hn,rfl⟩,⟨r.xn,rfl⟩,⟨r.yn,rfl⟩,⟨r.un,rfl⟩,⟨r.zn,rfl⟩⟩
theorem Quad.liftO {g₁ h₁ x₁ y₁ u₁ z₁:Q}
 (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (t:F):
 let m:=ord t g
 let n:=ord t h
 let i:=ord t x
 let j:=ord t y
 let k:=ord t u
 let l:=ord t z
 Half m n i j k l/\Orders t g₁ h₁ x₁ y₁ u₁ z₁ (m/2) (n/2) (i/2) (j/2) (k/2) (l/2):=by
 simp only[ag,ah,ax,ay,au,az,ord_pow t s.gn,ord_pow t s.hn,ord_pow t s.xn,
  ord_pow t s.yn,ord_pow t s.un,ord_pow t s.zn]
 constructor
 ·constructor<;>omega
 simpa using s.here t
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpSignal60
section UnitCpFirst60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs Quad
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
theorem uBV4 (r:Quad g h x y u z) (rel:R*T=h*T^2) (tn:T≠0)
 (nh:∂ h≠0) (du:∂ u=0) (gc:∂ g≠0->deg (∂ g)<=m):
 deg (∂ (R*T))<=2*deg T+max (deg x+deg g-deg u) (m+deg h-deg g):=by
 have dz:=congrArg rationalDerivative r.link
 rw[ufR,du,zero_add,<-dlextra r.base] at dz
 have dh:=congrArg rationalDerivative r.ratio
 rw[ugO,ugO,du,zero_mul,zero_add,dz] at dh
 have degz:=congrArg spatialDegree r.ratio
 rw[uc8 r.zn r.gn,uc8 r.un r.hn] at degz
 have step:deg (u*∂ h)<=max (deg x+deg g) (deg z+m):=by
  have ne:=mul_ne_zero r.un nh
  rw[<-dh] at ne ⊢
  refine cap_add ?_ ?_ ne
  ·intro t
   have dx:=left_ne_zero_of_mul t
   rw[uc8 dx r.gn]
   have dx':=ujh _ dx
   omega
  intro t
  have dg:=right_ne_zero_of_mul t
  rw[uc8 r.zn dg]
  have dg':=gc dg
  omega
 rw[uc8 r.un nh] at step
 rw[rel,ds,uc8 nh (pow_ne_zero _ tn),udA tn]
 omega
theorem product (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0) (nh:∂ h≠0)
 (nb:∂ ν≠0->deg (∂ ν)<=0) (gc:∂ g≠0->deg (∂ g)<=m)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R)
 (td:4*deg T<=n) (rd:R+ν*T=0\/4*deg (R+ν*T)<=n):
 Chosen en g h x y u z R T n d m:=by
 have rel:R*T=h*T^2:=by rw[rt];field_simp
 have dn:∂ (R*T)≠0:=by rw[rel,ds];exact mul_ne_zero nh (pow_ne_zero _ tn)
 have cap:deg (∂ (R*T))<=(n/2+2*deg T)/2:=by
  have c:=uAki R T ν n tn nb td rd dn
  omega
 have lo (t:F):ord t R+ord t T-(ord t R+ord t T)%2<=ord t (∂ (R*T)):=by
  rw[<-ord_mul t rn tn]
  exact ugV t (mul_ne_zero rn tn) dn
 cases en
 ·refine ⟨.np,_,1,uv2 (by simp),⟨rfl,dn,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],trivial,fun _=>lo t,by simp⟩
 by_cases du:∂ u=0
 ·refine ⟨.pb,_,1,uv2 (by simp),⟨rfl,dn,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,fun _=>uBV4 r rel tn nh du gc⟩⟩
  intro t
  refine ⟨fun _=>lo t,⟨flat_order r.un du t,?_⟩,by simp,by simp⟩
  intro oz
  by_contra! big
  obtain ⟨ne,ordz⟩:=uiJ t r.zn r.xn (oz.trans_lt big)
  have dxz:∂ (z+x)=0:=by
   have eq:=congrArg rationalDerivative r.link
   rw[ufR,du,zero_add,<-dlextra r.base] at eq
   rw[ufR,eq,<-two_mul,CharTwo.two_eq_zero,zero_mul]
  have even:=flat_order ne dxz t
  rw[ordz,oz] at even
  contradiction
 have aux:uAYH .pa g h x y u z (∂ (R*T)) (dl u) n d:=by
  by_cases mn:mix g h x u=0
  ·obtain ⟨dg,dx,dy⟩:=(r.vanish mn).resolve_left (fun t=>nh t.1)
   refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t
   exact ⟨flat_order r.gn dg t,flat_order r.xn dx t,flat_order r.yn dy t⟩
  refine ⟨true,false,_,mn,?_,fun t=>r.mixLow (r.here t) mn⟩
  have dh:4*deg (∂ h)<=n-4*deg T:=by
   rw[rel,ds,uc8 nh (pow_ne_zero _ tn),udA tn] at cap
   omega
  have hm:=r.mix_cap (max (2*deg (g+h)) (2*deg (∂ h))) (2*deg (g+h))
   (le_max_left _ _) (fun _=>le_max_right _ _) rfl mn
  simp only [cap63,if_true]
  omega
 refine ⟨.pa,_,_,aux,⟨rfl,dn,div_ne_zero du r.un,cap,dlmax _ r.un du,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b,c⟩:=r.uLow (r.here t) du
 exact ⟨fun _=>lo t,⟨a,b,c⟩,by simp,by simp⟩
theorem uDBM (r:Quad g h x y u z)
 (dh:∂ h=0) (ng:∂ g≠0) (gc:deg (∂ g)<=m) (mu:dl (x*u)≠0):
 deg (dl (x*u))<=max (-deg x) (m-deg g+deg h-deg (g+h)):=by
 have eq:dl (x*u)=dl y/x+dl g*(h/(g+h)):=by rw[<-r.hf dh,r.mix₂,r.yx]
 rw[eq] at mu ⊢
 refine cap_add ?_ ?_ mu
 ·intro a
  have nd:dl y≠0:=fun z=>a (by rw[z,zero_div])
  have bd:=dlmax _ r.yn (mt (dlzero r.yn).mpr nd)
  rw[ufz nd r.xn]
  exact le_trans (by omega) (le_max_left _ _)
 intro _
 have nn:dl g≠0:=mt (dlzero r.gn).mp ng
 rw[uc8 nn (div_ne_zero r.hn r.fn),ufz r.hn r.fn]
 unfold dl
 rw[ufz ng r.gn]
 exact le_trans (by omega) (le_max_right _ _)
theorem bothActive (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0) (dh:∂ h=0) (ng:∂ g≠0)
 (gc:deg (∂ g)<=m):
 Chosen en g h x y u z R T n d m:=by
 have hg (t:F):ord t g-(ord t g)%2<=ord t (∂ g):=ugV t r.gn ng
 have ph (t:F):ord t h%2=0:=flat_order r.hn dh t
 have pn (t:F):(ord t R+ord t T)%2=0:=by
  have w:=ph t
  rw[rt,ord_div t rn tn] at w
  omega
 by_cases mf:mix g h x u=0
 ·have nf:∂ (x*u)=0:=(dlzero (mul_ne_zero r.xn r.un)).mp ((r.hf dh).symm.trans mf)
  have low (t:F):(ord t x+ord t u)%2=0/\
   GPay (ord t g) (ord t x) (ord t y) (ord t z) (ord t (∂ g)):=by
   have a:=flat_order (mul_ne_zero r.xn r.un) nf t
   rw[ord_mul t r.xn r.un] at a
   obtain ⟨b,c⟩:=r.mixG (r.here t) mf ng
   exact ⟨a,b,c⟩
  cases en
  ·refine ⟨.nr,_,1,uv2 (by simp),⟨rfl,ng,one_ne_zero,gc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
   intro t;exact ⟨by simp[Tag.zero],⟨ph t,low t⟩,by simp,fun _=>hg t⟩
  refine ⟨.qb,_,1,uv2 (by simp),⟨rfl,ng,one_ne_zero,gc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨fun _=>⟨pn t,hg t⟩,⟨ph t,low t⟩,by simp,by simp⟩
 have mu:dl (x*u)≠0:=(r.hf dh) ▸ mf
 have uc:=dlmax _ (mul_ne_zero r.xn r.un) (mt (dlzero (mul_ne_zero r.xn r.un)).mpr mu)
 have low (t:F): -((ord t x+ord t u)%2)<=ord t (dl (x*u))/\
  MixOrd (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t (dl (x*u))):=by
  refine ⟨(lowL ((r.here t).ax.prod (r.here t).au)).low mu,?_⟩
  rw[<-r.hf dh]
  exact r.mixLow (r.here t) mf
 cases en
 ·refine ⟨.nq,1,dl (x*u),uv2 (by simp),⟨rfl,one_ne_zero,mu,by simp[Tag.route,Route.cap,spatialDegree],uc,?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],⟨ph t,low t⟩,by simp,by simp⟩
 refine ⟨.qa,_,dl (x*u),uv2 (by simp),⟨rfl,ng,mu,gc,le_min uc (uDBM r dh ng gc mu),?_,by simp⟩⟩
 intro t;exact ⟨fun _=>⟨pn t,hg t⟩,⟨ph t,low t⟩,by simp,by simp⟩
theorem pure (r:Quad g h x y u z)
 (dg:∂ g=0) (dh:∂ h=0) (dx:∂ x≠0) (en:Bool):
 Chosen en g h x y u z R T n d m:=by
 have yn:∂ y≠0:=(dlextra r.base) ▸ dx
 have nz:dl y≠0:=div_ne_zero yn r.yn
 have yl:=dlmax y r.yn yn
 cases en
 ·have eq:dl (x*u)=dl (x*y):=by rw[dlprod r.xn r.un,dlprod r.xn r.yn,r.both dg dh]
  have mn:mix g h x u≠0:=by rw[r.hf dh,eq,r.xy];exact div_ne_zero (div_ne_zero dx r.xn) r.yn
  have mu:dl (x*u)≠0:=(r.hf dh) ▸ mn
  have t0:=dlmax _ (mul_ne_zero r.xn r.un) (mt (dlzero (mul_ne_zero r.xn r.un)).mpr mu)
  refine ⟨.nq,1,dl (x*u),uv2 (by simp),⟨rfl,one_ne_zero,mu,by simp[Tag.route,Route.cap,spatialDegree],t0,?_,by simp⟩⟩
  intro t
  refine ⟨by simp[Tag.zero],⟨flat_order r.hn dh t,(lowL ((r.here t).ax.prod (r.here t).au)).low mu,?_⟩,by simp,by simp⟩
  rw[<-r.hf dh]
  exact r.mixLow (r.here t) mn
 refine ⟨.lg,dl y,1,uv2 (by simp),⟨rfl,nz,one_ne_zero,yl,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=r.yLow (r.here t) yn
 have eq:=flat_order r.gn dg t
 exact ⟨fun _=>⟨eq,by omega,by omega⟩,trivial,by simp,by simp⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpFirst60
section UnitCpSecond60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open Quad
theorem uDeD {g h x y u z:Q} (r:Quad g h x y u z)
 (dh:∂ h=0) (du:∂ u=0) (ng:∂ g≠0) (q:F):
 let gord:=ord q g
 let xord:=ord q x
 let yord:=ord q y
 let zord:=ord q z
 gord-zord+xord-xord%2<=ord q (∂ g)/\gord-zord+yord-yord%2<=ord q (∂ g)/\gord-zord%2<=ord q (∂ g):=by
 have ab:=congrArg rationalDerivative r.ratio
 rw[ugO,ugO,dh,du,zero_mul,mul_zero,add_zero] at ab
 have eq:∂ z*g=z*∂ g:=(eq_neg_of_add_eq_zero_left ab).trans (CharTwo.neg_eq _)
 have zn:∂ z≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero r.zn ng)
 have yz:∂ y=∂ z:=by rw[<-r.link,ufR,du,zero_add]
 have xz:∂ x=∂ z:=(dlextra r.base).trans yz
 have xo:=ugV q r.xn (xz ▸ zn)
 have yo:=ugV q r.yn (yz ▸ zn)
 have zo:=ugV q r.zn zn
 have pr:=congrArg (ord q) eq
 rw[ord_mul q zn r.gn,ord_mul q r.zn ng] at pr
 rw[xz] at xo
 rw[yz] at yo
 dsimp only
 omega
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
private theorem uBlK {g ν V:Q} {u:ℤ}
 (gu:g+ν≠0->deg (g+ν)<=u) (u0:0<=u)
 (low: ∃ h:Q,deg (ν+h^4)<4) (ve:g=V^2) (dv: ∂ V≠0):
 deg ((∂ V)^2)<=u+3:=by
 obtain ⟨h,hh⟩:=low
 let L:=V+h^2
 have dl: ∂ L=∂ V:=by unfold L;rw[ufR,uhJ,add_zero]
 have ln:L≠0:=by
  intro z;apply dv;rw[<-dl,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have form:L^2=(g+ν)+(ν+h^4):=by
  unfold L
  rw[add_pow_char _ _ 2,<-pow_mul,<-ve,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^2)<=u+3:=by
  have n:=pow_ne_zero 2 ln
  rw[form] at n ⊢
  exact cap_add (fun z=> by have:=gu z;omega) (fun _=> by omega) n
 have bound:=ujh L (dl ▸ dv)
 rw[dl] at bound
 rw[udA ln] at cap
 rw[udA dv]
 omega
theorem uBlJ {R T ν U:Q} {n:ℤ} (tn:T≠0)
 (td:4*deg T<=n) (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
 (low: ∃ h:Q,deg (ν+h^8)<8) (ue:R/T=U^4) (du: ∂ U≠0):
 deg ((∂ U)^4*T^2)<=(n/2+2*deg T)/2+7:=by
 obtain ⟨h,hh⟩:=low
 let L:=U+h^2
 have dl: ∂ L=∂ U:=by unfold L;rw[ufR,uhJ,add_zero]
 have ln:L≠0:=by
  intro z;apply du;rw[<-dl,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have form:L^4=(R+ν*T)/T+(ν+h^8):=by
  have f:(R+ν*T)/T=R/T+ν:=by rw[add_div,mul_div_cancel_right₀ _ tn]
  unfold L
  rw[show (U+h^2)^4=U^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul,<-ue,f,
   add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^4)<=n/4-deg T+7:=by
  have nn:=pow_ne_zero 4 ln
  rw[form] at nn ⊢
  apply cap_add _ (fun _=> by omega) nn
  intro z
  have rn:R+ν*T≠0:=fun hh=>z (by rw[hh,zero_div])
  rw[ufz rn tn]
  have h:=rd.resolve_left rn
  omega
 have bound:=ujh L (dl ▸ du)
 rw[dl] at bound
 rw[udA ln] at cap
 rw[uc8 (pow_ne_zero _ du) (pow_ne_zero _ tn),udA du,udA tn]
 omega
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
include s ag ah ax ay au az rt rn tn
theorem flatH (dh:∂ h₁=0) (ng:∂ g₁≠0)
 (gu:g+ν≠0->deg (g+ν)<=m) (m0:0<=m) (low: ∃ b:Q,deg (ν+b^4)<4):
 Chosen true g h x y u z R T n d m:=by
 have vc:=uBlK gu m0 low ag ng
 have nz:=pow_ne_zero 2 ng
 have old (t:F):Route.root41.point (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
  (ord t R) (ord t T) (ord t ((∂ g₁)^2)):=by
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have a1:=a.a
  have a2:=a.b
  have a3:=a.c
  have a4:=flat_order s.hn dh t
  have b1:=b.ah.2
  rw[rt,ord_div t rn tn] at b1 a2
  have b2:=(lowD b.ag).low ng
  rw[ord_pow t ng]
  unfold Route.point
  refine ⟨by omega,by omega,by omega,?_⟩
  omega
 by_cases mf:mix g₁ h₁ x₁ u₁=0
 ·have nf:∂ (x₁*u₁)=0:=(dlzero (mul_ne_zero s.xn s.un)).mp ((s.hf dh).symm.trans mf)
  refine ⟨.hb,_,1,uv2 (by simp),⟨rfl,nz,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have c:=flat_order (mul_ne_zero s.xn s.un) nf t
  rw[ord_mul t s.xn s.un,b.ax.2,b.au.2] at c
  obtain ⟨d₁,d₂⟩:=s.mixG b mf ng
  refine ⟨fun _=>old t,⟨a,?_,?_⟩,by simp,by simp⟩
  ·have ax:=a.c;have au:=a.e;omega
  rw[ord_pow t ng]
  constructor<;>omega
 have mu:dl (x₁*u₁)≠0:=(s.hf dh) ▸ mf
 have uc:=dlmax _ (mul_ne_zero s.xn s.un) (mt (dlzero (mul_ne_zero s.xn s.un)).mpr mu)
 refine ⟨.ha,_,dl (x₁*u₁),?_,⟨rfl,nz,mu,vc,uc,?_,by simp⟩⟩
 ·by_cases du:∂ u₁=0
  ·refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t
   have f:=flat_order s.un du t
   obtain ⟨a,b,c⟩:=uDeD s dh du ng t
   simp only[unC,ujk,Bool.false_eq_true,if_false,ag,ax,ay,az,au,ord_pow t s.gn,
    ord_pow t s.xn,ord_pow t s.yn,ord_pow t s.zn,ord_pow t s.un,ord_pow t ng]
   omega
  refine ⟨true,false,_,div_ne_zero du s.un,dlmax _ s.un du,?_⟩
  intro t
  obtain ⟨_,o⟩:=s.liftO ag ah ax ay au az t
  obtain ⟨a,b,c⟩:=s.uLow o du
  exact ⟨a,b,c⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 refine ⟨fun _=>old t,⟨a,?_,(lowL (b.ax.prod b.au)).low mu⟩,by simp,by simp⟩
 rw[<-s.hf dh]
 exact s.mixLow b mf
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpSecond60
section UnitCpTilt60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open Quad
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
private theorem uBlA {g ν V:Q} {u:ℤ}
 (gu:g+ν≠0->deg (g+ν)<=u) (u0:0<=u)
 (low: ∃ h:Q,deg (ν+h^8)<8) (ve:g=V^4) (dv:∂ V≠0):
 deg ((∂ V)^4)<=u+7:=by
 obtain ⟨h,hh⟩:=low
 let L:=V+h^2
 have dl:∂ L=∂ V:=by unfold L;rw[ufR,uhJ,add_zero]
 have ln:L≠0:=by
  intro z;apply dv;rw[<-dl,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have form:L^4=(g+ν)+(ν+h^8):=by
  unfold L
  rw[show (V+h^2)^4=V^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,
   <-pow_mul,<-ve,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^4)<=u+7:=by
  have n:=pow_ne_zero 4 ln
  rw[form] at n ⊢
  exact cap_add (fun z=>by have:=gu z;omega) (fun _=>by omega) n
 have bound:=ujh L (dl ▸ dv)
 rw[dl] at bound
 rw[udA ln] at cap
 rw[udA dv]
 omega
include s ag ah ax ay au az rt rn tn
theorem tilt (dh:∂ h₁=0) (dg:∂ g₁=0) (dx:∂ x₁≠0)
 (td:4*deg T<=n):
 Chosen true g h x y u z R T n d m:=by
 have dy:∂ y₁≠0:=(dlextra s.base) ▸ dx
 have ly:dl y₁≠0:=div_ne_zero dy s.yn
 have lu:dl u₁≠0:=by rw[s.both dg dh];exact ly
 have lc:=dlmax y₁ s.yn dy
 have vc:deg (T*dl y₁)<=(n/2+2*deg T)/4:=by
  rw[uc8 tn ly]
  omega
 refine ⟨.tilt,_,dl y₁,uv2 (by simp),⟨rfl,mul_ne_zero tn ly,ly,vc,lc,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 have t1:=flat_order s.gn dg t
 have t2:=flat_order s.hn dh t
 rw[b.ag.2] at t1
 rw[b.ah.2] at t2
 have gu:ord t g%4=0:=by have:=a.a;omega
 have hu:ord t h%4=0:=by have:=a.b;omega
 have hh:=hu
 rw[rt,ord_div t rn tn] at hh
 obtain ⟨o,p⟩:=s.yLow b dy
 have un: -((ord t u/2)%2)<=ord t (dl y₁):=by
  rw[<-s.both dg dh]
  exact (lowL b.au).low lu
 refine ⟨?_,⟨a,gu,hu,o,p,un⟩,by simp,by simp⟩
 intro _
 have e:=a.c
 have f:=a.d
 rw[ord_mul t tn ly]
 exact ⟨by omega,hh,gu,ord t x/2,ord t y/2,by omega,by omega,by omega,by omega⟩
theorem lowBoth (dh:∂ h₁=0) (dg:∂ g₁=0) (dx:∂ x₁=0)
 (td:4*deg T<=n) (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
 (low: ∃ b:Q,deg (ν+b^8)<8) (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R)
 (gu:g+ν≠0->deg (g+ν)<=m) (m0:0<=m):
 Chosen true g h x y u z R T n d m:=by
 obtain ⟨g₂,h₂,x₂,y₂,u₂,z₂,b,fg,fh,fx,fy,fu,fz⟩:=s.lift dg dh dx
 have eq:R/T=h₂^4:=by rw[<-rt,ah,fh,<-pow_mul]
 have oo (t:F):ord t R-ord t T=4*ord t h₂:=by
  rw[<-ord_div t rn tn,eq,ord_pow t b.hn];rfl
 have old (t:F):ord t g%4=0/\ord t x%4=0/\ord t y%4=0/\ord t u%2=0:=by
  rw[ag,ax,ay,au,fg,fx,fy,ord_pow t (pow_ne_zero _ b.gn),ord_pow t (pow_ne_zero _ b.xn),
   ord_pow t (pow_ne_zero _ b.yn),ord_pow t b.gn,ord_pow t b.xn,ord_pow t b.yn,ord_pow t s.un]
  refine ⟨by omega,by omega,by omega,by omega⟩
 have half63 (t:F):
  ord t g=4*ord t g₂/\ord t h=4*ord t h₂/\ord t x=4*ord t x₂/\
  ord t y=4*ord t y₂/\ord t u=4*ord t u₂/\ord t z=4*ord t z₂:=by
  simp only[ag,ah,ax,ay,au,az,ord_pow t s.gn,ord_pow t s.hn,ord_pow t s.xn,ord_pow t s.yn,
   ord_pow t s.un,ord_pow t s.zn,fg,fh,fx,fy,fu,fz,ord_pow t b.gn,ord_pow t b.hn,
   ord_pow t b.xn,ord_pow t b.yn,ord_pow t b.un,ord_pow t b.zn,ord_pow t (pow_ne_zero _ b.gn),
   ord_pow t (pow_ne_zero _ b.hn),ord_pow t (pow_ne_zero _ b.xn),ord_pow t (pow_ne_zero _ b.yn),
   ord_pow t (pow_ne_zero _ b.un),ord_pow t (pow_ne_zero _ b.zn)]
  omega
 by_cases dz:∂ h₂=0
 ·have pick (l:Q) (t:F):Pick .eight (ord t g) (ord t h) (ord t x) (ord t y)
   (ord t u) (ord t z) (ord t R) (ord t T) (ord t R) (ord t l):=by
   obtain ⟨a1,a2,a3,a4⟩:=old t
   have e:=oo t
   have f:=flat_order b.hn dz t
   exact ⟨fun _=>⟨by omega,by omega,by omega,by omega,a1,by omega,by omega⟩,a4,by simp,by simp⟩
  by_cases g0:∂ g₂=0
  ·refine ⟨.eight,R,1,?_,⟨rfl,rn,one_ne_zero,le_rfl,?_,pick 1,by simp⟩⟩
   ·refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
    intro t
    have e:=half63 t
    have f:=flat_order b.gn g0 t
    simp only[unC,Bool.false_eq_true,if_false]
    omega
   simp only[slit72,Tag.limit,spatialDegree,map_one,RatFunc.intDegree_one]
   omega
  have eg:g=g₂^4:=by rw[ag,fg,<-pow_mul]
  have bd:=uBlA gu m0 low eg g0
  refine ⟨.eight,R,(∂ g₂)^4,?_,⟨rfl,rn,pow_ne_zero _ g0,le_rfl,bd,pick _,by simp⟩⟩
  by_cases mf:mix g₂ h₂ x₂ u₂=0
  ·have nf:∂ (x₂*u₂)=0:=(dlzero (mul_ne_zero b.xn b.un)).mp ((b.hf dz).symm.trans mf)
   refine ⟨false,true,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t
   have f:=flat_order (mul_ne_zero b.xn b.un) nf t
   rw[ord_mul t b.xn b.un] at f
   obtain ⟨c₁,c₂⟩:=b.mixG (b.here t) mf g0
   have h₀:=ugV t b.gn g0
   obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
   simp only[unC,Bool.false_eq_true,if_false,if_true,ord_pow t g0,q1,q3,q4,q5,q6]
   omega
  have mu:dl (x₂*u₂)≠0:=(b.hf dz) ▸ mf
  have lim:=dlmax _ (mul_ne_zero b.xn b.un) (mt (dlzero (mul_ne_zero b.xn b.un)).mpr mu)
  refine ⟨true,true,_,mu,lim,?_⟩
  intro t
  obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
  have h₀:=ugV t b.gn g0
  simp only[unC,if_true,ord_pow t g0,q1,q2,q3,q4,q5,q6]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw[<-b.hf dz]
  convert b.mixLow (b.here t) mf using 1<;>first | rfl | omega
 have vc:=uBlJ tn td rd low eq dz
 have vn:=mul_ne_zero (pow_ne_zero 4 dz) (pow_ne_zero 2 tn)
 refine ⟨.four,_,1,?_,⟨rfl,vn,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 ·by_cases mf:mix g₂ h₂ x₂ u₂=0
  ·obtain ⟨gflat,xflat,yflat⟩:=(b.vanish mf).resolve_left (fun a=> dz a.1)
   have du:∂ u₂≠0:=by
    intro d0
    have iz:∂ z₂=0:=by rw[<-b.link,ufR,d0,zero_add] at yflat;exact yflat
    have t:=congrArg rationalDerivative b.ratio
    rw[ugO,ugO,iz,d0,gflat,zero_mul,mul_zero,add_zero,zero_mul,zero_add] at t
    exact mul_ne_zero b.un dz t.symm
   refine ⟨false,false,_,div_ne_zero du b.un,dlmax _ b.un du,?_⟩
   intro t
   obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
   obtain ⟨a₁,a₂,a₃⟩:=b.uLow (b.here t) du
   have A:=flat_order b.gn gflat t
   have X₁:=flat_order b.xn xflat t
   have Y₁:=flat_order b.yn yflat t
   simp only[unC,ujk,Bool.false_eq_true,if_false,q1,q3,q4,q5,q6]
   refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
   have l:ULow (ord t x₂) (ord t y₂) (ord t u₂) (ord t z₂) (ord t (dl u₂)):=⟨a₁,a₂,a₃⟩
   convert l using 1<;> first | rfl | omega
  have hlim:deg (mix g₂ h₂ x₂ u₂)<=max 0 ((n+2097152-4*d+28)/16):=by
   have eqg:g+h=(g₂+h₂)^4:=by
    rw[ag,ah,fg,fh,<-pow_mul,<-pow_mul]
    exact (add_pow_char_pow _ _ 2 2).symm
   rw[eqg,udA b.fn] at dd
   have conv:=vc
   rw[uc8 (pow_ne_zero 4 dz) (pow_ne_zero 2 tn),
    udA dz,udA tn] at conv
   refine cap_add (fun e=>(dlmax _ (mul_ne_zero b.xn b.un)
    (mt (dlzero (mul_ne_zero b.xn b.un)).mpr e)).trans (le_max_left _ _)) ?_ mf
   intro _
   rw[ufz dz b.fn]
   omega
  refine ⟨true,false,_,mf,hlim,?_⟩
  intro t
  obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
  have e:=b.mixLow (b.here t) mf
  simp only[unC,ujk,if_true,q1,q2,q3,q4,q5,q6]
  refine ⟨by omega,by omega,?_⟩
  convert e using 1<;>omega
 intro t
 obtain ⟨a1,a2,a3,a4⟩:=old t
 have e:=oo t
 have f:=ugV t b.hn dz
 refine ⟨fun _=>⟨by omega,by omega,by omega,?_,a1,by omega,by omega⟩,a4,by simp,by simp⟩
 rw[ord_mul t (pow_ne_zero _ dz) (pow_ne_zero _ tn),ord_pow t dz,ord_pow t tn]
 omega
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpTilt60
section UnitCpEven60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open Quad
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
include s ag ah ax ay au az rt rn tn
theorem highH (dh:∂ h₁≠0)
 (gu:g+ν≠0->deg (g+ν)<=m) (m0:0<=m)
 (td:4*deg T<=n) (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
 (low: ∃ b:Q,deg (ν+b^4)<4)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R):
 Chosen true g h x y u z R T n d m:=by
 have vc:deg (T*∂ h₁)<=(n/2+2*deg T)/4:=by
  have l:=uBOO R T ν h₁ n tn td rd low (rt.symm.trans ah) dh
  omega
 have nz:=mul_ne_zero tn dh
 have old (t:F):Route.even.point (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
  (ord t R) (ord t T) (ord t (T*∂ h₁)):=by
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  obtain ⟨a1,a2,a3,a4,_,_⟩:=a
  have b2:=(lowD b.ah).low dh
  rw[ord_mul t tn dh]
  rw[rt,ord_div t rn tn] at a2 b2
  exact ⟨by omega,by omega,by omega,by omega,(ord t R-ord t T)/2,by omega,by omega⟩
 by_cases mf:mix g₁ h₁ x₁ u₁=0
 ·obtain ⟨dg,dx,dy⟩:=(s.vanish mf).resolve_left (fun p=>dh p.1)
  refine ⟨.eb,_,1,uv2 (by simp),⟨rfl,nz,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have q1:=flat_order s.gn dg t
  have q2:=flat_order s.xn dx t
  have q3:=flat_order s.yn dy t
  rw[b.ag.2] at q1
  rw[b.ax.2] at q2
  rw[b.ay.2] at q3
  refine ⟨fun _=>old t,⟨a,?_⟩,by simp,by simp⟩
  obtain ⟨a1,a2,a3,a4,_,_⟩:=a
  exact ⟨by omega,by omega,by omega⟩
 have fs:2*deg (g₁+h₁)=deg (g+h):=by
  rw[ag,ah,<-add_pow_char _ _ 2,udA s.fn];rfl
 have df:2*deg (g₁+h₁)<=m+n/4-deg T:=by
  rw[fs]
  have eq:g+h=(g+ν)+(R+ν*T)/T:=by
   rw[rt,add_div,mul_div_cancel_right₀ _ tn,add_assoc,add_comm (R/T),<-add_assoc ν,
    CharTwo.add_self_eq_zero,zero_add]
  have t0:g+h≠0:=by rw[ag,ah,<-add_pow_char _ _ 2];exact pow_ne_zero _ s.fn
  rw[eq] at t0 ⊢
  refine cap_add (fun b=>by have:=gu b;omega) ?_ t0
  intro b
  have c:R+ν*T≠0:=fun e=>b (by rw[e,zero_div])
  rw[ufz c tn]
  have:=rd.resolve_left c
  omega
 have ch:∂ h₁≠0->2*deg (∂ h₁)<=m+n/4-deg T:=by
  rw[uc8 tn dh] at vc
  omega
 have lc:deg (mix g₁ h₁ x₁ u₁)<=(m+(n+2097152)/4-d)/2:=by
  have cc:=s.mix_cap _ _ df ch fs mf
  omega
 refine ⟨.ea,_,_,uv2 (by simp),⟨rfl,nz,mf,vc,lc,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 exact ⟨fun _=>old t,⟨a,s.mixLow b mf⟩,by simp,by simp⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpEven60
section UnitCpCuts60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
theorem choose (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
 (nb:∂ ν≠0->deg (∂ ν)<=0)
 (gu:g+ν≠0->deg (g+ν)<=m) (m0:0<=m)
 (td:4*deg T<=n) (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
 (low: ∃ b:Q,deg (ν+b^4)<4) (low8: ∃ b:Q,deg (ν+b^8)<8)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R):
 Chosen en g h x y u z R T n d m:=by
 have gc:∂ g≠0->deg (∂ g)<=m:=by
  intro dg
  have eq:∂ g=∂ (g+ν)+∂ ν:=by
   rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[eq] at dg ⊢
  refine cap_add ?_ (fun n=>(nb n).trans m0) dg
  intro n
  refine le_trans (ujh _ n) ((sub_le_self _ (by decide:(0:ℤ)<=1)).trans (gu ?_))
  intro z;apply n;rw[z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 by_cases dh:∂ h=0
 case neg=>exact product r en rt rn tn dh nb gc tr dd td rd
 by_cases dg:∂ g=0
 case neg=>exact bothActive r en rt rn tn dh dg (gc dg)
 by_cases dx:∂ x=0
 case neg=>exact pure r dg dh dx en
 obtain ⟨g₁,h₁,x₁,y₁,u₁,z₁,s,ag,ah,ax,ay,au,az⟩:=r.lift dg dh dx
 cases en
 ·refine ⟨.ns,1,1,uv2 (by simp),⟨rfl,one_ne_zero,one_ne_zero,by simp[Tag.route,Route.cap,spatialDegree],
   by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t
  exact ⟨by simp[Tag.zero],(s.liftO ag ah ax ay au az t).1,by simp,by simp⟩
 by_cases f:∂ h₁=0
 case neg=>exact highH s ag ah ax ay au az rt rn tn f gu m0 td rd low tr dd
 by_cases b:∂ g₁=0
 case neg=>exact flatH s ag ah ax ay au az rt rn tn f b gu m0 low
 by_cases c:∂ x₁=0
 ·exact lowBoth s ag ah ax ay au az rt rn tn f b c td rd low8 tr dd gu m0
 exact tilt s ag ah ax ay au az rt rn tn f b c td
def Tri (a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
theorem triangle {a b c:Q} (an:a≠0) (bn:b≠0) (cn:c≠0) (eq:a+b=c) (t:F):
 Tri (ord t a) (ord t b) (ord t c):=by
 obtain ⟨p,q,r⟩:=u44 t an bn cn eq
 exact ⟨min_le_iff.mp r,min_le_iff.mp q,min_le_iff.mp p⟩
structure Loc (c:Tag) (K O L A G Y₀ R T V W:ℤ):Prop where
 atPlace:∃ x y u z:ℤ,
  2*x=K-2*A-4*R/\2*y=O+2*G-L-2*A-4*R/\u=O+2*G+T-A-2*R/\z=O+G+Y₀-A-R/\
  Tri x y 0/\Tri u z y/\Pick c (G-Y₀) (R-T) x y u z R T V W
theorem loc_old {k o l a b e p q v w:ℤ} {c:Tag}
 (h:Loc c k o l a b e p q v w) (hh:c.zero=true):
 ∃ J W:ℤ,2*J=o-l+2*e-2*a/\2*W=k-2*a/\c.route.point (b-e) J W p q v:=by
 obtain ⟨x,y,u,z,r,s,_,_,_,_,t⟩:=h.atPlace
 exact ⟨y-(b-e)+2*p,x+2*p,by omega,by omega,t.old hh⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
open ucs
def grade (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .pa =>6*k+2*a-2*d+3*o-z+24*i-4*b+3*T+3*v+3*w
 | .pb =>3*k+a-2*d+3*o+10*i-3*T+4*v
 | .qa =>4*k-3*l-a+13*i-2*R+4*H+2*w
 | .qb =>2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v
 | .lg =>k-l+5*i+yy+v
 | .ea =>2*k-l+a-z+6*i-R+2*H+v+2*w
 | .eb =>2*k-s+a+d-z+7*i+yy+2*v
 | .tilt =>2*k-2*l+a-z+10*i-b+2*w
 | .ha =>21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w
 | .hb =>2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v
 | .four =>14*k-l-12*s+5*a+8*d-4*o-4*z+47*i-8*b+4*yy+2*R+4*H+2*v
 | .eight =>7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R
 | .np =>k+d+4*i+P+v
 | .nq =>7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w
 | .nr =>4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy)
 | .ns =>k-2*l+2*o-2*z+8*i+4*P
structure Cell (c:Tag) (o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ):Prop where
 data:AlphaCompanionOrderRows o g a h y m k Q l R T θ g₁ f d s π₀ zd i e
 bs:0<=b/\b<=i
 g0:0<=g
 g1:0<=g₁
 node:e=1->y=(if 0<g then 1 else 0)/\f=(if 0<g₁ then 1 else 0)
 par:l%2=f
 s0:0<=s
 boost:b=1->a=0\/0 < m->m+1<=k+2*i
 h0:0<=H
 hc:H+i<=1
 hh:H<=e
 tp:0<=T+k+3*i
 ro: -π₀-1+e<=4*R
 one:b=1->a=1->k=-2->0<=R
 sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q
 sharper:0<g->m+i-e<=a+2*Q
 yr:0<=yy
 red:g=0\/yy=0
 ze:c.zero=true->g=g₁/\y=f/\l<=2*s-o/\(i=0->m=0->a=3->h=1->s=1->2<=k)/\(0<s->l=2*s-o)/\yy=zd
 nz:c.zero=false->d<=P/\0<=P+d/\(P+d)%2=0/\g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P
 raw:Loc c (k+4*H) o l a g yy R T v w
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
/-- The two sources coincide on the zero-cross branch. In particular a simple
leading root can never have middle order zero. -/
theorem Cell.zeroFactor77 {c:Tag}
 (q:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (z:c.zero=true):a+h=2*o+y/\a+h=4*d+3*y/\a+h ≠ 1:=by
 have r:=q.data.factor
 have t:=q.data.second_factor
 have u:=(q.ze z).2.1
 have n:=q.data.source
 exact ⟨r,by omega,by omega⟩
theorem zeroCounts77 {a h i H E e:ℤ} (exclude:a+h ≠ 1) (an:0<=a)
 (hn : -i<=h) (ni:0<=i) (nh:0<=H) (ne:0<=E)
 (total:i+H+E<=e) (bit:e<=1)
 (grid:e=1/\i=0/\H=0/\E=0->a=0) :
 E=(if E=1/\(a ≠ 1\/h ≠ 0) then 1 else 0:ℤ)/\
 3*(a%2)<=a+2*(i+H+E+(if e=0/\a=1/\h > 0 then 1 else 0:ℤ)):=by
 constructor <;> split_ifs <;> omega
theorem Cell.ke {c:Tag} (h₀:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k%2=0:=by
 obtain ⟨_,_,_,_,p,_⟩:=h₀.raw.atPlace
 omega
theorem Cell.tr {c:Tag} (h₀:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k+4*H>=θ-l\/k+4*H>=2*a+4*R:=by
 obtain ⟨_,_,_,_,p,q,_,_,⟨t,_⟩,_⟩:=h₀.raw.atPlace
 have f:=h₀.data.wronskian
 omega
theorem Cell.large {c:Tag} (h₀:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 l<=-o-2*min (yy+R) (g+T)/\(yy+R=g+T\/l=-o-2*min (yy+R) (g+T)):=by
 obtain ⟨_,_,_,_,_,q,t,u,_,⟨r,s,w⟩,_⟩:=h₀.raw.atPlace
 omega
end
section
open ucs
section
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
theorem uCMo {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F->ℤ):
 (∑ x∈set,grade c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
 grade c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x) (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x) (∑ x∈set,v x) (∑ x∈set,w x):=by
 cases c<;>simp only[grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
theorem uCMn (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
 (r:0<=grade c k l s a d o z i b yy P R H T v w) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀):
 0<=grade c k l s a d o z j b yy P R H T V₀ W₀:=by
 cases c<;>simp only[grade] at *<;>omega
end
section
set_option maxHeartbeats 2800000
def supplement (t:Route) (k l s a d j z p b y R v B u e o:ℤ):Prop:=match t with
 | .fourth=>0<=28*k-2*l-24*s+10*a+16*d-8*j-8*z+94*p-16*b+8*y+4*R+8*v+(B+4*R-4194304+28)
 | .eighth52=>0<=7*k-l-7*s+2*a+3*d-j-z+23*p-8*b+v+R
 | .root41=>0<=21*k-13*l-6*s+11*a+24*d-13*j-7*z+70*p+36*y-2*R+4*v+2*(R-524288)+18*(u-y+3)\/0<=2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)
 | .tilt41=>0<=2*k-2*l+a-z+10*p-b
 | .even=>0<=16*k-8*l+8*a-8*z+48*p-8*R+16*v+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o)\/0<=8*k-4*s+4*a+4*d-4*z+28*p+4*y+(B+4*R-4194304)
 | .product=>0<=24*k+8*a-8*d+12*j-4*z+96*p-16*b+12*(R-524288)+3*(B+4*R-4194304)\/0<=3*k+a-2*d+3*j+10*p-3*(R-524288)+(B+4*R-4194304)
 | .quotient=>0<=4*k-3*l-a+13*p-2*R+4*v\/0<=2*k-2*l-a+2*j+10*p-3*b+4*y-2*R+2*(u-y)
 | .logarithm=>0<=k-l+5*p+y
def persist (k l s a d j z p b y R v B h P:ℤ):Prop:=
 0<=4*k+4*d+16*p+4*P+(B+4*R-4194304)\/
 0<=7*k-3*l-6*s-d+2*j+24*p+3*P-2*R+2*v\/
 0<=8*k-2*l-10*s+2*a+2*d+4*j-2*z+32*p-6*b+2*P-2*R+(a+h-2*j+4*y)\/
 0<=k-2*l+2*j-2*z+8*p+4*P
theorem pay (c:Tag) (k l s a d j z p b y R v B u e o h P T m D:ℤ)
 (payoff:0<=grade c k l s a d j z p b y P R v T
  (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
 (zero:c.zero=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o):
 (c.zero=true->supplement c.route k l s a d j z p b y R v B u e o)/\(c.zero=false->persist k l s a d j z p b y R v B h P):=by
 cases c<;>simp only[Tag.zero,Tag.route,Tag.limit,grade,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,supplement,persist,
  false_implies,true_implies,and_true,true_and] at *<;>omega
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCpCuts60
section UnitCpNative60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
def height {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):ℤ:=
  (max A.layer.num.natDegree A.layer.den.natDegree:ℤ)-A.layer.den.natDegree
noncomputable def distance {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):ℤ:=
  deg A.phi-(A.layer.den.natDegree:ℤ)+524288
def umA (c:Tag) (flag:Bool) (K₇ O L₇ A G₇ Y₀ R T V W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=K₇-2*A-4*R/\2*y=O+2*G₇-L₇-2*A-4*R/\u=O+2*G₇+T-A-2*R/\z=O+G₇+Y₀-A-R/\
  ujk c flag (G₇-Y₀) (R-T) x y u z V W
def ulN (c:Tag) (flag active:Bool) (K₇ O L₇ A G₇ Y₀ R T V U W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=K₇-2*A-4*R/\2*y=O+2*G₇-L₇-2*A-4*R/\u=O+2*G₇+T-A-2*R/\z=O+G₇+Y₀-A-R/\
  unC c flag active (G₇-Y₀) (R-T) x y u z V U W
structure Pass {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T) (r:K[X])
 (c:Tag) (v l:G):Prop where
 same:c.zero=true↔A.P=0
 vn:v≠0
 ln:l≠0
 vc:deg v<=c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*deg T) (height A) (deg R)
 lc:deg l<=c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)
 lc72:deg l<=slit72 c (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
  ((D.gj 2).natDegree+2*deg R-deg (udG p q r)/2) (height A+deg R-distance A)
 atSite:∀ x:L,Loc c (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l)
 bonus:∃ (flag active:Bool) (extra:G),extra≠0/\deg extra<=cap63 c flag (NativeAlphaData.bound4 D s) (distance A)/\
  ∀ x:L,ulN c flag active (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra)
 pb:c=.pb->2*deg v<=4*deg T+max
  (deg (udG p q r)-2*(deg A.layer.next+2*(A.layer.den.natDegree:ℤ))-2*deg R)
  (2*height A)
theorem native
 {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (p0:s.P0≠0) (qn:q≠0) (r:K[X])
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Rn:R≠0) (Tn:T≠0)
 (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (tr:deg R=deg T+524288)
 (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399):∃ c v l,Pass A r c v l:=by
 let a:=planeMap (D.gj 2)
 let f:=A.layer.next
 let d:=planeMap A.layer.den
 let e:=planeMap A.G
 let c:=planeMap (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have an:a≠0:=nz _ D.ucc
 have fn:f≠0:=A.layer.next_ne
 have dn:d≠0:=nz _ A.layer.den_ne
 have qe:planeMap q=f*e^2:=A.layer.wronskian
 have en:e≠0:=fun z=> nz _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
 have pn:=A.phi_ne r p0 p2 q2 r2 norm
 have gn:g≠0:=div_ne_zero en dn
 have jn:J≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero fn pn) dn) an
 have rel:=utn s p q r p2 q2 r2 R T norm
 have he:planeMap (C (Ndom.coeff 1))=c^4:=by
  unfold c
  rw[<-A.gamma_eq,map_pow,map_pow]
 have ue:ud5 s q r=f*A.phi^2:=A.shifted_eq r p2 q2 r2 norm
 rw[qe,ue,he] at rel
 have we:udG p q r=w^2*a^2:=by
  have term:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w
  rw[term,add_pow_char _ _ 2,div_pow]
  field_simp
  linear_combination -rel-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have wn:w≠0:=fun z=> ukF s p q r p2 q2 r2
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have ne (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n
 obtain ⟨td,rd⟩:=A.u2l Tn norm
 have tl:4*deg (ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rwa [uec jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0\/
  4*deg (ext R+ext (planeMap A.nu)*ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rw[<-map_mul,<-map_add]
  by_cases zero:R+planeMap A.nu*T=0
  ·left;rw[zero,map_zero]
  right
  rw[uec jK _ zero]
  exact rd.resolve_left zero
 have eq:ext w=(ext (c*R))^2+ext g*ext J:=by unfold w;simp only[map_add,map_pow,map_mul]
 have cn:c≠0:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have gu:ext g+ext (planeMap A.nu)≠0->
  deg (ext g+ext (planeMap A.nu))<=
   height A:=by
  unfold height
  rw[<-map_add]
  have form:g+planeMap A.nu=planeMap (C A.gamma*A.layer.num)/planeMap A.layer.den:=by
   unfold g e d
   simp only[NativeAlphaData.G,alphaG,map_add,map_mul]
   field_simp[show planeMap A.layer.den≠0 from dn]
   linear_combination (planeMap A.nu*planeMap A.layer.den)*CharTwo.two_eq_zero (R:=E)
  rw[form]
  intro n
  have vn:=(_root_.map_ne_zero ext).mp n
  have nl:planeMap (C A.gamma*A.layer.num)≠0:=
   fun z=> vn (by rw[z,zero_div])
  rw[uec jK _ vn,ufz nl dn,
   spatialDegree_algebraMap,spatialDegree_algebraMap]
  have m:natDegree (C A.gamma*A.layer.num)<=(C A.gamma).natDegree+A.layer.num.natDegree:=natDegree_mul_le
  rw[natDegree_C,zero_add] at m
  omega
 have rord (x:L):ord x (ext (c*R))=ord x (ext R):=by
  rw[map_mul,ord_mul x (ne _ cn) (ne _ Rn)]
  unfold c
  rw[uiZ,zero_add]
 let U:=planeMap q*T/a
 let Z₀:=f*e*d*R/a
 let b:=(c*R)^2
 have bb:b≠0:=pow_ne_zero _ (mul_ne_zero cn Rn)
 have uu:U≠0:=div_ne_zero (mul_ne_zero (nz _ qn) Tn) an
 have zz:Z₀≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fn en) dn) Rn) an
 have ph:A.phi=d*R+e*T:=rfl
 have split:U+Z₀=g*J:=by
  unfold g J U Z₀
  rw[qe,ph]
  field_simp
  ring
 have rel₂:g*Z₀=U*(R/T):=by
  unfold g U Z₀
  rw[qe]
  field_simp
 have gf:g+R/T=A.phi/(d*T):=by
  unfold g
  rw[ph]
  field_simp
  ring
 have dg:distance A=deg (ext g+ext (R/T))+deg (ext R):=by
  rw[<-map_add,gf,uec jK _ (div_ne_zero pn (mul_ne_zero dn Tn)),
   ufz pn (mul_ne_zero dn Tn),uc8 dn Tn,
   uec jK _ Rn]
  unfold d
  rw[spatialDegree_algebraMap]
  unfold distance
  omega
 have eb:=ne _ bb
 have qu:Quad (ext g) (ext (R/T)) (ext w/ext b) (ext (g*J)/ext b) (ext U/ext b) (ext Z₀/ext b):=by
  refine ⟨ne _ gn,ne _ (div_ne_zero Rn Tn),div_ne_zero (ne _ wn) eb,
   div_ne_zero (ne _ (mul_ne_zero gn jn)) eb,div_ne_zero (ne _ uu) eb,
   div_ne_zero (ne _ zz) eb,?_,?_,?_⟩
  ·have wb:w+g*J=b:=by unfold w b;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[<-add_div,<-map_add,wb,div_self eb]
  ·rw[<-add_div,<-map_add,split]
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (ext Z₀),<-map_mul,rel₂,map_mul]
 have t' :deg (ext R)=deg (ext T)+524288:=by
  rw[uec jK _ Rn,uec jK _ Tn,tr]
 obtain ⟨k,v,l,⟨flag,active,extra,en63,lim63,info⟩,j⟩:=choose qu (decide (A.P=0)) (map_div₀ ext R T) (ne _ Rn) (ne _ Tn)
  (ext_deriv (nu_low A)) gu (by unfold height;omega) tl rl (uABQ A) (uAVp A) t' dg
 have vc:=j.vc
 have ed:deg e=524288+(A.layer.den.natDegree:ℤ):=by
  unfold e planeMap
  rw[spatialDegree_algebraMap,A.G_degree bn qn q2 width]
  omega
 have gd:deg g=524288:=by
  unfold g
  rw[ufz en dn]
  have ddeg:deg d=A.layer.den.natDegree:=by unfold d planeMap;rw[spatialDegree_algebraMap]
  omega
 have lc72:=j.lc
 have xd:deg (ext w/ext b)=deg (udG p q r)/2-((D.gj 2).natDegree:ℤ)-2*deg R:=by
  have cd:deg c=0:=by unfold c planeMap;rw[spatialDegree_algebraMap,natDegree_C];rfl
  have bd:deg b=2*deg R:=by
   unfold b
   rw[udA (mul_ne_zero cn Rn),uc8 cn Rn,cd,zero_add]
   rfl
  have ad:deg a=(D.gj 2).natDegree:=by unfold a planeMap;rw[spatialDegree_algebraMap]
  rw[ufz (ne _ wn) eb,uec jK _ wn,uec jK _ bb,bd,
   we,uc8 (pow_ne_zero _ wn) (pow_ne_zero _ an),udA wn,udA an,ad]
  omega
 have qd:height A-deg (ext g)+deg (ext (R/T))-deg (ext g+ext (R/T))=height A+deg R-distance A:=by
  rw[uec jK _ gn,gd,uec jK _ (div_ne_zero Rn Tn),ufz Rn Tn]
  rw[uec jK _ Rn] at dg
  clear * - dg tr;omega
 rw[xd,qd,show -(deg (udG p q r)/2-((D.gj 2).natDegree:ℤ)-2*deg R)=
  ((D.gj 2).natDegree:ℤ)+2*deg R-deg (udG p q r)/2 by omega] at lc72
 have lc:deg l<=k.limit (NativeAlphaData.bound4 D s) (distance A) (height A):=by
  rw[sub_add_cancel] at lc72
  exact lc72.trans (uDaz _ _ _ _)
 rw[uec jK _ Rn,uec jK _ Tn] at vc
 rw[sub_add_cancel] at lc72 lim63
 have both63 (x:L):Loc k (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l)/\
  ulN k flag active (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra):=by
  have uo:=congrArg (fun a=> ord x (ext a)) ue
  have wo:=congrArg (fun a=> ord x (ext a)) we
  simp only[map_mul,map_pow] at uo wo
  rw[ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ pn)),ord_pow x (ne _ pn)] at uo
  rw[ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),ord_pow x (ne _ wn),
   ord_pow x (ne _ an)] at wo
  have ge:ord x (ext g)=ord x (ext e)-ord x (ext d):=by
   unfold g
   rw[map_div₀,ord_div x (ne _ en) (ne _ dn)]
  have je:ord x (ext J)=ord x (ext f)+ord x (ext A.phi)+ord x (ext d)-ord x (ext a):=by
   unfold J
   simp only[map_mul,map_div₀]
   rw[ord_div x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn)) (ne _ an),
    ord_mul x (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn),ord_mul x (ne _ fn) (ne _ pn)]
  have bo:ord x (ext b)=2*ord x (ext R):=by
   unfold b
   rw[map_pow,ord_pow x (ne _ (mul_ne_zero cn Rn)),rord];rfl
  have Uo:ord x (ext U)=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a):=by
   unfold U
   rw[qe,map_div₀,map_mul,map_mul,map_pow,ord_div x
    (mul_ne_zero (mul_ne_zero (ne _ fn) (pow_ne_zero _ (ne _ en))) (ne _ Tn)) (ne _ an),
    ord_mul x (mul_ne_zero (ne _ fn) (pow_ne_zero _ (ne _ en))) (ne _ Tn),
    ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ en)),ord_pow x (ne _ en)]
   rfl
  have Zo:ord x (ext Z₀)=ord x (ext f)+ord x (ext e)+ord x (ext d)+ord x (ext R)-ord x (ext a):=by
   unfold Z₀
   simp only[map_div₀,map_mul]
   rw[ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn)) (ne _ an),
    ord_mul x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn),
    ord_mul x (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn),ord_mul x (ne _ fn) (ne _ en)]
  have tri:=triangle qu.xn qu.yn one_ne_zero qu.base x
  rw[ord_one] at tri
  have tri':=triangle qu.un qu.zn qu.yn qu.link x
  have newSite:=info x
  have site:=j.point x
  rw[ge,map_div₀,ord_div x (ne _ Rn) (ne _ Tn)] at site newSite
  let xx:=ord x (ext w/ext b)
  let yy:=ord x (ext (g*J)/ext b)
  let uu63:=ord x (ext U/ext b)
  let zz63:=ord x (ext Z₀/ext b)
  suffices rel63:2*xx=ord x (ext (udG p q r))-2*ord x (ext a)-4*ord x (ext R)/\
   2*yy=ord x (ext f)+2*ord x (ext e)-(-ord x (ext (ud5 s q r)))-2*ord x (ext a)-4*ord x (ext R)/\
   uu63=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a)-2*ord x (ext R)/\
   zz63=ord x (ext f)+ord x (ext e)+ord x (ext d)-ord x (ext a)-ord x (ext R) by
   obtain ⟨a₁,a₂,a₃,a₄⟩:=rel63
   exact ⟨⟨⟨xx,yy,uu63,zz63,a₁,a₂,a₃,a₄,tri,tri',site⟩⟩,xx,yy,uu63,zz63,a₁,a₂,a₃,a₄,newSite⟩
  dsimp only[xx,yy,uu63,zz63]
  refine ⟨?_,?_,?_,?_⟩
  ·rw[ord_div x (ne _ wn) eb,bo]
   omega
  ·rw[ord_div x (ne _ (mul_ne_zero gn jn)) eb,bo,map_mul,ord_mul x (ne _ gn) (ne _ jn),ge,je]
   omega
  ·rw[ord_div x (ne _ uu) eb,bo,Uo]
  rw[ord_div x (ne _ zz) eb,bo,Zo]
  ring
 refine ⟨k,v,l,⟨by rw[j.same];simp,j.vn,j.ln,vc,lc,lc72,fun x=>(both63 x).1,
  ⟨flag,active,extra,en63,lim63,fun x=>(both63 x).2⟩,?_⟩⟩
 intro hk
 have bound:=j.pb hk
 rw[uec jK _ Tn,ufz (ne _ wn) eb,
  ufz (ne _ uu) eb,uec jK _ wn,uec jK _ uu,
  uec jK _ gn,uec jK _ (div_ne_zero Rn Tn),
  ufz Rn Tn] at bound
 have ud:deg U=deg A.layer.next+2*deg e+deg T-deg a:=by
  unfold U
  rw[ufz (mul_ne_zero (nz _ qn) Tn) an,uc8 (nz _ qn) Tn,congrArg spatialDegree qe,
   uc8 fn (pow_ne_zero _ en),udA en]
  rfl
 rw[we,uc8 (pow_ne_zero _ wn) (pow_ne_zero _ an),udA wn,udA an]
 clear * - bound ed gd ud tr
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCpNative60
end
