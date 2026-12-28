import ProximityPrize.SubmissionBinaryLower.BetaKOne42
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalNormalized6407
set_option Elab.async false
set_option linter.all false
section UnitGroupOfNativeAlphaTerminalTransportBonuses6407
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma aj (n:ℕ) (f:ℕ ->F[X]) :
  (∑ ij∈Finset.antidiagonal n,f ij.1*f ij.2) =
   if n % 2=0 then (f (n/2)) ^ 2 else 0:=by
 classical
 let s:=Finset.antidiagonal n
 let swap:ℕ × ℕ -> ℕ × ℕ:=fun ij => (ij.2,ij.1)
 have aq:∀ ij∈s,swap ij∈s:=by
  intro ij hij
  rw[Finset.mem_antidiagonal] at hij ⊢
  dsimp only[swap]
  omega
 have av:∀ ij,swap (swap ij)=ij:=fun ⟨_,_⟩ => rfl
 let lo:=s.filter (fun ij => ij.1 < ij.2)
 let hi:=s.filter (fun ij => ij.2 < ij.1)
 let eqSet:=s.filter (fun ij => ij.1=ij.2)
 have aD:Disjoint lo hi:=by
  rw[Finset.disjoint_left]
  intro ij h1 h2
  have a:=(Finset.mem_filter.mp h1).2
  have b:=(Finset.mem_filter.mp h2).2
  omega
 have aC:Disjoint (lo ∪ hi) eqSet:=by
  rw[Finset.disjoint_left]
  intro ij h1 h2
  have e:=(Finset.mem_filter.mp h2).2
  rcases Finset.mem_union.mp h1 with h|h
  ·have a:=(Finset.mem_filter.mp h).2;omega
  ·have a:=(Finset.mem_filter.mp h).2;omega
 have aG:(lo ∪ hi) ∪ eqSet=s:=by
  ext ij
  simp only[lo,hi,eqSet,Finset.mem_union,Finset.mem_filter]
  constructor
  ·rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩)<;>exact h
  ·intro h
   rcases lt_trichotomy ij.1 ij.2 with h1|h2|h3
   ·exact Or.inl (Or.inl ⟨h,h1⟩)
   ·exact Or.inr ⟨h,h2⟩
   ·exact Or.inl (Or.inr ⟨h,h3⟩)
 have aF:(∑ ij∈hi,f ij.1*f ij.2) = ∑ ij∈lo,f ij.1*f ij.2:=by
  refine Finset.sum_bij (fun ij _ => swap ij) ?_ ?_ ?_ ?_
  ·intro ij hij
   have ⟨hm,hlt⟩:=Finset.mem_filter.mp hij
   exact Finset.mem_filter.mpr ⟨aq ij hm,hlt⟩
  ·intro a _ b _ hab
   have:=congrArg swap hab
   simpa [av] using this
  ·intro ij hij
   have ⟨hm,hlt⟩:=Finset.mem_filter.mp hij
   exact ⟨swap ij,Finset.mem_filter.mpr ⟨aq ij hm,hlt⟩,av ij⟩
  ·intro ij _
   dsimp only[swap]
   ring
 have aw:(∑ ij∈s,f ij.1*f ij.2) = ∑ ij∈eqSet,f ij.1*f ij.2:=by
  rw[← aG,Finset.sum_union aC,Finset.sum_union aD,aF,
   CharTwo.add_self_eq_zero,zero_add]
 rw[aw]
 by_cases hev:n % 2=0
 ·rw[ite_eq_left hev]
  have aA:eqSet={(n/2,n/2)}:=by
   ext ⟨a,b⟩
   simp only[eqSet,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.mem_singleton,
    Prod.mk.injEq]
   constructor
   ·rintro ⟨h1,h2⟩;omega
   ·rintro ⟨rfl,rfl⟩;omega
  rw[aA,Finset.sum_singleton,sq]
 ·rw[ite_eq_right hev]
  have aB:eqSet = ∅:=by
   ext ⟨a,b⟩
   simp only[eqSet,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.notMem_empty,
    iff_false]
   rintro ⟨h1,h2⟩
   omega
  rw[aB,Finset.sum_empty]
theorem uw0 (k:ℕ) (p:F[X]) :
  hasseDeriv (2*k) (p ^ 2)=(hasseDeriv k p) ^ 2:=by
 rw[sq,hasseDeriv_mul]
 have h:=aj (2*k) (fun i => hasseDeriv i p)
 rw[h]
 have aq:(2*k) % 2=0:=by omega
 rw[ite_eq_left aq,Nat.mul_div_cancel_left k (by decide:0<2)]
theorem jJ2 (k:ℕ) (p:F[X]) :
  hasseDeriv (2*k+1) (p ^ 2)=0:=by
 rw[sq,hasseDeriv_mul]
 have h:=aj (2*k+1) (fun i => hasseDeriv i p)
 rw[h]
 have hodd:(2*k+1) % 2≠0:=by omega
 rw[ite_eq_right hodd]
theorem uyv (m k:ℕ) (p:F[X]) :
  hasseDeriv (k*2 ^ m) (p ^ (2 ^ m))=(hasseDeriv k p) ^ (2 ^ m):=by
 induction m generalizing k with
 | zero => simp
 | succ m ih =>
  have aq:2 ^ (m+1)=2*2 ^ m:=by ring
  have aq':p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[← pow_mul,mul_comm,aq]
  have av:k*2 ^ (m+1)=2*(k*2 ^ m):=by ring
  rw[aq',av,uw0,ih k,← pow_mul,mul_comm (2 ^ m) 2,← aq]
theorem unl (m n:ℕ) (h:¬ (2 ^ m∣n)) (p:F[X]) :
  hasseDeriv n (p ^ (2 ^ m))=0:=by
 induction m generalizing n with
 | zero => exact (h (one_dvd n)).elim
 | succ m ih =>
  have hpow':p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[← pow_mul,Nat.pow_succ]
  rw[hpow']
  by_cases hev:n % 2=0
  ·obtain ⟨k,rfl⟩:∃ k,n=2*k:=⟨n/2,by omega⟩
   rw[uw0]
   have aq:¬ (2 ^ m∣k):=by
    intro hd
    apply h
    obtain ⟨q,rfl⟩:=hd
    exact ⟨q,by ring⟩
   rw[ih k aq,zero_pow (by decide)]
  ·obtain ⟨k,rfl⟩:∃ k,n=2*k+1:=⟨n/2,by omega⟩
   exact jJ2 k _
omit [CharP F 2] in
theorem uAGd (k:ℕ) (p:F[X]) :
  (hasseDeriv k p).natDegree<=p.natDegree-k:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[hasseDeriv_coeff]
 have aq:p.natDegree<n+k:=by omega
 rw[coeff_eq_zero_of_natDegree_lt aq,mul_zero]
omit [CharP F 2] in
theorem natDegree_hasseDeriv_le (k:ℕ) (p:F[X]) :
  (hasseDeriv k p).natDegree<=p.natDegree:=
 (uAGd k p).trans (Nat.sub_le _ _)
theorem jJ3 (r m:ℕ) (hm:0 < m) :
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
  ·have aq:((X:F[X]) ^ (2 ^ r)).natDegree < m:=by
    rw[natDegree_X_pow]
    omega
   exact hasseDeriv_eq_zero_of_lt_natDegree _ _ aq
theorem u7Q (M:F[X])
  (hlin:∀ n:ℕ,M.coeff n≠0-> ∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0 < m) :
  hasseDeriv m M=C (M.coeff m):=by
 conv_lhs => rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum]
 have aq:∀ n∈M.support,
   hasseDeriv m (C (M.coeff n)*(X:F[X]) ^ n)=if m=n then C (M.coeff n) else 0:=by
  intro n hn
  obtain ⟨r,rfl⟩:=hlin n (mem_support_iff.mp hn)
  rw[← smul_eq_C_mul,map_smul,jJ3 r m hm]
  split_ifs with h
  ·rw[smul_eq_C_mul,mul_one]
  ·rw[smul_zero]
 rw[Finset.sum_congr rfl aq]
 by_cases hmem:m∈M.support
 ·rw[Finset.sum_eq_single m]
  ·simp
  ·intro n _ av;simp[Ne.symm av]
  ·intro hm';exact (hm' hmem).elim
 ·rw[Finset.sum_eq_zero]
  ·rw[notMem_support_iff.mp hmem,map_zero]
  ·intro n hn
   have av:m≠n:=fun h => hmem (h ▸ hn)
   simp[av]
theorem u2G (M:F[X])
  (hlin:∀ n:ℕ,M.coeff n≠0-> ∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0 < m) :
  (hasseDeriv m M).natDegree<=0:=by
 rw[u7Q M hlin m hm,natDegree_C]
noncomputable def hasseD (i:ℕ) (J E:F[X]):F[X]:=
 E*hasseDeriv i J+J*hasseDeriv i E
theorem uAAy (M J E source:F[X]) (m i:ℕ) :
  let ℓ:=2 ^ m
  J ^ ℓ=M*E ^ ℓ+source →
  (hasseD i J E) ^ ℓ =
   (E ^ ℓ*hasseDeriv (i*ℓ) source+(hasseDeriv i E) ^ ℓ*source) +
   E ^ ℓ*(∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ):=by
 intro ℓ hloc
 have hℓpos:0<ℓ:=by positivity
 have h1:hasseDeriv (i*ℓ) (J ^ ℓ) =
   hasseDeriv (i*ℓ) (M*E ^ ℓ)+hasseDeriv (i*ℓ) source:=by
  rw[hloc,map_add]
 rw[uyv m i J] at h1
 have aG:hasseDeriv (i*ℓ) (M*E ^ ℓ) =
   ∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ:=by
  rw[hasseDeriv_mul]
  have aD:∀ ij∈Finset.antidiagonal (i*ℓ),¬ (ℓ∣ij.2) →
    hasseDeriv ij.1 M*hasseDeriv ij.2 (E ^ ℓ)=0:=by
   intro ij _ hnd
   rw[unl m ij.2 hnd E,mul_zero]
  have aq:∀ a b:ℕ,a+b=i*ℓ -> ℓ∣b-> ∃ q,q<=i/\b=q*ℓ/\a=(i-q)*ℓ:=by
   intro a b hab hd
   obtain ⟨q,rfl⟩:=hd
   have aw:q<=i:=by
    have aJ:ℓ*q<=ℓ*i:=by rw[mul_comm ℓ i];omega
    exact Nat.le_of_mul_le_mul_left aJ hℓpos
   refine ⟨q,aw,mul_comm ℓ q,?_⟩
   rw[Nat.sub_mul]
   have:q*ℓ <=i*ℓ:=Nat.mul_le_mul_right ℓ aw
   have hcomm:ℓ*q=q*ℓ:=mul_comm ℓ q
   omega
  rw[← Finset.sum_filter_of_ne (p:=fun ij => ℓ∣ij.2)]
  ·refine Finset.sum_bij (fun ij _ => ij.1/ℓ) ?_ ?_ ?_ ?_
   ·intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij
    rw[Finset.mem_antidiagonal] at ha
    obtain ⟨q,aw,_,aA⟩:=aq ij.1 ij.2 ha hd
    rw[Finset.mem_range,aA,Nat.mul_div_cancel _ hℓpos]
    omega
   ·intro a ha b hb hab
    have ⟨haa,hda⟩:=Finset.mem_filter.mp ha
    have ⟨hbb,hdb⟩:=Finset.mem_filter.mp hb
    rw[Finset.mem_antidiagonal] at haa hbb
    obtain ⟨qa,hqale,aM,aA⟩:=aq a.1 a.2 haa hda
    obtain ⟨qb,hqble,aL,aH⟩:=aq b.1 b.2 hbb hdb
    rw[aA,aH,Nat.mul_div_cancel _ hℓpos,Nat.mul_div_cancel _ hℓpos] at hab
    have aC:qa=qb:=by omega
    exact Prod.ext (by rw[aA,aH,aC]) (by rw[aM,aL,aC])
   ·intro k hk
    rw[Finset.mem_range] at hk
    refine ⟨(k*ℓ,(i-k)*ℓ),?_,?_⟩
    ·rw[Finset.mem_filter,Finset.mem_antidiagonal]
     refine ⟨?_,⟨i-k,by ring⟩⟩
     rw[← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    ·exact Nat.mul_div_cancel k hℓpos
   ·intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij
    rw[Finset.mem_antidiagonal] at ha
    obtain ⟨q,aw,aI,aB⟩:=aq ij.1 ij.2 ha hd
    have hdiv:ij.1/ℓ=i-q:=by rw[aB,Nat.mul_div_cancel _ hℓpos]
    have hsub:i-(i-q)=q:=by omega
    rw[hdiv,hsub,← aB,aI,uyv m q E]
  ·intro ij hij hne
   by_contra hnd
   exact hne (aD ij hij hnd)
 have av :
   (∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ) =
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
 rw[aG,av] at h1
 have aF:(hasseD i J E) ^ ℓ =
   E ^ ℓ*(hasseDeriv i J) ^ ℓ+(hasseDeriv i E) ^ ℓ*J ^ ℓ:=by
  unfold hasseD
  rw[add_pow_char_pow _ _ 2 m,mul_pow,mul_pow,mul_comm (J ^ ℓ)]
 rw[aF,h1,hloc]
 linear_combination
  CharTwo.two_eq_zero (R:=F[X])*(M*E ^ ℓ*(hasseDeriv i E) ^ ℓ)
theorem jJ4 (M J E source:F[X]) (j i:ℕ)
  (hlin:∀ n:ℕ,M.coeff n≠0-> ∃ r:ℕ,n=2 ^ r)
  (aB:J ^ (2 ^ (j+2))=M*E ^ (2 ^ (j+2))+source) :
  4*(2 ^ j*(hasseD i J E).natDegree)<=8*(2 ^ j*E.natDegree)+source.natDegree:=by
 let ℓ:=2 ^ (j+2)
 have hℓ:ℓ=4*2 ^ j:=by unfold ℓ;rw[pow_add];ring
 have aF:=uAAy M J E source (j+2) i aB
 change (hasseD i J E) ^ ℓ=_ at aF
 have av:((hasseD i J E) ^ ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have aA:(E ^ ℓ*hasseDeriv (i*ℓ) source).natDegree<=ℓ*E.natDegree+source.natDegree:=by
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
 have aq :
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree<=
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1<=k:=(Finset.mem_Icc.mp hk).1
  have aD:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have aG:=u2G M hlin (k*ℓ) aD
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree
    <=(hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E) ^ ℓ).natDegree:=natDegree_mul_le
   _<=0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right aG _
   _<=ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have aw :
   (E ^ ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree<=
    2*(ℓ*E.natDegree):=by
  calc
   _<=(E ^ ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree:=
     natDegree_mul_le
   _<=ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left aq _
   _=2*(ℓ*E.natDegree):=by ring
 have aC:((hasseD i J E) ^ ℓ).natDegree<=2*(ℓ*E.natDegree)+source.natDegree:=by
  rw[aF]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E ^ ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E) ^ ℓ*source)).trans (max_le aA hdeg2)
  exact max_le (ha.trans (by omega)) (aw.trans (by omega))
 rw[av,hℓ] at aC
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
  rw[← pow_mul];congr 1;ring
 rw[hasseDeriv_mul]
 have aq:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[aq]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply]
 have av:hasseDeriv 1 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 1 (by decide) _
 have aw:hasseDeriv 2 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 2 (by decide) _
 rw[av,aw,zero_mul,zero_mul,add_zero,add_zero]
omit [CharP F 2] in
private lemma al (x:F):hasseDeriv 2 (X-C x:F[X])=0:=by
 apply hasseDeriv_eq_zero_of_lt_natDegree
 rw[natDegree_X_sub_C]
 decide
omit [CharP F 2] in
private lemma ab (x:F) (u:F[X]) :
  hasseDeriv 2 ((X-C x)*u)=u.derivative+(X-C x)*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have aq:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[aq]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,
  al,zero_mul,zero_add,add_comm]
private lemma am (x:F):hasseDeriv 2 ((X-C x:F[X]) ^ 2)=1:=by
 have h:=uw0 1 (X-C x:F[X])
 simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using h
private lemma ak (x:F) (u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ 2*u)=u+(X-C x) ^ 2*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have aq:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[aq]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,am,one_mul]
 have hd:((X-C x:F[X]) ^ 2).derivative=0:=by
  rw[derivative_pow,derivative_X_sub_C,mul_one,map_natCast]
  have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
  rw[h2,zero_mul]
 rw[hd,zero_mul,zero_add,add_comm]
private lemma ao (x:F) (u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ 3*u) =
   (X-C x)*u+(X-C x) ^ 2*u.derivative+(X-C x) ^ 3*hasseDeriv 2 u:=by
 have h3:(X-C x) ^ 3*u=(X-C x) ^ 2*((X-C x)*u):=by ring
 rw[h3,ak,ab]
 ring
omit [CharP F 2] in
private lemma a8 (x:F) (m:ℕ) (p:F[X])
  (h:(X-C x) ^ m∣p):(X-C x) ^ (m-1)∣p.derivative:=by
 rcases h with ⟨u,rfl⟩
 rw[derivative_mul,derivative_pow,derivative_X_sub_C,mul_one]
 refine dvd_add ?_ ?_
 ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
 ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
omit [CharP F 2] in
private lemma ai (x:F) (m:ℕ) (p:F[X])
  (h:(X-C x) ^ m∣p):(X-C x) ^ (m-2)∣hasseDeriv 2 p:=by
 induction m generalizing p with
 | zero => simp
 | succ m ih =>
  rcases m with _|m
  ·simp
  ·rcases h with ⟨u,rfl⟩
   have aw:(X-C x) ^ (m+2)*u=(X-C x)*((X-C x) ^ (m+1)*u):=by ring
   rw[aw,ab]
   refine dvd_add ?_ ?_
   ·have hd:=a8 x (m+1) ((X-C x) ^ (m+1)*u) (dvd_mul_right _ _)
    exact (pow_dvd_pow _ (by omega)).trans hd
   ·have aA:=ih ((X-C x) ^ (m+1)*u) (dvd_mul_right _ _)
    have aq:=mul_dvd_mul_left (X-C x) aA
    have av:(X-C x) ^ (m+2-2)∣(X-C x)*(X-C x) ^ (m+1-2):=by
     rw[← pow_succ']
     exact pow_dvd_pow _ (by omega)
    exact av.trans aq
noncomputable def YRq (P Q:F[X]):F[X]:=(P*Q).derivative
noncomputable def YRu (P Q:F[X]):F[X]:=hasseDeriv 2 P*Q+P*hasseDeriv 2 Q
noncomputable def YRe (J E P Q:F[X]):F[X]:=
 hasseD 1 J E*(YRu P Q*J*P+YRq P Q*(J.derivative*P+J*P.derivative)) +
  hasseD 2 J E*YRq P Q*J*P
noncomputable def YRr (J E P Q:F[X]):FractionRing F[X]:=
 algebraMap F[X] (FractionRing F[X]) (YRe J E P Q) /
  (algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P)
omit [CharP F 2] in
private lemma ι_ne_zero {p:F[X]} (hp:p≠0) :
  (algebraMap F[X] (FractionRing F[X]) p)≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr hp
omit [CharP F 2] in
theorem uw1 (J E P Q:F[X]) (Jn:J≠0) (Pn:P≠0) :
  YRr J E P Q≠0↔YRe J E P Q≠0:=by
 unfold YRr
 have aq:algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P≠0:=
  mul_ne_zero (ι_ne_zero Jn) (ι_ne_zero Pn)
 rw[div_ne_zero_iff]
 constructor
 ·intro ⟨h,_⟩ hz
  exact h (by rw[hz,map_zero])
 ·intro h
  exact ⟨ι_ne_zero h,aq⟩
theorem YRC (x:F) (P Q:F[X]) (Wn:YRq P Q≠0) :
  (YRq P Q).rootMultiplicity x % 2=0:=by
 have hd:(YRq P Q).derivative=0:=by
  unfold YRq
  ext n
  simp only[coeff_derivative,coeff_zero]
  have h2:2∣(n+1)*(n+2):=(Nat.even_mul_succ_self (n+1)).two_dvd
  have hz:(((n+1)*(n+2):ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr h2
  have hmul:((n+1:ℕ):F)*((n+2:ℕ):F)=0:=by
   simpa only [Nat.cast_mul] using hz
  have av:((n+1:ℕ):F)+1=((n+2:ℕ):F):=by push_cast;ring
  have aq:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
  rw[av,aq,mul_assoc,mul_comm ((n+2:ℕ):F),hmul,mul_zero]
 by_contra hne
 have hodd:(YRq P Q).rootMultiplicity x % 2=1:=by omega
 exact ((u4G x (YRq P Q) Wn).1 hodd).1 hd
omit [CharP F 2] in
private lemma uxa (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (cop:IsCoprime P Q) :
  P.rootMultiplicity x=0\/Q.rootMultiplicity x=0:=by
 by_contra h
 push Not at h
 have hP:X-C x∣P:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff Pn];omega
 have hQ:X-C x∣Q:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff Qn];omega
 exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
omit [CharP F 2] in
private lemma a9 (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (cop:IsCoprime P Q) :
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
   (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=by
 rcases uxa x Pn Qn cop with h|h
 ·rw[h];simp
 ·rw[h];simp
theorem YRI (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (cop:IsCoprime P Q) (Wn:YRq P Q≠0) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-1:ℤ)<=((YRq P Q).rootMultiplicity x:ℤ) - |b|)/\
  (b % 2=0->0<=((YRq P Q).rootMultiplicity x:ℤ) - |b|):=by
 intro b
 have aq:=a9 x Pn Qn cop
 have av:=JnG x (P*Q) (mul_ne_zero Pn Qn) Wn
 rw[rootMultiplicity_mul (mul_ne_zero Pn Qn)] at av
 have h1:((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) -
   ((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) % 2<=
   ((YRq P Q).rootMultiplicity x:ℤ):=av.1
 push_cast at h1
 dsimp only[b]
 rw[aq]
 refine ⟨by omega,?_⟩
 intro hev
 have hev2:((P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ)) % 2=0:=by omega
 omega
theorem YRJ (x:F) {P Q:F[X]} (Wn:YRq P Q≠0) :
  let ν:ℤ:=((P+Q).rootMultiplicity x:ℤ)
  ν-ν % 2<=((YRq P Q).rootMultiplicity x:ℤ):=by
 intro ν
 have aq:YRq P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold YRq
  rw[derivative_mul,derivative_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have av:(X-C x) ^ ((P+Q).rootMultiplicity x-1)∣YRq P Q:=by
  rw[aq]
  refine dvd_add ?_ ?_
  ·exact dvd_mul_of_dvd_left (a8 x _ _ (pow_rootMultiplicity_dvd _ x)) _
  ·exact dvd_mul_of_dvd_left
    ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd _ x)) _
 have hle:(P+Q).rootMultiplicity x-1<=(YRq P Q).rootMultiplicity x:=
  (le_rootMultiplicity_iff Wn).mpr av
 have hev:=YRC x P Q Wn
 dsimp only[ν]
 omega
omit [CharP F 2] in
theorem YRD (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:YRr J E P Q≠0) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-2:ℤ)<=ord x (YRr J E P Q) - |b|):=by
 intro b
 have aq:YRe J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have aA:ord x (YRr J E P Q) =
   ((YRe J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold YRr
  rw[← map_mul,uo4 x aq (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have aB:=a9 x Pn Qn cop
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have hP:(X-C x) ^ p∣P:=pow_rootMultiplicity_dvd P x
 have hQ:(X-C x) ^ q∣Q:=pow_rootMultiplicity_dvd Q x
 have aD:(X-C x) ^ (p+q)∣P*Q:=by rw[pow_add];exact mul_dvd_mul hP hQ
 have hW:(X-C x) ^ (p+q-1)∣YRq P Q:=a8 x _ _ aD
 have hT:(X-C x) ^ (p+q-2)∣YRu P Q:=by
  unfold YRu
  refine dvd_add ?_ ?_
  ·have h1:=mul_dvd_mul (ai x p P hP) hQ
   rw[← pow_add] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hP (ai x q Q hQ)
   rw[← pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
 have aw:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul hJ hP
 have aw':(X-C x) ^ (μ+p-1)∣J.derivative*P+J*P.derivative:=by
  rw[← derivative_mul]
  exact a8 x _ _ aw
 have av:(X-C x) ^ (μ+2*p+q-2)∣YRe J E P Q:=by
  unfold YRe
  refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  ·have h1:=mul_dvd_mul hT aw
   rw[← pow_add,← mul_assoc] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hW aw'
   rw[← pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
  ·have h3:(X-C x) ^ ((p+q-1)+(μ+p))∣YRq P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul hW aw
   have h4:(X-C x) ^ ((p+q-1)+(μ+p))∣hasseD 2 J E*YRq P Q*J*P:=by
    have:=dvd_mul_of_dvd_right h3 (hasseD 2 J E)
    simpa only [mul_assoc] using this
   exact (pow_dvd_pow _ (by omega)).trans h4
 have aC:=(le_rootMultiplicity_iff aq).mpr av
 dsimp only[b]
 rw[aA,aB]
 dsimp only[μ,p,q] at aC
 omega
theorem u0Q (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:YRr J E P Q≠0)
  (h4:4∣((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-1:ℤ)<=ord x (YRr J E P Q) - |b|)/\
  (J.rootMultiplicity x=0->0<=ord x (YRr J E P Q) - |b|):=by
 intro b
 have aq:YRe J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have aB:ord x (YRr J E P Q) =
   ((YRe J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold YRr
  rw[← map_mul,uo4 x aq (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have aC:=a9 x Pn Qn cop
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have aJ:4∣p/\4∣q:=by
  rcases uxa x Pn Qn cop with hp0|hq0
  ·refine ⟨by dsimp only[p];rw[hp0];exact dvd_zero 4,?_⟩
   dsimp only[p,q] at hp0 ⊢
   omega
  ·refine ⟨?_,by dsimp only[q];rw[hq0];exact dvd_zero 4⟩
   dsimp only[p,q] at hq0 ⊢
   omega
 obtain ⟨kp,aH⟩:=aJ.1
 obtain ⟨kq,aI⟩:=aJ.2
 obtain ⟨U,aD⟩:(X-C x) ^ p∣P:=pow_rootMultiplicity_dvd P x
 obtain ⟨V,aG⟩:(X-C x) ^ q∣Q:=pow_rootMultiplicity_dvd Q x
 have hP':(X-C x) ^ p∣P.derivative:=by
  rw[aD,aH,uvl];exact dvd_mul_right _ _
 have hQ':(X-C x) ^ q∣Q.derivative:=by
  rw[aG,aI,uvl];exact dvd_mul_right _ _
 have aL:(X-C x) ^ p∣hasseDeriv 2 P:=by
  rw[aD,aH,uyw];exact dvd_mul_right _ _
 have aM:(X-C x) ^ q∣hasseDeriv 2 Q:=by
  rw[aG,aI,uyw];exact dvd_mul_right _ _
 have hP:(X-C x) ^ p∣P:=⟨U,aD⟩
 have hQ:(X-C x) ^ q∣Q:=⟨V,aG⟩
 have hW:(X-C x) ^ (p+q)∣YRq P Q:=by
  unfold YRq;rw[derivative_mul,pow_add]
  exact dvd_add (mul_dvd_mul hP' hQ) (mul_dvd_mul hP hQ')
 have hT:(X-C x) ^ (p+q)∣YRu P Q:=by
  unfold YRu;rw[pow_add]
  exact dvd_add (mul_dvd_mul aL hQ) (mul_dvd_mul hP aM)
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have aA:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul hJ hP
 have hJ'P:(X-C x) ^ (μ-1+p)∣J.derivative*P:=by
  rw[pow_add];exact mul_dvd_mul (a8 x μ J hJ) hP
 have aA':(X-C x) ^ (μ+p)∣J*P.derivative:=by
  rw[pow_add];exact mul_dvd_mul hJ hP'
 have av:(X-C x) ^ (μ-1+2*p+q)∣YRe J E P Q:=by
  unfold YRe
  refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  ·have h1:=mul_dvd_mul hT aA
   rw[← pow_add,← mul_assoc] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hW (dvd_add hJ'P ((pow_dvd_pow _ (by omega)).trans aA'))
   rw[← pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
  ·have h3:(X-C x) ^ ((p+q)+(μ+p))∣YRq P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul hW aA
   have h4':(X-C x) ^ ((p+q)+(μ+p))∣hasseD 2 J E*YRq P Q*J*P:=by
    have:=dvd_mul_of_dvd_right h3 (hasseD 2 J E)
    simpa only [mul_assoc] using this
   exact (pow_dvd_pow _ (by omega)).trans h4'
 have aw:=(le_rootMultiplicity_iff aq).mpr av
 dsimp only[b]
 refine ⟨?_,?_⟩
 ·rw[aB,aC];dsimp only[μ,p,q] at aw;omega
 ·intro hμ0
  have aF:(X-C x) ^ (2*p+q)∣YRe J E P Q:=by
   unfold YRe
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have h1:=mul_dvd_mul hT hP
    rw[← pow_add] at h1
    have h1':(X-C x) ^ (p+q+p)∣YRu P Q*J*P:=by
     rw[mul_right_comm];exact dvd_mul_of_dvd_left h1 J
    exact (pow_dvd_pow _ (by omega)).trans h1'
   ·have h2:(X-C x) ^ p∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_right hP' _)
    have h2':=mul_dvd_mul hW h2
    rw[← pow_add] at h2'
    exact (pow_dvd_pow _ (by omega)).trans h2'
   ·have h3:(X-C x) ^ (p+q+p)∣hasseD 2 J E*YRq P Q*J*P:=by
     have:=mul_dvd_mul hW hP
     rw[← pow_add] at this
     have h3':=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left this J) (hasseD 2 J E)
     simpa only [mul_assoc,mul_left_comm,mul_comm] using h3'
    exact (pow_dvd_pow _ (by omega)).trans h3
  have aK:=(le_rootMultiplicity_iff aq).mpr aF
  rw[aB,aC]
  dsimp only[μ,p,q] at aK hμ0 ⊢
  omega
theorem YRE (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:YRr J E P Q≠0)
  (aJ:J.rootMultiplicity x=1)
  (hb_pos:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))
  (hb_mod1:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=1) :
  0<=ord x (YRr J E P Q) -
   |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have aw:YRe J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have hq0:Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn cop with hp0|hq0
  ·omega
  ·exact hq0
 have hp_mod:P.rootMultiplicity x % 4=1:=by omega
 let k:=P.rootMultiplicity x/4
 have aC:P.rootMultiplicity x=4*k+1:=by omega
 set π:F[X]:=X-C x
 have hπ_d:π.derivative=1:=derivative_X_sub_C x
 have hπ_4d:∀ u:F[X],(π ^ (4*k)*u).derivative=π ^ (4*k)*u.derivative:=
  uvl x k
 have hπ_4h:∀ u:F[X],hasseDeriv 2 (π ^ (4*k)*u)=π ^ (4*k)*hasseDeriv 2 u:=
  uyw x k
 have hπ_1h:∀ u:F[X],hasseDeriv 2 (π*u)=u.derivative+π*hasseDeriv 2 u:=
  ab x
 obtain ⟨J₀,av⟩:π∣J:=by
  have:=pow_rootMultiplicity_dvd J x;rwa [aJ,pow_one] at this
 obtain ⟨P₀,aD⟩:π ^ (4*k+1)∣P:=by
  have:=pow_rootMultiplicity_dvd P x;rwa [aC] at this
 have aq:P=π ^ (4*k)*(π*P₀):=by rw[aD];ring
 have hJ':J.derivative=J₀+π*J₀.derivative:=by
  rw[av,derivative_mul,hπ_d,one_mul]
 have aP:hasseDeriv 2 J=J₀.derivative+π*hasseDeriv 2 J₀:=by
  rw[av,hπ_1h]
 have hP':P.derivative=π ^ (4*k)*(P₀+π*P₀.derivative):=by
  rw[aq,hπ_4d,derivative_mul,hπ_d,one_mul]
 have aQ:hasseDeriv 2 P=π ^ (4*k)*(P₀.derivative+π*hasseDeriv 2 P₀):=by
  rw[aq,hπ_4h,hπ_1h]
 have aO:hasseD 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold hasseD;rw[hasseDeriv_one,hJ',av];ring
 have aM:hasseD 2 J E=E*J₀.derivative+π*(E*hasseDeriv 2 J₀+J₀*hasseDeriv 2 E):=by
  unfold hasseD;rw[aP,av];ring
 have hW:YRq P Q=π ^ (4*k)*(P₀*Q+π*(P₀.derivative*Q+P₀*Q.derivative)):=by
  unfold YRq;rw[derivative_mul,hP',aq];ring
 have hT:YRu P Q=π ^ (4*k)*(P₀.derivative*Q+π*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q)):=by
  unfold YRu;rw[aQ,aq];ring
 have aB:J.derivative*P+J*P.derivative =
   π ^ (4*k+2)*(J₀.derivative*P₀+J₀*P₀.derivative):=by
  rw[hJ',hP',av,aq]
  linear_combination CharTwo.two_eq_zero (R:=F[X])*(π ^ (4*k+1)*J₀*P₀)
 have aN:J*P=π ^ (4*k+2)*(J₀*P₀):=by
  rw[av,aq];ring
 let A1:=E*J₀.derivative+J₀*E.derivative
 let A2:=E*hasseDeriv 2 J₀+J₀*hasseDeriv 2 E
 let Bw:=P₀.derivative*Q+P₀*Q.derivative
 let Bt:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q
 let Cjp:=J₀.derivative*P₀+J₀*P₀.derivative
 have aA:YRe J E P Q =
   π ^ (8*k+3)*(
    (E*J₀)*(Bt*(J₀*P₀)+Bw*Cjp) +
    A1*((P₀.derivative*Q+π*Bt)*(J₀*P₀)+(P₀*Q+π*Bw)*Cjp) +
    (E*J₀.derivative)*(Bw*(J₀*P₀)) +
    A2*((P₀*Q+π*Bw)*(J₀*P₀))):=by
  unfold YRe
  rw[mul_assoc (YRu P Q) J P,mul_assoc (hasseD 2 J E*YRq P Q) J P,
   aO,aM,hW,hT,aB,aN]
  dsimp only[A1,A2,Bw,Bt,Cjp]
  linear_combination
   CharTwo.two_eq_zero (R:=F[X]) *
    (π ^ (8*k+2)*(E*J₀ ^ 2*P₀*P₀.derivative*Q +
     E*J₀*J₀.derivative*P₀ ^ 2*Q))
 have aI:π ^ (8*k+3)∣YRe J E P Q:=⟨_,aA⟩
 have hle:8*k+3<=(YRe J E P Q).rootMultiplicity x:=
  (le_rootMultiplicity_iff aw).mpr aI
 have aG:ord x (YRr J E P Q) =
   ((YRe J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold YRr
  rw[← map_mul,uo4 x aw (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have aH:=a9 x Pn Qn cop
 rw[aG,aH,aJ,hq0,aC]
 omega
theorem YRO (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (En:E≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (aN:J.rootMultiplicity x=1) (hE0:E.rootMultiplicity x=0)
  (hb_pos:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))
  (aI:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=2\/
       ((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=3) :
  YRr J E P Q≠0:=by
 rw[uw1 J E P Q Jn Pn]
 have hq0:Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn cop with hp0|hq0
  ·omega
  ·exact hq0
 set π:F[X]:=X-C x
 have hπ_ne:π≠0:=X_sub_C_ne_zero x
 have hπ_d:π.derivative=1:=derivative_X_sub_C x
 have hπ_eval:π.eval x=0:=by simp[π]
 obtain ⟨J₀,av,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
 rw[aN,pow_one] at av
 have hJ₀_eval:J₀.eval x≠0:=fun h => hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have aD:E.eval x≠0:=fun h => by
  have:1<=E.rootMultiplicity x:=
   (le_rootMultiplicity_iff En).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have aH:Q.eval x≠0:=fun h => by
  have:1<=Q.rootMultiplicity x:=
   (le_rootMultiplicity_iff Qn).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain ⟨P₀,aB,hP₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 have hP₀_eval:P₀.eval x≠0:=fun h => hP₀_ndvd (dvd_iff_isRoot.mpr h)
 have aA:(E*J₀ ^ 2*P₀ ^ 2*Q).eval x≠0:=by
  simp only[eval_mul,eval_pow]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero aD (pow_ne_zero 2 hJ₀_eval))
   (pow_ne_zero 2 hP₀_eval)) aH
 have hJ':J.derivative=J₀+π*J₀.derivative:=by
  rw[av,derivative_mul,hπ_d,one_mul]
 have aL:hasseD 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold hasseD;rw[hasseDeriv_one,hJ',av];ring
 let k:=P.rootMultiplicity x/4
 have hπ_4d:∀ u:F[X],(π ^ (4*k)*u).derivative=π ^ (4*k)*u.derivative:=
  uvl x k
 have hπ_4h:∀ u:F[X],hasseDeriv 2 (π ^ (4*k)*u)=π ^ (4*k)*hasseDeriv 2 u:=
  uyw x k
 rcases aI with hmod2|hmod3
 ·have aC:P.rootMultiplicity x=4*k+2:=by omega
  rw[aC] at aB
  have aq:P=π ^ (4*k)*(π ^ 2*P₀):=by rw[aB];ring
  have hP':P.derivative=π ^ (4*k+2)*P₀.derivative:=by
   rw[aq,hπ_4d,derivative_mul,derivative_pow,hπ_d,mul_one,map_natCast]
   have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
   rw[h2,zero_mul,zero_mul,zero_add]
   ring
  have aJ:hasseDeriv 2 P=π ^ (4*k)*(P₀+π ^ 2*hasseDeriv 2 P₀):=by
   rw[aq,hπ_4h,ak]
  have hW:YRq P Q=π ^ (4*k+2)*(P₀.derivative*Q+P₀*Q.derivative):=by
   unfold YRq;rw[derivative_mul,hP',aq];ring
  have hT:YRu P Q=π ^ (4*k)*(P₀*Q+π ^ 2*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q)):=by
   unfold YRu;rw[aJ,aq];ring
  have aK:J*P=π ^ (4*k+3)*(J₀*P₀):=by rw[av,aq];ring
  have aw:J.derivative*P+J*P.derivative =
    π ^ (4*k+2)*(J₀*P₀+π*(J₀.derivative*P₀+J₀*P₀.derivative)):=by
   rw[hJ',hP',av,aq];ring
  let A1:=E*J₀.derivative+J₀*E.derivative
  let Bw:=P₀.derivative*Q+P₀*Q.derivative
  let Bt:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q
  let Cjp:=J₀.derivative*P₀+J₀*P₀.derivative
  let rest:=
   (E*J₀)*(π*Bt*(J₀*P₀)) +
   A1*((P₀*Q+π ^ 2*Bt)*(J₀*P₀)) +
   (E*J₀+π*A1)*(Bw*(J₀*P₀+π*Cjp)) +
   π*(hasseD 2 J E*Bw*(J₀*P₀))
  have hR:YRe J E P Q=π ^ (8*k+3)*(E*J₀ ^ 2*P₀ ^ 2*Q+π*rest):=by
   unfold YRe
   rw[aL,hT,hW,aw,mul_assoc (π ^ (4*k)*_),mul_assoc (hasseD 2 J E*_),aK]
   dsimp only[rest,A1,Bw,Bt,Cjp]
   ring
  intro hzero
  rw[hR] at hzero
  have aG:=(mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hπ_ne)
  have aF:=congrArg (Polynomial.eval x) aG
  rw[eval_add,eval_mul (p:=π),hπ_eval,zero_mul,add_zero,eval_zero] at aF
  exact aA aF
 ·have aC:P.rootMultiplicity x=4*k+3:=by omega
  rw[aC] at aB
  have aq:P=π ^ (4*k)*(π ^ 3*P₀):=by rw[aB];ring
  have hP':P.derivative=π ^ (4*k+2)*(P₀+π*P₀.derivative):=by
   rw[aq,hπ_4d,derivative_mul,derivative_pow,hπ_d,mul_one,map_natCast]
   have h3:((3:ℕ):F[X])=1:=by
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero
    push_cast;linear_combination h2
   rw[h3,one_mul]
   ring
  have aJ:hasseDeriv 2 P=π ^ (4*k+1)*(P₀+π*P₀.derivative+π ^ 2*hasseDeriv 2 P₀):=by
   rw[aq,hπ_4h,ao]
   ring
  have hW:YRq P Q=π ^ (4*k+2)*(P₀*Q+π*(P₀.derivative*Q+P₀*Q.derivative)):=by
   unfold YRq;rw[derivative_mul,hP',aq];ring
  have hT:YRu P Q=π ^ (4*k+1) *
    (P₀*Q+π*(P₀.derivative*Q+π*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q))):=by
   unfold YRu;rw[aJ,aq];ring
  have aK:J*P=π ^ (4*k+4)*(J₀*P₀):=by rw[av,aq];ring
  have aw:J.derivative*P+J*P.derivative =
    π ^ (4*k+4)*(J₀.derivative*P₀+J₀*P₀.derivative):=by
   rw[hJ',hP',av,aq]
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
  have hR:YRe J E P Q=π ^ (8*k+5)*(E*J₀ ^ 2*P₀ ^ 2*Q+π*rest):=by
   unfold YRe
   rw[aL,hT,hW,aw,mul_assoc (π ^ (4*k+1)*_),mul_assoc (hasseD 2 J E*_),aK]
   dsimp only[rest,A1,Bw,Bt,Cjp]
   ring
  intro hzero
  rw[hR] at hzero
  have aG:=(mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hπ_ne)
  have aF:=congrArg (Polynomial.eval x) aG
  rw[eval_add,eval_mul (p:=π),hπ_eval,zero_mul,add_zero,eval_zero] at aF
  exact aA aF
theorem u2H (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:YRr J E P Q≠0)
  (hb0:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0) :
  let ν:=(P+Q).rootMultiplicity x
  (1<=ν ->(ν:ℤ)-2<=ord x (YRr J E P Q))/\
  (4<=ν ->3<=ord x (YRr J E P Q)):=by
 intro ν
 have aq:YRe J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have aD:P.rootMultiplicity x=0/\Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn cop with hp0|hq0<;>exact ⟨by omega,by omega⟩
 have aB:ord x (YRr J E P Q) =
   ((YRe J E P Q).rootMultiplicity x:ℤ)-(J.rootMultiplicity x:ℤ):=by
  unfold YRr
  rw[← map_mul,uo4 x aq (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn),aD.1]
  push_cast;ring
 have aw:YRq P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold YRq;rw[derivative_mul,derivative_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have av:YRu P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
  unfold YRu;rw[map_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
 let μ:=J.rootMultiplicity x
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have hJ':(X-C x) ^ (μ-1)∣J.derivative:=a8 x μ J hJ
 have hS:(X-C x) ^ ν∣P+Q:=pow_rootMultiplicity_dvd (P+Q) x
 constructor
 ·intro hν1
  have hW:(X-C x) ^ (ν-1)∣YRq P Q:=by
   rw[aw]
   exact dvd_add
    (dvd_mul_of_dvd_left (a8 x ν (P+Q) hS) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hS) _)
  have hT:(X-C x) ^ (ν-2)∣YRu P Q:=by
   rw[av]
   exact dvd_add
    (dvd_mul_of_dvd_left (ai x ν (P+Q) hS) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 2)).trans hS) _)
  have aA:(X-C x) ^ (μ+ν-2)∣YRe J E P Q:=by
   unfold YRe
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have h1:=dvd_mul_of_dvd_left (mul_dvd_mul hT hJ) P
    rw[← pow_add] at h1
    exact (pow_dvd_pow _ (by omega)).trans h1
   ·have h2:(X-C x) ^ (μ-1)∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_left hJ' _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hJ) _)
    have h2':=mul_dvd_mul hW h2
    rw[← pow_add] at h2'
    exact (pow_dvd_pow _ (by omega)).trans h2'
   ·have h3:(X-C x) ^ ((ν-1)+μ)∣YRq P Q*J:=by
     rw[pow_add];exact mul_dvd_mul hW hJ
    have h4:(X-C x) ^ ((ν-1)+μ)∣hasseD 2 J E*YRq P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (hasseD 2 J E)) P
     simpa only [mul_assoc] using this
    exact (pow_dvd_pow _ (by omega)).trans h4
  have aC:=(le_rootMultiplicity_iff aq).mpr aA
  rw[aB];dsimp only[μ,ν] at aC ⊢;omega
 ·intro hν4
  obtain ⟨U,hU⟩:(X-C x) ^ 4∣P+Q:=(pow_dvd_pow _ hν4).trans hS
  have hS':(X-C x) ^ 4∣(P+Q).derivative:=by
   rw[hU,show (4:ℕ)=4*1 by decide,uvl]
   exact dvd_mul_right _ _
  have aH:(X-C x) ^ 4∣hasseDeriv 2 (P+Q):=by
   rw[hU,show (4:ℕ)=4*1 by decide,uyw]
   exact dvd_mul_right _ _
  have aF:(X-C x) ^ 4∣YRq P Q:=by
   rw[aw]
   exact dvd_add (dvd_mul_of_dvd_left hS' _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have aG:(X-C x) ^ 4∣YRu P Q:=by
   rw[av]
   exact dvd_add (dvd_mul_of_dvd_left aH _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have aA:(X-C x) ^ (μ+3)∣YRe J E P Q:=by
   unfold YRe
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have h1:=dvd_mul_of_dvd_left (mul_dvd_mul aG hJ) P
    rw[← pow_add] at h1
    exact (pow_dvd_pow _ (by omega)).trans h1
   ·have h2:(X-C x) ^ (μ-1)∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_left hJ' _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hJ) _)
    have h2':=mul_dvd_mul aF h2
    rw[← pow_add] at h2'
    exact (pow_dvd_pow _ (by omega)).trans h2'
   ·have h3:(X-C x) ^ (4+μ)∣YRq P Q*J:=by
     rw[pow_add];exact mul_dvd_mul aF hJ
    have h4:(X-C x) ^ (4+μ)∣hasseD 2 J E*YRq P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (hasseD 2 J E)) P
     simpa only [mul_assoc] using this
    exact (pow_dvd_pow _ (by omega)).trans h4
  have aC:=(le_rootMultiplicity_iff aq).mpr aA
  rw[aB];dsimp only[μ] at aC ⊢;omega
theorem YRP (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (En:E≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Wn:YRq P Q≠0) (Rz:YRr J E P Q=0)
  (aN:J.rootMultiplicity x=1) (hE0:E.rootMultiplicity x=0)
  (hb0:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0) :
  let ν:=(P+Q).rootMultiplicity x
  (1<=ν ->2<=((YRq P Q).rootMultiplicity x:ℤ))/\
  (4<=ν ->6<=((YRq P Q).rootMultiplicity x:ℤ)):=by
 intro ν
 have aw:YRe J E P Q=0:=by
  by_contra hne
  exact (uw1 J E P Q Jn Pn).mpr hne Rz
 have hpq0:P.rootMultiplicity x=0/\Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn cop with hp0|hq0<;>exact ⟨by omega,by omega⟩
 set π:F[X]:=X-C x
 have hπ_ne:π≠0:=X_sub_C_ne_zero x
 have hπ_d:π.derivative=1:=derivative_X_sub_C x
 have hπ_eval:π.eval x=0:=by simp[π]
 obtain ⟨J₀,aq,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
 rw[aN,pow_one] at aq
 have hJ₀_eval:J₀.eval x≠0:=fun h => hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have aC:E.eval x≠0:=fun h => by
  have:1<=E.rootMultiplicity x:=
   (le_rootMultiplicity_iff En).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have aD:P.eval x≠0:=fun h => by
  have:1<=P.rootMultiplicity x:=
   (le_rootMultiplicity_iff Pn).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have hJ':J.derivative=J₀+π*J₀.derivative:=by
  rw[aq,derivative_mul,hπ_d,one_mul]
 have aI:hasseD 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold hasseD;rw[hasseDeriv_one,hJ',aq];ring
 let A1:=E*J₀.derivative+J₀*E.derivative
 have aF:∀ m:ℕ,π ^ m∣YRu P Q-> π ^ m∣YRq P Q-> π ^ (m+1)∣YRq P Q:=by
  intro m hTm hWm
  obtain ⟨W₀,av⟩:=hWm
  obtain ⟨T₀,aA⟩:=hTm
  have aB:YRe J E P Q =
    π ^ m*(E*J₀ ^ 2*P*W₀ +
     π*((E*J₀+π*A1)*(T₀*J₀*P+W₀*(J₀.derivative*P+J₀*P.derivative)) +
      A1*(W₀*J₀*P)+hasseD 2 J E*W₀*J₀*P)):=by
   unfold YRe
   rw[aI,av,aA,hJ']
   conv_lhs =>
    arg 1;arg 2;arg 1;arg 1;arg 2
    rw[aq]
   conv_lhs =>
    arg 1;arg 2;arg 2;arg 2;arg 2;arg 1
    rw[aq]
   conv_lhs =>
    arg 2;arg 1;arg 2
    rw[aq]
   dsimp only[A1]
   ring
  rw[aw] at aB
  have aH:=(mul_eq_zero.mp aB.symm).resolve_left (pow_ne_zero m hπ_ne)
  have aG:=congrArg (Polynomial.eval x) aH
  rw[eval_add,eval_mul (p:=π),hπ_eval,zero_mul,add_zero,eval_zero] at aG
  have hW₀_eval:W₀.eval x=0:=by
   rw[eval_mul] at aG
   rcases mul_eq_zero.mp aG with h1|h2
   ·exfalso
    simp only[eval_mul,eval_pow] at h1
    exact mul_ne_zero (mul_ne_zero aC (pow_ne_zero 2 hJ₀_eval)) aD h1
   ·exact h2
  obtain ⟨W₁,hW₁⟩:=dvd_iff_isRoot.mpr hW₀_eval
  refine ⟨W₁,?_⟩
  rw[av,hW₁];ring
 have hevW:=YRC x P Q Wn
 constructor
 ·intro _
  have h1:π ^ 1∣YRq P Q:=aF 0 (by simp) (by simp)
  have aL:1<=(YRq P Q).rootMultiplicity x:=(le_rootMultiplicity_iff Wn).mpr h1
  omega
 ·intro hν4
  have hS:π ^ 4∣P+Q:=(pow_dvd_pow _ hν4).trans (pow_rootMultiplicity_dvd (P+Q) x)
  obtain ⟨U,hU⟩:=hS
  have hS':π ^ 4∣(P+Q).derivative:=by
   rw[hU,show (4:ℕ)=4*1 by decide,uvl]
   exact dvd_mul_right _ _
  have aK:π ^ 4∣hasseDeriv 2 (P+Q):=by
   rw[hU,show (4:ℕ)=4*1 by decide,uyw]
   exact dvd_mul_right _ _
  have aM:π ^ 4∣YRq P Q:=by
   have av:YRq P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
    unfold YRq;rw[derivative_mul,derivative_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
   rw[av]
   exact dvd_add (dvd_mul_of_dvd_left hS' _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have aJ:π ^ 4∣YRu P Q:=by
   have aA:YRu P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
    unfold YRu;rw[map_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
   rw[aA]
   exact dvd_add (dvd_mul_of_dvd_left aK _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have h5:π ^ 5∣YRq P Q:=aF 4 aJ aM
  have aL:5<=(YRq P Q).rootMultiplicity x:=(le_rootMultiplicity_iff Wn).mpr h5
  omega
omit [CharP F 2] in
theorem jJ5 (J E P Q:F[X])
  (Jn:J≠0) (Pn:P≠0) (Rn:YRr J E P Q≠0) :
  xdc (YRr J E P Q)<=
   max ((hasseD 1 J E).natDegree:ℤ) ((hasseD 2 J E).natDegree:ℤ) +
    (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
 have aw:YRe J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have hdeg:xdc (YRr J E P Q) =
   ((YRe J E P Q).natDegree:ℤ)-((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  unfold YRr
  rw[← map_mul,ufz (ι_ne_zero aw) (ι_ne_zero (mul_ne_zero Jn Pn)),
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul Jn Pn]
  push_cast;ring
 rw[hdeg]
 let dD:=max (hasseD 1 J E).natDegree (hasseD 2 J E).natDegree
 have aB:(YRu P Q).natDegree<=P.natDegree+Q.natDegree:=by
  unfold YRu
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·exact natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_hasseDeriv_le 2 P) _)
  ·exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_hasseDeriv_le 2 Q) _)
 have aC:(YRq P Q).natDegree<=P.natDegree+Q.natDegree:=by
  unfold YRq
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have aA:(J*P).natDegree<=J.natDegree+P.natDegree:=natDegree_mul_le
 have hJP'_deg:(J.derivative*P+J*P.derivative).natDegree<=J.natDegree+P.natDegree:=by
  rw[← derivative_mul]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have aq:(YRe J E P Q).natDegree<=dD+(P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
  unfold YRe
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·refine natDegree_mul_le.trans ?_
   have h1:(hasseD 1 J E).natDegree<=dD:=le_max_left _ _
   have h2:(YRu P Q*J*P+YRq P Q*(J.derivative*P+J*P.derivative)).natDegree<=
     (P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·rw[mul_assoc]
     exact natDegree_mul_le.trans (Nat.add_le_add aB aA)
    ·exact natDegree_mul_le.trans (Nat.add_le_add aC hJP'_deg)
   omega
  ·have h1:(hasseD 2 J E).natDegree<=dD:=le_max_right _ _
   have h2:(hasseD 2 J E*YRq P Q*J*P).natDegree<=
     (hasseD 2 J E).natDegree+(YRq P Q).natDegree+(J*P).natDegree:=by
    rw[mul_assoc (hasseD 2 J E*YRq P Q)]
    exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
   omega
 have aD:((YRe J E P Q).natDegree:ℤ)<=
   (dD:ℤ)+((P.natDegree:ℤ)+(Q.natDegree:ℤ))+((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  exact_mod_cast aq
 have av:(dD:ℤ)=max ((hasseD 1 J E).natDegree:ℤ) ((hasseD 2 J E).natDegree:ℤ):=by
  dsimp only[dD];push_cast;rfl
 linarith only[aD,av]
omit [CharP F 2] in
theorem jJ6 [IsAlgClosed F] (J E P Q:F[X])
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:YRr J E P Q≠0) (S:Finset F)
  (aA:YKJ (YRr J E P Q) ⊆ S)
  (aB:P.roots.toFinset ⊆ S) (av:Q.roots.toFinset ⊆ S) :
  (∑ x∈S,(ord x (YRr J E P Q) -
    |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|))<=
   max ((hasseD 1 J E).natDegree:ℤ) ((hasseD 2 J E).natDegree:ℤ):=by
 rw[Finset.sum_sub_distrib,ucW _ S aA]
 have aq :
   (∑ x∈S,|(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|) =
    (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
  have aw:∀ x∈S,
    |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
     (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=
   fun x _ => a9 x Pn Qn cop
  rw[Finset.sum_congr rfl aw,Finset.sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,
   ujo P S aB,ujo Q S av]
 rw[aq]
 have hdeg:=jJ5 J E P Q Jn Pn Rn
 linarith only[hdeg]
theorem utr [PerfectRing F 2] (root:FractionRing F[X]) (rn:root≠0) :
  let P:=(ratModel root).num
  let Q:=(ratModel root).denom
  P≠0/\Q≠0/\IsCoprime P Q/\
  (∀ x:F,ord x root=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))/\
  (xmE root≠0 →
   YRq P Q≠0/\
   ∀ x:F,ord x (xmE root/root) =
    ((YRq P Q).rootMultiplicity x:ℤ) - |ord x root|)/\
  (xmE root=0-> ∀ x:F,ord x root % 2=0)/\
  (root+1≠0-> ∀ x:F,ord x root=0 →
   ord x (root+1)=((P+Q).rootMultiplicity x:ℤ)):=by
 intro P Q
 have aF:ratModel root≠0:=(_root_.map_ne_zero ratModel).mpr rn
 have hP:P≠0:=RatFunc.num_ne_zero aF
 have hQ:Q≠0:=(ratModel root).denom_ne_zero
 have hcop:IsCoprime P Q:=(ratModel root).isCoprime_num_denom
 have aq:root=algebraMap F[X] (FractionRing F[X]) P /
   algebraMap F[X] (FractionRing F[X]) Q:=by
  apply ratModel.injective
  rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
  exact (ratModel root).num_div_denom.symm
 have aA:∀ x:F,ord x root=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ):=
  fun _ => rfl
 refine ⟨hP,hQ,hcop,aA,?_,?_,?_⟩
 ·intro hdr
  have av:xmE root =
    algebraMap F[X] (FractionRing F[X]) (YRq P Q) /
     (algebraMap F[X] (FractionRing F[X]) Q) ^ 2:=by
   rw[aq,uv8 P Q (ι_ne_zero hQ)]
   rfl
  have aG:YRq P Q≠0:=by
   intro hz
   apply hdr
   rw[av,hz,map_zero,zero_div]
  refine ⟨aG,fun x => ?_⟩
  have aB:xmE root/root =
    algebraMap F[X] (FractionRing F[X]) (YRq P Q) /
     algebraMap F[X] (FractionRing F[X]) (P*Q):=by
   rw[av,aq,map_mul]
   field_simp[ι_ne_zero hP,ι_ne_zero hQ]
  rw[aB,uo4 x aG (mul_ne_zero hP hQ),
   rootMultiplicity_mul (mul_ne_zero hP hQ),aA x,a9 x hP hQ hcop]
  push_cast;ring
 ·intro hdr0 x
  have av:xmE root =
    algebraMap F[X] (FractionRing F[X]) (YRq P Q) /
     (algebraMap F[X] (FractionRing F[X]) Q) ^ 2:=by
   rw[aq,uv8 P Q (ι_ne_zero hQ)]
   rfl
  have aD:(P*Q).derivative=0:=by
   rw[hdr0] at av
   have h0:algebraMap F[X] (FractionRing F[X]) (YRq P Q)=0:=
    (div_eq_zero_iff.mp av.symm).resolve_right (pow_ne_zero 2 (ι_ne_zero hQ))
   have aD':YRq P Q=0:=
    (IsFractionRing.injective F[X] (FractionRing F[X])) (by rw[h0,map_zero])
   exact aD'
  by_contra hodd
  have hodd':(P*Q).rootMultiplicity x % 2=1:=by
   rw[rootMultiplicity_mul (mul_ne_zero hP hQ)]
   rw[aA x] at hodd
   omega
  exact ((u4G x (P*Q) (mul_ne_zero hP hQ)).1 hodd').1 aD
 ·intro hr1 x h0
  have aw:root+1 =
    algebraMap F[X] (FractionRing F[X]) (P+Q) /
     algebraMap F[X] (FractionRing F[X]) Q:=by
   rw[aq,map_add]
   field_simp[ι_ne_zero hQ]
  have aC:P+Q≠0:=by
   intro hz;apply hr1;rw[aw,hz,map_zero,zero_div]
  have hq0:Q.rootMultiplicity x=0:=by
   rcases uxa x hP hQ hcop with hp0|hq0
   ·rw[aA x] at h0;omega
   ·exact hq0
  rw[aw,uo4 x aC hQ,hq0,Nat.cast_zero,sub_zero]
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
theorem jJ1 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (i:ℕ) :
  4*(2 ^ j*(hasseD i J e).natDegree)<=
   8*B.den.natDegree+(k3t (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=k3t (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have aq:(2:ℕ) ^ (j+2)=2 ^ j*4:=by rw[pow_add];rfl
 have aw:J ^ (2 ^ (j+2))=Ndom*e ^ (2 ^ (j+2))+source:=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← aq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin:∀ n:ℕ,Ndom.coeff n≠0-> ∃ r:ℕ,n=2 ^ r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have hcap:=jJ4 Ndom J e source j i hlin aw
 have av:B.den.natDegree=2 ^ j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[av,← sd]
 exact hcap
theorem u09 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (sites:Finset L) :
  4*(∑ x∈sites,uf0 j J x)<=
   4*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let Y₁:=k3t (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have powEq:(2:ℕ) ^ (j+2)=H*4:=by unfold H;rw[pow_add];rfl
 have eq:source=Ndom*e ^ (2 ^ (j+2))+J ^ (2 ^ (j+2)):=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← powEq] at loc
  linear_combination -loc-(J ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨low,high,lo,hi,lin,split⟩:=usP (j+2) (by omega)
 have cap:=YJM (j+2) Ndom low high J e source ⟨lo,hi⟩ en lin split eq
 have aF:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have aC:4*(H*(J*e).derivative.natDegree)<=4*B.den.natDegree+Y₁.natDegree:=by
  have hmul:4*H*(source.natDegree/(2 ^ (j+2)))<=source.natDegree:=by
   have hsc:4*H=2 ^ (j+2):=by rw[powEq,mul_comm]
   rw[hsc]
   exact Nat.mul_div_le _ _
  have av:=Nat.mul_le_mul_left (4*H) cap
  rw[Nat.mul_add] at av
  have h1:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have h2:4*H*e.natDegree=4*B.den.natDegree:=by rw[aF];ring
  rw[h1,h2] at av
  omega
 have aB:Function.Injective jK:=(algebraMap K L).injective
 have J0:=(Polynomial.map_ne_zero_iff aB).mpr Jn
 have e0:=(Polynomial.map_ne_zero_iff aB).mpr en
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[← Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[diff];exact (Polynomial.map_ne_zero_iff aB).mpr df
 have aw:=kML (J.map jK) (e.map jK) J0 e0 nz sites
 rw[diff,natDegree_map_eq_of_injective aB] at aw
 have aq :
   (∑ x∈sites,uf0 j J x) =
    ((H:ℤ)*(∑ x∈sites,(((J.map jK).rootMultiplicity x:ℤ) -
     ((J.map jK).rootMultiplicity x:ℤ) % 2))):=by
  unfold uf0
  rw[← Finset.mul_sum]
 rw[aq]
 have aA:4*((H:ℤ)*((J*e).derivative.natDegree:ℤ))<=
   4*(B.den.natDegree:ℤ)+(Y₁.natDegree:ℤ):=by
  exact_mod_cast aC
 have aD:4*((H:ℤ)*(∑ x∈sites,(((J.map jK).rootMultiplicity x:ℤ) -
   ((J.map jK).rootMultiplicity x:ℤ) % 2)))<=
   4*((H:ℤ)*((J*e).derivative.natDegree:ℤ)):=by
  have aG:(0:ℤ)<=4*(H:ℤ):=by positivity
  have h:=mul_le_mul_of_nonneg_left aw aG
  linarith only[h]
 exact aD.trans aA
theorem YRv (i:ℕ) (J e:K[X]) :
  hasseD i (J.map jK) (e.map jK)=(hasseD i J e).map jK:=by
 unfold hasseD
 rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hasseDeriv_map,hasseDeriv_map]
theorem YRy (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0)
  (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (root:EL) (rn:root≠0)
  (aL:YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (sites:Finset L)
  (aw:YKJ (YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) ⊆ sites)
  (aq:YKJ root ⊆ sites) :
  4*((2 ^ j:ℕ):ℤ) *
   (∑ x∈sites,(ord x (YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) -
    |ord x root|))<=
   8*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 have aG:Function.Injective jK:=(algebraMap K L).injective
 have aM:JL≠0:=(Polynomial.map_ne_zero_iff aG).mpr Jn
 have aJ:=utr root rn
 obtain ⟨aP,aO,hcop,aH,_,_,_⟩:=aJ
 have aB:P.roots.toFinset ⊆ sites:=Finset.subset_union_left.trans aq
 have aA:Q.roots.toFinset ⊆ sites:=Finset.subset_union_right.trans aq
 have aC:=jJ6 JL eL P Q aM aP aO hcop aL sites aw aB aA
 have av:(∑ x∈sites,(ord x (YRr JL eL P Q) - |ord x root|)) =
   ∑ x∈sites,(ord x (YRr JL eL P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|):=by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw[aH x]
 rw[av]
 have aF:=jJ1 A B j J e gd ed 1
 have aD:=jJ1 A B j J e gd ed 2
 have aK:(hasseD 1 JL eL).natDegree=(hasseD 1 J e).natDegree:=by
  rw[YRv,natDegree_map_eq_of_injective aG]
 have aQ:(hasseD 2 JL eL).natDegree=(hasseD 2 J e).natDegree:=by
  rw[YRv,natDegree_map_eq_of_injective aG]
 rw[aK,aQ] at aC
 have aN:(0:ℤ)<=4*((2 ^ j:ℕ):ℤ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left aC aN
 have aI:4*((2 ^ j:ℕ):ℤ) *
   max ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  rcases le_total ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ) with h|h
  ·rw[max_eq_right h,mul_assoc];exact_mod_cast aD
  ·rw[max_eq_left h,mul_assoc];exact_mod_cast aF
 exact hmul.trans aI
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
noncomputable def YRz (D:ubN) (x:L):ℤ :=
 -13*udQ D x+28*u5m (fun i => D.k i=1) x+
  30*u5m (fun i => D.k i=0) x
theorem YRR (D:ubN) (cap:∀ i,D.k i<=3) (s:Finset L)
  (ht:uil D⊆s)
  (ho:uwH (fun i => D.k i=1)⊆s)
  (hz:uwH (fun i => D.k i=0)⊆s) :
  (∑ x∈s,YRz D x)=
   -13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ):=by
 unfold YRz
 simp only[Finset.sum_add_distrib,←Finset.mul_sum]
 rw[uo9 D cap s ht,kGT _ _ ho,kGT _ _ hz,one_card,zero_card]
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
private lemma ap (j:ℕ):((2^j:ℕ):ℤ) % 3≠0:=by
 induction j with
 | zero=> decide
 | succ j ih=>
  rw[pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  omega
lemma YRQ (r H:ℤ) (hH3:H % 3≠0):
 (3*r-2*H) % 3≠0:=by omega
lemma YRf (j:ℕ) (hj:4<=j):
  let H:ℤ:=((2^j:ℕ):ℤ)
  16<=H/\16∣H/\H % 3≠0/\(H=16\/H=32\/64<=H):=by
 intro H
 have h16:(16:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) hj
 have av:(16:ℕ)∣2^j:=by
  have:2^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,← pow_add,Nat.add_sub_of_le hj]
  exact ⟨2^(j-4),this⟩
 have aq:j=4\/j=5\/6<=j:=by omega
 refine ⟨by dsimp only[H];exact_mod_cast h16,by dsimp only[H];exact_mod_cast av,
  ap j,?_⟩
 rcases aq with rfl|rfl|h6
 ·left;decide
 ·right;left;decide
 ·right;right
  have h64:(64:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) h6
  dsimp only[H];exact_mod_cast h64
lemma unj (H G c:ℤ) (hH:16<=H) (aB:0<=G)
  (aA:H∣G) (hc:c=G-H*((G/H) % 2)):
  0<=c/\(G=0\/G=H\/2*H<=G)/\
  (2*H<=G->2*G<=3*c/\15*G+12*H<=30*c):=by
 obtain ⟨q,rfl⟩:=aA
 have aq:0<H:=by linarith only[hH]
 have hq0:0<=q:=by nlinarith only[aq,aB]
 have hdiv:H*q/H=q:=Int.mul_ediv_cancel_left q (ne_of_gt aq)
 rw[hdiv] at hc
 have av:q % 2=0\/q % 2=1:=by omega
 refine ⟨?_,?_,?_⟩
 ·rcases av with h|h
  ·rw[hc,h];nlinarith only[aq,hq0]
  ·have hq1:1<=q:=by omega
   rw[hc,h];nlinarith only[aq,hq1]
 ·have hq3:q=0\/q=1\/2<=q:=by omega
  rcases hq3 with rfl|rfl|h2
  ·left;ring
  ·right;left;ring
  ·right;right;nlinarith only[aq,h2]
 ·intro h2H
  have hq2:2<=q:=by nlinarith only[aq,h2H]
  have aw:q=2\/q=3\/4<=q:=by omega
  rcases aw with rfl|rfl|h4
  ·rw[hc];norm_num;constructor<;>linarith only[aq]
  ·rw[hc];norm_num;constructor<;>linarith only[aq]
  ·rcases av with h|h<;>rw[hc,h]<;>constructor<;>nlinarith only[aq,h4]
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
 have aB: -δ<=n.determinantRoot:=by
  have:=pr.effective_pole_nonneg;omega
 have aw:n.shiftedLoss=2*w-r:=by
  have h1:=pr.loss;have h2:=pr.phi_eq;dsimp only[w,r];omega
 have av:2*w>r+2*δ →
   2*w-r+n.wronskianOrder-6*δ<=4*n.determinantRoot:=by
  intro hgt
  have hsc:=pr.shift_cap
  rw[aw] at hsc
  dsimp only[δ] at hgt ⊢
  have:2*w-r-2*kind.lowAllowance<=2*n.effectivePole-n.wronskianOrder:=by
   omega
  omega
 have hshift:2*w-r-6*δ<=4*n.determinantRoot:=by
  by_cases hgt:2*w>r+2*δ
  ·have:=av hgt;omega
  ·omega
 have hδ01:δ=0\/δ=1:=by cases kind<;>simp[δ,TerminalSiteKind.lowAllowance]
 have aC:v=0\/v=1:=by cases kind<;>simp[v,TerminalSiteKind.threeCredit]
 have aD:δ=0->n.finalSource=1->1<=r:=by
  intro hδ0 aD
  have ho:=pr.uiX
  have hf:=pr.second_factor
  have hC:=pr.cross_polynomial_nonneg
  dsimp only[δ] at hδ0
  omega
 have hv1:v=1->δ=0/\n.leading=1/\w+4<=2*n.determinantRoot/\
   1<=r/\n.effectivePole+4<=2*n.wronskianOrder:=by
  intro hv1
  have aq:kind = .three:=by cases kind<;>simp_all [v,TerminalSiteKind.threeCredit]
  have hδ0:δ=0:=by subst aq;rfl
  have aG:=pr.three_leading aq
  have hm2:=pr.three_middle aq
  have hres:=pr.three_resultant aq
  have hS:=pr.S_eq
  have hdet:=pr.det_eq
  have he:=pr.second_source_simple
  have hff:=pr.first_factor
  have hy:=pr.first_source_simple
  have hC:=pr.cross_polynomial_nonneg
  have hcap:=pr.three_effective_pole_cap aq
  dsimp only[w]
  refine ⟨hδ0,aG,?_,?_,hcap⟩
  ·omega
  ·omega
 have hGpos_δ1:0<n.secondNumerator->δ=1->n.finalSource=1:=by
  intro hGpos hδ1
  have aA:kind.isNode=1:=by
   cases kind<;>simp_all [δ,TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode]
  have aF:=pr.originY1 aA
  rw[ite_eq_left hGpos] at aF
  exact aF
 exact ⟨hr,hθ0,aB,hshift,av,aD,hδ01,aC,hv1,hGpos_δ1⟩
lemma ul6 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hG:n.secondNumerator=0):
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  0<=n.firstCoefficient/\
  0<=r/\
  (δ=1->n.finalSource=0)/\
  w<=r+δ /\
  (w<0-> -w<=n.determinantRoot)/\
  (v=1->2<=r/\w<=0/\(w<0->1-w<=n.determinantRoot)):=by
 intro r w δ v
 obtain ⟨hr,_,hK_lo,_,_,_,hδ01,_,hv1,_⟩:=uod pr
 have hδ1_node:δ=1->kind.isNode=1:=by
  cases kind<;>simp[δ,TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode]
 have hδ1_e0:δ=1->n.finalSource=0:=by
  intro hδ1
  have aG:=pr.originY1 (hδ1_node hδ1)
  rw[hG] at aG
  simpa using aG
 have aY:0<=n.firstCoefficient:=by
  have hso:=pr.uiX
  have aT:=pr.second_factor
  rcases hδ01 with hδ0|hδ1
  ·omega
  ·have bf:=hδ1_e0 hδ1
   omega
 have hC0:=pr.cross_polynomial_nonneg
 have hu0:=pr.first_numerator_nonneg
 have ha0:=pr.leading_nonneg
 have hm0:=pr.middle_lower
 have hff:=pr.first_factor
 have hy:=pr.first_source_simple
 have he:=pr.second_source_simple
 have aF:=pr.polar_triangle
 have aC:=pr.root_triangle
 have aN:=pr.polar_eq
 have hw_eq:=pr.w_eq
 have hphi:=pr.phi_eq
 have hsh:n.shiftedRoot=n.firstCoefficient+n.firstNumerator+n.crossPolynomial-w:=by
  dsimp only[w];omega
 have aN':n.polarOrder=n.leading-2*w:=by
  rw[aN];dsimp only[w];omega
 have ba:0<=r:=by omega
 have aP:w<=r+δ:=by
  by_contra hgt
  push Not at hgt
  rcases hδ01 with hδ0|hδ1
  ·have hK0:0<=n.determinantRoot:=by omega
   have aA:n.polarOrder<n.determinantRoot:=by omega
   have hsh_le_pol:n.shiftedRoot<=n.polarOrder:=by
    have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=aF
    omega
   have av:n.firstNumerator=0/\n.crossPolynomial=0/\n.middle=0/\
     n.initialSource=1/\w=r+1:=by omega
   have aZ:=pr.middle_plane
   have hcf:=pr.umD
   have aT:=pr.second_factor
   have hD:=pr.D_eq
   have aU:=pr.wronskian
   have hm_nn:=pr.effective_pole_nonneg
   have aM:0<=n.halfPole:=by unfold TerminalPointNumbers.halfPole;omega
   have aB:2*n.middlePayment δ<=r+1:=by
    unfold TerminalPointNumbers.middlePayment
    dsimp only[δ] at hδ0 ⊢
    rw[hδ0,av.2.2.1,aU,av.1]
    have:n.firstCoefficient=r:=by omega
    omega
   dsimp only[w,δ] at av hδ0 aB ⊢
   rw[hδ0] at aZ aB
   omega
  ·have hK1: -1<=n.determinantRoot:=by omega
   have aD:n.leading<=2*n.firstCoefficient+1+(if 0<n.firstNumerator then 1 else 0):=by
    have aV:=pr.originY (hδ1_node hδ1)
    split_ifs at aV ⊢<;>omega
   have aA:n.polarOrder<n.determinantRoot:=by
    split_ifs at aD<;>omega
   have hpol_lt_sh:n.polarOrder<n.shiftedRoot:=by
    split_ifs at aD<;>omega
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=aF
   omega
 have aJ:w<0-> -w<=n.determinantRoot:=by
  intro hneg
  have:min n.polarOrder n.shiftedRoot<=n.determinantRoot:=aC
  omega
 have aQ:v=1->2<=r/\w<=0/\(w<0->1-w<=n.determinantRoot):=by
  intro hv
  have aq:kind = .three:=by cases kind<;>simp_all [v,TerminalSiteKind.threeCredit]
  have aI:kind.isNode=1:=by subst aq;rfl
  have hδ0:δ=0:=by subst aq;rfl
  have bf:n.finalSource=0:=by
   have aG:=pr.originY1 aI;rw[hG] at aG;simpa using aG
  have b9:=pr.three_leading aq
  have hm2:=pr.three_middle aq
  have aT:=pr.second_factor
  have ho2:2<=n.firstCoefficient:=by omega
  have aW:2<=r:=by omega
  have aw:n.effectivePole=0:=by
   by_contra hne
   have aO:0<n.effectivePole:=by have:=pr.effective_pole_nonneg;omega
   have aR:=pr.quartic_first aO
   have aS:=pr.quartic_limit
   rw[aI,hG] at aR aS
   dsimp only[δ] at hδ0
   rw[hδ0] at aR aS
   omega
  have aX:w<=0:=by
   have a_:=pr.polar_lower
   have aM:n.halfPole=0:=by unfold TerminalPointNumbers.halfPole;rw[aw];decide
   have aU:=pr.wronskian
   dsimp only[δ] at hδ0
   rw[aM,aw,hδ0,b9] at a_
   dsimp only[w]
   omega
  have aH:w<0->1-w<=n.determinantRoot:=by
   intro hneg
   have:min n.polarOrder n.shiftedRoot<=n.determinantRoot:=aC
   omega
  exact ⟨aW,aX,aH⟩
 exact ⟨aY,ba,hδ1_e0,aP,aJ,aQ⟩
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
 obtain ⟨hr,_,aB,_,_,_,hδ01,_,_,_⟩:=uod pr
 have hz0:n.secondDenominator=0:=by
  rcases pr.coprime_second with h|h<;>omega
 have huf:=pr.cross_upper_first
 have hyd:=pr.first_denominator_nonneg
 have aC:n.secondNumerator<=n.firstNumerator:=by omega
 have ho:=pr.uiX
 have aw:2*n.secondNumerator-δ<=r:=by dsimp only[δ];omega
 have aA:w<=r:=by
  by_contra hgt
  push Not at hgt
  have av:=pr.polar_eq
  have hw_eq:=pr.w_eq
  have hphi:=pr.phi_eq
  have hff:=pr.first_factor
  have hy:=pr.first_source_simple
  have hm:=pr.middle_lower
  have aq:=pr.polar_triangle
  have av':n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
   rw[av];dsimp only[w];omega
  have hsh:n.shiftedRoot=n.firstCoefficient+n.firstNumerator+n.crossPolynomial-w:=by
   dsimp only[w];omega
  have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=aq
  dsimp only[δ] at hδ01 aB aw ⊢
  omega
 exact ⟨aC,aw,aA⟩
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
  rcases pr.coprime_second with h|h<;>omega
 have hcl:=pr.cross_low
 have huf:=pr.cross_upper_first
 have hyd:=pr.first_denominator_nonneg
 have aq:n.firstNumerator=n.crossPolynomial:=by omega
 have hθr:n.wronskianOrder=r:=by have:=pr.wronskian;omega
 have av:v=1->2<=r:=by
  intro hv
  have hcap:=(hv1 hv).2.2.2.2
  have hm0:=pr.effective_pole_nonneg
  omega
 exact ⟨aq,hθr,by omega,by omega,av⟩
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
   n.effectivePole=w-δ /\
   w<=2*r+δ-4*v/\
   w-3*δ<=2*n.determinantRoot/\
   5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2/\
   (δ=0->w % 2=1->w+1<=2*n.determinantRoot))\/
   (δ=1/\v=0/\w=r+1/\n.determinantRoot = -1/\r<=1/\
   0<n.leading+2*n.secondNumerator-w-r/\
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial)):=by
 intro r w δ v
 have hG:0<n.secondNumerator:=by omega
 have hC:n.crossPolynomial<n.secondNumerator:=by
  by_contra hge
  push Not at hge
  have hwle:=(unb pr hG hge).2.2
  omega
 obtain ⟨aT,hθr,aX,aU,_⟩:=ukb pr hG hC
 obtain ⟨hr,_,hK_lo,_,_,_,hδ01,aI,hv1,_⟩:=uod pr
 have aK:=pr.polar_eq
 have hw_eq:=pr.w_eq
 have hphi:=pr.phi_eq
 have aK':n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  rw[aK];dsimp only[w];omega
 have hsh:n.shiftedRoot=r-w:=by dsimp only[w];omega
 have av:=pr.polar_triangle
 have aF:=pr.shift_triangle
 refine ⟨hC,aT,hθr,aX,?_⟩
 by_cases hmain:w=2*n.secondNumerator+n.leading-r
 ·left
  have ha0:=pr.leading_nonneg
  have hw9:9<=w:=by omega
  have aO:n.shiftedLoss=2*w-r:=by
   have h1:=pr.loss;dsimp only[w];omega
  have aC:w-δ<=n.effectivePole:=by
   have hsc:=pr.shift_cap
   rw[aO,hθr] at hsc
   dsimp only[δ] at hδ01 ⊢
   omega
  have aG:n.halfPole>n.wronskianOrder-n.effectivePole:=by
   unfold TerminalPointNumbers.halfPole
   dsimp only[δ] at hδ01 aC ⊢
   omega
  have hpe:=pr.polar_exact aG
  have aq:n.effectivePole=w-δ:=by
   dsimp only[w,δ] at hmain aC hδ01 ⊢
   omega
  have aN:w<=2*r+δ-4*v:=by
   have hcap:=pr.effective_pole_cap
   rcases aI with aQ|hv1'
   ·omega
   ·have ⟨hδ0,_,_,_,h3cap⟩:=hv1 hv1'
    omega
  have aV:w-3*δ<=2*n.determinantRoot:=by
   have aD:=pr.determinant_lower
   have aJ:=pr.det_eq
   unfold TerminalPointNumbers.halfPole at aD
   dsimp only[δ] at aq ⊢
   omega
  have aB:δ=0->w % 2=1->w+1<=2*n.determinantRoot:=by
   intro hδ0 hodd
   have aD:=pr.determinant_lower
   have aJ:=pr.det_eq
   unfold TerminalPointNumbers.halfPole at aD
   dsimp only[δ] at hδ0 aq
   rw[hδ0,aq] at aD
   omega
  have aY:5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2:=by
   have aW:=pr.middle_plane
   have hcf:=pr.umD
   have hD:=pr.D_eq
   have hsf:=pr.second_factor
   have aR:=pr.middle_lower
   have hcap:=pr.effective_pole_cap
   have aS:4*n.middlePayment δ<=2*r-n.effectivePole+2:=by
    unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
    dsimp only[δ] at aR ⊢
    omega
   dsimp only[w,r,δ] at aW aS aq ⊢
   omega
  exact ⟨hmain,aq,aN,aV,aY,aB⟩
 ·right
  have hK_eq_sh:n.determinantRoot=r-w:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=av
   have:min n.determinantRoot n.polarOrder<=n.shiftedRoot:=aF
   omega
  have hδ1:δ=1:=by omega
  have aL:w=r+1:=by omega
  have aM:n.determinantRoot = -1:=by omega
  have aQ:v=0:=by
   rcases aI with h|h
   ·exact h
   ·have:=(hv1 h).1;omega
  have aA:0<n.leading+2*n.secondNumerator-w-r:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=av
   omega
  have aH:r<=1:=by
   have aw:kind = .one\/kind = .zero:=by
    cases kind<;>simp_all [δ,TerminalSiteKind.lowAllowance]
   have hres:0<=11+n.leading+n.finalSource+4*n.resultantDirection:=by
    rcases aw with hk|hk
    ·have:=pr.one_resultant hk;omega
    ·exact pr.zero_resultant hk
   have hS:=pr.S_eq
   have aJ:=pr.det_eq
   have hff:=pr.first_factor
   have hy:=pr.first_source_simple
   have aR:=pr.middle_lower
   have he:=pr.second_source_simple
   have hC0:=pr.cross_polynomial_nonneg
   dsimp only[δ] at hδ1
   omega
  exact ⟨hδ1,aQ,aL,aM,aH,aA,aU⟩
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma a7 (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
noncomputable def upA (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (e:K[X]) (C₄:EL):EL:=
 (ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))/C₄
lemma YRL
  (data:A.TerminalData B r)
  (j:ℕ) (level:4<=j) (e:K[X]) (en:e≠0)
  (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4)))
  (rn:root≠0) (aI:root+1≠0) (x:L)
  (m:ℤ)
  (aR:(data.pointNumbers x m).secondDenominator=0)
  (aT:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
  (aS:0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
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
 have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (a7 _ en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[← cPow,z,zero_pow (by decide)])
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
 have zEq:((ext (planeMap e))^(2^(j-2)))^4=ext (planeMap B.den):=by
  rw[← pow_mul,pw,dPow,map_pow,map_pow]
 have clearance:ext (A.terminalD B)=ext B.next*ext (A.terminalCross B):=by
  unfold NativeAlphaData.terminalD;rw[map_mul]
 let errA:E:=planeMap B.den*((planeMap (C A.gamma))^2*planeMap (D.gj 2)) *
  (A.terminalZ B)^2*data.S/((A.terminalV B)^2*A.terminalY B)
 let errB:E:=planeMap (A.secondG B)*planeMap A.layer.den/(A.terminalCross B)
 have aP:(u+1)^4=ext errA+ext errB:=by
  have core:=congrArg ext data.fourth_error_identity
  simp only[map_mul,map_add,map_pow] at core
  have val:=Kad (ext (A.terminalD B)) (ext (A.terminalV B))
   (ext data.S) (ext (A.terminalY B)) (ext (planeMap B.den))
   ((ext (planeMap e))^(2^(j-2)))
   (ext ((planeMap (C A.gamma))^2*planeMap (D.gj 2))) (ext (A.terminalZ B))
   (ext (planeMap (A.secondG B))) (ext (planeMap A.layer.den))
   (ext B.next) (ext (A.terminalCross B)) C₄
   Vn Sn Yn (lift _ B.next_ne) (lift _ data.terminalCross_ne) zEq cPow clearance
   (by simpa only [NativeAlphaData.TerminalData.fourthErrA,
     NativeAlphaData.TerminalData.fourthErrB,map_mul,map_pow,map_div₀] using core)
  simpa only [u,upA,errA,errB,map_mul,map_pow,map_div₀] using val
 have aO:u+1=(root+1)^(2^(j-4)):=by
  dsimp only[u];rw[ratioPow,add_pow_char_pow _ _ 2 (j-4),one_pow]
 have aA:u+1≠0:=by rw[aO];exact pow_ne_zero _ aI
 have aC:errA≠0:=
  div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (a7 _ B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (a7 _ (C_ne_zero.mpr A.gamma_ne))) (a7 _ D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B))
 have aD:errB≠0:=
  div_ne_zero (mul_ne_zero (a7 _ data.secondG_ne) (a7 _ A.layer.den_ne)) data.terminalCross_ne
 have aG:ext errA+ext errB≠0:=by rw[← aP];exact pow_ne_zero 4 aA
 have aF:ord x (ext errA) =
   (data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource):=by
  have aJ:errA=data.fourthErrA/(A.terminalV B*data.S*A.terminalY B):=by
   dsimp only[errA];unfold NativeAlphaData.TerminalData.fourthErrA;field_simp
  have h4:=(data.fourth_error_orders x).1
  have hV:ord x (ext (A.terminalV B)) =
    ord x (ext A.terminalK)-2*ord x (ext (A.terminalD B)):=by
   unfold NativeAlphaData.terminalV
   rw[map_div₀,map_pow,ord_div x (lift _ data.root_ne) (pow_ne_zero 2 Dn),ord_pow x Dn]
   push_cast;ring
  have hS:ord x (ext data.S) =
    2*ord x (ext A.terminalK)+ord x (ext R)-ord x (ext (planeMap (A.secondG B))):=by
   have h1:=congrArg (ord x) (congrArg ext data.R_eq)
   have h2:=congrArg (ord x) (congrArg ext data.det)
   have aK:ext data.S=ext (udG p q r)*ext data.direction:=by
    unfold NativeAlphaData.TerminalData.S;rw[map_mul]
   have h3:=congrArg (ord x) aK
   rw[map_mul,ord_mul x (lift _ (a7 _ data.secondG_ne)) (lift _ data.direction_ne)] at h1
   rw[map_pow,ord_pow x (lift _ data.root_ne)] at h2
   rw[ord_mul x (lift _ data.det_ne) (lift _ data.direction_ne)] at h3
   push_cast at h2
   linarith only[h1,h2,h3]
  rw[aJ,map_div₀,map_mul,map_mul,
   ord_div x (lift _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero Vn Sn) Yn),
   ord_mul x (mul_ne_zero Vn Sn) Yn,ord_mul x Vn Sn]
  dsimp only[NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY] at aR ⊢
  linarith only[h4,hV,hS,aR]
 have aH:ord x (ext errB) =
   (data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
   (data.pointNumbers x m).crossPolynomial:=by
  dsimp only[errB]
  rw[map_div₀,map_mul,
   ord_div x (mul_ne_zero (lift _ (a7 _ data.secondG_ne)) (lift _ (a7 _ A.layer.den_ne)))
    (lift _ data.terminalCross_ne),
   ord_mul x (lift _ (a7 _ data.secondG_ne)) (lift _ (a7 _ A.layer.den_ne))]
  rfl
 have aq:min (ord x (ext errA)) (ord x (ext errB))<=ord x ((u+1)^4):=by
  rw[aP];exact ulG x (lift _ aC) (lift _ aD) aG
 have av:4*ord x ((u+1)^4)=((2^j:ℕ):ℤ)*ord x (root+1):=by
  rw[ord_pow x aA,aO,ord_pow x aI]
  have aN:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,← pow_add,Nat.add_sub_of_le level]
  have aM:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast aN
  rw[aM];ring
 have aw:0<ord x (root+1):=by
  have aB:0 < min (ord x (ext errA)) (ord x (ext errB)):=by
   rw[lt_min_iff,aF,aH];exact ⟨aT,aS⟩
  have aL:(0:ℤ)<((2^j:ℕ):ℤ):=by positivity
  nlinarith only[aB,aq,av,aL]
 have aQ:ord x root=0:=by
  have aJ:(1:EL)+(root+1)=root:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have ha:=uiJ x (one_ne_zero:(1:EL)≠0) aI (by simpa only [ord_one] using aw)
  rw[aJ,ord_one] at ha
  exact ha.2
 have hν_eq:ord x (root+1)=(((ratModel root).num+(ratModel root).denom).rootMultiplicity x:ℤ):=
  (utr root rn).2.2.2.2.2.2 aI x aQ
 rw[hν_eq] at av aw
 rw[aF,aH] at aq
 exact ⟨aQ,by omega,by linarith only[aq,av]⟩
lemma utx (data:A.TerminalData B r)
  (bn:D.gj 1≠0) (qn:q≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067):
  xdc (ext (planeMap (A.secondG B)))=524288+(B.den.natDegree:ℤ)/\
  2*xdc (ext A.terminalK)=xdc (udG p q r)/\
  xdc (ext (A.terminalY B))=((k3t (C A.eta) B.num B.den).natDegree:ℤ)/\
  xdc (ext R)=xdc R/\
  2*xdc (ext (A.terminalD B))=xdc A.P+xdc B.next:=by
 have hG:xdc (ext (planeMap (A.secondG B)))=524288+(B.den.natDegree:ℤ):=by
  rw[uec _ _ (a7 _ data.secondG_ne),spatialDegree_algebraMap,
   (A.uln B bn width).2]
  push_cast;ring
 obtain ⟨_,hD,hK⟩:=data.signed_degree_rows bn qn q2 width
 have hK':2*xdc (ext A.terminalK)=xdc (udG p q r):=by
  rw[uec _ _ data.root_ne];omega
 have hY:xdc (ext (A.terminalY B))=((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[uec _ _ (A.ulL B)]
  unfold NativeAlphaData.terminalY
  exact spatialDegree_algebraMap _
 have hR:xdc (ext R)=xdc R:=
  uec _ _ data.R_ne
 have hD':2*xdc (ext (A.terminalD B))=xdc A.P+xdc B.next:=by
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
  ((2^j:ℕ):ℤ)*ord x root =
   4*((data.pointNumbers x m).secondDenominator+(data.pointNumbers x m).determinantRoot -
    (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) +
    ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection)):=by
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.den_ne
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (a7 _ en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[← cPow,z,zero_pow (by decide)])
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
 have zEq:((ext (planeMap e))^(2^(j-2)))^4=ext (planeMap B.den):=by
  rw[← pow_mul,pw,dPow,map_pow,map_pow]
 have av:=Kac x (ext (A.terminalD B)) (ext (A.terminalV B)) (ext data.S)
  (ext (A.terminalY B)) (ext (planeMap B.den)) ((ext (planeMap e))^(2^(j-2))) C₄
  Dn Vn Sn Yn zn cn zEq cPow
 have aq:ord x (upA A B j e C₄)=((2^(j-4):ℕ):ℤ)*ord x root:=by
  rw[ratioPow,ord_pow x rn]
 have aw:((2^j:ℕ):ℤ)*ord x root=4*(4*(((2^(j-4):ℕ):ℤ)*ord x root)):=by
  have:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,← pow_add,Nat.add_sub_of_le level]
  have hZ:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast this
  rw[hZ];ring
 have hV:=pr.V_eq;have hS:=pr.S_eq;have aA:=pr.det_eq
 change 4*ord x (upA A B j e C₄)=_ at av
 rw[aq] at av
 dsimp only[NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY] at av hV hS aA ⊢
 linarith only[aw,av,hV,hS,aA]
end GlobalBridge
end
section
lemma YRM {kind:TerminalSiteKind} {n:TerminalPointNumbers}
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
   n.effectivePole=w-δ /\
   w<=2*r+δ-4*v/\
   w-3*δ<=2*n.determinantRoot/\
   5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2/\
   (δ=0->w % 2=1->w+1<=2*n.determinantRoot))\/
   (δ=1/\v=0/\w=r+1/\n.determinantRoot = -1/\r<=1/\
   0<n.leading+2*n.secondNumerator-w-r/\
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial)):=by
 intro r w δ v
 have hG:0<n.secondNumerator:=by omega
 have hC:n.crossPolynomial<n.secondNumerator:=by
  by_contra hge
  push Not at hge
  have hwle:=(unb pr hG hge).2.2
  omega
 obtain ⟨aT,hθr,aX,aU,_⟩:=ukb pr hG hC
 obtain ⟨hr,_,hK_lo,_,_,_,hδ01,aI,hv1,_⟩:=uod pr
 have aK:=pr.polar_eq
 have hw_eq:=pr.w_eq
 have hphi:=pr.phi_eq
 have aK':n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  rw[aK];dsimp only[w];omega
 have hsh:n.shiftedRoot=r-w:=by dsimp only[w];omega
 have av:=pr.polar_triangle
 have aF:=pr.shift_triangle
 refine ⟨hC,aT,hθr,aX,?_⟩
 by_cases hmain:w=2*n.secondNumerator+n.leading-r
 ·left
  have ha0:=pr.leading_nonneg
  have hw9:5<=w:=by omega
  have aO:n.shiftedLoss=2*w-r:=by
   have h1:=pr.loss;dsimp only[w];omega
  have aC:w-δ<=n.effectivePole:=by
   have hsc:=pr.shift_cap
   rw[aO,hθr] at hsc
   dsimp only[δ] at hδ01 ⊢
   omega
  have aG:n.halfPole>n.wronskianOrder-n.effectivePole:=by
   unfold TerminalPointNumbers.halfPole
   dsimp only[δ] at hδ01 aC ⊢
   omega
  have hpe:=pr.polar_exact aG
  have aq:n.effectivePole=w-δ:=by
   dsimp only[w,δ] at hmain aC hδ01 ⊢
   omega
  have aN:w<=2*r+δ-4*v:=by
   have hcap:=pr.effective_pole_cap
   rcases aI with aQ|hv1'
   ·omega
   ·have ⟨hδ0,_,_,_,h3cap⟩:=hv1 hv1'
    omega
  have aV:w-3*δ<=2*n.determinantRoot:=by
   have aD:=pr.determinant_lower
   have aJ:=pr.det_eq
   unfold TerminalPointNumbers.halfPole at aD
   dsimp only[δ] at aq ⊢
   omega
  have aB:δ=0->w % 2=1->w+1<=2*n.determinantRoot:=by
   intro hδ0 hodd
   have aD:=pr.determinant_lower
   have aJ:=pr.det_eq
   unfold TerminalPointNumbers.halfPole at aD
   dsimp only[δ] at hδ0 aq
   rw[hδ0,aq] at aD
   omega
  have aY:5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2:=by
   have aW:=pr.middle_plane
   have hcf:=pr.umD
   have hD:=pr.D_eq
   have hsf:=pr.second_factor
   have aR:=pr.middle_lower
   have hcap:=pr.effective_pole_cap
   have aS:4*n.middlePayment δ<=2*r-n.effectivePole+2:=by
    unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
    dsimp only[δ] at aR ⊢
    omega
   dsimp only[w,r,δ] at aW aS aq ⊢
   omega
  exact ⟨hmain,aq,aN,aV,aY,aB⟩
 ·right
  have hK_eq_sh:n.determinantRoot=r-w:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=av
   have:min n.determinantRoot n.polarOrder<=n.shiftedRoot:=aF
   omega
  have hδ1:δ=1:=by omega
  have aL:w=r+1:=by omega
  have aM:n.determinantRoot = -1:=by omega
  have aQ:v=0:=by
   rcases aI with h|h
   ·exact h
   ·have:=(hv1 h).1;omega
  have aA:0<n.leading+2*n.secondNumerator-w-r:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=av
   omega
  have aH:r<=1:=by
   have aw:kind = .one\/kind = .zero:=by
    cases kind<;>simp_all [δ,TerminalSiteKind.lowAllowance]
   have hres:0<=11+n.leading+n.finalSource+4*n.resultantDirection:=by
    rcases aw with hk|hk
    ·have:=pr.one_resultant hk;omega
    ·exact pr.zero_resultant hk
   have hS:=pr.S_eq
   have aJ:=pr.det_eq
   have hff:=pr.first_factor
   have hy:=pr.first_source_simple
   have aR:=pr.middle_lower
   have he:=pr.second_source_simple
   have hC0:=pr.cross_polynomial_nonneg
   dsimp only[δ] at hδ1
   omega
  exact ⟨hδ1,aQ,aL,aM,aH,aA,aU⟩
end
end ProximityPrize.SubmissionBinaryLower.ube
end UnitTDich60
