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
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma uAPs (n:ℕ)(f:ℕ → F[X]) :
  (∑ ij∈Finset.antidiagonal n,f ij.1*f ij.2) =
   if n % 2=0 then (f (n/2)) ^ 2 else 0:=by
 classical
 let s:=Finset.antidiagonal n;let d:ℕ × ℕ → ℕ × ℕ:=fun ij=>(ij.2,ij.1)
 have j:∀ ij∈s,d ij∈s:=by
  intro ij hij;rw[Finset.mem_antidiagonal] at hij ⊢;dsimp only[d];omega
 have i:∀ ij,d (d ij)=ij:=fun ⟨_,_⟩=>rfl
 let g:=s.filter (fun ij=>ij.1 < ij.2)
 let hi:=s.filter (fun ij=>ij.2 < ij.1)
 let c:=s.filter (fun ij=>ij.1=ij.2)
 have p:Disjoint g hi:=by
  rw[Finset.disjoint_left];intro ij h1 h2;have a:=(Finset.mem_filter.mp h1).2;have b:=(Finset.mem_filter.mp h2).2;omega
 have q:Disjoint (g ∪ hi) c:=by
  rw[Finset.disjoint_left];intro ij h1 h2;have e:=(Finset.mem_filter.mp h2).2;rcases Finset.mem_union.mp h1 with h | h
  .have a:=(Finset.mem_filter.mp h).2;omega
  .have a:=(Finset.mem_filter.mp h).2;omega
 have t:(g ∪ hi) ∪ c=s:=by
  ext ij;simp only[g,hi,c,Finset.mem_union,Finset.mem_filter];constructor
  .rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩)<;>exact h
  .intro h
   rcases lt_trichotomy ij.1 ij.2 with h1 | h2 | h3
   .exact Or.inl (Or.inl ⟨h,h1⟩)
   .exact Or.inr ⟨h,h2⟩
   .exact Or.inl (Or.inr ⟨h,h3⟩)
 have r:(∑ ij∈hi,f ij.1*f ij.2) = ∑ ij∈g,f ij.1*f ij.2:=by
  refine Finset.sum_bij (fun ij _=>d ij) ?_ ?_ ?_ ?_
  .intro ij hij
   have ⟨hm,hlt⟩:=Finset.mem_filter.mp hij;exact Finset.mem_filter.mpr ⟨j ij hm,hlt⟩
  .intro a _ b _ hab
   have:=congrArg d hab;simpa [i] using this
  .intro ij hij
   have ⟨hm,hlt⟩:=Finset.mem_filter.mp hij;exact ⟨d ij,Finset.mem_filter.mpr ⟨j ij hm,hlt⟩,i ij⟩
  .intro ij _
   dsimp only[d];ring
 have m:(∑ ij∈s,f ij.1*f ij.2) = ∑ ij∈c,f ij.1*f ij.2:=by
  rw[← t,Finset.sum_union q,Finset.sum_union p,r,
   CharTwo.add_self_eq_zero,zero_add]
 rw[m]
 by_cases k:n % 2=0
 .rw[ite_eq_left k]
  have l:c={(n/2,n/2)}:=by
   ext ⟨a,b⟩
   simp only[c,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.mem_singleton,
    Prod.mk.injEq]
   constructor
   .rintro ⟨h1,h2⟩;omega
   .rintro ⟨rfl,rfl⟩;omega
  rw[l,Finset.sum_singleton,sq]
 .rw[ite_eq_right k]
  have o:c = ∅:=by
   ext ⟨a,b⟩
   simp only[c,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.notMem_empty,
    iff_false]
   rintro ⟨h1,h2⟩;omega
  rw[o,Finset.sum_empty]
lemma uw0 (k:ℕ)(p:F[X]) :
  hasseDeriv (2*k) (p ^ 2)=(hasseDeriv k p) ^ 2:=by
 rw[sq,hasseDeriv_mul];have h:=uAPs (2*k) (fun i=>hasseDeriv i p)
 rw[h];have a:(2*k) % 2=0:=by omega
 rw[ite_eq_left a,Nat.mul_div_cancel_left k (by decide:0<2)]
lemma uAFm (k:ℕ)(p:F[X]) :
  hasseDeriv (2*k+1) (p ^ 2)=0:=by
 rw[sq,hasseDeriv_mul];have h:=uAPs (2*k+1) (fun i=>hasseDeriv i p)
 rw[h];have a:(2*k+1) % 2≠0:=by omega
 rw[ite_eq_right a]
lemma uyv (m k:ℕ)(p:F[X]) :
  hasseDeriv (k*2 ^ m) (p ^ (2 ^ m))=(hasseDeriv k p) ^ (2 ^ m):=by
 induction m generalizing k with
 | zero=>simp
 | succ m ih =>
  have a:2 ^ (m+1)=2*2 ^ m:=by ring
  have b:p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[← pow_mul,mul_comm,a]
  have c:k*2 ^ (m+1)=2*(k*2 ^ m):=by ring
  rw[b,c,uw0,ih k,← pow_mul,mul_comm (2 ^ m) 2,← a]
lemma unl (m n:ℕ)(h:¬ (2 ^ m∣n))(p:F[X]) :
  hasseDeriv n (p ^ (2 ^ m))=0:=by
 induction m generalizing n with
 | zero=>exact (h (one_dvd n)).elim
 | succ m ih =>
  have a:p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[← pow_mul,Nat.pow_succ]
  rw[a]
  by_cases d:n % 2=0
  .obtain ⟨k,rfl⟩:∃ k,n=2*k:=⟨n/2,by omega⟩
   rw[uw0]
   have b:¬ (2 ^ m∣k):=by
    intro c;apply h;obtain ⟨q,rfl⟩:=c;exact ⟨q,by ring⟩
   rw[ih k b,zero_pow (by decide)]
  .obtain ⟨k,rfl⟩:∃ k,n=2*k+1:=⟨n/2,by omega⟩
   exact uAFm k _
omit [CharP F 2] in
lemma uAGd (k:ℕ)(p:F[X]) :
  (hasseDeriv k p).natDegree≤p.natDegree-k:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr;intro n hn;rw[hasseDeriv_coeff];have a:p.natDegree<n+k:=by omega
 rw[coeff_eq_zero_of_natDegree_lt a,mul_zero]
omit [CharP F 2] in
lemma natDegree_hasseDeriv_le (k:ℕ)(p:F[X]) :
  (hasseDeriv k p).natDegree≤p.natDegree :=
 (uAGd k p).trans (Nat.sub_le _ _)
lemma uAhA (r m:ℕ)(d:0 < m) :
  hasseDeriv m ((X:F[X]) ^ (2 ^ r))=if m=2 ^ r then 1 else 0:=by
 by_cases a:m=2 ^ r
 .subst a
  rw[ite_eq_left rfl];have h1:=uyv r 1 (X:F[X]);rw[one_mul,hasseDeriv_one,derivative_X,one_pow] at h1;exact h1
 .rw[ite_eq_right a]
  by_cases f:m<2 ^ r
  .apply unl r m _ (X:F[X])
   intro c;have e:=Nat.le_of_dvd d c;omega
  .have b:((X:F[X]) ^ (2 ^ r)).natDegree < m:=by
    rw[natDegree_X_pow];omega
   exact hasseDeriv_eq_zero_of_lt_natDegree _ _ b
lemma u7Q (M:F[X])(c:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2 ^ r)(m:ℕ)(e:0 < m) :
  hasseDeriv m M=C (M.coeff m):=by
 conv_lhs=>rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum]
 have b:∀ n∈M.support,
   hasseDeriv m (C (M.coeff n)*(X:F[X]) ^ n)=if m=n then C (M.coeff n) else 0:=by
  intro n hn;obtain ⟨r,rfl⟩:=c n (mem_support_iff.mp hn);rw[← smul_eq_C_mul,map_smul,uAhA r m e];split_ifs with h
  .rw[smul_eq_C_mul,mul_one]
  .rw[smul_zero]
 rw[Finset.sum_congr rfl b]
 by_cases a:m∈M.support
 .rw[Finset.sum_eq_single m]
  .simp
  .intro n _ hne;simp[Ne.symm hne]
  .intro d;exact (d a).elim
 .rw[Finset.sum_eq_zero]
  .rw[notMem_support_iff.mp a,map_zero]
  .intro n hn
   have hne:m≠n:=fun h=>a (h ▸ hn)
   simp[hne]
lemma u2G (M:F[X])(a:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2 ^ r)(m:ℕ)(b:0 < m) :
  (hasseDeriv m M).natDegree≤0:=by
 rw[u7Q M a m b,natDegree_C]
noncomputable def hasseD (i:ℕ)(J E:F[X]):F[X] :=
 E*hasseDeriv i J+J*hasseDeriv i E
lemma uAAy (M J E source:F[X])(m i:ℕ) :
  let ℓ:=2 ^ m
  J ^ ℓ=M*E ^ ℓ+source →
  (hasseD i J E) ^ ℓ =
   (E ^ ℓ*hasseDeriv (i*ℓ) source+(hasseDeriv i E) ^ ℓ*source) +
   E ^ ℓ*(∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ):=by
 intro ℓ hloc;have c:0<ℓ:=by positivity
 have h1:hasseDeriv (i*ℓ) (J ^ ℓ) =
   hasseDeriv (i*ℓ) (M*E ^ ℓ)+hasseDeriv (i*ℓ) source:=by
  rw[hloc,map_add]
 rw[uyv m i J] at h1
 have j:hasseDeriv (i*ℓ) (M*E ^ ℓ) =
   ∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ:=by
  rw[hasseDeriv_mul]
  have l:∀ ij∈Finset.antidiagonal (i*ℓ),¬ (ℓ∣ij.2) →
    hasseDeriv ij.1 M*hasseDeriv ij.2 (E ^ ℓ)=0:=by
   intro ij _ hnd;rw[unl m ij.2 hnd E,mul_zero]
  have d:∀ a b:ℕ,a+b=i*ℓ → ℓ∣b → ∃ q,q ≤ i∧b=q*ℓ∧a=(i-q)*ℓ:=by
   intro a b hab hd;obtain ⟨q,rfl⟩:=hd
   have e:q ≤ i:=by
    have r:ℓ*q≤ℓ*i:=by rw[mul_comm ℓ i];omega
    exact Nat.le_of_mul_le_mul_left r c
   refine ⟨q,e,mul_comm ℓ q,?_⟩;rw[Nat.sub_mul];have:q*ℓ ≤ i*ℓ:=Nat.mul_le_mul_right ℓ e;have s:ℓ*q=q*ℓ:=mul_comm ℓ q;omega
  rw[← Finset.sum_filter_of_ne (p:=fun ij=>ℓ∣ij.2)]
  .refine Finset.sum_bij (fun ij _=>ij.1/ℓ) ?_ ?_ ?_ ?_
   .intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij;rw[Finset.mem_antidiagonal] at ha;obtain ⟨q,e,_,ha1⟩:=d ij.1 ij.2 ha hd;rw[Finset.mem_range,ha1,Nat.mul_div_cancel _ c];omega
   .intro a ha b hb hab
    have ⟨haa,hda⟩:=Finset.mem_filter.mp ha;have ⟨hbb,hdb⟩:=Finset.mem_filter.mp hb;rw[Finset.mem_antidiagonal] at haa hbb;obtain ⟨qa,hqale,ha2,ha1⟩:=d a.1 a.2 haa hda;obtain ⟨qb,hqble,hb2,hb1⟩:=d b.1 b.2 hbb hdb;rw[ha1,hb1,Nat.mul_div_cancel _ c,Nat.mul_div_cancel _ c] at hab;have f:qa=qb:=by omega
    exact Prod.ext (by rw[ha1,hb1,f]) (by rw[ha2,hb2,f])
   .intro k hk
    rw[Finset.mem_range] at hk;refine ⟨(k*ℓ,(i-k)*ℓ),?_,?_⟩
    .rw[Finset.mem_filter,Finset.mem_antidiagonal]
     refine ⟨?_,⟨i-k,by ring⟩⟩
     rw[← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    .exact Nat.mul_div_cancel k c
   .intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij;rw[Finset.mem_antidiagonal] at ha;obtain ⟨q,e,h2eq,h1eq⟩:=d ij.1 ij.2 ha hd;have n:ij.1/ℓ=i-q:=by rw[h1eq,Nat.mul_div_cancel _ c]
    have o:i-(i-q)=q:=by omega
    rw[n,o,← h1eq,h2eq,uyv m q E]
  .intro ij hij hne
   by_contra hnd
   exact hne (l ij hij hnd)
 have g :
   (∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ) =
    M*(hasseDeriv i E) ^ ℓ +
    ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ:=by
  rw[Finset.sum_range_succ'];simp only[zero_mul,hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero,add_comm];congr 1;refine Finset.sum_bij (fun k _=>k+1) ?_ ?_ ?_ ?_
  .intro k hk;rw[Finset.mem_range] at hk;rw[Finset.mem_Icc];omega
  .intro a _ b _ hab;omega
  .intro k hk;rw[Finset.mem_Icc] at hk;exact ⟨k-1,Finset.mem_range.mpr (by omega),by omega⟩
  .intro k _;rfl
 rw[j,g] at h1
 have h:(hasseD i J E) ^ ℓ =
   E ^ ℓ*(hasseDeriv i J) ^ ℓ+(hasseDeriv i E) ^ ℓ*J ^ ℓ:=by
  unfold hasseD;rw[add_pow_char_pow _ _ 2 m,mul_pow,mul_pow,mul_comm (J ^ ℓ)]
 rw[h,h1,hloc]
 linear_combination
  CharTwo.two_eq_zero (R:=F[X])*(M*E ^ ℓ*(hasseDeriv i E) ^ ℓ)
lemma uAg8 (M J E source:F[X])(j i:ℕ)(g:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2 ^ r)(h:J ^ (2 ^ (j+2))=M*E ^ (2 ^ (j+2))+source) :
  4*(2 ^ j*(hasseD i J E).natDegree)≤8*(2 ^ j*E.natDegree)+source.natDegree:=by
 let ℓ:=2 ^ (j+2)
 have o:ℓ=4*2 ^ j:=by unfold ℓ;rw[pow_add];ring
 have a:=uAAy M J E source (j+2) i h
 change (hasseD i J E) ^ ℓ=_ at a
 have b:((hasseD i J E) ^ ℓ).natDegree=ℓ*(hasseD i J E).natDegree :=
  natDegree_pow _ _
 have d:(E ^ ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E ^ ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (E ^ ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have e:((hasseDeriv i E) ^ ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E) ^ ℓ*source).natDegree
    ≤ ((hasseDeriv i E) ^ ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree :=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have c :
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have q:1≤k:=(Finset.mem_Icc.mp hk).1
  have l:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have p:=u2G M g (k*ℓ) l
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E) ^ ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right p _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have f :
   (E ^ ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E ^ ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree :=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left c _
   _=2*(ℓ*E.natDegree):=by ring
 have m:((hasseD i J E) ^ ℓ).natDegree≤2*(ℓ*E.natDegree)+source.natDegree:=by
  rw[a]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E ^ ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E) ^ ℓ*source)).trans (max_le d e)
  exact max_le (ha.trans (by omega)) (f.trans (by omega))
 rw[b,o] at m
 have s:4*(2 ^ j*(hasseD i J E).natDegree)=4*2 ^ j*(hasseD i J E).natDegree:=by ring
 have t:8*(2 ^ j*E.natDegree)=2*(4*2 ^ j*E.natDegree):=by ring
 omega
private lemma uvl (x:F)(k:ℕ)(u:F[X]) :
  ((X-C x) ^ (4*k)*u).derivative=(X-C x) ^ (4*k)*u.derivative:=by
 rw[derivative_mul,derivative_pow]
 have h4:((4*k:ℕ):F[X])=0:=by
  rw[CharP.cast_eq_zero_iff F[X] 2];exact ⟨2*k,by ring⟩
 rw[map_natCast,h4,zero_mul,zero_mul,zero_mul,zero_add]
private lemma uyw (x:F)(k:ℕ)(u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ (4*k)*u)=(X-C x) ^ (4*k)*hasseDeriv 2 u:=by
 have h4:(X-C x) ^ (4*k)=((X-C x) ^ k) ^ (2 ^ 2):=by
  rw[← pow_mul];congr 1;ring
 rw[hasseDeriv_mul];have a:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[a]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply]
 have b:hasseDeriv 1 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 1 (by decide) _
 have c:hasseDeriv 2 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 2 (by decide) _
 rw[b,c,zero_mul,zero_mul,add_zero,add_zero]
omit [CharP F 2] in
private lemma uAhB (x:F):hasseDeriv 2 (X-C x:F[X])=0:=by apply hasseDeriv_eq_zero_of_lt_natDegree;rw[natDegree_X_sub_C];decide
omit [CharP F 2] in
private lemma uAFn (x:F)(u:F[X]) :
  hasseDeriv 2 ((X-C x)*u)=u.derivative+(X-C x)*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul];have a:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[a]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,
  uAhB,zero_mul,zero_add,add_comm]
private lemma uAhD (x:F):hasseDeriv 2 ((X-C x:F[X]) ^ 2)=1:=by have h:=uw0 1 (X-C x:F[X]);simpa only[mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using h
private lemma uAUH (x:F)(u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ 2*u)=u+(X-C x) ^ 2*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul];have a:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[a]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,uAhD,one_mul]
 have b:((X-C x:F[X]) ^ 2).derivative=0:=by
  rw[derivative_pow,derivative_X_sub_C,mul_one,map_natCast];have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2;rw[h2,zero_mul]
 rw[b,zero_mul,zero_add,add_comm]
private lemma uAhC (x:F)(u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ 3*u) =
   (X-C x)*u+(X-C x) ^ 2*u.derivative+(X-C x) ^ 3*hasseDeriv 2 u:=by
 have h3:(X-C x) ^ 3*u=(X-C x) ^ 2*((X-C x)*u):=by ring
 rw[h3,uAUH,uAFn];ring
omit [CharP F 2] in
private lemma u6o (x:F)(m:ℕ)(p:F[X])(h:(X-C x) ^ m∣p):(X-C x) ^ (m-1)∣p.derivative:=by rcases h with ⟨u,rfl⟩;rw[derivative_mul,derivative_pow,derivative_X_sub_C,mul_one];refine dvd_add ?_ ?_;{exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _};{exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _}
omit [CharP F 2] in
private lemma uAdv (x:F)(m:ℕ)(p:F[X])(h:(X-C x) ^ m∣p):(X-C x) ^ (m-2)∣hasseDeriv 2 p:=by
 induction m generalizing p with
 | zero=>simp
 | succ m ih =>
  rcases m with _ | m
  .simp
  .rcases h with ⟨u,rfl⟩
   have b:(X-C x) ^ (m+2)*u=(X-C x)*((X-C x) ^ (m+1)*u):=by ring
   rw[b,uAFn];refine dvd_add ?_ ?_
   .have e:=u6o x (m+1) ((X-C x) ^ (m+1)*u) (dvd_mul_right _ _)
    exact (pow_dvd_pow _ (by omega)).trans e
   .have d:=ih ((X-C x) ^ (m+1)*u) (dvd_mul_right _ _)
    have a:=mul_dvd_mul_left (X-C x) d
    have c:(X-C x) ^ (m+2-2)∣(X-C x)*(X-C x) ^ (m+1-2):=by
     rw[← pow_succ'];exact pow_dvd_pow _ (by omega)
    exact c.trans a
noncomputable def hasseW (P Q:F[X]):F[X]:=(P*Q).derivative
noncomputable def hasseT (P Q:F[X]):F[X]:=hasseDeriv 2 P*Q+P*hasseDeriv 2 Q
noncomputable def hasseRNum (J E P Q:F[X]):F[X] :=
 hasseD 1 J E*(hasseT P Q*J*P+hasseW P Q*(J.derivative*P+J*P.derivative)) +
  hasseD 2 J E*hasseW P Q*J*P
noncomputable def hasseR (J E P Q:F[X]):FractionRing F[X] :=
 algebraMap F[X] (FractionRing F[X]) (hasseRNum J E P Q) /
  (algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P)
omit [CharP F 2] in
private lemma ι_ne_zero {p:F[X]}(a:p≠0) :
  (algebraMap F[X] (FractionRing F[X]) p)≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr a
omit [CharP F 2] in
lemma uw1 (J E P Q:F[X])(b:J≠0)(c:P≠0) :
  hasseR J E P Q≠0↔hasseRNum J E P Q≠0:=by
 unfold hasseR
 have a:algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P≠0 :=
  mul_ne_zero (ι_ne_zero b) (ι_ne_zero c)
 rw[div_ne_zero_iff];constructor
 .intro ⟨h,_⟩ hz
  exact h (by rw[hz,map_zero])
 .intro h
  exact ⟨ι_ne_zero h,a⟩
lemma uAFo (x:F)(P Q:F[X])(e:hasseW P Q≠0) :
  (hasseW P Q).rootMultiplicity x % 2=0:=by
 have f:(hasseW P Q).derivative=0:=by
  unfold hasseW;ext n;simp only[coeff_derivative,coeff_zero];have h2:2∣(n+1)*(n+2):=(Nat.even_mul_succ_self (n+1)).two_dvd;have g:(((n+1)*(n+2):ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr h2
  have c:((n+1:ℕ):F)*((n+2:ℕ):F)=0:=by
   simpa only[Nat.cast_mul] using g
  have a:((n+1:ℕ):F)+1=((n+2:ℕ):F):=by push_cast;ring
  have b:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
  rw[a,b,mul_assoc,mul_comm ((n+2:ℕ):F),c,mul_zero]
 by_contra hne
 have d:(hasseW P Q).rootMultiplicity x % 2=1:=by omega
 exact ((u4G x (hasseW P Q) e).1 d).1 f
omit [CharP F 2] in
private lemma uxa (x:F) {P Q:F[X]}(b:P≠0)(c:Q≠0)(a:IsCoprime P Q) :
  P.rootMultiplicity x=0∨Q.rootMultiplicity x=0:=by
 by_contra h
 push Not at h
 have d:X-C x∣P:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff b];omega
 have e:X-C x∣Q:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff c];omega
 exact (irreducible_X_sub_C x).not_isUnit (a.isUnit_of_dvd' d e)
omit [CharP F 2] in
private lemma u1c (x:F) {P Q:F[X]}(b:P≠0)(c:Q≠0)(a:IsCoprime P Q) :
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
   (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=by rcases uxa x b c a with h | h;{rw[h];simp};{rw[h];simp}
lemma uAUJ (x:F) {P Q:F[X]}(a:P≠0)(c:Q≠0)(f:IsCoprime P Q)(g:hasseW P Q≠0) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-1:ℤ)≤((hasseW P Q).rootMultiplicity x:ℤ) - |b|) ∧
  (b % 2=0 → 0≤((hasseW P Q).rootMultiplicity x:ℤ) - |b|):=by
 intro b;have e:=u1c x a c f;have d:=uAc0 x (P*Q) (mul_ne_zero a c) g;rw[rootMultiplicity_mul (mul_ne_zero a c)] at d
 have h1:((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) -
   ((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) % 2 ≤
   ((hasseW P Q).rootMultiplicity x:ℤ):=d.1
 push_cast at h1
 dsimp only[b];rw[e];refine ⟨by omega,?_⟩
 intro i;have h:((P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ)) % 2=0:=by omega
 omega
lemma uAUK (x:F) {P Q:F[X]}(a:hasseW P Q≠0) :
  let ν:ℤ:=((P+Q).rootMultiplicity x:ℤ)
  ν-ν % 2≤((hasseW P Q).rootMultiplicity x:ℤ):=by
 intro ν
 have b:hasseW P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold hasseW;rw[derivative_mul,derivative_add];linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have c:(X-C x) ^ ((P+Q).rootMultiplicity x-1)∣hasseW P Q:=by
  rw[b];refine dvd_add ?_ ?_
  .exact dvd_mul_of_dvd_left (u6o x _ _ (pow_rootMultiplicity_dvd _ x)) _
  .exact dvd_mul_of_dvd_left
    ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd _ x)) _
 have e:(P+Q).rootMultiplicity x-1≤(hasseW P Q).rootMultiplicity x :=
  (le_rootMultiplicity_iff a).mpr c
 have d:=uAFo x P Q a;dsimp only[ν];omega
omit [CharP F 2] in
lemma uAFp (x:F) {J E P Q:F[X]}(e:J≠0)(a:P≠0)(r:Q≠0)(m:IsCoprime P Q)(s:hasseR J E P Q≠0) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-2:ℤ)≤ord x (hasseR J E P Q) - |b|):=by
 intro b;have g:hasseRNum J E P Q≠0:=(uw1 J E P Q e a).mp s
 have l:ord x (hasseR J E P Q) =
   ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[← map_mul,uo4 x g (mul_ne_zero e a),
   rootMultiplicity_mul (mul_ne_zero e a)]
  push_cast;ring
 have k:=u1c x a r m;let μ:=J.rootMultiplicity x;let p:=P.rootMultiplicity x;let q:=Q.rootMultiplicity x;have t:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x;have c:(X-C x) ^ p∣P:=pow_rootMultiplicity_dvd P x;have f:(X-C x) ^ q∣Q:=pow_rootMultiplicity_dvd Q x;have n:(X-C x) ^ (p+q)∣P*Q:=by rw[pow_add];exact mul_dvd_mul c f
 have h:(X-C x) ^ (p+q-1)∣hasseW P Q:=u6o x _ _ n
 have v:(X-C x) ^ (p+q-2)∣hasseT P Q:=by
  unfold hasseT;refine dvd_add ?_ ?_
  .have h1:=mul_dvd_mul (uAdv x p P c) f
   rw[← pow_add] at h1;exact (pow_dvd_pow _ (by omega)).trans h1
  .have h2:=mul_dvd_mul c (uAdv x q Q f)
   rw[← pow_add] at h2;exact (pow_dvd_pow _ (by omega)).trans h2
 have d:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul t c
 have j:(X-C x) ^ (μ+p-1)∣J.derivative*P+J*P.derivative:=by
  rw[← derivative_mul];exact u6o x _ _ d
 have i:(X-C x) ^ (μ+2*p+q-2)∣hasseRNum J E P Q:=by
  unfold hasseRNum;refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  .have h1:=mul_dvd_mul v d
   rw[← pow_add,← mul_assoc] at h1;exact (pow_dvd_pow _ (by omega)).trans h1
  .have h2:=mul_dvd_mul h j
   rw[← pow_add] at h2;exact (pow_dvd_pow _ (by omega)).trans h2
  .have h3:(X-C x) ^ ((p+q-1)+(μ+p))∣hasseW P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul h d
   have h4:(X-C x) ^ ((p+q-1)+(μ+p))∣hasseD 2 J E*hasseW P Q*J*P:=by
    have:=dvd_mul_of_dvd_right h3 (hasseD 2 J E);simpa only[mul_assoc] using this
   exact (pow_dvd_pow _ (by omega)).trans h4
 have o:=(le_rootMultiplicity_iff g).mpr i;dsimp only[b];rw[l,k];dsimp only[μ,p,q] at o;omega
lemma hRise9 (x:F) {J E P Q:F[X]}(f:J≠0)(c:P≠0)(w:Q≠0)(o:IsCoprime P Q)(y:hasseR J E P Q≠0) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((J.rootMultiplicity x:ℤ)-3≤ord x (hasseR J E P Q) - |b|):=by
 intro b;have h:hasseRNum J E P Q≠0:=(uw1 J E P Q f c).mp y
 have m:ord x (hasseR J E P Q) =
   ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[← map_mul,uo4 x h (mul_ne_zero f c),
   rootMultiplicity_mul (mul_ne_zero f c)]
  push_cast;ring
 have l:=u1c x c w o;let μ:=J.rootMultiplicity x;let p:=P.rootMultiplicity x;let q:=Q.rootMultiplicity x;have a:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x;have d:(X-C x) ^ p∣P:=pow_rootMultiplicity_dvd P x;have g:(X-C x) ^ q∣Q:=pow_rootMultiplicity_dvd Q x;have r:(X-C x) ^ (p+q)∣P*Q:=by rw[pow_add];exact mul_dvd_mul d g
 have i:(X-C x) ^ (p+q-1)∣hasseW P Q:=u6o x _ _ r
 have z:(X-C x) ^ (p+q-2)∣hasseT P Q:=by
  unfold hasseT;refine dvd_add ?_ ?_
  .have h1:=mul_dvd_mul (uAdv x p P d) g
   rw[← pow_add] at h1;exact (pow_dvd_pow _ (by omega)).trans h1
  .have h2:=mul_dvd_mul d (uAdv x q Q g)
   rw[← pow_add] at h2;exact (pow_dvd_pow _ (by omega)).trans h2
 have e:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul a d
 have k:(X-C x) ^ (μ+p-1)∣J.derivative*P+J*P.derivative:=by
  rw[← derivative_mul];exact u6o x _ _ e
 have s:(X-C x) ^ (μ-1)∣hasseD 1 J E:=by
  unfold hasseD;rw[hasseDeriv_one]
  exact dvd_add (dvd_mul_of_dvd_right (u6o x _ _ a) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans a) _)
 have t:(X-C x) ^ (μ-2)∣hasseD 2 J E:=by
  unfold hasseD
  exact dvd_add (dvd_mul_of_dvd_right (uAdv x _ _ a) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans a) _)
 have j:(X-C x) ^ (2*μ+2*p+q-3)∣hasseRNum J E P Q:=by
  unfold hasseRNum;refine dvd_add ?_ ?_
  .have h1:=mul_dvd_mul z e
   rw[← pow_add,← mul_assoc] at h1;have h2:=mul_dvd_mul i k;rw[← pow_add] at h2
   have n:(X-C x) ^ (μ+2*p+q-2)∣
      hasseT P Q*J*P+hasseW P Q*(J.derivative*P+J*P.derivative):=
    dvd_add ((pow_dvd_pow _ (by omega)).trans h1) ((pow_dvd_pow _ (by omega)).trans h2)
   have hd:=mul_dvd_mul s n;rw[←pow_add] at hd;exact (pow_dvd_pow _ (by omega)).trans hd
  .have hd:=mul_dvd_mul t (mul_dvd_mul i e)
   rw[←pow_add,←pow_add] at hd;rw[mul_assoc (hasseD 2 J E*hasseW P Q),mul_assoc];exact (pow_dvd_pow _ (by omega)).trans hd
 have v:=(le_rootMultiplicity_iff h).mpr j;dsimp only[b];rw[m,l];dsimp only[μ,p,q] at v;omega
lemma u0Q (x:F) {J E P Q:F[X]}(f:J≠0)(a:P≠0)(n:Q≠0)(j:IsCoprime P Q)(Rn:hasseR J E P Q≠0)(h4:4∣((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-1:ℤ)≤ord x (hasseR J E P Q) - |b|) ∧
  (J.rootMultiplicity x=0 → 0≤ord x (hasseR J E P Q) - |b|):=by
 intro b;have d:hasseRNum J E P Q≠0:=(uw1 J E P Q f a).mp Rn
 have i:ord x (hasseR J E P Q) =
   ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[← map_mul,uo4 x d (mul_ne_zero f a),
   rootMultiplicity_mul (mul_ne_zero f a)]
  push_cast;ring
 have h:=u1c x a n j;let μ:=J.rootMultiplicity x;let p:=P.rootMultiplicity x;let q:=Q.rootMultiplicity x
 have l:4∣p∧4∣q:=by
  rcases uxa x a n j with hp0 | hq0
  .refine ⟨by dsimp only[p];rw[hp0];exact dvd_zero 4,?_⟩
   dsimp only[p,q] at hp0 ⊢;omega
  .refine ⟨?_,by dsimp only[q];rw[hq0];exact dvd_zero 4⟩
   dsimp only[p,q] at hq0 ⊢;omega
 obtain ⟨kp,hkp⟩:=l.1;obtain ⟨kq,hkq⟩:=l.2;obtain ⟨U,hPU⟩:(X-C x) ^ p∣P:=pow_rootMultiplicity_dvd P x;obtain ⟨V,hQV⟩:(X-C x) ^ q∣Q:=pow_rootMultiplicity_dvd Q x
 have e:(X-C x) ^ p∣P.derivative:=by
  rw[hPU,hkp,uvl];exact dvd_mul_right _ _
 have ae:(X-C x) ^ q∣Q.derivative:=by
  rw[hQV,hkq,uvl];exact dvd_mul_right _ _
 have ad:(X-C x) ^ p∣hasseDeriv 2 P:=by
  rw[hPU,hkp,uyw];exact dvd_mul_right _ _
 have af:(X-C x) ^ q∣hasseDeriv 2 Q:=by
  rw[hQV,hkq,uyw];exact dvd_mul_right _ _
 have hP:(X-C x) ^ p∣P:=⟨U,hPU⟩;have hQ:(X-C x) ^ q∣Q:=⟨V,hQV⟩
 have c:(X-C x) ^ (p+q)∣hasseW P Q:=by
  unfold hasseW;rw[derivative_mul,pow_add]
  exact dvd_add (mul_dvd_mul e hQ) (mul_dvd_mul hP ae)
 have o:(X-C x) ^ (p+q)∣hasseT P Q:=by
  unfold hasseT;rw[pow_add]
  exact dvd_add (mul_dvd_mul ad hQ) (mul_dvd_mul hP af)
 have g:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x;have m:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul g hP
 have v:(X-C x) ^ (μ-1+p)∣J.derivative*P:=by
  rw[pow_add];exact mul_dvd_mul (u6o x μ J g) hP
 have w:(X-C x) ^ (μ+p)∣J*P.derivative:=by
  rw[pow_add];exact mul_dvd_mul g e
 have r:(X-C x) ^ (μ-1+2*p+q)∣hasseRNum J E P Q:=by
  unfold hasseRNum;refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  .have h1:=mul_dvd_mul o m
   rw[← pow_add,← mul_assoc] at h1;exact (pow_dvd_pow _ (by omega)).trans h1
  .have h2:=mul_dvd_mul c (dvd_add v ((pow_dvd_pow _ (by omega)).trans w))
   rw[← pow_add] at h2;exact (pow_dvd_pow _ (by omega)).trans h2
  .have h3:(X-C x) ^ ((p+q)+(μ+p))∣hasseW P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul c m
   have ac:(X-C x) ^ ((p+q)+(μ+p))∣hasseD 2 J E*hasseW P Q*J*P:=by
    have:=dvd_mul_of_dvd_right h3 (hasseD 2 J E);simpa only[mul_assoc] using this
   exact (pow_dvd_pow _ (by omega)).trans ac
 have s:=(le_rootMultiplicity_iff d).mpr r;dsimp only[b];refine ⟨?_,?_⟩
 .rw[i,h];dsimp only[μ,p,q] at s;omega
 .intro z
  have t:(X-C x) ^ (2*p+q)∣hasseRNum J E P Q:=by
   unfold hasseRNum;refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   .have h1:=mul_dvd_mul o hP
    rw[← pow_add] at h1
    have aa:(X-C x) ^ (p+q+p)∣hasseT P Q*J*P:=by
     rw[mul_right_comm];exact dvd_mul_of_dvd_left h1 J
    exact (pow_dvd_pow _ (by omega)).trans aa
   .have h2:(X-C x) ^ p∣J.derivative*P+J*P.derivative :=
     dvd_add (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_right e _)
    have k:=mul_dvd_mul c h2;rw[← pow_add] at k;exact (pow_dvd_pow _ (by omega)).trans k
   .have h3:(X-C x) ^ (p+q+p)∣hasseD 2 J E*hasseW P Q*J*P:=by
     have:=mul_dvd_mul c hP;rw[← pow_add] at this;have ab:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left this J) (hasseD 2 J E);simpa only[mul_assoc,mul_left_comm,mul_comm] using ab
    exact (pow_dvd_pow _ (by omega)).trans h3
  have y:=(le_rootMultiplicity_iff d).mpr t;rw[i,h];dsimp only[μ,p,q] at y z ⊢;omega
lemma uAFq (x:F) {J E P Q:F[X]}(f:J≠0)(c:P≠0)(r:Q≠0)(l:IsCoprime P Q)(Rn:hasseR J E P Q≠0)(n:J.rootMultiplicity x=1)(ag:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))(af:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=1) :
  0≤ord x (hasseR J E P Q) -
   |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have g:hasseRNum J E P Q≠0:=(uw1 J E P Q f c).mp Rn
 have hq0:Q.rootMultiplicity x=0:=by
  rcases uxa x c r l with hp0 | hq0
  .omega
  .exact hq0
 have ah:P.rootMultiplicity x % 4=1:=by omega
 let k:=P.rootMultiplicity x/4;have i:P.rootMultiplicity x=4*k+1:=by omega
 set π:F[X]:=X-C x
 have j:π.derivative=1:=derivative_X_sub_C x
 have v:∀ u:F[X],(π ^ (4*k)*u).derivative=π ^ (4*k)*u.derivative :=
  uvl x k
 have w:∀ u:F[X],hasseDeriv 2 (π ^ (4*k)*u)=π ^ (4*k)*hasseDeriv 2 u :=
  uyw x k
 have h:∀ u:F[X],hasseDeriv 2 (π*u)=u.derivative+π*hasseDeriv 2 u :=
  uAFn x
 obtain ⟨J₀,hJ_eq⟩:π∣J:=by
  have:=pow_rootMultiplicity_dvd J x;rwa[n,pow_one] at this
 obtain ⟨P₀,hP_eq⟩:π ^ (4*k+1)∣P:=by
  have:=pow_rootMultiplicity_dvd P x;rwa[i] at this
 have a:P=π ^ (4*k)*(π*P₀):=by rw[hP_eq];ring
 have m:J.derivative=J₀+π*J₀.derivative:=by
  rw[hJ_eq,derivative_mul,j,one_mul]
 have ad:hasseDeriv 2 J=J₀.derivative+π*hasseDeriv 2 J₀:=by
  rw[hJ_eq,h]
 have o:P.derivative=π ^ (4*k)*(P₀+π*P₀.derivative):=by
  rw[a,v,derivative_mul,j,one_mul]
 have ae:hasseDeriv 2 P=π ^ (4*k)*(P₀.derivative+π*hasseDeriv 2 P₀):=by
  rw[a,w,h]
 have ab:hasseD 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold hasseD;rw[hasseDeriv_one,m,hJ_eq];ring
 have ac:hasseD 2 J E=E*J₀.derivative+π*(E*hasseDeriv 2 J₀+J₀*hasseDeriv 2 E):=by
  unfold hasseD;rw[ad,hJ_eq];ring
 have hW:hasseW P Q=π ^ (4*k)*(P₀*Q+π*(P₀.derivative*Q+P₀*Q.derivative)):=by
  unfold hasseW;rw[derivative_mul,o,a];ring
 have hT:hasseT P Q=π ^ (4*k)*(P₀.derivative*Q+π*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q)):=by
  unfold hasseT;rw[ae,a];ring
 have t:J.derivative*P+J*P.derivative =
   π ^ (4*k+2)*(J₀.derivative*P₀+J₀*P₀.derivative):=by
  rw[m,o,hJ_eq,a];linear_combination CharTwo.two_eq_zero (R:=F[X])*(π ^ (4*k+1)*J₀*P₀)
 have hJP:J*P=π ^ (4*k+2)*(J₀*P₀):=by
  rw[hJ_eq,a];ring
 let p:=E*J₀.derivative+J₀*E.derivative;let q:=E*hasseDeriv 2 J₀+J₀*hasseDeriv 2 E;let b:=P₀.derivative*Q+P₀*Q.derivative;let e:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q;let d:=J₀.derivative*P₀+J₀*P₀.derivative
 have s:hasseRNum J E P Q =
   π ^ (8*k+3)*(
    (E*J₀)*(e*(J₀*P₀)+b*d) +
    p*((P₀.derivative*Q+π*e)*(J₀*P₀)+(P₀*Q+π*b)*d) +
    (E*J₀.derivative)*(b*(J₀*P₀)) +
    q*((P₀*Q+π*b)*(J₀*P₀))):=by
  unfold hasseRNum
  rw[mul_assoc (hasseT P Q) J P,mul_assoc (hasseD 2 J E*hasseW P Q) J P,
   ab,ac,hW,hT,t,hJP]
  dsimp only[p,q,b,e,d]
  linear_combination
   CharTwo.two_eq_zero (R:=F[X]) *
    (π ^ (8*k+2)*(E*J₀ ^ 2*P₀*P₀.derivative*Q +
     E*J₀*J₀.derivative*P₀ ^ 2*Q))
 have z:π ^ (8*k+3)∣hasseRNum J E P Q:=⟨_,s⟩
 have ai:8*k+3≤(hasseRNum J E P Q).rootMultiplicity x :=
  (le_rootMultiplicity_iff g).mpr z
 have aa:ord x (hasseR J E P Q) =
   ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[← map_mul,uo4 x g (mul_ne_zero f c),
   rootMultiplicity_mul (mul_ne_zero f c)]
  push_cast;ring
 have y:=u1c x c r l;rw[aa,y,n,hq0,i];omega
lemma uAzl (x:F) {J E P Q:F[X]}(Jn:J≠0)(En:E≠0)(t:P≠0)(Qn:Q≠0)(ak:IsCoprime P Q)(al:J.rootMultiplicity x=1)(an:E.rootMultiplicity x=0)(am:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))(aj:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=2 ∨
       ((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=3) :
  hasseR J E P Q≠0:=by
 rw[uw1 J E P Q Jn t]
 have hq0:Q.rootMultiplicity x=0:=by
  rcases uxa x t Qn ak with hp0 | hq0
  .omega
  .exact hq0
 set π:F[X]:=X-C x
 have ad:π≠0:=X_sub_C_ne_zero x;have n:π.derivative=1:=derivative_X_sub_C x;have aa:π.eval x=0:=by simp[π]
 obtain ⟨J₀,hJ_eq,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x;rw[al,pow_one] at hJ_eq;have af:J₀.eval x≠0:=fun h=>hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have ah:E.eval x≠0:=fun h=>by
  have:1≤E.rootMultiplicity x :=
   (le_rootMultiplicity_iff En).mpr (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have ai:Q.eval x≠0:=fun h=>by
  have:1≤Q.rootMultiplicity x :=
   (le_rootMultiplicity_iff Qn).mpr (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain ⟨P₀,hP_eq,hP₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P t x;have ag:P₀.eval x≠0:=fun h=>hP₀_ndvd (dvd_iff_isRoot.mpr h)
 have z:(E*J₀ ^ 2*P₀ ^ 2*Q).eval x≠0:=by
  simp only[eval_mul,eval_pow]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ah (pow_ne_zero 2 af))
   (pow_ne_zero 2 ag)) ai
 have q:J.derivative=J₀+π*J₀.derivative:=by
  rw[hJ_eq,derivative_mul,n,one_mul]
 have ae:hasseD 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold hasseD;rw[hasseDeriv_one,q,hJ_eq];ring
 let k:=P.rootMultiplicity x/4
 have ab:∀ u:F[X],(π ^ (4*k)*u).derivative=π ^ (4*k)*u.derivative :=
  uvl x k
 have ac:∀ u:F[X],hasseDeriv 2 (π ^ (4*k)*u)=π ^ (4*k)*hasseDeriv 2 u :=
  uyw x k
 rcases aj with hmod2 | hmod3
 .have m:P.rootMultiplicity x=4*k+2:=by omega
  rw[m] at hP_eq;have a:P=π ^ (4*k)*(π ^ 2*P₀):=by rw[hP_eq];ring
  have i:P.derivative=π ^ (4*k+2)*P₀.derivative:=by
   rw[a,ab,derivative_mul,derivative_pow,n,mul_one,map_natCast];have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2;rw[h2,zero_mul,zero_mul,zero_add];ring
  have s:hasseDeriv 2 P=π ^ (4*k)*(P₀+π ^ 2*hasseDeriv 2 P₀):=by
   rw[a,ac,uAUH]
  have y:hasseW P Q=π ^ (4*k+2)*(P₀.derivative*Q+P₀*Q.derivative):=by
   unfold hasseW;rw[derivative_mul,i,a];ring
  have w:hasseT P Q=π ^ (4*k)*(P₀*Q+π ^ 2*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q)):=by
   unfold hasseT;rw[s,a];ring
  have r:J*P=π ^ (4*k+3)*(J₀*P₀):=by rw[hJ_eq,a];ring
  have l:J.derivative*P+J*P.derivative =
    π ^ (4*k+2)*(J₀*P₀+π*(J₀.derivative*P₀+J₀*P₀.derivative)):=by
   rw[q,i,hJ_eq,a];ring
  let b:=E*J₀.derivative+J₀*E.derivative;let d:=P₀.derivative*Q+P₀*Q.derivative;let c:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q;let g:=J₀.derivative*P₀+J₀*P₀.derivative
  let f :=
   (E*J₀)*(π*c*(J₀*P₀)) +
   b*((P₀*Q+π ^ 2*c)*(J₀*P₀)) +
   (E*J₀+π*b)*(d*(J₀*P₀+π*g)) +
   π*(hasseD 2 J E*d*(J₀*P₀))
  have v:hasseRNum J E P Q=π ^ (8*k+3)*(E*J₀ ^ 2*P₀ ^ 2*Q+π*f):=by
   unfold hasseRNum;rw[ae,w,y,l,mul_assoc (π ^ (4*k)*_),mul_assoc (hasseD 2 J E*_),r];dsimp only[f,b,d,c,g];ring
  intro e;rw[v] at e;have o:=(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ ad);have j:=congrArg (Polynomial.eval x) o;rw[eval_add,eval_mul (p:=π),aa,zero_mul,add_zero,eval_zero] at j;exact z j
 .have m:P.rootMultiplicity x=4*k+3:=by omega
  rw[m] at hP_eq;have a:P=π ^ (4*k)*(π ^ 3*P₀):=by rw[hP_eq];ring
  have i:P.derivative=π ^ (4*k+2)*(P₀+π*P₀.derivative):=by
   rw[a,ab,derivative_mul,derivative_pow,n,mul_one,map_natCast]
   have h3:((3:ℕ):F[X])=1:=by
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero
    push_cast;linear_combination h2
   rw[h3,one_mul];ring
  have s:hasseDeriv 2 P=π ^ (4*k+1)*(P₀+π*P₀.derivative+π ^ 2*hasseDeriv 2 P₀):=by
   rw[a,ac,uAhC];ring
  have y:hasseW P Q=π ^ (4*k+2)*(P₀*Q+π*(P₀.derivative*Q+P₀*Q.derivative)):=by
   unfold hasseW;rw[derivative_mul,i,a];ring
  have w:hasseT P Q=π ^ (4*k+1) *
    (P₀*Q+π*(P₀.derivative*Q+π*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q))):=by
   unfold hasseT;rw[s,a];ring
  have r:J*P=π ^ (4*k+4)*(J₀*P₀):=by rw[hJ_eq,a];ring
  have l:J.derivative*P+J*P.derivative =
    π ^ (4*k+4)*(J₀.derivative*P₀+J₀*P₀.derivative):=by
   rw[q,i,hJ_eq,a];linear_combination CharTwo.two_eq_zero (R:=F[X])*(π ^ (4*k+3)*J₀*P₀)
  let b:=E*J₀.derivative+J₀*E.derivative;let d:=P₀.derivative*Q+P₀*Q.derivative;let c:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q;let g:=J₀.derivative*P₀+J₀*P₀.derivative
  let f :=
   (E*J₀)*((P₀.derivative*Q+π*c)*(J₀*P₀)) +
   b*((P₀*Q+π*(P₀.derivative*Q+π*c))*(J₀*P₀)) +
   (E*J₀+π*b)*((P₀*Q+π*d)*g) +
   hasseD 2 J E*(P₀*Q+π*d)*(J₀*P₀)
  have v:hasseRNum J E P Q=π ^ (8*k+5)*(E*J₀ ^ 2*P₀ ^ 2*Q+π*f):=by
   unfold hasseRNum;rw[ae,w,y,l,mul_assoc (π ^ (4*k+1)*_),mul_assoc (hasseD 2 J E*_),r];dsimp only[f,b,d,c,g];ring
  intro e;rw[v] at e;have o:=(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ ad);have j:=congrArg (Polynomial.eval x) o;rw[eval_add,eval_mul (p:=π),aa,zero_mul,add_zero,eval_zero] at j;exact z j
lemma u2H (x:F) {J E P Q:F[X]}(h:J≠0)(d:P≠0)(t:Q≠0)(p:IsCoprime P Q)(v:hasseR J E P Q≠0)(y:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0) :
  let ν:=(P+Q).rootMultiplicity x
  (1≤ν → (ν:ℤ)-2≤ord x (hasseR J E P Q)) ∧
  (4≤ν → 3≤ord x (hasseR J E P Q)):=by
 intro ν;have e:hasseRNum J E P Q≠0:=(uw1 J E P Q h d).mp v
 have n:P.rootMultiplicity x=0∧Q.rootMultiplicity x=0:=by
  rcases uxa x d t p with hp0 | hq0<;>exact ⟨by omega,by omega⟩
 have k:ord x (hasseR J E P Q) =
   ((hasseRNum J E P Q).rootMultiplicity x:ℤ)-(J.rootMultiplicity x:ℤ):=by
  unfold hasseR
  rw[← map_mul,uo4 x e (mul_ne_zero h d),
   rootMultiplicity_mul (mul_ne_zero h d),n.1]
  push_cast;ring
 have j:hasseW P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold hasseW;rw[derivative_mul,derivative_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have i:hasseT P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
  unfold hasseT;rw[map_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
 let μ:=J.rootMultiplicity x;have a:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x;have l:(X-C x) ^ (μ-1)∣J.derivative:=u6o x μ J a;have c:(X-C x) ^ ν∣P+Q:=pow_rootMultiplicity_dvd (P+Q) x;constructor
 .intro w
  have hW:(X-C x) ^ (ν-1)∣hasseW P Q:=by
   rw[j]
   exact dvd_add
    (dvd_mul_of_dvd_left (u6o x ν (P+Q) c) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans c) _)
  have hT:(X-C x) ^ (ν-2)∣hasseT P Q:=by
   rw[i]
   exact dvd_add
    (dvd_mul_of_dvd_left (uAdv x ν (P+Q) c) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 2)).trans c) _)
  have f:(X-C x) ^ (μ+ν-2)∣hasseRNum J E P Q:=by
   unfold hasseRNum;refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   .have h1:=dvd_mul_of_dvd_left (mul_dvd_mul hT a) P
    rw[← pow_add] at h1;exact (pow_dvd_pow _ (by omega)).trans h1
   .have h2:(X-C x) ^ (μ-1)∣J.derivative*P+J*P.derivative :=
     dvd_add (dvd_mul_of_dvd_left l _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans a) _)
    have b:=mul_dvd_mul hW h2;rw[← pow_add] at b;exact (pow_dvd_pow _ (by omega)).trans b
   .have h3:(X-C x) ^ ((ν-1)+μ)∣hasseW P Q*J:=by
     rw[pow_add];exact mul_dvd_mul hW a
    have h4:(X-C x) ^ ((ν-1)+μ)∣hasseD 2 J E*hasseW P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (hasseD 2 J E)) P;simpa only[mul_assoc] using this
    exact (pow_dvd_pow _ (by omega)).trans h4
  have g:=(le_rootMultiplicity_iff e).mpr f;rw[k];dsimp only[μ,ν] at g ⊢;omega
 .intro o
  obtain ⟨U,hU⟩:(X-C x) ^ 4∣P+Q:=(pow_dvd_pow _ o).trans c
  have q:(X-C x) ^ 4∣(P+Q).derivative:=by
   rw[hU,show (4:ℕ)=4*1 by decide,uvl]
   exact dvd_mul_right _ _
  have r:(X-C x) ^ 4∣hasseDeriv 2 (P+Q):=by
   rw[hU,show (4:ℕ)=4*1 by decide,uyw]
   exact dvd_mul_right _ _
  have m:(X-C x) ^ 4∣hasseW P Q:=by
   rw[j];exact dvd_add (dvd_mul_of_dvd_left q _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have s:(X-C x) ^ 4∣hasseT P Q:=by
   rw[i];exact dvd_add (dvd_mul_of_dvd_left r _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have f:(X-C x) ^ (μ+3)∣hasseRNum J E P Q:=by
   unfold hasseRNum;refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   .have h1:=dvd_mul_of_dvd_left (mul_dvd_mul s a) P
    rw[← pow_add] at h1;exact (pow_dvd_pow _ (by omega)).trans h1
   .have h2:(X-C x) ^ (μ-1)∣J.derivative*P+J*P.derivative :=
     dvd_add (dvd_mul_of_dvd_left l _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans a) _)
    have b:=mul_dvd_mul m h2;rw[← pow_add] at b;exact (pow_dvd_pow _ (by omega)).trans b
   .have h3:(X-C x) ^ (4+μ)∣hasseW P Q*J:=by
     rw[pow_add];exact mul_dvd_mul m a
    have h4:(X-C x) ^ (4+μ)∣hasseD 2 J E*hasseW P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (hasseD 2 J E)) P;simpa only[mul_assoc] using this
    exact (pow_dvd_pow _ (by omega)).trans h4
  have g:=(le_rootMultiplicity_iff e).mpr f;rw[k];dsimp only[μ] at g ⊢;omega
lemma uAzn (x:F) {J E P Q:F[X]}(i:J≠0)(En:E≠0)(c:P≠0)(Qn:Q≠0)(w:IsCoprime P Q)(d:hasseW P Q≠0)(Rz:hasseR J E P Q=0)(z:J.rootMultiplicity x=1)(ah:E.rootMultiplicity x=0)(ai:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0) :
  let ν:=(P+Q).rootMultiplicity x
  (1≤ν → 2≤((hasseW P Q).rootMultiplicity x:ℤ)) ∧
  (4≤ν → 6≤((hasseW P Q).rootMultiplicity x:ℤ)):=by
 intro ν
 have l:hasseRNum J E P Q=0:=by
  by_contra hne
  exact (uw1 J E P Q i c).mpr hne Rz
 have ag:P.rootMultiplicity x=0∧Q.rootMultiplicity x=0:=by
  rcases uxa x c Qn w with hp0 | hq0<;>exact ⟨by omega,by omega⟩
 set π:F[X]:=X-C x
 have r:π≠0:=X_sub_C_ne_zero x;have s:π.derivative=1:=derivative_X_sub_C x;have n:π.eval x=0:=by simp[π]
 obtain ⟨J₀,hJ_eq,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J i x;rw[z,pow_one] at hJ_eq;have j:J₀.eval x≠0:=fun h=>hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have o:E.eval x≠0:=fun h=>by
  have:1≤E.rootMultiplicity x :=
   (le_rootMultiplicity_iff En).mpr (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have q:P.eval x≠0:=fun h=>by
  have:1≤P.rootMultiplicity x :=
   (le_rootMultiplicity_iff c).mpr (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have g:J.derivative=J₀+π*J₀.derivative:=by
  rw[hJ_eq,derivative_mul,s,one_mul]
 have y:hasseD 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold hasseD;rw[hasseDeriv_one,g,hJ_eq];ring
 let b:=E*J₀.derivative+J₀*E.derivative
 have f:∀ m:ℕ,π ^ m∣hasseT P Q → π ^ m∣hasseW P Q → π ^ (m+1)∣hasseW P Q:=by
  intro m hTm hWm;obtain ⟨W₀,hW_eq⟩:=hWm;obtain ⟨T₀,hT_eq⟩:=hTm
  have e:hasseRNum J E P Q =
    π ^ m*(E*J₀ ^ 2*P*W₀ +
     π*((E*J₀+π*b)*(T₀*J₀*P+W₀*(J₀.derivative*P+J₀*P.derivative)) +
      b*(W₀*J₀*P)+hasseD 2 J E*W₀*J₀*P)):=by
   unfold hasseRNum;rw[y,hW_eq,hT_eq,g]
   conv_lhs =>
    arg 1;arg 2;arg 1;arg 1;arg 2
    rw[hJ_eq]
   conv_lhs =>
    arg 1;arg 2;arg 2;arg 2;arg 2;arg 1
    rw[hJ_eq]
   conv_lhs =>
    arg 2;arg 1;arg 2
    rw[hJ_eq]
   dsimp only[b];ring
  rw[l] at e;have t:=(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero m r);have a:=congrArg (Polynomial.eval x) t;rw[eval_add,eval_mul (p:=π),n,zero_mul,add_zero,eval_zero] at a
  have k:W₀.eval x=0:=by
   rw[eval_mul] at a;rcases mul_eq_zero.mp a with h1 | h2
   .exfalso
    simp only[eval_mul,eval_pow] at h1;exact mul_ne_zero (mul_ne_zero o (pow_ne_zero 2 j)) q h1
   .exact h2
  obtain ⟨W₁,hW₁⟩:=dvd_iff_isRoot.mpr k;refine ⟨W₁,?_⟩;rw[hW_eq,hW₁];ring
 have af:=uAFo x P Q d;constructor
 .intro _
  have h1:π ^ 1∣hasseW P Q:=f 0 (by simp) (by simp)
  have ae:1≤(hasseW P Q).rootMultiplicity x:=(le_rootMultiplicity_iff d).mpr h1;omega
 .intro v
  have hS:π ^ 4∣P+Q:=(pow_dvd_pow _ v).trans (pow_rootMultiplicity_dvd (P+Q) x);obtain ⟨U,hU⟩:=hS
  have aa:π ^ 4∣(P+Q).derivative:=by
   rw[hU,show (4:ℕ)=4*1 by decide,uvl]
   exact dvd_mul_right _ _
  have ab:π ^ 4∣hasseDeriv 2 (P+Q):=by
   rw[hU,show (4:ℕ)=4*1 by decide,uyw]
   exact dvd_mul_right _ _
  have ad:π ^ 4∣hasseW P Q:=by
   have hW_eq:hasseW P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
    unfold hasseW;rw[derivative_mul,derivative_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
   rw[hW_eq];exact dvd_add (dvd_mul_of_dvd_left aa _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have ac:π ^ 4∣hasseT P Q:=by
   have hT_eq:hasseT P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
    unfold hasseT;rw[map_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
   rw[hT_eq];exact dvd_add (dvd_mul_of_dvd_left ab _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have h5:π ^ 5∣hasseW P Q:=f 4 ac ad;have ae:5≤(hasseW P Q).rootMultiplicity x:=(le_rootMultiplicity_iff d).mpr h5;omega
omit [CharP F 2] in
lemma uDcx (J E P Q:F[X])(b:J≠0)(c:P≠0)(m:hasseR J E P Q≠0) :
  spatialDegree (hasseR J E P Q) ≤
   max ((hasseD 1 J E).natDegree:ℤ) ((hasseD 2 J E).natDegree:ℤ) +
    (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
 have h:hasseRNum J E P Q≠0:=(uw1 J E P Q b c).mp m
 have l:spatialDegree (hasseR J E P Q) =
   ((hasseRNum J E P Q).natDegree:ℤ)-((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  unfold hasseR
  rw[← map_mul,ufz (ι_ne_zero h) (ι_ne_zero (mul_ne_zero b c)),
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul b c]
  push_cast;ring
 rw[l];let a:=max (hasseD 1 J E).natDegree (hasseD 2 J E).natDegree
 have i:(hasseT P Q).natDegree≤P.natDegree+Q.natDegree:=by
  unfold hasseT;refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  .exact natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_hasseDeriv_le 2 P) _)
  .exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_hasseDeriv_le 2 Q) _)
 have j:(hasseW P Q).natDegree≤P.natDegree+Q.natDegree:=by
  unfold hasseW;exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have g:(J*P).natDegree≤J.natDegree+P.natDegree:=natDegree_mul_le
 have d:(J.derivative*P+J*P.derivative).natDegree≤J.natDegree+P.natDegree:=by
  rw[← derivative_mul];exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have f:(hasseRNum J E P Q).natDegree≤a+(P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
  unfold hasseRNum;refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  .refine natDegree_mul_le.trans ?_
   have h1:(hasseD 1 J E).natDegree≤a:=le_max_left _ _
   have h2:(hasseT P Q*J*P+hasseW P Q*(J.derivative*P+J*P.derivative)).natDegree ≤
     (P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    .rw[mul_assoc]
     exact natDegree_mul_le.trans (Nat.add_le_add i g)
    .exact natDegree_mul_le.trans (Nat.add_le_add j d)
   omega
  .have h1:(hasseD 2 J E).natDegree≤a:=le_max_right _ _
   have h2:(hasseD 2 J E*hasseW P Q*J*P).natDegree ≤
     (hasseD 2 J E).natDegree+(hasseW P Q).natDegree+(J*P).natDegree:=by
    rw[mul_assoc (hasseD 2 J E*hasseW P Q)];exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
   omega
 have k:((hasseRNum J E P Q).natDegree:ℤ) ≤
   (a:ℤ)+((P.natDegree:ℤ)+(Q.natDegree:ℤ))+((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  exact_mod_cast f
 have e:(a:ℤ)=max ((hasseD 1 J E).natDegree:ℤ) ((hasseD 2 J E).natDegree:ℤ):=by
  dsimp only[a];push_cast;rfl
 linarith only[k,e]
omit [CharP F 2] in
lemma uCNW [IsAlgClosed F](J E P Q:F[X])(i:J≠0)(a:P≠0)(j:Q≠0)(h:IsCoprime P Q)(k:hasseR J E P Q≠0)(S:Finset F)(e:terminalSupport (hasseR J E P Q) ⊆ S)(c:P.roots.toFinset ⊆ S)(d:Q.roots.toFinset ⊆ S) :
  (∑ x∈S,(ord x (hasseR J E P Q) -
    |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|)) ≤
   max ((hasseD 1 J E).natDegree:ℤ) ((hasseD 2 J E).natDegree:ℤ):=by
 rw[Finset.sum_sub_distrib,ucW _ S e]
 have b :
   (∑ x∈S,|(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|) =
    (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
  have f:∀ x∈S,
    |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
     (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ) :=
   fun x _=>u1c x a j h
  rw[Finset.sum_congr rfl f,Finset.sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,
   ujo P S c,ujo Q S d]
 rw[b];have g:=uDcx J E P Q i a k;linarith only[g]
lemma utr [PerfectRing F 2](a:FractionRing F[X])(t:a≠0) :
  let P:=(ratModel a).num;let Q:=(ratModel a).denom
  P≠0∧Q≠0∧IsCoprime P Q ∧
  (∀ x:F,ord x a=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) ∧
  (rationalDerivative a≠0 →
   hasseW P Q≠0 ∧
   ∀ x:F,ord x (rationalDerivative a/a) =
    ((hasseW P Q).rootMultiplicity x:ℤ) - |ord x a|) ∧
  (rationalDerivative a=0 → ∀ x:F,ord x a % 2=0) ∧
  (a+1≠0 → ∀ x:F,ord x a=0 →
   ord x (a+1)=((P+Q).rootMultiplicity x:ℤ)):=by
 intro P Q;have m:ratModel a≠0:=(_root_.map_ne_zero ratModel).mpr t;have c:P≠0:=RatFunc.num_ne_zero m;have b:Q≠0:=(ratModel a).denom_ne_zero;have g:IsCoprime P Q:=(ratModel a).isCoprime_num_denom
 have e:a=algebraMap F[X] (FractionRing F[X]) P /
   algebraMap F[X] (FractionRing F[X]) Q:=by
  apply ratModel.injective;rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes];exact (ratModel a).num_div_denom.symm
 have f:∀ x:F,ord x a=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) :=
  fun _=>rfl
 refine ⟨c,b,g,f,?_,?_,?_⟩
 .intro r
  have d:rationalDerivative a =
    algebraMap F[X] (FractionRing F[X]) (hasseW P Q) /
     (algebraMap F[X] (FractionRing F[X]) Q) ^ 2:=by
   rw[e,uv8 P Q (ι_ne_zero b)]
   rfl
  have j:hasseW P Q≠0:=by
   intro h;apply r;rw[d,h,map_zero,zero_div]
  refine ⟨j,fun x=>?_⟩
  have k:rationalDerivative a/a =
    algebraMap F[X] (FractionRing F[X]) (hasseW P Q) /
     algebraMap F[X] (FractionRing F[X]) (P*Q):=by
   rw[d,e,map_mul];field_simp[ι_ne_zero c,ι_ne_zero b]
  rw[k,uo4 x j (mul_ne_zero c b),
   rootMultiplicity_mul (mul_ne_zero c b),f x,u1c x c b g]
  push_cast;ring
 .intro p x
  have d:rationalDerivative a =
    algebraMap F[X] (FractionRing F[X]) (hasseW P Q) /
     (algebraMap F[X] (FractionRing F[X]) Q) ^ 2:=by
   rw[e,uv8 P Q (ι_ne_zero b)]
   rfl
  have q:(P*Q).derivative=0:=by
   rw[p] at d
   have h0:algebraMap F[X] (FractionRing F[X]) (hasseW P Q)=0 :=
    (div_eq_zero_iff.mp d.symm).resolve_right (pow_ne_zero 2 (ι_ne_zero b))
   have o:hasseW P Q=0 :=
    (IsFractionRing.injective F[X] (FractionRing F[X])) (by rw[h0,map_zero])
   exact o
  by_contra hodd
  have n:(P*Q).rootMultiplicity x % 2=1:=by
   rw[rootMultiplicity_mul (mul_ne_zero c b)];rw[f x] at hodd;omega
  exact ((u4G x (P*Q) (mul_ne_zero c b)).1 n).1 q
 .intro s x h0
  have i:a+1 =
    algebraMap F[X] (FractionRing F[X]) (P+Q) /
     algebraMap F[X] (FractionRing F[X]) Q:=by
   rw[e,map_add];field_simp[ι_ne_zero b]
  have l:P+Q≠0:=by
   intro h;apply s;rw[i,h,map_zero,zero_div]
  have hq0:Q.rootMultiplicity x=0:=by
   rcases uxa x c b g with hp0 | hq0
   .rw[f x] at h0;omega
   .exact hq0
  rw[i,uo4 x l b,hq0,Nat.cast_zero,sub_zero]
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
lemma uBFh (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(o:A.secondG B=J ^ (2 ^ j))(b:B.den=e ^ (2 ^ j))(i:ℕ) :
  4*(2 ^ j*(hasseD i J e).natDegree) ≤
   8*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let a:=alphaY (C A.eta) B.num B.den;let source:=(C A.gamma) ^ 4*a;have f:a≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have t:source.natDegree=a.natDegree:=by
  unfold source;rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) f,natDegree_pow,natDegree_C];omega
 have d:(2:ℕ) ^ (j+2)=2 ^ j*4:=by rw[pow_add];rfl
 have m:J ^ (2 ^ (j+2))=Ndom*e ^ (2 ^ (j+2))+source:=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator;rw[o,b,← pow_mul,← pow_mul,← d] at loc;linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have l:∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2 ^ r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl;rw[upX] at h;exact h
 have g:=uAg8 Ndom J e source j i l m;have k:B.den.natDegree=2 ^ j*e.natDegree:=by rw[b,natDegree_pow]
 rw[k,← t];exact g
lemma u09 (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(Jn:J≠0)(n:e≠0)(df:(J*e).derivative≠0)(gd:A.secondG B=J ^ (2 ^ j))(m:B.den=e ^ (2 ^ j))(a:Finset L) :
  4*(∑ x∈a,uf0 j J x) ≤
   4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j;let b:=alphaY (C A.eta) B.num B.den;let source:=(C A.gamma) ^ 4*b;have w:b≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=b.natDegree:=by
  unfold source;rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) w,natDegree_pow,natDegree_C];omega
 have i:(2:ℕ) ^ (j+2)=H*4:=by unfold H;rw[pow_add];rfl
 have eq:source=Ndom*e ^ (2 ^ (j+2))+J ^ (2 ^ (j+2)):=by
  have l:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator;rw[gd,m,← pow_mul,← pow_mul,← i] at l;linear_combination -l-(J ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨low,high,lo,hi,lin,split⟩:=usP (j+2) (by omega)
 have cap:=uASE (j+2) Ndom low high J e source ⟨lo,hi⟩ n lin split eq;have y:B.den.natDegree=H*e.natDegree:=by rw[m,natDegree_pow]
 have t:4*(H*(J*e).derivative.natDegree)≤4*B.den.natDegree+b.natDegree:=by
  have ab:4*H*(source.natDegree/(2 ^ (j+2))) ≤ source.natDegree:=by
   have aa:4*H=2 ^ (j+2):=by rw[i,mul_comm]
   rw[aa];exact Nat.mul_div_le _ _
  have g:=Nat.mul_le_mul_left (4*H) cap;rw[Nat.mul_add] at g;have h1:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have h2:4*H*e.natDegree=4*B.den.natDegree:=by rw[y];ring
  rw[h1,h2] at g;omega
 have d:Function.Injective jK:=(algebraMap K L).injective;have J0:=(Polynomial.map_ne_zero_iff d).mpr Jn;have e0:=(Polynomial.map_ne_zero_iff d).mpr n
 have k:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[← Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[k];exact (Polynomial.map_ne_zero_iff d).mpr df
 have f:=uAd5 (J.map jK) (e.map jK) J0 e0 nz a;rw[k,natDegree_map_eq_of_injective d] at f
 have o :
   (∑ x∈a,uf0 j J x) =
    ((H:ℤ)*(∑ x∈a,(((J.map jK).rootMultiplicity x:ℤ) -
     ((J.map jK).rootMultiplicity x:ℤ) % 2))):=by
  unfold uf0;rw[← Finset.mul_sum]
 rw[o]
 have r:4*((H:ℤ)*((J*e).derivative.natDegree:ℤ)) ≤
   4*(B.den.natDegree:ℤ)+(b.natDegree:ℤ):=by
  exact_mod_cast t
 have v:4*((H:ℤ)*(∑ x∈a,(((J.map jK).rootMultiplicity x:ℤ) -
   ((J.map jK).rootMultiplicity x:ℤ) % 2))) ≤
   4*((H:ℤ)*((J*e).derivative.natDegree:ℤ)):=by
  have z:(0:ℤ)≤4*(H:ℤ):=by positivity
  have h:=mul_le_mul_of_nonneg_left f z;linarith only[h]
 exact v.trans r
lemma hasseD_map (i:ℕ)(J e:K[X]) :
  hasseD i (J.map jK) (e.map jK)=(hasseD i J e).map jK:=by unfold hasseD;rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hasseDeriv_map,hasseDeriv_map]
lemma uAGf (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(Jn:J≠0)(l:A.secondG B=J ^ (2 ^ j))(k:B.den=e ^ (2 ^ j))(a:EL)(rn:a≠0)(ac:hasseR (J.map jK) (e.map jK) (ratModel a).num (ratModel a).denom≠0)(b:Finset L)(o:terminalSupport (hasseR (J.map jK) (e.map jK) (ratModel a).num (ratModel a).denom) ⊆ b)(g:terminalSupport a ⊆ b) :
  4*((2 ^ j:ℕ):ℤ) *
   (∑ x∈b,(ord x (hasseR (J.map jK) (e.map jK) (ratModel a).num (ratModel a).denom) -
    |ord x a|)) ≤
   8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let c:=J.map jK;let d:=e.map jK;let P:=(ratModel a).num;let Q:=(ratModel a).denom;have f:Function.Injective jK:=(algebraMap K L).injective;have ab:c≠0:=(Polynomial.map_ne_zero_iff f).mpr Jn;have z:=utr a rn;obtain ⟨hPn,hQn,hcop,hord,_,_,_⟩:=z;have m:P.roots.toFinset ⊆ b:=Finset.subset_union_left.trans g;have n:Q.roots.toFinset ⊆ b:=Finset.subset_union_right.trans g;have i:=uCNW c d P Q ab hPn hQn hcop ac b o m n
 have r:(∑ x∈b,(ord x (hasseR c d P Q) - |ord x a|)) =
   ∑ x∈b,(ord x (hasseR c d P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|):=by
  refine Finset.sum_congr rfl (fun x _=>?_)
  rw[hord x]
 rw[r];have t:=uBFh A B j J e l k 1;have v:=uBFh A B j J e l k 2
 have ad:(hasseD 1 c d).natDegree=(hasseD 1 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective f]
 have ae:(hasseD 2 c d).natDegree=(hasseD 2 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective f]
 rw[ad,ae] at i;have aa:(0:ℤ)≤4*((2 ^ j:ℕ):ℤ):=by positivity
 have y:=mul_le_mul_of_nonneg_left i aa
 have w:4*((2 ^ j:ℕ):ℤ) *
   max ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ) ≤
   8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rcases le_total ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ) with h | h
  .rw[max_eq_right h,mul_assoc];exact_mod_cast v
  .rw[max_eq_left h,mul_assoc];exact_mod_cast t
 exact y.trans w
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
private lemma one_card (D:ubN) :
  (@Finset.filter I (fun i:I=>D.k i=1) (fun _=>Classical.propDecidable _) Finset.univ).card=D.n1:=by unfold ubN.n1;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter]
private lemma zero_card (D:ubN) :
  (@Finset.filter I (fun i:I=>D.k i=0) (fun _=>Classical.propDecidable _) Finset.univ).card=D.n0:=by unfold ubN.n0;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter]
noncomputable def uACS (D:ubN)(x:L):ℤ :=
 -13*udQ D x+28*u5m (fun i=>D.k i=1) x+
  30*u5m (fun i=>D.k i=0) x
lemma uDh7 (D:ubN)(cap:∀ i,D.k i≤3)(s:Finset L)(b:uil D⊆s)(a:uwH (fun i=>D.k i=1)⊆s)(c:uwH (fun i=>D.k i=0)⊆s) :
  (∑ x∈s,uACS D x)=
   -13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ):=by unfold uACS;simp only[Finset.sum_add_distrib,←Finset.mul_sum];rw[uo9 D cap s b,uBOn _ _ a,uBOn _ _ c,one_card,zero_card]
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
  rw[pow_succ,Nat.cast_mul,Nat.cast_ofNat];omega
lemma uBOg (r H:ℤ)(a:H % 3≠0):
  (3*r-2*H) % 3≠0:=by omega
lemma H_properties (j:ℕ)(a:4≤j):
  let H:ℤ:=((2^j:ℕ):ℤ)
  16≤H∧16∣H∧H % 3≠0∧(H=16∨H=32∨64≤H):=by
 intro H;have h16:(16:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) a
 have c:(16:ℕ)∣2^j:=by
  have:2^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,← pow_add,Nat.add_sub_of_le a]
  exact ⟨2^(j-4),this⟩
 have b:j=4∨j=5∨6≤j:=by omega
 refine ⟨by dsimp only[H];exact_mod_cast h16,by dsimp only[H];exact_mod_cast c,
  uDzI j,?_⟩
 rcases b with rfl | rfl | h6
 .left;decide
 .right;left;decide
 .right;right
  have h64:(64:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) h6
  dsimp only[H];exact_mod_cast h64
lemma unj (H G c:ℤ)(n:16≤H)(j:0≤G)(f:H∣G)(b:c=G-H*((G/H) % 2)):
  0≤c∧(G=0∨G=H∨2*H≤G) ∧
  (2*H≤G→2*G≤3*c∧15*G+12*H≤30*c):=by
 obtain ⟨q,rfl⟩:=f;have a:0<H:=by linarith only[n]
 have k:0≤q:=by nlinarith only[a,j]
 have g:H*q/H=q:=Int.mul_ediv_cancel_left q (ne_of_gt a);rw[g] at b;have d:q % 2=0∨q % 2=1:=by omega
 refine ⟨?_,?_,?_⟩
 .rcases d with h | h
  .rw[b,h];nlinarith only[a,k]
  .have l:1≤q:=by omega
   rw[b,h];nlinarith only[a,l]
 .have m:q=0∨q=1∨2≤q:=by omega
  rcases m with rfl | rfl | h2
  .left;ring
  .right;left;ring
  .right;right;nlinarith only[a,h2]
 .intro i
  have o:2≤q:=by nlinarith only[a,i]
  have e:q=2∨q=3∨4≤q:=by omega
  rcases e with rfl | rfl | h4
  .rw[b];norm_num;constructor<;>linarith only[a]
  .rw[b];norm_num;constructor<;>linarith only[a]
  .rcases d with h | h<;>rw[b,h]<;>constructor<;>nlinarith only[a,h4]
lemma uod {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows b n):
  let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=b.lowAllowance;let v:=b.threeCredit
  r=n.firstCoefficient+2*n.crossPolynomial ∧
  0≤n.wronskianOrder ∧
  -δ≤n.determinantRoot ∧
  2*w-r-6*δ≤4*n.determinantRoot ∧
  (2*w>r+2*δ→2*w-r+n.wronskianOrder-6*δ≤4*n.determinantRoot) ∧
  (δ=0→n.finalSource=1→1≤r) ∧
  (δ=0∨δ=1) ∧
  (v=0∨v=1) ∧
  (v=1→δ=0∧n.leading=1∧w+4≤2*n.determinantRoot ∧
   1≤r∧n.effectivePole+4≤2*n.wronskianOrder) ∧
  (0<n.secondNumerator→δ=1→n.finalSource=1):=by
 intro r w δ v
 have hr:r=n.firstCoefficient+2*n.crossPolynomial:=by
  have hD:=a.D_eq;have y:=a.second_factor;dsimp only[r];omega
 have q:0≤n.wronskianOrder:=by
  have h1:=a.effective_pole_nonneg;have h2:=a.effective_pole_cap;omega
 have ad:n.effectivePole≤2*n.halfPole:=by
  unfold TerminalPointNumbers.halfPole;omega
 have z:n.effectivePole-2*δ≤2*n.determinantRoot:=by
  have h1:=a.determinant_lower;have h2:=a.det_eq;dsimp only[δ];omega
 have j: -δ≤n.determinantRoot:=by
  have:=a.effective_pole_nonneg;omega
 have k:n.shiftedLoss=2*w-r:=by
  have h1:=a.loss;have h2:=a.phi_eq;dsimp only[w,r];omega
 have e:2*w>r+2*δ →
   2*w-r+n.wronskianOrder-6*δ≤4*n.determinantRoot:=by
  intro d;have t:=a.shift_cap;rw[k] at t;dsimp only[δ] at d ⊢
  have:2*w-r-2*b.lowAllowance≤2*n.effectivePole-n.wronskianOrder:=by
   omega
  omega
 have hshift:2*w-r-6*δ≤4*n.determinantRoot:=by
  by_cases d:2*w>r+2*δ
  .have:=e d;omega
  .omega
 have m:δ=0∨δ=1:=by cases b<;>simp[δ,TerminalSiteKind.lowAllowance]
 have p:v=0∨v=1:=by cases b<;>simp[v,TerminalSiteKind.threeCredit]
 have f:δ=0→n.finalSource=1→1≤r:=by
  intro hδ0 f;have ho:=a.uiX;have y:=a.second_factor;have x:=a.cross_polynomial_nonneg;dsimp only[δ] at hδ0;omega
 have g:v=1→δ=0∧n.leading=1∧w+4≤2*n.determinantRoot ∧
   1≤r∧n.effectivePole+4≤2*n.wronskianOrder:=by
  intro g;have c:b = .three:=by cases b<;>simp_all [v,TerminalSiteKind.threeCredit]
  have hδ0:δ=0:=by subst c;rfl
  have s:=a.three_leading c;have ae:=a.three_middle c;have ab:=a.three_resultant c;have hS:=a.S_eq;have aa:=a.det_eq;have he:=a.second_source_simple;have ac:=a.first_factor;have hy:=a.first_source_simple;have x:=a.cross_polynomial_nonneg;have o:=a.three_effective_pole_cap c;dsimp only[w];refine ⟨hδ0,s,?_,?_,o⟩
  .omega
  .omega
 have i:0<n.secondNumerator→δ=1→n.finalSource=1:=by
  intro hGpos hδ1
  have l:b.isNode=1:=by
   cases b<;>simp_all [δ,TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode]
  have h:=a.originY1 l;rw[ite_eq_left hGpos] at h;exact h
 exact ⟨hr,q,j,hshift,e,f,m,p,g,i⟩
lemma ul6 {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows b n)(f:n.secondNumerator=0):
  let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=b.lowAllowance;let v:=b.threeCredit
  0≤n.firstCoefficient ∧
  0≤r ∧
  (δ=1→n.finalSource=0) ∧
  w≤r+δ ∧
  (w<0 → -w≤n.determinantRoot) ∧
  (v=1→2≤r∧w≤0∧(w<0→1-w≤n.determinantRoot)):=by
 intro r w δ v;obtain ⟨hr,_,hK_lo,_,_,_,hδ01,_,hv1,_⟩:=uod a
 have g:δ=1→b.isNode=1:=by
  cases b<;>simp[δ,TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode]
 have i:δ=1→n.finalSource=0:=by
  intro hδ1;have c:=a.originY1 (g hδ1);rw[f] at c;simpa using c
 have aj:0≤n.firstCoefficient:=by
  have aH:=a.uiX;have t:=a.second_factor;rcases hδ01 with hδ0 | hδ1
  .omega
  .have ah:=i hδ1
   omega
 have ax:=a.cross_polynomial_nonneg;have aI:=a.first_numerator_nonneg;have aA:=a.leading_nonneg;have aD:=a.middle_lower;have aC:=a.first_factor;have hy:=a.first_source_simple;have he:=a.second_source_simple;have l:=a.polar_triangle;have m:=a.root_triangle;have af:=a.polar_eq;have av:=a.w_eq;have aw:=a.phi_eq
 have aG:n.shiftedRoot=n.firstCoefficient+n.firstNumerator+n.crossPolynomial-w:=by
  dsimp only[w];omega
 have au:n.polarOrder=n.leading-2*w:=by
  rw[af];dsimp only[w];omega
 have al:0≤r:=by omega
 have ad:w≤r+δ:=by
  by_contra hgt
  push Not at hgt
  rcases hδ01 with hδ0 | hδ1
  .have ay:0≤n.determinantRoot:=by omega
   have y:n.polarOrder<n.determinantRoot:=by omega
   have aq:n.shiftedRoot≤n.polarOrder:=by
    have:min n.determinantRoot n.shiftedRoot≤n.polarOrder:=l;omega
   have e:n.firstNumerator=0∧n.crossPolynomial=0∧n.middle=0 ∧
     n.initialSource=1∧w=r+1:=by omega
   have ai:=a.middle_plane;have aB:=a.umD;have t:=a.second_factor;have hD:=a.D_eq;have x:=a.wronskian;have ar:=a.effective_pole_nonneg;have p:0≤n.halfPole:=by unfold TerminalPointNumbers.halfPole;omega
   have k:2*n.middlePayment δ≤r+1:=by
    unfold TerminalPointNumbers.middlePayment;dsimp only[δ] at hδ0 ⊢;rw[hδ0,e.2.2.1,x,e.1];have:n.firstCoefficient=r:=by omega
    omega
   dsimp only[w,δ] at e hδ0 k ⊢;rw[hδ0] at ai k;omega
  .have az: -1≤n.determinantRoot:=by omega
   have j:n.leading≤2*n.firstCoefficient+1+(if 0<n.firstNumerator then 1 else 0):=by
    have ao:=a.originY (g hδ1);split_ifs at ao ⊢<;>omega
   have y:n.polarOrder<n.determinantRoot:=by
    split_ifs at j<;>omega
   have ap:n.polarOrder<n.shiftedRoot:=by
    split_ifs at j<;>omega
   have:min n.determinantRoot n.shiftedRoot≤n.polarOrder:=l;omega
 have aa:w<0 → -w≤n.determinantRoot:=by
  intro ae;have:min n.polarOrder n.shiftedRoot≤n.determinantRoot:=m;omega
 have ac:v=1→2≤r∧w≤0∧(w<0→1-w≤n.determinantRoot):=by
  intro hv;have d:b = .three:=by cases b<;>simp_all [v,TerminalSiteKind.threeCredit]
  have o:b.isNode=1:=by subst d;rfl
  have hδ0:δ=0:=by subst d;rfl
  have ah:n.finalSource=0:=by
   have c:=a.originY1 o;rw[f] at c;simpa using c
  have ag:=a.three_leading d;have aE:=a.three_middle d;have t:=a.second_factor;have aF:2≤n.firstCoefficient:=by omega
  have am:2≤r:=by omega
  have h:n.effectivePole=0:=by
   by_contra hne
   have ab:0<n.effectivePole:=by have:=a.effective_pole_nonneg;omega
   have q:=a.quartic_first ab;have s:=a.quartic_limit;rw[o,f] at q s;dsimp only[δ] at hδ0;rw[hδ0] at q s;omega
  have an:w≤0:=by
   have ak:=a.polar_lower;have p:n.halfPole=0:=by unfold TerminalPointNumbers.halfPole;rw[h];decide
   have x:=a.wronskian;dsimp only[δ] at hδ0;rw[p,h,hδ0,ag] at ak;dsimp only[w];omega
  have z:w<0→1-w≤n.determinantRoot:=by
   intro ae;have:min n.polarOrder n.shiftedRoot≤n.determinantRoot:=m;omega
  exact ⟨am,an,z⟩
 exact ⟨aj,al,i,ad,aa,ac⟩
lemma unb {c:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows c n)(t:0<n.secondNumerator)(s:n.secondNumerator≤n.crossPolynomial):
  let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=c.lowAllowance
  n.secondNumerator≤n.firstNumerator ∧
  2*n.secondNumerator-δ≤r ∧
  w≤r:=by
 intro r w δ;obtain ⟨hr,_,hK_lo,_,_,_,hδ01,_,_,_⟩:=uod a
 have q:n.secondDenominator=0:=by
  rcases a.coprime_second with h | h<;>lia
 have o:=a.cross_upper_first;have p:=a.first_denominator_nonneg;have g:n.secondNumerator≤n.firstNumerator:=by lia
 have x:=a.uiX;have b:2*n.secondNumerator-δ≤r:=by dsimp only[δ];lia
 have e:w≤r:=by
  by_contra hgt
  push Not at hgt
  have f:=a.polar_eq;have j:=a.w_eq;have k:=a.phi_eq;have l:=a.first_factor;have hy:=a.first_source_simple;have v:=a.middle_lower;have d:=a.polar_triangle
  have i:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
   rw[f];dsimp only[w];lia
  have m:n.shiftedRoot=n.firstCoefficient+n.firstNumerator+n.crossPolynomial-w:=by
   dsimp only[w];lia
  have:min n.determinantRoot n.shiftedRoot≤n.polarOrder:=d;dsimp only[δ] at hδ01 hK_lo b ⊢
  lia
 exact ⟨g,b,e⟩
lemma ukb {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows b n)(o:0<n.secondNumerator)(m:n.crossPolynomial<n.secondNumerator):
  let r:=2*n.terminalDenominator+n.finalSource;let v:=b.threeCredit
  n.firstNumerator=n.crossPolynomial ∧
  n.wronskianOrder=r ∧
  0≤r ∧
  0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ∧
  (v=1→2≤r):=by
 intro r v;obtain ⟨hr,hθ0,_,_,_,_,_,_,hv1,_⟩:=uod a
 have l:n.secondDenominator=0:=by
  rcases a.coprime_second with h | h<;>omega
 have g:=a.cross_low;have j:=a.cross_upper_first;have k:=a.first_denominator_nonneg;have d:n.firstNumerator=n.crossPolynomial:=by omega
 have c:n.wronskianOrder=r:=by have:=a.wronskian;omega
 have e:v=1→2≤r:=by
  intro hv;have f:=(hv1 hv).2.2.2.2;have i:=a.effective_pole_nonneg;omega
 exact ⟨d,c,by omega,by omega,e⟩
lemma uwK {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows b n)(ap:8≤n.secondNumerator)(az:2*n.terminalDenominator+n.finalSource<n.secondNumerator-n.firstDirection):
  let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=b.lowAllowance;let v:=b.threeCredit
  n.crossPolynomial<n.secondNumerator ∧
  n.firstNumerator=n.crossPolynomial ∧
  n.wronskianOrder=r ∧
  0≤r ∧
  ((w=2*n.secondNumerator+n.leading-r ∧
   n.effectivePole=w-δ ∧
   w≤2*r+δ-4*v ∧
   w-3*δ≤2*n.determinantRoot ∧
   5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2 ∧
   (δ=0→w % 2=1→w+1≤2*n.determinantRoot)) ∨
   (δ=1∧v=0∧w=r+1∧n.determinantRoot = -1∧r≤1 ∧
   0<n.leading+2*n.secondNumerator-w-r ∧
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial)):=by
 intro r w δ v;have hG:0<n.secondNumerator:=by lia
 have l:n.crossPolynomial<n.secondNumerator:=by
  by_contra hge
  push Not at hge
  have an:=(unb a hG hge).2.2
  lia
 obtain ⟨huC,hθr,hr0,hLS,_⟩:=ukb a hG l;obtain ⟨hr,_,hK_lo,_,_,_,hδ01,hv01,hv1,_⟩:=uod a;have ad:=a.polar_eq;have ak:=a.w_eq;have al:=a.phi_eq
 have aj:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  rw[ad];dsimp only[w];lia
 have ax:n.shiftedRoot=r-w:=by dsimp only[w];lia
 have e:=a.polar_triangle;have t:=a.shift_triangle;refine ⟨l,huC,hθr,hr0,?_⟩
 by_cases g:w=2*n.secondNumerator+n.leading-r
 .left
  have aq:=a.leading_nonneg;have ay:9≤w:=by lia
  have y:n.shiftedLoss=2*w-r:=by
   have h1:=a.loss;dsimp only[w];lia
  have f:w-δ≤n.effectivePole:=by
   have ah:=a.shift_cap;rw[y,hθr] at ah;dsimp only[δ] at hδ01 ⊢
   lia
  have q:n.halfPole>n.wronskianOrder-n.effectivePole:=by
   unfold TerminalPointNumbers.halfPole;dsimp only[δ] at hδ01 f ⊢
   lia
  have av:=a.polar_exact q
  have c:n.effectivePole=w-δ:=by
   dsimp only[w,δ] at g f hδ01 ⊢
   lia
  have z:w≤2*r+δ-4*v:=by
   have ac:=a.effective_pole_cap;rcases hv01 with hv0 | hv1'
   .lia
   .have ⟨hδ0,_,_,_,h3cap⟩:=hv1 hv1'
    lia
  have ae:w-3*δ≤2*n.determinantRoot:=by
   have d:=a.determinant_lower;have i:=a.det_eq;unfold TerminalPointNumbers.halfPole at d;dsimp only[δ] at c ⊢
   lia
  have o:δ=0→w % 2=1→w+1≤2*n.determinantRoot:=by
   intro hδ0 hodd;have d:=a.determinant_lower;have i:=a.det_eq;unfold TerminalPointNumbers.halfPole at d;dsimp only[δ] at hδ0 c;rw[hδ0,c] at d
   lia
  have af:5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2:=by
   have ag:=a.middle_plane;have ar:=a.umD;have hD:=a.D_eq;have aw:=a.second_factor;have k:=a.middle_lower;have ac:=a.effective_pole_cap
   have ab:4*n.middlePayment δ≤2*r-n.effectivePole+2:=by
    unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole;dsimp only[δ] at k ⊢
    lia
   dsimp only[w,r,δ] at ag ab c ⊢
   lia
  exact ⟨g,c,z,ae,af,o⟩
 .right
  have ai:n.determinantRoot=r-w:=by
   have:min n.determinantRoot n.shiftedRoot≤n.polarOrder:=e;have:min n.determinantRoot n.polarOrder≤n.shiftedRoot:=t
   lia
  have j:δ=1:=by lia
  have aa:w=r+1:=by lia
  have x:n.determinantRoot = -1:=by lia
  have hv0:v=0:=by
   rcases hv01 with h | h
   .exact h
   .have:=(hv1 h).1;lia
  have p:0<n.leading+2*n.secondNumerator-w-r:=by
   have:min n.determinantRoot n.shiftedRoot≤n.polarOrder:=e
   lia
  have s:r≤1:=by
   have m:b = .one∨b = .zero:=by
    cases b<;>simp_all [δ,TerminalSiteKind.lowAllowance]
   have am:0≤11+n.leading+n.finalSource+4*n.resultantDirection:=by
    rcases m with hk | hk
    .have:=a.one_resultant hk;lia
    .exact a.zero_resultant hk
   have hS:=a.S_eq;have i:=a.det_eq;have au:=a.first_factor;have hy:=a.first_source_simple;have k:=a.middle_lower;have he:=a.second_source_simple;have ao:=a.cross_polynomial_nonneg;dsimp only[δ] at j
   lia
  exact ⟨j,hv0,aa,x,s,p,hLS⟩
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X])(h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
noncomputable def upA (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(e:K[X])(a:EL):EL:=
 (ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))/a
lemma uAX3
  (data:A.TerminalData B r)(j:ℕ)(aq:4≤j)(e:K[X])(en:e≠0)(ar:B.den=e^(2^j))(f b:EL)(aa:f^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))(ak:upA A B j e f=b^(2^(j-4)))(rn:b≠0)(i:b+1≠0)(x:L)(m:ℤ)(af:(data.pointNumbers x m).secondDenominator=0)(av:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))(aw:0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
   (data.pointNumbers x m).crossPolynomial):
  ord x b=0 ∧
  0<((ratModel b).num+(ratModel b).denom).rootMultiplicity x ∧
  4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
    ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
    (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
   ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
    (data.pointNumbers x m).crossPolynomial) ≤
   ((2^j:ℕ):ℤ)*(((ratModel b).num+(ratModel b).denom).rootMultiplicity x:ℤ):=by
 let u:=upA A B j e f;have a (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn;have Dn:=a _ data.den_ne;have h:=a _ data.terminalV_ne;have g:=a _ data.S_ne;have k:=a _ (A.ulL B);have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (a _ (nzK _ en))
 have cn:f≠0:=fun z=> mul_ne_zero (mul_ne_zero h g) k
  (by rw[← aa,z,zero_pow (by decide)])
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
 have ay:((ext (planeMap e))^(2^(j-2)))^4=ext (planeMap B.den):=by
  rw[← pow_mul,pw,ar,map_pow,map_pow]
 have ag:ext (A.terminalD B)=ext B.next*ext (A.terminalCross B):=by
  unfold NativeAlphaData.terminalD;rw[map_mul]
 let c:E:=planeMap B.den*((planeMap (C A.gamma))^2*planeMap (D.gj 2)) *
  (A.terminalZ B)^2*data.S/((A.terminalV B)^2*A.terminalY B)
 let d:E:=planeMap (A.secondG B)*planeMap A.layer.den/(A.terminalCross B)
 have ad:(u+1)^4=ext c+ext d:=by
  have ab:=congrArg ext data.fourth_error_identity;simp only[map_mul,map_add,map_pow] at ab
  have ax:=uDiF (ext (A.terminalD B)) (ext (A.terminalV B))
   (ext data.S) (ext (A.terminalY B)) (ext (planeMap B.den))
   ((ext (planeMap e))^(2^(j-2)))
   (ext ((planeMap (C A.gamma))^2*planeMap (D.gj 2))) (ext (A.terminalZ B))
   (ext (planeMap (A.secondG B))) (ext (planeMap A.layer.den))
   (ext B.next) (ext (A.terminalCross B)) f
   h g k (a _ B.next_ne) (a _ data.terminalCross_ne) ay aa ag
   (by simpa only[NativeAlphaData.TerminalData.fourthErrA,
     NativeAlphaData.TerminalData.fourthErrB,map_mul,map_pow,map_div₀] using ab)
  simpa only[u,upA,c,d,map_mul,map_pow,map_div₀] using ax
 have ae:u+1=(b+1)^(2^(j-4)):=by
  dsimp only[u];rw[ak,add_pow_char_pow _ _ 2 (j-4),one_pow]
 have t:u+1≠0:=by rw[ae];exact pow_ne_zero _ i
 have ah:c≠0:=
  div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nzK _ B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (nzK _ (C_ne_zero.mpr A.gamma_ne))) (nzK _ D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B))
 have ai:d≠0:=
  div_ne_zero (mul_ne_zero (nzK _ data.secondG_ne) (nzK _ A.layer.den_ne)) data.terminalCross_ne
 have al:ext c+ext d≠0:=by rw[← ad];exact pow_ne_zero 4 t
 have v:ord x (ext c) =
   (data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource):=by
  have o:c=data.fourthErrA/(A.terminalV B*data.S*A.terminalY B):=by
   dsimp only[c];unfold NativeAlphaData.TerminalData.fourthErrA;field_simp
  have h4:=(data.fourth_error_orders x).1
  have hV:ord x (ext (A.terminalV B)) =
    ord x (ext A.terminalK)-2*ord x (ext (A.terminalD B)):=by
   unfold NativeAlphaData.terminalV;rw[map_div₀,map_pow,ord_div x (a _ data.root_ne) (pow_ne_zero 2 Dn),ord_pow x Dn]
   push_cast;ring
  have hS:ord x (ext data.S) =
    2*ord x (ext A.terminalK)+ord x (ext R)-ord x (ext (planeMap (A.secondG B))):=by
   have h1:=congrArg (ord x) (congrArg ext data.R_eq);have h2:=congrArg (ord x) (congrArg ext data.det)
   have ao:ext data.S=ext (udG p q r)*ext data.direction:=by
    unfold NativeAlphaData.TerminalData.S;rw[map_mul]
   have h3:=congrArg (ord x) ao;rw[map_mul,ord_mul x (a _ (nzK _ data.secondG_ne)) (a _ data.direction_ne)] at h1;rw[map_pow,ord_pow x (a _ data.root_ne)] at h2;rw[ord_mul x (a _ data.det_ne) (a _ data.direction_ne)] at h3
   push_cast at h2
   linarith only[h1,h2,h3]
  rw[o,map_div₀,map_mul,map_mul,
   ord_div x (a _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero h g) k),
   ord_mul x (mul_ne_zero h g) k,ord_mul x h g]
  dsimp only[NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY] at af ⊢;linarith only[h4,hV,hS,af]
 have y:ord x (ext d) =
   (data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
   (data.pointNumbers x m).crossPolynomial:=by
  dsimp only[d]
  rw[map_div₀,map_mul,
   ord_div x (mul_ne_zero (a _ (nzK _ data.secondG_ne)) (a _ (nzK _ A.layer.den_ne)))
    (a _ data.terminalCross_ne),
   ord_mul x (a _ (nzK _ data.secondG_ne)) (a _ (nzK _ A.layer.den_ne))]
  rfl
 have l:min (ord x (ext c)) (ord x (ext d))≤ord x ((u+1)^4):=by
  rw[ad];exact ulG x (a _ ah) (a _ ai) al
 have n:4*ord x ((u+1)^4)=((2^j:ℕ):ℤ)*ord x (b+1):=by
  rw[ord_pow x t,ae,ord_pow x i]
  have au:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,← pow_add,Nat.add_sub_of_le aq]
  have ap:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast au
  rw[ap];ring
 have s:0<ord x (b+1):=by
  have aj:0 < min (ord x (ext c)) (ord x (ext d)):=by
   rw[lt_min_iff,v,y];exact ⟨av,aw⟩
  have an:(0:ℤ)<((2^j:ℕ):ℤ):=by positivity
  nlinarith only[aj,l,n,an]
 have ac:ord x b=0:=by
  have o:(1:EL)+(b+1)=b:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have ha:=uiJ x (one_ne_zero:(1:EL)≠0) i (by simpa only[ord_one] using s)
  rw[o,ord_one] at ha;exact ha.2
 have am:ord x (b+1)=(((ratModel b).num+(ratModel b).denom).rootMultiplicity x:ℤ):=
  (utr b rn).2.2.2.2.2.2 i x ac
 rw[am] at n s;rw[v,y] at l;exact ⟨ac,by omega,by linarith only[l,n]⟩
lemma utx (data:A.TerminalData B r)(a:D.gj 1≠0)(h:q≠0)(g:q^2=(D.gj 2*D.gj 1).derivative)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  spatialDegree (ext (planeMap (A.secondG B)))=524288+(B.den.natDegree:ℤ) ∧
  2*spatialDegree (ext A.terminalK)=spatialDegree (udG p q r) ∧
  spatialDegree (ext (A.terminalY B))=((alphaY (C A.eta) B.num B.den).natDegree:ℤ) ∧
  spatialDegree (ext R)=spatialDegree R ∧
  2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=by
 have d:spatialDegree (ext (planeMap (A.secondG B)))=524288+(B.den.natDegree:ℤ):=by
  rw[uec _ _ (nzK _ data.secondG_ne),spatialDegree_algebraMap,
   (A.uln B a width).2]
  push_cast;ring
 obtain ⟨_,hD,hK⟩:=data.signed_degree_rows a h g width
 have c:2*spatialDegree (ext A.terminalK)=spatialDegree (udG p q r):=by
  rw[uec _ _ data.root_ne];omega
 have f:spatialDegree (ext (A.terminalY B))=((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[uec _ _ (A.ulL B)];unfold NativeAlphaData.terminalY;exact spatialDegree_algebraMap _
 have e:spatialDegree (ext R)=spatialDegree R:=
  uec _ _ data.R_ne
 have b:2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=by
  rw[uec _ _ data.den_ne];exact hD
 exact ⟨d,c,f,e,b⟩
lemma u1K
  (data:A.TerminalData B r)(j:ℕ)(t:4≤j)(e:K[X])(en:e≠0)(v:B.den=e^(2^j))(a b:EL)(g:a^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))(q:upA A B j e a=b^(2^(j-4)))(rn:b≠0) {y:TerminalSiteKind}(x:L)(m:ℤ)(f:TerminalPointRows y (data.pointNumbers x m)):
  ((2^j:ℕ):ℤ)*ord x b =
   4*((data.pointNumbers x m).secondDenominator+(data.pointNumbers x m).determinantRoot -
    (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) +
    ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection)):=by
 have c (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn;have Dn:=c _ data.den_ne;have k:=c _ data.terminalV_ne;have i:=c _ data.S_ne;have l:=c _ (A.ulL B);have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (c _ (nzK _ en))
 have cn:a≠0:=fun z=> mul_ne_zero (mul_ne_zero k i) l
  (by rw[← g,z,zero_pow (by decide)])
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
 have aa:((ext (planeMap e))^(2^(j-2)))^4=ext (planeMap B.den):=by
  rw[← pow_mul,pw,v,map_pow,map_pow]
 have d:=uBPB x (ext (A.terminalD B)) (ext (A.terminalV B)) (ext data.S)
  (ext (A.terminalY B)) (ext (planeMap B.den)) ((ext (planeMap e))^(2^(j-2))) a
  Dn k i l zn cn aa g
 have p:ord x (upA A B j e a)=((2^(j-4):ℕ):ℤ)*ord x b:=by
  rw[q,ord_pow x rn]
 have s:((2^j:ℕ):ℤ)*ord x b=4*(4*(((2^(j-4):ℕ):ℤ)*ord x b)):=by
  have:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,← pow_add,Nat.add_sub_of_le t]
  have hZ:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast this
  rw[hZ];ring
 have o:=f.V_eq;have n:=f.S_eq;have h:=f.det_eq
 change 4*ord x (upA A B j e a)=_ at d;rw[p] at d;dsimp only[NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY] at d o n h ⊢;linarith only[s,d,o,n,h]
end GlobalBridge
end
section
lemma uAnQ {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows b n)(ap:4≤n.secondNumerator)(az:2*n.terminalDenominator+n.finalSource<n.secondNumerator-n.firstDirection):
  let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=b.lowAllowance;let v:=b.threeCredit
  n.crossPolynomial<n.secondNumerator ∧
  n.firstNumerator=n.crossPolynomial ∧
  n.wronskianOrder=r ∧
  0≤r ∧
  ((w=2*n.secondNumerator+n.leading-r ∧
   n.effectivePole=w-δ ∧
   w≤2*r+δ-4*v ∧
   w-3*δ≤2*n.determinantRoot ∧
   5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2 ∧
   (δ=0→w % 2=1→w+1≤2*n.determinantRoot)) ∨
   (δ=1∧v=0∧w=r+1∧n.determinantRoot = -1∧r≤1 ∧
   0<n.leading+2*n.secondNumerator-w-r ∧
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial)):=by
 intro r w δ v;have hG:0<n.secondNumerator:=by lia
 have l:n.crossPolynomial<n.secondNumerator:=by
  by_contra hge
  push Not at hge
  have an:=(unb a hG hge).2.2
  lia
 obtain ⟨huC,hθr,hr0,hLS,_⟩:=ukb a hG l;obtain ⟨hr,_,hK_lo,_,_,_,hδ01,hv01,hv1,_⟩:=uod a;have ad:=a.polar_eq;have ak:=a.w_eq;have al:=a.phi_eq
 have aj:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  rw[ad];dsimp only[w];lia
 have ax:n.shiftedRoot=r-w:=by dsimp only[w];lia
 have e:=a.polar_triangle;have t:=a.shift_triangle;refine ⟨l,huC,hθr,hr0,?_⟩
 by_cases g:w=2*n.secondNumerator+n.leading-r
 .left
  have aq:=a.leading_nonneg;have ay:5≤w:=by lia
  have y:n.shiftedLoss=2*w-r:=by
   have h1:=a.loss;dsimp only[w];lia
  have f:w-δ≤n.effectivePole:=by
   have ah:=a.shift_cap;rw[y,hθr] at ah;dsimp only[δ] at hδ01 ⊢
   lia
  have q:n.halfPole>n.wronskianOrder-n.effectivePole:=by
   unfold TerminalPointNumbers.halfPole;dsimp only[δ] at hδ01 f ⊢
   lia
  have av:=a.polar_exact q
  have c:n.effectivePole=w-δ:=by
   dsimp only[w,δ] at g f hδ01 ⊢
   lia
  have z:w≤2*r+δ-4*v:=by
   have ac:=a.effective_pole_cap;rcases hv01 with hv0 | hv1'
   .lia
   .have ⟨hδ0,_,_,_,h3cap⟩:=hv1 hv1'
    lia
  have ae:w-3*δ≤2*n.determinantRoot:=by
   have d:=a.determinant_lower;have i:=a.det_eq;unfold TerminalPointNumbers.halfPole at d;dsimp only[δ] at c ⊢
   lia
  have o:δ=0→w % 2=1→w+1≤2*n.determinantRoot:=by
   intro hδ0 hodd;have d:=a.determinant_lower;have i:=a.det_eq;unfold TerminalPointNumbers.halfPole at d;dsimp only[δ] at hδ0 c;rw[hδ0,c] at d
   lia
  have af:5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2:=by
   have ag:=a.middle_plane;have ar:=a.umD;have hD:=a.D_eq;have aw:=a.second_factor;have k:=a.middle_lower;have ac:=a.effective_pole_cap
   have ab:4*n.middlePayment δ≤2*r-n.effectivePole+2:=by
    unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole;dsimp only[δ] at k ⊢
    lia
   dsimp only[w,r,δ] at ag ab c ⊢
   lia
  exact ⟨g,c,z,ae,af,o⟩
 .right
  have ai:n.determinantRoot=r-w:=by
   have:min n.determinantRoot n.shiftedRoot≤n.polarOrder:=e;have:min n.determinantRoot n.polarOrder≤n.shiftedRoot:=t
   lia
  have j:δ=1:=by lia
  have aa:w=r+1:=by lia
  have x:n.determinantRoot = -1:=by lia
  have hv0:v=0:=by
   rcases hv01 with h | h
   .exact h
   .have:=(hv1 h).1;lia
  have p:0<n.leading+2*n.secondNumerator-w-r:=by
   have:min n.determinantRoot n.shiftedRoot≤n.polarOrder:=e
   lia
  have s:r≤1:=by
   have m:b = .one∨b = .zero:=by
    cases b<;>simp_all [δ,TerminalSiteKind.lowAllowance]
   have am:0≤11+n.leading+n.finalSource+4*n.resultantDirection:=by
    rcases m with hk | hk
    .have:=a.one_resultant hk;lia
    .exact a.zero_resultant hk
   have hS:=a.S_eq;have i:=a.det_eq;have au:=a.first_factor;have hy:=a.first_source_simple;have k:=a.middle_lower;have he:=a.second_source_simple;have ao:=a.cross_polynomial_nonneg;dsimp only[δ] at j
   lia
  exact ⟨j,hv0,aa,x,s,p,hLS⟩
end
