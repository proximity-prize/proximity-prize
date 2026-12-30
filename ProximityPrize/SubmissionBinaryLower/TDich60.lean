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
private lemma HCg (n:ℕ) (f:ℕ→F[X]):
  (∑ ij∈Finset.antidiagonal n,f ij.1*f ij.2)=
   if n % 2=0 then (f (n/2)) ^ 2 else 0:=by
 classical
 let s:=Finset.antidiagonal n
 let swap:ℕ × ℕ→ℕ × ℕ:=fun ij=>(ij.2,ij.1)
 have GTl:∀ ij∈s,swap ij∈s:=by
  intro ij hij
  rw[Finset.mem_antidiagonal] at hij ⊢
  dsimp only[swap]
  omega
 have GTk:∀ ij,swap (swap ij)=ij:=fun ⟨_,_⟩=>rfl
 let lo:=s.filter (fun ij=>ij.1< ij.2)
 let hi:=s.filter (fun ij=>ij.2< ij.1)
 let CyW:=s.filter (fun ij=>ij.1=ij.2)
 have Ilo:Disjoint lo hi:=by
  rw[Finset.disjoint_left]
  intro ij h1 h2
  have a:=(Finset.mem_filter.mp h1).2
  have b:=(Finset.mem_filter.mp h2).2
  omega
 have Ilp:Disjoint (lo ∪ hi) CyW:=by
  rw[Finset.disjoint_left]
  intro ij h1 h2
  have e:=(Finset.mem_filter.mp h2).2
  rcases Finset.mem_union.mp h1 with h | h
  ·have a:=(Finset.mem_filter.mp h).2;omega
  ·have a:=(Finset.mem_filter.mp h).2;omega
 have DSx:(lo ∪ hi) ∪ CyW=s:=by
  ext ij
  simp only[lo,hi,CyW,Finset.mem_union,Finset.mem_filter]
  constructor
  ·rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩)<;>exact h
  ·intro h
   rcases lt_trichotomy ij.1 ij.2 with h1 | h2 | h3
   ·exact Or.inl (Or.inl ⟨h,h1⟩)
   ·exact Or.inr ⟨h,h2⟩
   ·exact Or.inl (Or.inr ⟨h,h3⟩)
 have Ils:(∑ ij∈hi,f ij.1*f ij.2)=∑ ij∈lo,f ij.1*f ij.2:=by
  refine Finset.sum_bij (fun ij _=>swap ij) ?_ ?_ ?_ ?_
  ·intro ij hij
   have ⟨hm,hlt⟩:=Finset.mem_filter.mp hij
   exact Finset.mem_filter.mpr ⟨GTl ij hm,hlt⟩
  ·intro a _ b _ hab
   have:=congrArg swap hab
   simpa [GTk] using this
  ·intro ij hij
   have ⟨hm,hlt⟩:=Finset.mem_filter.mp hij
   exact ⟨swap ij,Finset.mem_filter.mpr ⟨GTl ij hm,hlt⟩,GTk ij⟩
  ·intro ij _
   dsimp only[swap]
   ring
 have Ib8:(∑ ij∈s,f ij.1*f ij.2)=∑ ij∈CyW,f ij.1*f ij.2:=by
  rw[← DSx,Finset.sum_union Ilp,Finset.sum_union Ilo,Ils,
   CharTwo.add_self_eq_zero,zero_add]
 rw[Ib8]
 by_cases hev:n % 2=0
 ·rw[ite_eq_left hev]
  have Ib5:CyW={(n/2,n/2)}:=by
   ext ⟨a,b⟩
   simp only[CyW,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.mem_singleton,
    Prod.mk.injEq]
   constructor
   ·rintro ⟨h1,h2⟩;omega
   ·rintro ⟨rfl,rfl⟩;omega
  rw[Ib5,Finset.sum_singleton,sq]
 ·rw[ite_eq_right hev]
  have IdI:CyW=∅:=by
   ext ⟨a,b⟩
   simp only[CyW,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.notMem_empty,
    iff_false]
   rintro ⟨h1,h2⟩
   omega
  rw[IdI,Finset.sum_empty]
theorem uw0 (k:ℕ) (p:F[X]):
  hasseDeriv (2*k) (p ^ 2)=(hasseDeriv k p) ^ 2:=by
 rw[sq,hasseDeriv_mul]
 have h:=HCg (2*k) (fun i=>hasseDeriv i p)
 rw[h]
 have hev:(2*k) % 2=0:=by omega
 rw[ite_eq_left hev,Nat.mul_div_cancel_left k (by decide:0<2)]
theorem G2g (k:ℕ) (p:F[X]):
  hasseDeriv (2*k+1) (p ^ 2)=0:=by
 rw[sq,hasseDeriv_mul]
 have h:=HCg (2*k+1) (fun i=>hasseDeriv i p)
 rw[h]
 have A1z:(2*k+1) % 2≠0:=by omega
 rw[ite_eq_right A1z]
theorem uyv (m k:ℕ) (p:F[X]):
  hasseDeriv (k*2 ^ m) (p ^ (2 ^ m))=(hasseDeriv k p) ^ (2 ^ m):=by
 induction m generalizing k with
 | zero=>simp
 | succ m ih=>
  have BUH:2 ^ (m+1)=2*2 ^ m:=by ring
  have FKT:p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[← pow_mul,mul_comm,BUH]
  have CEo:k*2 ^ (m+1)=2*(k*2 ^ m):=by ring
  rw[FKT,CEo,uw0,ih k,← pow_mul,mul_comm (2 ^ m) 2,← BUH]
theorem unl (m n:ℕ) (h:¬ (2 ^ m∣n)) (p:F[X]):
  hasseDeriv n (p ^ (2 ^ m))=0:=by
 induction m generalizing n with
 | zero=>exact (h (one_dvd n)).elim
 | succ m ih=>
  have FKT:p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[← pow_mul,Nat.pow_succ]
  rw[FKT]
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
   exact G2g k _
omit [CharP F 2] in
theorem G3I (k:ℕ) (p:F[X]):
  (hasseDeriv k p).natDegree≤p.natDegree-k:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[hasseDeriv_coeff]
 have hgt:p.natDegree<n+k:=by omega
 rw[coeff_eq_zero_of_natDegree_lt hgt,mul_zero]
omit [CharP F 2] in
theorem natDegree_hasseDeriv_le (k:ℕ) (p:F[X]):
  (hasseDeriv k p).natDegree≤p.natDegree:=
 (G3I k p).trans (Nat.sub_le _ _)
theorem Jok (r m:ℕ) (hm:0<m):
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
  ·have hgt:((X:F[X]) ^ (2 ^ r)).natDegree<m:=by
    rw[natDegree_X_pow]
    omega
   exact hasseDeriv_eq_zero_of_lt_natDegree _ _ hgt
theorem u7Q (M:F[X])
  (ASi:∀ n:ℕ,M.coeff n≠0→∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0<m):
  hasseDeriv m M=C (M.coeff m):=by
 conv_lhs=>rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum]
 have Axc:∀ n∈M.support,
   hasseDeriv m (C (M.coeff n)*(X:F[X]) ^ n)=if m=n then C (M.coeff n) else 0:=by
  intro n hn
  obtain ⟨r,rfl⟩:=ASi n (mem_support_iff.mp hn)
  rw[← smul_eq_C_mul,map_smul,Jok r m hm]
  split_ifs with h
  ·rw[smul_eq_C_mul,mul_one]
  ·rw[smul_zero]
 rw[Finset.sum_congr rfl Axc]
 by_cases AEr:m∈M.support
 ·rw[Finset.sum_eq_single m]
  ·simp
  ·intro n _ UA;simp[Ne.symm UA]
  ·intro hm';exact (hm' AEr).elim
 ·rw[Finset.sum_eq_zero]
  ·rw[notMem_support_iff.mp AEr,map_zero]
  ·intro n hn
   have UA:m≠n:=fun h=>AEr (h ▸ hn)
   simp[UA]
theorem u2G (M:F[X])
  (ASi:∀ n:ℕ,M.coeff n≠0→∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0<m):
  (hasseDeriv m M).natDegree≤0:=by
 rw[u7Q M ASi m hm,natDegree_C]
noncomputable def AFK (i:ℕ) (J E:F[X]):F[X]:=
 E*hasseDeriv i J+J*hasseDeriv i E
theorem FWm (M J E source:F[X]) (m i:ℕ):
  let ℓ:=2 ^ m
  J ^ ℓ=M*E ^ ℓ+source→
  (AFK i J E) ^ ℓ=
   (E ^ ℓ*hasseDeriv (i*ℓ) source+(hasseDeriv i E) ^ ℓ*source)+
   E ^ ℓ*(∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ):=by
 intro ℓ AxE
 have DaZ:0<ℓ:=by positivity
 have h1:hasseDeriv (i*ℓ) (J ^ ℓ)=
   hasseDeriv (i*ℓ) (M*E ^ ℓ)+hasseDeriv (i*ℓ) source:=by
  rw[AxE,map_add]
 rw[uyv m i J] at h1
 have BCl:hasseDeriv (i*ℓ) (M*E ^ ℓ)=
   ∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ:=by
  rw[hasseDeriv_mul]
  have hzero:∀ ij∈Finset.antidiagonal (i*ℓ),¬ (ℓ∣ij.2)→
    hasseDeriv ij.1 M*hasseDeriv ij.2 (E ^ ℓ)=0:=by
   intro ij _ hnd
   rw[unl m ij.2 hnd E,mul_zero]
  have EWO:∀ a b:ℕ,a+b=i*ℓ→ℓ∣b→∃ q,q≤ i∧b=q*ℓ∧a=(i-q)*ℓ:=by
   intro a b hab hd
   obtain ⟨q,rfl⟩:=hd
   have Drs:q≤ i:=by
    have hle:ℓ*q≤ℓ*i:=by rw[mul_comm ℓ i];omega
    exact Nat.le_of_mul_le_mul_left hle DaZ
   refine ⟨q,Drs,mul_comm ℓ q,?_⟩
   rw[Nat.sub_mul]
   have:q*ℓ≤ i*ℓ:=Nat.mul_le_mul_right ℓ Drs
   have Bhj:ℓ*q=q*ℓ:=mul_comm ℓ q
   omega
  rw[← Finset.sum_filter_of_ne (p:=fun ij=>ℓ∣ij.2)]
  ·refine Finset.sum_bij (fun ij _=>ij.1/ℓ) ?_ ?_ ?_ ?_
   ·intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij
    rw[Finset.mem_antidiagonal] at ha
    obtain ⟨q,Drs,_,ha1⟩:=EWO ij.1 ij.2 ha hd
    rw[Finset.mem_range,ha1,Nat.mul_div_cancel _ DaZ]
    omega
   ·intro a ha b hb hab
    have ⟨haa,hda⟩:=Finset.mem_filter.mp ha
    have ⟨hbb,hdb⟩:=Finset.mem_filter.mp hb
    rw[Finset.mem_antidiagonal] at haa hbb
    obtain ⟨qa,hqale,ha2,ha1⟩:=EWO a.1 a.2 haa hda
    obtain ⟨qb,hqble,hb2,hb1⟩:=EWO b.1 b.2 hbb hdb
    rw[ha1,hb1,Nat.mul_div_cancel _ DaZ,Nat.mul_div_cancel _ DaZ] at hab
    have Gp7:qa=qb:=by omega
    exact Prod.ext (by rw[ha1,hb1,Gp7]) (by rw[ha2,hb2,Gp7])
   ·intro k hk
    rw[Finset.mem_range] at hk
    refine ⟨(k*ℓ,(i-k)*ℓ),?_,?_⟩
    ·rw[Finset.mem_filter,Finset.mem_antidiagonal]
     refine ⟨?_,⟨i-k,by ring⟩⟩
     rw[← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    ·exact Nat.mul_div_cancel k DaZ
   ·intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij
    rw[Finset.mem_antidiagonal] at ha
    obtain ⟨q,Drs,h2eq,h1eq⟩:=EWO ij.1 ij.2 ha hd
    have hdiv:ij.1/ℓ=i-q:=by rw[h1eq,Nat.mul_div_cancel _ DaZ]
    have AQ2:i-(i-q)=q:=by omega
    rw[hdiv,AQ2,← h1eq,h2eq,uyv m q E]
  ·intro ij hij UA
   by_contra hnd
   exact UA (hzero ij hij hnd)
 have Ib7:
   (∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ)=
    M*(hasseDeriv i E) ^ ℓ+
    ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ:=by
  rw[Finset.sum_range_succ']
  simp only[zero_mul,hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero,add_comm]
  congr 1
  refine Finset.sum_bij (fun k _=>k+1) ?_ ?_ ?_ ?_
  ·intro k hk;rw[Finset.mem_range] at hk;rw[Finset.mem_Icc];omega
  ·intro a _ b _ hab;omega
  ·intro k hk;rw[Finset.mem_Icc] at hk;exact ⟨k-1,Finset.mem_range.mpr (by omega),by omega⟩
  ·intro k _;rfl
 rw[BCl,Ib7] at h1
 have It9:(AFK i J E) ^ ℓ=
   E ^ ℓ*(hasseDeriv i J) ^ ℓ+(hasseDeriv i E) ^ ℓ*J ^ ℓ:=by
  unfold AFK
  rw[add_pow_char_pow _ _ 2 m,mul_pow,mul_pow,mul_comm (J ^ ℓ)]
 rw[It9,h1,AxE]
 linear_combination
  CharTwo.two_eq_zero (R:=F[X])*(M*E ^ ℓ*(hasseDeriv i E) ^ ℓ)
theorem IET (M J E source:F[X]) (j i:ℕ)
  (ASi:∀ n:ℕ,M.coeff n≠0→∃ r:ℕ,n=2 ^ r)
  (AxE:J ^ (2 ^ (j+2))=M*E ^ (2 ^ (j+2))+source):
  4*(2 ^ j*(AFK i J E).natDegree)≤8*(2 ^ j*E.natDegree)+source.natDegree:=by
 let ℓ:=2 ^ (j+2)
 have D7O:ℓ=4*2 ^ j:=by unfold ℓ;rw[pow_add];ring
 have hid:=FWm M J E source (j+2) i AxE
 change (AFK i J E) ^ ℓ=_ at hid
 have Dm5:((AFK i J E) ^ ℓ).natDegree=ℓ*(AFK i J E).natDegree:=
  natDegree_pow _ _
 have CRu:(E ^ ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E ^ ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤(E ^ ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have B1W:((hasseDeriv i E) ^ ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E) ^ ℓ*source).natDegree
    ≤((hasseDeriv i E) ^ ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have DaA:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have AGG:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M ASi (k*ℓ) AGG
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree
    ≤(hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E) ^ ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have D21:
   (E ^ ℓ*∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E ^ ℓ).natDegree+
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left DaA _
   _=2*(ℓ*E.natDegree):=by ring
 have Bko:((AFK i J E) ^ ℓ).natDegree≤2*(ℓ*E.natDegree)+source.natDegree:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E ^ ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E) ^ ℓ*source)).trans (max_le CRu B1W)
  exact max_le (ha.trans (by omega)) (D21.trans (by omega))
 rw[Dm5,D7O] at Bko
 have hl1:4*(2 ^ j*(AFK i J E).natDegree)=4*2 ^ j*(AFK i J E).natDegree:=by ring
 have hl2:8*(2 ^ j*E.natDegree)=2*(4*2 ^ j*E.natDegree):=by ring
 omega
private lemma uvl (x:F) (k:ℕ) (u:F[X]):
  ((X-C x) ^ (4*k)*u).derivative=(X-C x) ^ (4*k)*u.derivative:=by
 rw[derivative_mul,derivative_pow]
 have h4:((4*k:ℕ):F[X])=0:=by
  rw[CharP.cast_eq_zero_iff F[X] 2]
  exact ⟨2*k,by ring⟩
 rw[map_natCast,h4,zero_mul,zero_mul,zero_mul,zero_add]
private lemma uyw (x:F) (k:ℕ) (u:F[X]):
  hasseDeriv 2 ((X-C x) ^ (4*k)*u)=(X-C x) ^ (4*k)*hasseDeriv 2 u:=by
 have h4:(X-C x) ^ (4*k)=((X-C x) ^ k) ^ (2 ^ 2):=by
  rw[← pow_mul];congr 1;ring
 rw[hasseDeriv_mul]
 have D2w:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[D2w]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply]
 have hz1:hasseDeriv 1 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 1 (by decide) _
 have hz2:hasseDeriv 2 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 2 (by decide) _
 rw[hz1,hz2,zero_mul,zero_mul,add_zero,add_zero]
omit [CharP F 2] in
private lemma Jol (x:F):hasseDeriv 2 (X-C x:F[X])=0:=by
 apply hasseDeriv_eq_zero_of_lt_natDegree
 rw[natDegree_X_sub_C]
 decide
omit [CharP F 2] in
private lemma G2h (x:F) (u:F[X]):
  hasseDeriv 2 ((X-C x)*u)=u.derivative+(X-C x)*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have D2w:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[D2w]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,
  Jol,zero_mul,zero_add,add_comm]
private lemma Jon (x:F):hasseDeriv 2 ((X-C x:F[X]) ^ 2)=1:=by
 have h:=uw0 1 (X-C x:F[X])
 simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using h
private lemma IBr (x:F) (u:F[X]):
  hasseDeriv 2 ((X-C x) ^ 2*u)=u+(X-C x) ^ 2*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have D2w:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[D2w]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,Jon,one_mul]
 have hd:((X-C x:F[X]) ^ 2).derivative=0:=by
  rw[derivative_pow,derivative_X_sub_C,mul_one,map_natCast]
  have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
  rw[h2,zero_mul]
 rw[hd,zero_mul,zero_add,add_comm]
private lemma Jom (x:F) (u:F[X]):
  hasseDeriv 2 ((X-C x) ^ 3*u)=
   (X-C x)*u+(X-C x) ^ 2*u.derivative+(X-C x) ^ 3*hasseDeriv 2 u:=by
 have h3:(X-C x) ^ 3*u=(X-C x) ^ 2*((X-C x)*u):=by ring
 rw[h3,IBr,G2h]
 ring
omit [CharP F 2] in
private lemma K6 (x:F) (m:ℕ) (p:F[X])
  (h:(X-C x) ^ m∣p):(X-C x) ^ (m-1)∣p.derivative:=by
 rcases h with ⟨u,rfl⟩
 rw[derivative_mul,derivative_pow,derivative_X_sub_C,mul_one]
 refine dvd_add ?_ ?_
 ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
 ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
omit [CharP F 2] in
private lemma L6 (x:F) (m:ℕ) (p:F[X])
  (h:(X-C x) ^ m∣p):(X-C x) ^ (m-2)∣hasseDeriv 2 p:=by
 induction m generalizing p with
 | zero=>simp
 | succ m ih=>
  rcases m with _ | m
  ·simp
  ·rcases h with ⟨u,rfl⟩
   have C1O:(X-C x) ^ (m+2)*u=(X-C x)*((X-C x) ^ (m+1)*u):=by ring
   rw[C1O,G2h]
   refine dvd_add ?_ ?_
   ·have hd:=K6 x (m+1) ((X-C x) ^ (m+1)*u) (dvd_mul_right _ _)
    exact (pow_dvd_pow _ (by omega)).trans hd
   ·have hih:=ih ((X-C x) ^ (m+1)*u) (dvd_mul_right _ _)
    have A96:=mul_dvd_mul_left (X-C x) hih
    have BUH:(X-C x) ^ (m+2-2)∣(X-C x)*(X-C x) ^ (m+1-2):=by
     rw[← pow_succ']
     exact pow_dvd_pow _ (by omega)
    exact BUH.trans A96
noncomputable def AlQ (P Q:F[X]):F[X]:=(P*Q).derivative
noncomputable def BO7 (P Q:F[X]):F[X]:=hasseDeriv 2 P*Q+P*hasseDeriv 2 Q
noncomputable def A4D (J E P Q:F[X]):F[X]:=
 AFK 1 J E*(BO7 P Q*J*P+AlQ P Q*(J.derivative*P+J*P.derivative))+
  AFK 2 J E*AlQ P Q*J*P
noncomputable def Axb (J E P Q:F[X]):FractionRing F[X]:=
 algebraMap F[X] (FractionRing F[X]) (A4D J E P Q)/
  (algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P)
omit [CharP F 2] in
private lemma ι_ne_zero {p:F[X]} (hp:p≠0):
  (algebraMap F[X] (FractionRing F[X]) p)≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr hp
omit [CharP F 2] in
theorem uw1 (J E P Q:F[X]) (Jn:J≠0) (Pn:P≠0):
  Axb J E P Q≠0↔A4D J E P Q≠0:=by
 unfold Axb
 have BSg:algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P≠0:=
  mul_ne_zero (ι_ne_zero Jn) (ι_ne_zero Pn)
 rw[div_ne_zero_iff]
 constructor
 ·intro ⟨h,_⟩ hz
  exact h (by rw[hz,map_zero])
 ·intro h
  exact ⟨ι_ne_zero h,BSg⟩
theorem G2i (x:F) (P Q:F[X]) (Wn:AlQ P Q≠0):
  (AlQ P Q).rootMultiplicity x % 2=0:=by
 have hd:(AlQ P Q).derivative=0:=by
  unfold AlQ
  ext n
  simp only[coeff_derivative,coeff_zero]
  have h2:2∣(n+1)*(n+2):=(Nat.even_mul_succ_self (n+1)).two_dvd
  have hz:(((n+1)*(n+2):ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr h2
  have hmul:((n+1:ℕ):F)*((n+2:ℕ):F)=0:=by
   simpa only [Nat.cast_mul] using hz
  have Q6:((n+1:ℕ):F)+1=((n+2:ℕ):F):=by push_cast;ring
  have Q7:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
  rw[Q6,Q7,mul_assoc,mul_comm ((n+2:ℕ):F),hmul,mul_zero]
 by_contra UA
 have A1z:(AlQ P Q).rootMultiplicity x % 2=1:=by omega
 exact ((u4G x (AlQ P Q) Wn).1 A1z).1 hd
omit [CharP F 2] in
private lemma uxa (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (WU:IsCoprime P Q):
  P.rootMultiplicity x=0∨Q.rootMultiplicity x=0:=by
 by_contra h
 push Not at h
 have hP:X-C x∣P:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff Pn];omega
 have hQ:X-C x∣Q:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff Qn];omega
 exact (irreducible_X_sub_C x).not_isUnit (WU.isUnit_of_dvd' hP hQ)
omit [CharP F 2] in
private lemma u1c (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (WU:IsCoprime P Q):
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
   (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=by
 rcases uxa x Pn Qn WU with h | h
 ·rw[h];simp
 ·rw[h];simp
theorem IBt (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (WU:IsCoprime P Q) (Wn:AlQ P Q≠0):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-1:ℤ)≤((AlQ P Q).rootMultiplicity x:ℤ) - |b|)∧
  (b % 2=0→0≤((AlQ P Q).rootMultiplicity x:ℤ) - |b|):=by
 intro b
 have C9h:=u1c x Pn Qn WU
 have L8:=IES x (P*Q) (mul_ne_zero Pn Qn) Wn
 rw[rootMultiplicity_mul (mul_ne_zero Pn Qn)] at L8
 have h1:((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) -
   ((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) % 2≤
   ((AlQ P Q).rootMultiplicity x:ℤ):=L8.1
 push_cast at h1
 dsimp only[b]
 rw[C9h]
 refine ⟨by omega,?_⟩
 intro hev
 have MDv:((P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ)) % 2=0:=by omega
 omega
theorem IBu (x:F) {P Q:F[X]} (Wn:AlQ P Q≠0):
  let ν:ℤ:=((P+Q).rootMultiplicity x:ℤ)
  ν-ν % 2≤((AlQ P Q).rootMultiplicity x:ℤ):=by
 intro ν
 have A1n:AlQ P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold AlQ
  rw[derivative_mul,derivative_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have AuL:(X-C x) ^ ((P+Q).rootMultiplicity x-1)∣AlQ P Q:=by
  rw[A1n]
  refine dvd_add ?_ ?_
  ·exact dvd_mul_of_dvd_left (K6 x _ _ (pow_rootMultiplicity_dvd _ x)) _
  ·exact dvd_mul_of_dvd_left
    ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd _ x)) _
 have hle:(P+Q).rootMultiplicity x-1≤(AlQ P Q).rootMultiplicity x:=
  (le_rootMultiplicity_iff Wn).mpr AuL
 have hev:=G2i x P Q Wn
 dsimp only[ν]
 omega
omit [CharP F 2] in
theorem G2j (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Rn:Axb J E P Q≠0):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-2:ℤ)≤ord x (Axb J E P Q) - |b|):=by
 intro b
 have CRT:A4D J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have AdN:ord x (Axb J E P Q)=
   ((A4D J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold Axb
  rw[← map_mul,uo4 x CRT (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have C9h:=u1c x Pn Qn WU
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have hP:(X-C x) ^ p∣P:=pow_rootMultiplicity_dvd P x
 have hQ:(X-C x) ^ q∣Q:=pow_rootMultiplicity_dvd Q x
 have L8:(X-C x) ^ (p+q)∣P*Q:=by rw[pow_add];exact mul_dvd_mul hP hQ
 have hW:(X-C x) ^ (p+q-1)∣AlQ P Q:=K6 x _ _ L8
 have hT:(X-C x) ^ (p+q-2)∣BO7 P Q:=by
  unfold BO7
  refine dvd_add ?_ ?_
  ·have h1:=mul_dvd_mul (L6 x p P hP) hQ
   rw[← pow_add] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hP (L6 x q Q hQ)
   rw[← pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
 have K3:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul hJ hP
 have LC:(X-C x) ^ (μ+p-1)∣J.derivative*P+J*P.derivative:=by
  rw[← derivative_mul]
  exact K6 x _ _ K3
 have Lq:(X-C x) ^ (μ+2*p+q-2)∣A4D J E P Q:=by
  unfold A4D
  refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  ·have h1:=mul_dvd_mul hT K3
   rw[← pow_add,← mul_assoc] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hW LC
   rw[← pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
  ·have h3:(X-C x) ^ ((p+q-1)+(μ+p))∣AlQ P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul hW K3
   have h4:(X-C x) ^ ((p+q-1)+(μ+p))∣AFK 2 J E*AlQ P Q*J*P:=by
    have:=dvd_mul_of_dvd_right h3 (AFK 2 J E)
    simpa only [mul_assoc] using this
   exact (pow_dvd_pow _ (by omega)).trans h4
 have hle:=(le_rootMultiplicity_iff CRT).mpr Lq
 dsimp only[b]
 rw[AdN,C9h]
 dsimp only[μ,p,q] at hle
 omega
theorem O1c (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Rn:Axb J E P Q≠0):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((J.rootMultiplicity x:ℤ)-3≤ord x (Axb J E P Q) - |b|):=by
 intro b
 have CRT:A4D J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have AdN:ord x (Axb J E P Q)=
   ((A4D J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold Axb
  rw[← map_mul,uo4 x CRT (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have C9h:=u1c x Pn Qn WU
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have hP:(X-C x) ^ p∣P:=pow_rootMultiplicity_dvd P x
 have hQ:(X-C x) ^ q∣Q:=pow_rootMultiplicity_dvd Q x
 have L8:(X-C x) ^ (p+q)∣P*Q:=by rw[pow_add];exact mul_dvd_mul hP hQ
 have hW:(X-C x) ^ (p+q-1)∣AlQ P Q:=K6 x _ _ L8
 have hT:(X-C x) ^ (p+q-2)∣BO7 P Q:=by
  unfold BO7
  refine dvd_add ?_ ?_
  ·have h1:=mul_dvd_mul (L6 x p P hP) hQ
   rw[← pow_add] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hP (L6 x q Q hQ)
   rw[← pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
 have K3:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul hJ hP
 have LC:(X-C x) ^ (μ+p-1)∣J.derivative*P+J*P.derivative:=by
  rw[← derivative_mul]
  exact K6 x _ _ K3
 have hd1:(X-C x) ^ (μ-1)∣AFK 1 J E:=by
  unfold AFK
  rw[hasseDeriv_one]
  exact dvd_add (dvd_mul_of_dvd_right (K6 x _ _ hJ) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans hJ) _)
 have hd2:(X-C x) ^ (μ-2)∣AFK 2 J E:=by
  unfold AFK
  exact dvd_add (dvd_mul_of_dvd_right (L6 x _ _ hJ) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans hJ) _)
 have Lq:(X-C x) ^ (2*μ+2*p+q-3)∣A4D J E P Q:=by
  unfold A4D
  refine dvd_add ?_ ?_
  ·have h1:=mul_dvd_mul hT K3
   rw[← pow_add,← mul_assoc] at h1
   have h2:=mul_dvd_mul hW LC
   rw[← pow_add] at h2
   have step:(X-C x) ^ (μ+2*p+q-2)∣
      BO7 P Q*J*P+AlQ P Q*(J.derivative*P+J*P.derivative):=
    dvd_add ((pow_dvd_pow _ (by omega)).trans h1) ((pow_dvd_pow _ (by omega)).trans h2)
   have hd:=mul_dvd_mul hd1 step
   rw[←pow_add] at hd
   exact (pow_dvd_pow _ (by omega)).trans hd
  ·have hd:=mul_dvd_mul hd2 (mul_dvd_mul hW K3)
   rw[←pow_add,←pow_add] at hd
   rw[mul_assoc (AFK 2 J E*AlQ P Q),mul_assoc]
   exact (pow_dvd_pow _ (by omega)).trans hd
 have hle:=(le_rootMultiplicity_iff CRT).mpr Lq
 dsimp only[b]
 rw[AdN,C9h]
 dsimp only[μ,p,q] at hle
 omega
theorem u0Q (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Rn:Axb J E P Q≠0)
  (h4:4∣((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-1:ℤ)≤ord x (Axb J E P Q) - |b|)∧
  (J.rootMultiplicity x=0→0≤ord x (Axb J E P Q) - |b|):=by
 intro b
 have CRT:A4D J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have AdN:ord x (Axb J E P Q)=
   ((A4D J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold Axb
  rw[← map_mul,uo4 x CRT (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have C9h:=u1c x Pn Qn WU
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have h4p:4∣p∧4∣q:=by
  rcases uxa x Pn Qn WU with hp0 | hq0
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
 have Si:(X-C x) ^ q∣hasseDeriv 2 Q:=by
  rw[hQV,hkq,uyw];exact dvd_mul_right _ _
 have hP:(X-C x) ^ p∣P:=⟨U,hPU⟩
 have hQ:(X-C x) ^ q∣Q:=⟨V,hQV⟩
 have hW:(X-C x) ^ (p+q)∣AlQ P Q:=by
  unfold AlQ;rw[derivative_mul,pow_add]
  exact dvd_add (mul_dvd_mul hP' hQ) (mul_dvd_mul hP hQ')
 have hT:(X-C x) ^ (p+q)∣BO7 P Q:=by
  unfold BO7;rw[pow_add]
  exact dvd_add (mul_dvd_mul hP2 hQ) (mul_dvd_mul hP Si)
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have K3:(X-C x) ^ (μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul hJ hP
 have Re:(X-C x) ^ (μ-1+p)∣J.derivative*P:=by
  rw[pow_add];exact mul_dvd_mul (K6 x μ J hJ) hP
 have LC:(X-C x) ^ (μ+p)∣J*P.derivative:=by
  rw[pow_add];exact mul_dvd_mul hJ hP'
 have On:(X-C x) ^ (μ-1+2*p+q)∣A4D J E P Q:=by
  unfold A4D
  refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  ·have h1:=mul_dvd_mul hT K3
   rw[← pow_add,← mul_assoc] at h1
   exact (pow_dvd_pow _ (by omega)).trans h1
  ·have h2:=mul_dvd_mul hW (dvd_add Re ((pow_dvd_pow _ (by omega)).trans LC))
   rw[← pow_add] at h2
   exact (pow_dvd_pow _ (by omega)).trans h2
  ·have h3:(X-C x) ^ ((p+q)+(μ+p))∣AlQ P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul hW K3
   have h4':(X-C x) ^ ((p+q)+(μ+p))∣AFK 2 J E*AlQ P Q*J*P:=by
    have:=dvd_mul_of_dvd_right h3 (AFK 2 J E)
    simpa only [mul_assoc] using this
   exact (pow_dvd_pow _ (by omega)).trans h4'
 have Pq:=(le_rootMultiplicity_iff CRT).mpr On
 dsimp only[b]
 refine ⟨?_,?_⟩
 ·rw[AdN,C9h];dsimp only[μ,p,q] at Pq;omega
 ·intro hμ0
  have RK:(X-C x) ^ (2*p+q)∣A4D J E P Q:=by
   unfold A4D
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have h1:=mul_dvd_mul hT hP
    rw[← pow_add] at h1
    have h1':(X-C x) ^ (p+q+p)∣BO7 P Q*J*P:=by
     rw[mul_right_comm];exact dvd_mul_of_dvd_left h1 J
    exact (pow_dvd_pow _ (by omega)).trans h1'
   ·have h2:(X-C x) ^ p∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_right hP' _)
    have h2':=mul_dvd_mul hW h2
    rw[← pow_add] at h2'
    exact (pow_dvd_pow _ (by omega)).trans h2'
   ·have h3:(X-C x) ^ (p+q+p)∣AFK 2 J E*AlQ P Q*J*P:=by
     have:=mul_dvd_mul hW hP
     rw[← pow_add] at this
     have h3':=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left this J) (AFK 2 J E)
     simpa only [mul_assoc,mul_left_comm,mul_comm] using h3'
    exact (pow_dvd_pow _ (by omega)).trans h3
  have Hr3:=(le_rootMultiplicity_iff CRT).mpr RK
  rw[AdN,C9h]
  dsimp only[μ,p,q] at Hr3 hμ0 ⊢
  omega
theorem G2k (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Rn:Axb J E P Q≠0)
  (hJ1:J.rootMultiplicity x=1)
  (Ilj:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))
  (Sm:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=1):
  0≤ord x (Axb J E P Q) -
   |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have CRT:A4D J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have hq0:Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn WU with hp0 | hq0
  ·omega
  ·exact hq0
 have Sq:P.rootMultiplicity x % 4=1:=by omega
 let k:=P.rootMultiplicity x/4
 have L5:P.rootMultiplicity x=4*k+1:=by omega
 set π:F[X]:=X-C x
 have K9:π.derivative=1:=derivative_X_sub_C x
 have LP:∀ u:F[X],(π ^ (4*k)*u).derivative=π ^ (4*k)*u.derivative:=
  uvl x k
 have LR:∀ u:F[X],hasseDeriv 2 (π ^ (4*k)*u)=π ^ (4*k)*hasseDeriv 2 u:=
  uyw x k
 have Mx:∀ u:F[X],hasseDeriv 2 (π*u)=u.derivative+π*hasseDeriv 2 u:=
  G2h x
 obtain ⟨AQ5,hJ_eq⟩:π∣J:=by
  have:=pow_rootMultiplicity_dvd J x;rwa [hJ1,pow_one] at this
 obtain ⟨lN,EZr⟩:π ^ (4*k+1)∣P:=by
  have:=pow_rootMultiplicity_dvd P x;rwa [L5] at this
 have K2:P=π ^ (4*k)*(π*lN):=by rw[EZr];ring
 have hJ':J.derivative=AQ5+π*AQ5.derivative:=by
  rw[hJ_eq,derivative_mul,K9,one_mul]
 have S3:hasseDeriv 2 J=AQ5.derivative+π*hasseDeriv 2 AQ5:=by
  rw[hJ_eq,Mx]
 have hP':P.derivative=π ^ (4*k)*(lN+π*lN.derivative):=by
  rw[K2,LP,derivative_mul,K9,one_mul]
 have hP2:hasseDeriv 2 P=π ^ (4*k)*(lN.derivative+π*hasseDeriv 2 lN):=by
  rw[K2,LR,Mx]
 have L7:AFK 1 J E=E*AQ5+π*(E*AQ5.derivative+AQ5*E.derivative):=by
  unfold AFK;rw[hasseDeriv_one,hJ',hJ_eq];ring
 have Rv:AFK 2 J E=E*AQ5.derivative+π*(E*hasseDeriv 2 AQ5+AQ5*hasseDeriv 2 E):=by
  unfold AFK;rw[S3,hJ_eq];ring
 have hW:AlQ P Q=π ^ (4*k)*(lN*Q+π*(lN.derivative*Q+lN*Q.derivative)):=by
  unfold AlQ;rw[derivative_mul,hP',K2];ring
 have hT:BO7 P Q=π ^ (4*k)*(lN.derivative*Q+π*(hasseDeriv 2 lN*Q+lN*hasseDeriv 2 Q)):=by
  unfold BO7;rw[hP2,K2];ring
 have L9:J.derivative*P+J*P.derivative=
   π ^ (4*k+2)*(AQ5.derivative*lN+AQ5*lN.derivative):=by
  rw[hJ',hP',hJ_eq,K2]
  linear_combination CharTwo.two_eq_zero (R:=F[X])*(π ^ (4*k+1)*AQ5*lN)
 have K3:J*P=π ^ (4*k+2)*(AQ5*lN):=by
  rw[hJ_eq,K2];ring
 let A1:=E*AQ5.derivative+AQ5*E.derivative
 let A2:=E*hasseDeriv 2 AQ5+AQ5*hasseDeriv 2 E
 let Bw:=lN.derivative*Q+lN*Q.derivative
 let Bt:=hasseDeriv 2 lN*Q+lN*hasseDeriv 2 Q
 let K8:=AQ5.derivative*lN+AQ5*lN.derivative
 have NL:A4D J E P Q=
   π ^ (8*k+3)*(
    (E*AQ5)*(Bt*(AQ5*lN)+Bw*K8)+
    A1*((lN.derivative*Q+π*Bt)*(AQ5*lN)+(lN*Q+π*Bw)*K8)+
    (E*AQ5.derivative)*(Bw*(AQ5*lN))+
    A2*((lN*Q+π*Bw)*(AQ5*lN))):=by
  unfold A4D
  rw[mul_assoc (BO7 P Q) J P,mul_assoc (AFK 2 J E*AlQ P Q) J P,
   L7,Rv,hW,hT,L9,K3]
  dsimp only[A1,A2,Bw,Bt,K8]
  linear_combination
   CharTwo.two_eq_zero (R:=F[X])*
    (π ^ (8*k+2)*(E*AQ5 ^ 2*lN*lN.derivative*Q+
     E*AQ5*AQ5.derivative*lN ^ 2*Q))
 have AuL:π ^ (8*k+3)∣A4D J E P Q:=⟨_,NL⟩
 have hle:8*k+3≤(A4D J E P Q).rootMultiplicity x:=
  (le_rootMultiplicity_iff CRT).mpr AuL
 have AdN:ord x (Axb J E P Q)=
   ((A4D J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold Axb
  rw[← map_mul,uo4 x CRT (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have C9h:=u1c x Pn Qn WU
 rw[AdN,C9h,hJ1,hq0,L5]
 omega
theorem M1S (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (En:E≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (hJ1:J.rootMultiplicity x=1) (hE0:E.rootMultiplicity x=0)
  (Ilj:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))
  (Q4:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=2∨
       ((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=3):
  Axb J E P Q≠0:=by
 rw[uw1 J E P Q Jn Pn]
 have hq0:Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn WU with hp0 | hq0
  ·omega
  ·exact hq0
 set π:F[X]:=X-C x
 have Lg:π≠0:=X_sub_C_ne_zero x
 have K9:π.derivative=1:=derivative_X_sub_C x
 have LL:π.eval x=0:=by simp[π]
 obtain ⟨AQ5,hJ_eq,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
 rw[hJ1,pow_one] at hJ_eq
 have Lo:AQ5.eval x≠0:=fun h=>hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have Lw:E.eval x≠0:=fun h=>by
  have:1≤E.rootMultiplicity x:=
   (le_rootMultiplicity_iff En).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have IiL:Q.eval x≠0:=fun h=>by
  have:1≤Q.rootMultiplicity x:=
   (le_rootMultiplicity_iff Qn).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain ⟨lN,EZr,hP₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 have N7:lN.eval x≠0:=fun h=>hP₀_ndvd (dvd_iff_isRoot.mpr h)
 have MT:(E*AQ5 ^ 2*lN ^ 2*Q).eval x≠0:=by
  simp only[eval_mul,eval_pow]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero Lw (pow_ne_zero 2 Lo))
   (pow_ne_zero 2 N7)) IiL
 have hJ':J.derivative=AQ5+π*AQ5.derivative:=by
  rw[hJ_eq,derivative_mul,K9,one_mul]
 have L7:AFK 1 J E=E*AQ5+π*(E*AQ5.derivative+AQ5*E.derivative):=by
  unfold AFK;rw[hasseDeriv_one,hJ',hJ_eq];ring
 let k:=P.rootMultiplicity x/4
 have LP:∀ u:F[X],(π ^ (4*k)*u).derivative=π ^ (4*k)*u.derivative:=
  uvl x k
 have LR:∀ u:F[X],hasseDeriv 2 (π ^ (4*k)*u)=π ^ (4*k)*hasseDeriv 2 u:=
  uyw x k
 rcases Q4 with Ldd | hmod3
 ·have L5:P.rootMultiplicity x=4*k+2:=by omega
  rw[L5] at EZr
  have K2:P=π ^ (4*k)*(π ^ 2*lN):=by rw[EZr];ring
  have hP':P.derivative=π ^ (4*k+2)*lN.derivative:=by
   rw[K2,LP,derivative_mul,derivative_pow,K9,mul_one,map_natCast]
   have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
   rw[h2,zero_mul,zero_mul,zero_add]
   ring
  have hP2:hasseDeriv 2 P=π ^ (4*k)*(lN+π ^ 2*hasseDeriv 2 lN):=by
   rw[K2,LR,IBr]
  have hW:AlQ P Q=π ^ (4*k+2)*(lN.derivative*Q+lN*Q.derivative):=by
   unfold AlQ;rw[derivative_mul,hP',K2];ring
  have hT:BO7 P Q=π ^ (4*k)*(lN*Q+π ^ 2*(hasseDeriv 2 lN*Q+lN*hasseDeriv 2 Q)):=by
   unfold BO7;rw[hP2,K2];ring
  have K3:J*P=π ^ (4*k+3)*(AQ5*lN):=by rw[hJ_eq,K2];ring
  have L9:J.derivative*P+J*P.derivative=
    π ^ (4*k+2)*(AQ5*lN+π*(AQ5.derivative*lN+AQ5*lN.derivative)):=by
   rw[hJ',hP',hJ_eq,K2];ring
  let A1:=E*AQ5.derivative+AQ5*E.derivative
  let Bw:=lN.derivative*Q+lN*Q.derivative
  let Bt:=hasseDeriv 2 lN*Q+lN*hasseDeriv 2 Q
  let K8:=AQ5.derivative*lN+AQ5*lN.derivative
  let ADd:=
   (E*AQ5)*(π*Bt*(AQ5*lN))+
   A1*((lN*Q+π ^ 2*Bt)*(AQ5*lN))+
   (E*AQ5+π*A1)*(Bw*(AQ5*lN+π*K8))+
   π*(AFK 2 J E*Bw*(AQ5*lN))
  have hR:A4D J E P Q=π ^ (8*k+3)*(E*AQ5 ^ 2*lN ^ 2*Q+π*ADd):=by
   unfold A4D
   rw[L7,hT,hW,L9,mul_assoc (π ^ (4*k)*_),mul_assoc (AFK 2 J E*_),K3]
   dsimp only[ADd,A1,Bw,Bt,K8]
   ring
  intro hzero
  rw[hR] at hzero
  have C1O:=(mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ Lg)
  have hev:=congrArg (Polynomial.eval x) C1O
  rw[eval_add,eval_mul (p:=π),LL,zero_mul,add_zero,eval_zero] at hev
  exact MT hev
 ·have L5:P.rootMultiplicity x=4*k+3:=by omega
  rw[L5] at EZr
  have K2:P=π ^ (4*k)*(π ^ 3*lN):=by rw[EZr];ring
  have hP':P.derivative=π ^ (4*k+2)*(lN+π*lN.derivative):=by
   rw[K2,LP,derivative_mul,derivative_pow,K9,mul_one,map_natCast]
   have h3:((3:ℕ):F[X])=1:=by
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero
    push_cast;linear_combination h2
   rw[h3,one_mul]
   ring
  have hP2:hasseDeriv 2 P=π ^ (4*k+1)*(lN+π*lN.derivative+π ^ 2*hasseDeriv 2 lN):=by
   rw[K2,LR,Jom]
   ring
  have hW:AlQ P Q=π ^ (4*k+2)*(lN*Q+π*(lN.derivative*Q+lN*Q.derivative)):=by
   unfold AlQ;rw[derivative_mul,hP',K2];ring
  have hT:BO7 P Q=π ^ (4*k+1)*
    (lN*Q+π*(lN.derivative*Q+π*(hasseDeriv 2 lN*Q+lN*hasseDeriv 2 Q))):=by
   unfold BO7;rw[hP2,K2];ring
  have K3:J*P=π ^ (4*k+4)*(AQ5*lN):=by rw[hJ_eq,K2];ring
  have L9:J.derivative*P+J*P.derivative=
    π ^ (4*k+4)*(AQ5.derivative*lN+AQ5*lN.derivative):=by
   rw[hJ',hP',hJ_eq,K2]
   linear_combination CharTwo.two_eq_zero (R:=F[X])*(π ^ (4*k+3)*AQ5*lN)
  let A1:=E*AQ5.derivative+AQ5*E.derivative
  let Bw:=lN.derivative*Q+lN*Q.derivative
  let Bt:=hasseDeriv 2 lN*Q+lN*hasseDeriv 2 Q
  let K8:=AQ5.derivative*lN+AQ5*lN.derivative
  let ADd:=
   (E*AQ5)*((lN.derivative*Q+π*Bt)*(AQ5*lN))+
   A1*((lN*Q+π*(lN.derivative*Q+π*Bt))*(AQ5*lN))+
   (E*AQ5+π*A1)*((lN*Q+π*Bw)*K8)+
   AFK 2 J E*(lN*Q+π*Bw)*(AQ5*lN)
  have hR:A4D J E P Q=π ^ (8*k+5)*(E*AQ5 ^ 2*lN ^ 2*Q+π*ADd):=by
   unfold A4D
   rw[L7,hT,hW,L9,mul_assoc (π ^ (4*k+1)*_),mul_assoc (AFK 2 J E*_),K3]
   dsimp only[ADd,A1,Bw,Bt,K8]
   ring
  intro hzero
  rw[hR] at hzero
  have C1O:=(mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ Lg)
  have hev:=congrArg (Polynomial.eval x) C1O
  rw[eval_add,eval_mul (p:=π),LL,zero_mul,add_zero,eval_zero] at hev
  exact MT hev
theorem u2H (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Rn:Axb J E P Q≠0)
  (hb0:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0):
  let ν:=(P+Q).rootMultiplicity x
  (1≤ν→(ν:ℤ)-2≤ord x (Axb J E P Q))∧
  (4≤ν→3≤ord x (Axb J E P Q)):=by
 intro ν
 have CRT:A4D J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have N5:P.rootMultiplicity x=0∧Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn WU with hp0 | hq0<;>exact ⟨by omega,by omega⟩
 have AdN:ord x (Axb J E P Q)=
   ((A4D J E P Q).rootMultiplicity x:ℤ)-(J.rootMultiplicity x:ℤ):=by
  unfold Axb
  rw[← map_mul,uo4 x CRT (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn),N5.1]
  push_cast;ring
 have A1n:AlQ P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold AlQ;rw[derivative_mul,derivative_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have Etw:BO7 P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
  unfold BO7;rw[map_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
 let μ:=J.rootMultiplicity x
 have hJ:(X-C x) ^ μ∣J:=pow_rootMultiplicity_dvd J x
 have hJ':(X-C x) ^ (μ-1)∣J.derivative:=K6 x μ J hJ
 have hS:(X-C x) ^ ν∣P+Q:=pow_rootMultiplicity_dvd (P+Q) x
 constructor
 ·intro hν1
  have hW:(X-C x) ^ (ν-1)∣AlQ P Q:=by
   rw[A1n]
   exact dvd_add
    (dvd_mul_of_dvd_left (K6 x ν (P+Q) hS) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hS) _)
  have hT:(X-C x) ^ (ν-2)∣BO7 P Q:=by
   rw[Etw]
   exact dvd_add
    (dvd_mul_of_dvd_left (L6 x ν (P+Q) hS) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 2)).trans hS) _)
  have AuL:(X-C x) ^ (μ+ν-2)∣A4D J E P Q:=by
   unfold A4D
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
   ·have h3:(X-C x) ^ ((ν-1)+μ)∣AlQ P Q*J:=by
     rw[pow_add];exact mul_dvd_mul hW hJ
    have h4:(X-C x) ^ ((ν-1)+μ)∣AFK 2 J E*AlQ P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (AFK 2 J E)) P
     simpa only [mul_assoc] using this
    exact (pow_dvd_pow _ (by omega)).trans h4
  have hle:=(le_rootMultiplicity_iff CRT).mpr AuL
  rw[AdN];dsimp only[μ,ν] at hle ⊢;omega
 ·intro hν4
  obtain ⟨U,hU⟩:(X-C x) ^ 4∣P+Q:=(pow_dvd_pow _ hν4).trans hS
  have hS':(X-C x) ^ 4∣(P+Q).derivative:=by
   rw[hU,show (4:ℕ)=4*1 by decide,uvl]
   exact dvd_mul_right _ _
  have hS2:(X-C x) ^ 4∣hasseDeriv 2 (P+Q):=by
   rw[hU,show (4:ℕ)=4*1 by decide,uyw]
   exact dvd_mul_right _ _
  have Ln:(X-C x) ^ 4∣AlQ P Q:=by
   rw[A1n]
   exact dvd_add (dvd_mul_of_dvd_left hS' _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have hT4:(X-C x) ^ 4∣BO7 P Q:=by
   rw[Etw]
   exact dvd_add (dvd_mul_of_dvd_left hS2 _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have AuL:(X-C x) ^ (μ+3)∣A4D J E P Q:=by
   unfold A4D
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have h1:=dvd_mul_of_dvd_left (mul_dvd_mul hT4 hJ) P
    rw[← pow_add] at h1
    exact (pow_dvd_pow _ (by omega)).trans h1
   ·have h2:(X-C x) ^ (μ-1)∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_left hJ' _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hJ) _)
    have h2':=mul_dvd_mul Ln h2
    rw[← pow_add] at h2'
    exact (pow_dvd_pow _ (by omega)).trans h2'
   ·have h3:(X-C x) ^ (4+μ)∣AlQ P Q*J:=by
     rw[pow_add];exact mul_dvd_mul Ln hJ
    have h4:(X-C x) ^ (4+μ)∣AFK 2 J E*AlQ P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (AFK 2 J E)) P
     simpa only [mul_assoc] using this
    exact (pow_dvd_pow _ (by omega)).trans h4
  have hle:=(le_rootMultiplicity_iff CRT).mpr AuL
  rw[AdN];dsimp only[μ] at hle ⊢;omega
theorem M1U (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (En:E≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Wn:AlQ P Q≠0) (Rz:Axb J E P Q=0)
  (hJ1:J.rootMultiplicity x=1) (hE0:E.rootMultiplicity x=0)
  (hb0:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0):
  let ν:=(P+Q).rootMultiplicity x
  (1≤ν→2≤((AlQ P Q).rootMultiplicity x:ℤ))∧
  (4≤ν→6≤((AlQ P Q).rootMultiplicity x:ℤ)):=by
 intro ν
 have Nn:A4D J E P Q=0:=by
  by_contra UA
  exact (uw1 J E P Q Jn Pn).mpr UA Rz
 have N5:P.rootMultiplicity x=0∧Q.rootMultiplicity x=0:=by
  rcases uxa x Pn Qn WU with hp0 | hq0<;>exact ⟨by omega,by omega⟩
 set π:F[X]:=X-C x
 have Lg:π≠0:=X_sub_C_ne_zero x
 have K9:π.derivative=1:=derivative_X_sub_C x
 have LL:π.eval x=0:=by simp[π]
 obtain ⟨AQ5,hJ_eq,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
 rw[hJ1,pow_one] at hJ_eq
 have Lo:AQ5.eval x≠0:=fun h=>hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have Lw:E.eval x≠0:=fun h=>by
  have:1≤E.rootMultiplicity x:=
   (le_rootMultiplicity_iff En).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have Po:P.eval x≠0:=fun h=>by
  have:1≤P.rootMultiplicity x:=
   (le_rootMultiplicity_iff Pn).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have hJ':J.derivative=AQ5+π*AQ5.derivative:=by
  rw[hJ_eq,derivative_mul,K9,one_mul]
 have L7:AFK 1 J E=E*AQ5+π*(E*AQ5.derivative+AQ5*E.derivative):=by
  unfold AFK;rw[hasseDeriv_one,hJ',hJ_eq];ring
 let A1:=E*AQ5.derivative+AQ5*E.derivative
 have A96:∀ m:ℕ,π ^ m∣BO7 P Q→π ^ m∣AlQ P Q→π ^ (m+1)∣AlQ P Q:=by
  intro m hTm hWm
  obtain ⟨W₀,A1n⟩:=hWm
  obtain ⟨tP,Etw⟩:=hTm
  have A4x:A4D J E P Q=
    π ^ m*(E*AQ5 ^ 2*P*W₀+
     π*((E*AQ5+π*A1)*(tP*AQ5*P+W₀*(AQ5.derivative*P+AQ5*P.derivative))+
      A1*(W₀*AQ5*P)+AFK 2 J E*W₀*AQ5*P)):=by
   unfold A4D
   rw[L7,A1n,Etw,hJ']
   conv_lhs=>
    arg 1;arg 2;arg 1;arg 1;arg 2
    rw[hJ_eq]
   conv_lhs=>
    arg 1;arg 2;arg 2;arg 2;arg 2;arg 1
    rw[hJ_eq]
   conv_lhs=>
    arg 2;arg 1;arg 2
    rw[hJ_eq]
   dsimp only[A1]
   ring
  rw[Nn] at A4x
  have C1O:=(mul_eq_zero.mp A4x.symm).resolve_left (pow_ne_zero m Lg)
  have hev:=congrArg (Polynomial.eval x) C1O
  rw[eval_add,eval_mul (p:=π),LL,zero_mul,add_zero,eval_zero] at hev
  have N8:W₀.eval x=0:=by
   rw[eval_mul] at hev
   rcases mul_eq_zero.mp hev with h1 | h2
   ·exfalso
    simp only[eval_mul,eval_pow] at h1
    exact mul_ne_zero (mul_ne_zero Lw (pow_ne_zero 2 Lo)) Po h1
   ·exact h2
  obtain ⟨AT4,hW₁⟩:=dvd_iff_isRoot.mpr N8
  refine ⟨AT4,?_⟩
  rw[A1n,hW₁];ring
 have T2:=G2i x P Q Wn
 constructor
 ·intro _
  have h1:π ^ 1∣AlQ P Q:=A96 0 (by simp) (by simp)
  have hle:1≤(AlQ P Q).rootMultiplicity x:=(le_rootMultiplicity_iff Wn).mpr h1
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
  have Ln:π ^ 4∣AlQ P Q:=by
   have A1n:AlQ P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
    unfold AlQ;rw[derivative_mul,derivative_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
   rw[A1n]
   exact dvd_add (dvd_mul_of_dvd_left hS' _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have hT4:π ^ 4∣BO7 P Q:=by
   have Etw:BO7 P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
    unfold BO7;rw[map_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
   rw[Etw]
   exact dvd_add (dvd_mul_of_dvd_left hS2 _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have h5:π ^ 5∣AlQ P Q:=A96 4 hT4 Ln
  have hle:5≤(AlQ P Q).rootMultiplicity x:=(le_rootMultiplicity_iff Wn).mpr h5
  omega
omit [CharP F 2] in
theorem Sx1 (J E P Q:F[X])
  (Jn:J≠0) (Pn:P≠0) (Rn:Axb J E P Q≠0):
  Mb (Axb J E P Q)≤
   max ((AFK 1 J E).natDegree:ℤ) ((AFK 2 J E).natDegree:ℤ)+
    (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
 have CRT:A4D J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have AOH:Mb (Axb J E P Q)=
   ((A4D J E P Q).natDegree:ℤ)-((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  unfold Axb
  rw[← map_mul,ufz (ι_ne_zero CRT) (ι_ne_zero (mul_ne_zero Jn Pn)),
   AAJ,AAJ,natDegree_mul Jn Pn]
  push_cast;ring
 rw[AOH]
 let dD:=max (AFK 1 J E).natDegree (AFK 2 J E).natDegree
 have Ilg:(BO7 P Q).natDegree≤P.natDegree+Q.natDegree:=by
  unfold BO7
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·exact natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_hasseDeriv_le 2 P) _)
  ·exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_hasseDeriv_le 2 Q) _)
 have Q3:(AlQ P Q).natDegree≤P.natDegree+Q.natDegree:=by
  unfold AlQ
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have Pe:(J*P).natDegree≤J.natDegree+P.natDegree:=natDegree_mul_le
 have Nz:(J.derivative*P+J*P.derivative).natDegree≤J.natDegree+P.natDegree:=by
  rw[← derivative_mul]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have P7:(A4D J E P Q).natDegree≤dD+(P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
  unfold A4D
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·refine natDegree_mul_le.trans ?_
   have h1:(AFK 1 J E).natDegree≤dD:=le_max_left _ _
   have h2:(BO7 P Q*J*P+AlQ P Q*(J.derivative*P+J*P.derivative)).natDegree≤
     (P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·rw[mul_assoc]
     exact natDegree_mul_le.trans (Nat.add_le_add Ilg Pe)
    ·exact natDegree_mul_le.trans (Nat.add_le_add Q3 Nz)
   omega
  ·have h1:(AFK 2 J E).natDegree≤dD:=le_max_right _ _
   have h2:(AFK 2 J E*AlQ P Q*J*P).natDegree≤
     (AFK 2 J E).natDegree+(AlQ P Q).natDegree+(J*P).natDegree:=by
    rw[mul_assoc (AFK 2 J E*AlQ P Q)]
    exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
   omega
 have BHC:((A4D J E P Q).natDegree:ℤ)≤
   (dD:ℤ)+((P.natDegree:ℤ)+(Q.natDegree:ℤ))+((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  exact_mod_cast P7
 have O2:(dD:ℤ)=max ((AFK 1 J E).natDegree:ℤ) ((AFK 2 J E).natDegree:ℤ):=by
  dsimp only[dD];push_cast;rfl
 linarith only[BHC,O2]
omit [CharP F 2] in
theorem M77 [IsAlgClosed F] (J E P Q:F[X])
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Rn:Axb J E P Q≠0) (S:Finset F)
  (GYO:AAa (Axb J E P Q) ⊆ S)
  (GYM:P.roots.toFinset ⊆ S) (GYN:Q.roots.toFinset ⊆ S):
  (∑ x∈S,(ord x (Axb J E P Q) -
    |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|))≤
   max ((AFK 1 J E).natDegree:ℤ) ((AFK 2 J E).natDegree:ℤ):=by
 rw[Finset.sum_sub_distrib,yA _ S GYO]
 have PL:
   (∑ x∈S, |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|)=
    (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
  have GYR:∀ x∈S,
    |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
     (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=
   fun x _=>u1c x Pn Qn WU
  rw[Finset.sum_congr rfl GYR,Finset.sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,
   ujo P S GYM,ujo Q S GYN]
 rw[PL]
 have AOH:=Sx1 J E P Q Jn Pn Rn
 linarith only[AOH]
theorem utr [PerfectRing F 2] (root:FractionRing F[X]) (rn:root≠0):
  let P:=(ratModel root).num
  let Q:=(ratModel root).denom
  P≠0∧Q≠0∧IsCoprime P Q∧
  (∀ x:F,ord x root=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))∧
  (Ou root≠0→
   AlQ P Q≠0∧
   ∀ x:F,ord x (Ou root/root)=
    ((AlQ P Q).rootMultiplicity x:ℤ) - |ord x root|)∧
  (Ou root=0→∀ x:F,ord x root % 2=0)∧
  (root+1≠0→∀ x:F,ord x root=0→
   ord x (root+1)=((P+Q).rootMultiplicity x:ℤ)):=by
 intro P Q
 have Gb9:ratModel root≠0:=(_root_.map_ne_zero ratModel).mpr rn
 have hP:P≠0:=RatFunc.num_ne_zero Gb9
 have hQ:Q≠0:=(ratModel root).denom_ne_zero
 have BHW:IsCoprime P Q:=(ratModel root).isCoprime_num_denom
 have LI:root=algebraMap F[X] (FractionRing F[X]) P/
   algebraMap F[X] (FractionRing F[X]) Q:=by
  apply ratModel.injective
  rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
  exact (ratModel root).num_div_denom.symm
 have AdN:∀ x:F,ord x root=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ):=
  fun _=>rfl
 refine ⟨hP,hQ,BHW,AdN,?_,?_,?_⟩
 ·intro hdr
  have D20:Ou root=
    algebraMap F[X] (FractionRing F[X]) (AlQ P Q)/
     (algebraMap F[X] (FractionRing F[X]) Q) ^ 2:=by
   rw[LI,uv8 P Q (ι_ne_zero hQ)]
   rfl
  have hWn:AlQ P Q≠0:=by
   intro hz
   apply hdr
   rw[D20,hz,map_zero,zero_div]
  refine ⟨hWn,fun x=>?_⟩
  have Py:Ou root/root=
    algebraMap F[X] (FractionRing F[X]) (AlQ P Q)/
     algebraMap F[X] (FractionRing F[X]) (P*Q):=by
   rw[D20,LI,map_mul]
   field_simp[ι_ne_zero hP,ι_ne_zero hQ]
  rw[Py,uo4 x hWn (mul_ne_zero hP hQ),
   rootMultiplicity_mul (mul_ne_zero hP hQ),AdN x,u1c x hP hQ BHW]
  push_cast;ring
 ·intro Gpw x
  have D20:Ou root=
    algebraMap F[X] (FractionRing F[X]) (AlQ P Q)/
     (algebraMap F[X] (FractionRing F[X]) Q) ^ 2:=by
   rw[LI,uv8 P Q (ι_ne_zero hQ)]
   rfl
  have hW0:(P*Q).derivative=0:=by
   rw[Gpw] at D20
   have h0:algebraMap F[X] (FractionRing F[X]) (AlQ P Q)=0:=
    (div_eq_zero_iff.mp D20.symm).resolve_right (pow_ne_zero 2 (ι_ne_zero hQ))
   have Rf:AlQ P Q=0:=
    (IsFractionRing.injective F[X] (FractionRing F[X])) (by rw[h0,map_zero])
   exact Rf
  by_contra A1z
  have GcV:(P*Q).rootMultiplicity x % 2=1:=by
   rw[rootMultiplicity_mul (mul_ne_zero hP hQ)]
   rw[AdN x] at A1z
   omega
  exact ((u4G x (P*Q) (mul_ne_zero hP hQ)).1 GcV).1 hW0
 ·intro hr1 x h0
  have MZ:root+1=
    algebraMap F[X] (FractionRing F[X]) (P+Q)/
     algebraMap F[X] (FractionRing F[X]) Q:=by
   rw[LI,map_add]
   field_simp[ι_ne_zero hQ]
  have Q1:P+Q≠0:=by
   intro hz;apply hr1;rw[MZ,hz,map_zero,zero_div]
  have hq0:Q.rootMultiplicity x=0:=by
   rcases uxa x hP hQ BHW with hp0 | hq0
   ·rw[AdN x] at h0;omega
   ·exact hq0
  rw[MZ,uo4 x Q1 hQ,hq0,Nat.cast_zero,sub_zero]
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem M40 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.WT B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (i:ℕ):
  4*(2 ^ j*(AFK i J e).natDegree)≤
   8*B.den.natDegree+(ACN (C A.eta) B.num B.den).natDegree:=by
 let ARw:=ACN (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*ARw
 have Dc4:ARw≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=ARw.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.AoP)) Dc4,natDegree_pow,natDegree_C]
  omega
 have Erv:(2:ℕ) ^ (j+2)=2 ^ j*4:=by rw[pow_add];rfl
 have AxE:J ^ (2 ^ (j+2))=LY*e ^ (2 ^ (j+2))+source:=by
  have loc:LY*B.den ^ 4=source+(A.WT B) ^ 4:=B.A1h
  rw[gd,ed,← pow_mul,← pow_mul,← Erv] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have ASi:∀ n:ℕ,LY.coeff n≠0→∃ r:ℕ,n=2 ^ r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have Abb:=IET LY J e source j i ASi AxE
 have BSg:B.den.natDegree=2 ^ j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[BSg,← sd]
 exact Abb
theorem u09 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.WT B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (ON:Finset L):
  4*(∑ x∈ON,uf0 j J x)≤
   4*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let ARw:=ACN (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*ARw
 have Dc4:ARw≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=ARw.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.AoP)) Dc4,natDegree_pow,natDegree_C]
  omega
 have Eug:(2:ℕ) ^ (j+2)=H*4:=by unfold H;rw[pow_add];rfl
 have eq:source=LY*e ^ (2 ^ (j+2))+J ^ (2 ^ (j+2)):=by
  have loc:LY*B.den ^ 4=source+(A.WT B) ^ 4:=B.A1h
  rw[gd,ed,← pow_mul,← pow_mul,← Eug] at loc
  linear_combination -loc-(J ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨low,high,lo,hi,lin,split⟩:=usP (j+2) (by omega)
 have Kw:=IAe (j+2) LY low high J e source ⟨lo,hi⟩ en lin split eq
 have BSg:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have Gb2:4*(H*(J*e).derivative.natDegree)≤4*B.den.natDegree+ARw.natDegree:=by
  have hmul:4*H*(source.natDegree/(2 ^ (j+2)))≤source.natDegree:=by
   have hsc:4*H=2 ^ (j+2):=by rw[Eug,mul_comm]
   rw[hsc]
   exact Nat.mul_div_le _ _
  have Fr7:=Nat.mul_le_mul_left (4*H) Kw
  rw[Nat.mul_add] at Fr7
  have h1:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have h2:4*H*e.natDegree=4*B.den.natDegree:=by rw[BSg];ring
  rw[h1,h2] at Fr7
  omega
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have J0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have e0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[← Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[diff];exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have Etz:=HC7 (J.map jK) (e.map jK) J0 e0 nz ON
 rw[diff,natDegree_map_eq_of_injective hjK] at Etz
 have DnY:
   (∑ x∈ON,uf0 j J x)=
    ((H:ℤ)*(∑ x∈ON,(((J.map jK).rootMultiplicity x:ℤ) -
     ((J.map jK).rootMultiplicity x:ℤ) % 2))):=by
  unfold uf0
  rw[← Finset.mul_sum]
 rw[DnY]
 have Ilb:4*((H:ℤ)*((J*e).derivative.natDegree:ℤ))≤
   4*(B.den.natDegree:ℤ)+(ARw.natDegree:ℤ):=by
  exact_mod_cast Gb2
 have A96:4*((H:ℤ)*(∑ x∈ON,(((J.map jK).rootMultiplicity x:ℤ) -
   ((J.map jK).rootMultiplicity x:ℤ) % 2)))≤
   4*((H:ℤ)*((J*e).derivative.natDegree:ℤ)):=by
  have h4H:(0:ℤ)≤4*(H:ℤ):=by positivity
  have h:=mul_le_mul_of_nonneg_left Etz h4H
  linarith only[h]
 exact A96.trans Ilb
theorem Dmb (i:ℕ) (J e:K[X]):
  AFK i (J.map jK) (e.map jK)=(AFK i J e).map jK:=by
 unfold AFK
 rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hasseDeriv_map,hasseDeriv_map]
theorem G3K (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0)
  (gd:A.WT B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (root:EL) (rn:root≠0)
  (hRn:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (ON:Finset L)
  (GYO:AAa (Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) ⊆ ON)
  (GTi:AAa root ⊆ ON):
  4*((2 ^ j:ℕ):ℤ)*
   (∑ x∈ON,(ord x (Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) -
    |ord x root|))≤
   8*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJn:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have Clh:=utr root rn
 obtain ⟨hPn,hQn,BHW,AdN,_,_,_⟩:=Clh
 have GYM:P.roots.toFinset ⊆ ON:=Finset.subset_union_left.trans GTi
 have GYN:Q.roots.toFinset ⊆ ON:=Finset.subset_union_right.trans GTi
 have ACa:=M77 JL eL P Q hJn hPn hQn BHW hRn ON GYO GYM GYN
 have GYR:(∑ x∈ON,(ord x (Axb JL eL P Q) - |ord x root|))=
   ∑ x∈ON,(ord x (Axb JL eL P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|):=by
  refine Finset.sum_congr rfl (fun x _=>?_)
  rw[AdN x]
 rw[GYR]
 have FKE:=M40 A B j J e gd ed 1
 have FKF:=M40 A B j J e gd ed 2
 have hd1:(AFK 1 JL eL).natDegree=(AFK 1 J e).natDegree:=by
  rw[Dmb,natDegree_map_eq_of_injective hjK]
 have hd2:(AFK 2 JL eL).natDegree=(AFK 2 J e).natDegree:=by
  rw[Dmb,natDegree_map_eq_of_injective hjK]
 rw[hd1,hd2] at ACa
 have h4H:(0:ℤ)≤4*((2 ^ j:ℕ):ℤ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left ACa h4H
 have CfF:4*((2 ^ j:ℕ):ℤ)*
   max ((AFK 1 J e).natDegree:ℤ) ((AFK 2 J e).natDegree:ℤ)≤
   8*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  rcases le_total ((AFK 1 J e).natDegree:ℤ) ((AFK 2 J e).natDegree:ℤ) with h | h
  ·rw[max_eq_right h,mul_assoc];exact_mod_cast FKF
  ·rw[max_eq_left h,mul_assoc];exact_mod_cast FKE
 exact hmul.trans CfF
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
private theorem PR (D:Mt):
  (@Finset.filter I (fun i:I=>D.k i=1) (fun _=>Classical.propDecidable _) Finset.univ).card=D.n1:=by
 unfold Mt.n1
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter]
private theorem Nt (D:Mt):
  (@Finset.filter I (fun i:I=>D.k i=0) (fun _=>Classical.propDecidable _) Finset.univ).card=D.n0:=by
 unfold Mt.n0
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter]
noncomputable def GAu (D:Mt) (x:L):ℤ:=
 -13*udQ D x+28*u5m (fun i=>D.k i=1) x+
  30*u5m (fun i=>D.k i=0) x
theorem S1a (D:Mt) (Kw:∀ i,D.k i≤3) (s:Finset L)
  (ht:uil D⊆s)
  (ho:uwH (fun i=>D.k i=1)⊆s)
  (hz:uwH (fun i=>D.k i=0)⊆s):
  (∑ x∈s,GAu D x)=
   -13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ):=by
 unfold GAu
 simp only[Finset.sum_add_distrib,←Finset.mul_sum]
 rw[uo9 D Kw s ht,M56 _ _ ho,M56 _ _ hz,PR,Nt]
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
private lemma Rh (j:ℕ):((2^j:ℕ):ℤ) % 3≠0:=by
 induction j with
 | zero=>decide
 | succ j ih=>
  rw[pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  omega
lemma M51 (r H:ℤ) (hH3:H % 3≠0):
  (3*r-2*H) % 3≠0:=by omega
lemma BhO (j:ℕ) (hj:4≤j):
  let H:ℤ:=((2^j:ℕ):ℤ)
  16≤H∧16∣H∧H % 3≠0∧(H=16∨H=32∨64≤H):=by
 intro H
 have YF:(16:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) hj
 have AuL:(16:ℕ)∣2^j:=by
  have:2^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,← pow_add,Nat.add_sub_of_le hj]
  exact ⟨2^(j-4),this⟩
 have BVB:j=4∨j=5∨6≤j:=by omega
 refine ⟨by dsimp only[H];exact_mod_cast YF,by dsimp only[H];exact_mod_cast AuL,
  Rh j,?_⟩
 rcases BVB with rfl | rfl | h6
 ·left;decide
 ·right;left;decide
 ·right;right
  have h64:(64:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) h6
  dsimp only[H];exact_mod_cast h64
lemma unj (H G c:ℤ) (hH:16≤H) (hG0:0≤G)
  (AQT:H∣G) (hc:c=G-H*((G/H) % 2)):
  0≤c∧(G=0∨G=H∨2*H≤G)∧
  (2*H≤G→2*G≤3*c∧15*G+12*H≤30*c):=by
 obtain ⟨q,rfl⟩:=AQT
 have AiW:0<H:=by linarith only[hH]
 have hq0:0≤q:=by nlinarith only[AiW,hG0]
 have hdiv:H*q/H=q:=Int.mul_ediv_cancel_left q (ne_of_gt AiW)
 rw[hdiv] at hc
 have N2:q % 2=0∨q % 2=1:=by omega
 refine ⟨?_,?_,?_⟩
 ·rcases N2 with h | h
  ·rw[hc,h];nlinarith only[AiW,hq0]
  ·have hq1:1≤q:=by omega
   rw[hc,h];nlinarith only[AiW,hq1]
 ·have hq3:q=0∨q=1∨2≤q:=by omega
  rcases hq3 with rfl | rfl | h2
  ·left;ring
  ·right;left;ring
  ·right;right;nlinarith only[AiW,h2]
 ·intro h2H
  have hq2:2≤q:=by nlinarith only[AiW,h2H]
  have BVB:q=2∨q=3∨4≤q:=by omega
  rcases BVB with rfl | rfl | h4
  ·rw[hc];norm_num;constructor<;>linarith only[AiW]
  ·rw[hc];norm_num;constructor<;>linarith only[AiW]
  ·rcases N2 with h | h<;>rw[hc,h]<;>constructor<;>nlinarith only[AiW,h4]
lemma uod {kind:ZR} {n:lI}
  (pr:AIk kind n):
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  r=n.AVK+2*n.ABa∧
  0≤n.AI5∧
  -δ≤n.tE∧
  2*w-r-6*δ≤4*n.tE∧
  (2*w>r+2*δ→2*w-r+n.AI5-6*δ≤4*n.tE)∧
  (δ=0→n.RE=1→1≤r)∧
  (δ=0∨δ=1)∧
  (v=0∨v=1)∧
  (v=1→δ=0∧n.leading=1∧w+4≤2*n.tE∧
   1≤r∧n.AGU+4≤2*n.AI5)∧
  (0<n.Np→δ=1→n.RE=1):=by
 intro r w δ v
 have hr:r=n.AVK+2*n.ABa:=by
  have hD:=pr.AmH;have hf:=pr.Zd;dsimp only[r];omega
 have HsC:0≤n.AI5:=by
  have h1:=pr.Bxn;have h2:=pr.CQ7;omega
 have hhp:n.AGU≤2*n.ATJ:=by
  unfold lI.ATJ;omega
 have Sz:n.AGU-2*δ≤2*n.tE:=by
  have h1:=pr.CcU;have h2:=pr.det_eq;dsimp only[δ];omega
 have Etr: -δ≤n.tE:=by
  have:=pr.Bxn;omega
 have CMi:n.Bra=2*w-r:=by
  have h1:=pr.XC;have h2:=pr.BJv;dsimp only[w,r];omega
 have Ep8:2*w>r+2*δ→
   2*w-r+n.AI5-6*δ≤4*n.tE:=by
  intro hgt
  have hsc:=pr.CLx
  rw[CMi] at hsc
  dsimp only[δ] at hgt ⊢
  have:2*w-r-2*kind.lowAllowance≤2*n.AGU-n.AI5:=by
   omega
  omega
 have BQq:2*w-r-6*δ≤4*n.tE:=by
  by_cases hgt:2*w>r+2*δ
  ·have:=Ep8 hgt;omega
  ·omega
 have B1X:δ=0∨δ=1:=by cases kind<;>simp[δ,ZR.lowAllowance]
 have CTn:v=0∨v=1:=by cases kind<;>simp[v,ZR.threeCredit]
 have he1:δ=0→n.RE=1→1≤r:=by
  intro Ap5 he1
  have ho:=pr.uiX
  have hf:=pr.Zd
  have hC:=pr.A1b
  dsimp only[δ] at Ap5
  omega
 have hv1:v=1→δ=0∧n.leading=1∧w+4≤2*n.tE∧
   1≤r∧n.AGU+4≤2*n.AI5:=by
  intro hv1
  have K5:kind= .three:=by cases kind<;>simp_all [v,ZR.threeCredit]
  have Ap5:δ=0:=by subst K5;rfl
  have ha1:=pr.CWL K5
  have hm2:=pr.DPA K5
  have Bv9:=pr.GRj K5
  have hS:=pr.BTx
  have CfD:=pr.det_eq
  have he:=pr.A7M
  have hff:=pr.A0I
  have hy:=pr.A1c
  have hC:=pr.A1b
  have Abb:=pr.GRK K5
  dsimp only[w]
  refine ⟨Ap5,ha1,?_,?_,Abb⟩
  ·omega
  ·omega
 have FlR:0<n.Np→δ=1→n.RE=1:=by
  intro CyY Bds
  have BdI:kind.isNode=1:=by
   cases kind<;>simp_all [δ,ZR.lowAllowance,ZR.isNode]
  have hy1:=pr.BO2 BdI
  rw[ite_eq_left CyY] at hy1
  exact hy1
 exact ⟨hr,HsC,Etr,BQq,Ep8,he1,B1X,CTn,hv1,FlR⟩
lemma ul6 {kind:ZR} {n:lI}
  (pr:AIk kind n) (hG:n.Np=0):
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  0≤n.AVK∧
  0≤r∧
  (δ=1→n.RE=0)∧
  w≤r+δ∧
  (w<0→ -w≤n.tE)∧
  (v=1→2≤r∧w≤0∧(w<0→1-w≤n.tE)):=by
 intro r w δ v
 obtain ⟨hr,_,Etr,_,_,_,B1X,_,hv1,_⟩:=uod pr
 have MP:δ=1→kind.isNode=1:=by
  cases kind<;>simp[δ,ZR.lowAllowance,ZR.isNode]
 have FnN:δ=1→n.RE=0:=by
  intro Bds
  have hy1:=pr.BO2 (MP Bds)
  rw[hG] at hy1
  simpa using hy1
 have ho0:0≤n.AVK:=by
  have hso:=pr.uiX
  have hsf:=pr.Zd
  rcases B1X with Ap5 | Bds
  ·omega
  ·have he0:=FnN Bds
   omega
 have hC0:=pr.A1b
 have hu0:=pr.BmB
 have ha0:=pr.BL8
 have hm0:=pr.Avg
 have hff:=pr.A0I
 have hy:=pr.A1c
 have he:=pr.A7M
 have K4:=pr.Cwn
 have Mp:=pr.Epa
 have C1P:=pr.CCq
 have Bmj:=pr.Cfw
 have FRu:=pr.BJv
 have hsh:n.BQf=n.AVK+n.Ajb+n.ABa-w:=by
  dsimp only[w];omega
 have MN:n.BMB=n.leading-2*w:=by
  rw[C1P];dsimp only[w];omega
 have hr0:0≤r:=by omega
 have Cyb:w≤r+δ:=by
  by_contra hgt
  push Not at hgt
  rcases B1X with Ap5 | Bds
  ·have hK0:0≤n.tE:=by omega
   have Nr:n.BMB<n.tE:=by omega
   have SW:n.BQf≤n.BMB:=by
    have:min n.tE n.BQf≤n.BMB:=K4
    omega
   have M8:n.Ajb=0∧n.ABa=0∧n.middle=0∧
     n.AUI=1∧w=r+1:=by omega
   have hmp:=pr.B84
   have hcf:=pr.umD
   have hsf:=pr.Zd
   have hD:=pr.AmH
   have hwr:=pr.tX
   have Su:=pr.Bxn
   have N4:0≤n.ATJ:=by unfold lI.ATJ;omega
   have Mo:2*n.AXk δ≤r+1:=by
    unfold lI.AXk
    dsimp only[δ] at Ap5 ⊢
    rw[Ap5,M8.2.2.1,hwr,M8.1]
    have:n.AVK=r:=by omega
    omega
   dsimp only[w,δ] at M8 Ap5 Mo ⊢
   rw[Ap5] at hmp Mo
   omega
  ·have hK1: -1≤n.tE:=by omega
   have CqH:n.leading≤2*n.AVK+1+(if 0<n.Ajb then 1 else 0):=by
    have hy0:=pr.D1V (MP Bds)
    split_ifs at hy0 ⊢<;>omega
   have Nr:n.BMB<n.tE:=by
    split_ifs at CqH<;>omega
   have SS:n.BMB<n.BQf:=by
    split_ifs at CqH<;>omega
   have:min n.tE n.BQf≤n.BMB:=K4
   omega
 have Q9:w<0→ -w≤n.tE:=by
  intro Aum
  have:min n.BMB n.BQf≤n.tE:=Mp
  omega
 have Gch:v=1→2≤r∧w≤0∧(w<0→1-w≤n.tE):=by
  intro hv
  have K5:kind= .three:=by cases kind<;>simp_all [v,ZR.threeCredit]
  have BdI:kind.isNode=1:=by subst K5;rfl
  have Ap5:δ=0:=by subst K5;rfl
  have he0:n.RE=0:=by
   have hy1:=pr.BO2 BdI;rw[hG] at hy1;simpa using hy1
  have ha1:=pr.CWL K5
  have hm2:=pr.DPA K5
  have hsf:=pr.Zd
  have ho2:2≤n.AVK:=by omega
  have hr2:2≤r:=by omega
  have Mc:n.AGU=0:=by
   by_contra UA
   have BF6:0<n.AGU:=by have:=pr.Bxn;omega
   have N6:=pr.HR8 BF6
   have hql:=pr.HR9
   rw[BdI,hG] at N6 hql
   dsimp only[δ] at Ap5
   rw[Ap5] at N6 hql
   omega
  have hw0:w≤0:=by
   have hpl:=pr.AEc
   have N4:n.ATJ=0:=by unfold lI.ATJ;rw[Mc];decide
   have hwr:=pr.tX
   dsimp only[δ] at Ap5
   rw[N4,Mc,Ap5,ha1] at hpl
   dsimp only[w]
   omega
  have Q0:w<0→1-w≤n.tE:=by
   intro Aum
   have:min n.BMB n.BQf≤n.tE:=Mp
   omega
  exact ⟨hr2,hw0,Q0⟩
 exact ⟨ho0,hr0,FnN,Cyb,Q9,Gch⟩
lemma unb {kind:ZR} {n:lI}
  (pr:AIk kind n) (hG:0<n.Np)
  (hC:n.Np≤n.ABa):
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  n.Np≤n.Ajb∧
  2*n.Np-δ≤r∧
  w≤r:=by
 intro r w δ
 obtain ⟨hr,_,Etr,_,_,_,B1X,_,_,_⟩:=uod pr
 have hz0:n.kU=0:=by
  rcases pr.A3N with h | h<;>lia
 have SE:=pr.DO0
 have hyd:=pr.AmB
 have huG:n.Np≤n.Ajb:=by lia
 have ho:=pr.uiX
 have F1v:2*n.Np-δ≤r:=by dsimp only[δ];lia
 have Cyb:w≤r:=by
  by_contra hgt
  push Not at hgt
  have C1P:=pr.CCq
  have Bmj:=pr.Cfw
  have FRu:=pr.BJv
  have hff:=pr.A0I
  have hy:=pr.A1c
  have hm:=pr.Avg
  have K4:=pr.Cwn
  have MN:n.BMB=n.leading+2*n.Np-2*w:=by
   rw[C1P];dsimp only[w];lia
  have hsh:n.BQf=n.AVK+n.Ajb+n.ABa-w:=by
   dsimp only[w];lia
  have:min n.tE n.BQf≤n.BMB:=K4
  dsimp only[δ] at B1X Etr F1v ⊢
  lia
 exact ⟨huG,F1v,Cyb⟩
lemma ukb {kind:ZR} {n:lI}
  (pr:AIk kind n) (hG:0<n.Np)
  (hC:n.ABa<n.Np):
  let r:=2*n.Xq+n.RE
  let v:=kind.threeCredit
  n.Ajb=n.ABa∧
  n.AI5=r∧
  0≤r∧
  0<n.Np+n.AOs-n.ABa∧
  (v=1→2≤r):=by
 intro r v
 obtain ⟨hr,HsC,_,_,_,_,_,_,hv1,_⟩:=uod pr
 have hz0:n.kU=0:=by
  rcases pr.A3N with h | h<;>omega
 have hcl:=pr.DZf
 have SE:=pr.DO0
 have hyd:=pr.AmB
 have huC:n.Ajb=n.ABa:=by omega
 have EeK:n.AI5=r:=by have:=pr.tX;omega
 have hv2:v=1→2≤r:=by
  intro hv
  have Abb:=(hv1 hv).2.2.2.2
  have hm0:=pr.Bxn
  omega
 exact ⟨huC,EeK,by omega,by omega,hv2⟩
lemma uwK {kind:ZR} {n:lI}
  (pr:AIk kind n) (S0:8≤n.Np)
  (hwr:2*n.Xq+n.RE<n.Np-n.W4):
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  n.ABa<n.Np∧
  n.Ajb=n.ABa∧
  n.AI5=r∧
  0≤r∧
  ((w=2*n.Np+n.leading-r∧
   n.AGU=w-δ∧
   w≤2*r+δ-4*v∧
   w-3*δ≤2*n.tE∧
   5*w≤4*n.Np+4*r-2*n.RE+5*δ+2∧
   (δ=0→w % 2=1→w+1≤2*n.tE))∨
   (δ=1∧v=0∧w=r+1∧n.tE= -1∧r≤1∧
   0<n.leading+2*n.Np-w-r∧
   0<n.Np+n.AOs-n.ABa)):=by
 intro r w δ v
 have hG:0<n.Np:=by lia
 have hC:n.ABa<n.Np:=by
  by_contra hge
  push Not at hge
  have HsB:=(unb pr hG hge).2.2
  lia
 obtain ⟨huC,EeK,hr0,hLS,_⟩:=ukb pr hG hC
 obtain ⟨hr,_,Etr,_,_,_,B1X,CTn,hv1,_⟩:=uod pr
 have C1P:=pr.CCq
 have Bmj:=pr.Cfw
 have FRu:=pr.BJv
 have MN:n.BMB=n.leading+2*n.Np-2*w:=by
  rw[C1P];dsimp only[w];lia
 have hsh:n.BQf=r-w:=by dsimp only[w];lia
 have K4:=pr.Cwn
 have MM:=pr.DO5
 refine ⟨hC,huC,EeK,hr0,?_⟩
 by_cases EZs:w=2*n.Np+n.leading-r
 ·left
  have ha0:=pr.BL8
  have SF:9≤w:=by lia
  have CMi:n.Bra=2*w-r:=by
   have h1:=pr.XC;dsimp only[w];lia
  have Brw:w-δ≤n.AGU:=by
   have hsc:=pr.CLx
   rw[CMi,EeK] at hsc
   dsimp only[δ] at B1X ⊢
   lia
  have M9:n.ATJ>n.AI5-n.AGU:=by
   unfold lI.ATJ
   dsimp only[δ] at B1X Brw ⊢
   lia
  have hpe:=pr.EGZ M9
  have CRx:n.AGU=w-δ:=by
   dsimp only[w,δ] at EZs Brw B1X ⊢
   lia
  have EI5:w≤2*r+δ-4*v:=by
   have Abb:=pr.CQ7
   rcases CTn with hv0 | hv1'
   ·lia
   ·have ⟨Ap5,_,_,_,h3cap⟩:=hv1 hv1'
    lia
  have h2K:w-3*δ≤2*n.tE:=by
   have hdl:=pr.CcU
   have CfD:=pr.det_eq
   unfold lI.ATJ at hdl
   dsimp only[δ] at CRx ⊢
   lia
  have FnD:δ=0→w % 2=1→w+1≤2*n.tE:=by
   intro Ap5 A1z
   have hdl:=pr.CcU
   have CfD:=pr.det_eq
   unfold lI.ATJ at hdl
   dsimp only[δ] at Ap5 CRx
   rw[Ap5,CRx] at hdl
   lia
  have h5w:5*w≤4*n.Np+4*r-2*n.RE+5*δ+2:=by
   have hmp:=pr.B84
   have hcf:=pr.umD
   have hD:=pr.AmH
   have hsf:=pr.Zd
   have hml:=pr.Avg
   have Abb:=pr.CQ7
   have F1j:4*n.AXk δ≤2*r-n.AGU+2:=by
    unfold lI.AXk lI.ATJ
    dsimp only[δ] at hml ⊢
    lia
   dsimp only[w,r,δ] at hmp F1j CRx ⊢
   lia
  exact ⟨EZs,CRx,EI5,h2K,h5w,FnD⟩
 ·right
  have O0:n.tE=r-w:=by
   have:min n.tE n.BQf≤n.BMB:=K4
   have:min n.tE n.BMB≤n.BQf:=MM
   lia
  have Bds:δ=1:=by lia
  have FKZ:w=r+1:=by lia
  have FJ9:n.tE= -1:=by lia
  have hv0:v=0:=by
   rcases CTn with h | h
   ·exact h
   ·have:=(hv1 h).1;lia
  have Lx:0<n.leading+2*n.Np-w-r:=by
   have:min n.tE n.BQf≤n.BMB:=K4
   lia
  have FHx:r≤1:=by
   have Ls:kind= .one∨kind= .zero:=by
    cases kind<;>simp_all [δ,ZR.lowAllowance]
   have Bv9:0≤11+n.leading+n.RE+4*n.Akp:=by
    rcases Ls with hk | hk
    ·have:=pr.GR4 hk;lia
    ·exact pr.FkH hk
   have hS:=pr.BTx
   have CfD:=pr.det_eq
   have hff:=pr.A0I
   have hy:=pr.A1c
   have hml:=pr.Avg
   have he:=pr.A7M
   have hC0:=pr.A1b
   dsimp only[δ] at Bds
   lia
  exact ⟨Bds,hv0,FKZ,FJ9,FHx,Lx,hLS⟩
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
noncomputable def upA (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (e:K[X]) (AeR:EL):EL:=
 (ext (KT e))^(2^(j-2))*(ext (A.AZE B)*ext (A.BAv B))/AeR
lemma IDe
  (data:A.AFC B r)
  (j:ℕ) (level:4≤j) (e:K[X]) (en:e≠0)
  (Zm:B.den=e^(2^j))
  (AeR root:EL) (BFC:AeR^4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root^(2^(j-4)))
  (rn:root≠0) (hr1:root+1≠0) (x:L)
  (m:ℤ)
  (hz0:(data.pointNumbers x m).kU=0)
  (hLF:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
   ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
   (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
  (hLS:0<(data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
   (data.pointNumbers x m).ABa):
  ord x root=0∧
  0<((ratModel root).num+(ratModel root).denom).rootMultiplicity x∧
  4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
    ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
    (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
   ((data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
    (data.pointNumbers x m).ABa)≤
   ((2^j:ℕ):ℤ)*(((ratModel root).num+(ratModel root).denom).rootMultiplicity x:ℤ):=by
 let u:=upA A B j e AeR
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.ASI
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (KT e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (nzK _ en))
 have cn:AeR≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[← BFC,z,zero_pow (by decide)])
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
 have zEq:((ext (KT e))^(2^(j-2)))^4=ext (KT B.den):=by
  rw[← pow_mul,pw,Zm,map_pow,map_pow]
 have N9:ext (A.AZE B)=ext B.next*ext (A.BGx B):=by
  unfold Ym.AZE;rw[map_mul]
 let K7:E:=KT B.den*((KT (C A.gamma))^2*KT (D.gj 2))*
  (A.DED B)^2*data.S/((A.BAv B)^2*A.AHp B)
 let Kj:E:=KT (A.WT B)*KT A.Ow.den/(A.BGx B)
 have hid:(u+1)^4=ext K7+ext Kj:=by
  have core:=congrArg ext data.fourth_error_identity
  simp only[map_mul,map_add,map_pow] at core
  have val:=S2Q (ext (A.AZE B)) (ext (A.BAv B))
   (ext data.S) (ext (A.AHp B)) (ext (KT B.den))
   ((ext (KT e))^(2^(j-2)))
   (ext ((KT (C A.gamma))^2*KT (D.gj 2))) (ext (A.DED B))
   (ext (KT (A.WT B))) (ext (KT A.Ow.den))
   (ext B.next) (ext (A.BGx B)) AeR
   Vn Sn Yn (lift _ B.next_ne) (lift _ data.terminalCross_ne) zEq BFC N9
   (by simpa only [Ym.AFC.fourthErrA,
     Ym.AFC.fourthErrB,map_mul,map_pow,map_div₀] using core)
  simpa only [u,upA,K7,Kj,map_mul,map_pow,map_div₀] using val
 have hu1:u+1=(root+1)^(2^(j-4)):=by
  dsimp only[u];rw[BG0,add_pow_char_pow _ _ 2 (j-4),one_pow]
 have Mr:u+1≠0:=by rw[hu1];exact pow_ne_zero _ hr1
 have P5:K7≠0:=
  div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nzK _ B.ASI)
   (mul_ne_zero (pow_ne_zero _ (nzK _ (C_ne_zero.mpr A.AoP))) (nzK _ D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B))
 have P6:Kj≠0:=
  div_ne_zero (mul_ne_zero (nzK _ data.Ba0) (nzK _ A.Ow.ASI)) data.terminalCross_ne
 have GWn:ext K7+ext Kj≠0:=by rw[← hid];exact pow_ne_zero 4 Mr
 have N0:ord x (ext K7)=
   (data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
   ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
   (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE):=by
  have heq:K7=data.fourthErrA/(A.BAv B*data.S*A.AHp B):=by
   dsimp only[K7];unfold Ym.AFC.fourthErrA;field_simp
  have h4:=(data.fourth_error_orders x).1
  have hV:ord x (ext (A.BAv B))=
    ord x (ext A.AY2)-2*ord x (ext (A.AZE B)):=by
   unfold Ym.BAv
   rw[map_div₀,map_pow,AOi x (lift _ data.C6Z) (pow_ne_zero 2 Dn),Vj x Dn]
   push_cast;ring
  have hS:ord x (ext data.S)=
    2*ord x (ext A.AY2)+ord x (ext R)-ord x (ext (KT (A.WT B))):=by
   have h1:=congrArg (ord x) (congrArg ext data.EKO)
   have h2:=congrArg (ord x) (congrArg ext data.det)
   have Qv:ext data.S=ext (udG p q r)*ext data.direction:=by
    unfold Ym.AFC.S;rw[map_mul]
   have h3:=congrArg (ord x) Qv
   rw[map_mul,Tp x (lift _ (nzK _ data.Ba0)) (lift _ data.BDp)] at h1
   rw[map_pow,Vj x (lift _ data.C6Z)] at h2
   rw[Tp x (lift _ data.CHH) (lift _ data.BDp)] at h3
   push_cast at h2
   linarith only[h1,h2,h3]
  rw[heq,map_div₀,map_mul,map_mul,
   AOi x (lift _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero Vn Sn) Yn),
   Tp x (mul_ne_zero Vn Sn) Yn,Tp x Vn Sn]
  dsimp only[Ym.AFC.pointNumbers,Ym.AHp] at hz0 ⊢
  linarith only[h4,hV,hS,hz0]
 have N1:ord x (ext Kj)=
   (data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
   (data.pointNumbers x m).ABa:=by
  dsimp only[Kj]
  rw[map_div₀,map_mul,
   AOi x (mul_ne_zero (lift _ (nzK _ data.Ba0)) (lift _ (nzK _ A.Ow.ASI)))
    (lift _ data.terminalCross_ne),
   Tp x (lift _ (nzK _ data.Ba0)) (lift _ (nzK _ A.Ow.ASI))]
  rfl
 have GWi:min (ord x (ext K7)) (ord x (ext Kj))≤ord x ((u+1)^4):=by
  rw[hid];exact ulG x (lift _ P5) (lift _ P6) GWn
 have M5:4*ord x ((u+1)^4)=((2^j:ℕ):ℤ)*ord x (root+1):=by
  rw[Vj x Mr,hu1,Vj x hr1]
  have BUH:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,← pow_add,Nat.add_sub_of_le level]
  have Rd:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast BUH
  rw[Rd];ring
 have Md:0<ord x (root+1):=by
  have P9:0<min (ord x (ext K7)) (ord x (ext Kj)):=by
   rw[lt_min_iff,N0,N1];exact ⟨hLF,hLS⟩
  have AiW:(0:ℤ)<((2^j:ℕ):ℤ):=by positivity
  nlinarith only[P9,GWi,M5,AiW]
 have hb0:ord x root=0:=by
  have heq:(1:EL)+(root+1)=root:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have ha:=uiJ x (one_ne_zero:(1:EL)≠0) hr1 (by simpa only [ord_one] using Md)
  rw[heq,ord_one] at ha
  exact ha.2
 have QL:ord x (root+1)=(((ratModel root).num+(ratModel root).denom).rootMultiplicity x:ℤ):=
  (utr root rn).2.2.2.2.2.2 hr1 x hb0
 rw[QL] at M5 Md
 rw[N0,N1] at GWi
 exact ⟨hb0,by omega,by linarith only[GWi,M5]⟩
lemma utx (data:A.AFC B r)
  (bn:D.gj 1≠0) (qn:q≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  Mb (ext (KT (A.WT B)))=524288+(B.den.natDegree:ℤ)∧
  2*Mb (ext A.AY2)=Mb (udG p q r)∧
  Mb (ext (A.AHp B))=((ACN (C A.eta) B.num B.den).natDegree:ℤ)∧
  Mb (ext R)=Mb R∧
  2*Mb (ext (A.AZE B))=Mb A.P+Mb B.next:=by
 have hG:Mb (ext (KT (A.WT B)))=524288+(B.den.natDegree:ℤ):=by
  rw[uec _ _ (nzK _ data.Ba0),AAJ,
   (A.uln B bn width).2]
  push_cast;ring
 obtain ⟨_,hD,hK⟩:=data.signed_degree_rows bn qn q2 width
 have S5:2*Mb (ext A.AY2)=Mb (udG p q r):=by
  rw[uec _ _ data.C6Z];omega
 have hY:Mb (ext (A.AHp B))=((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[uec _ _ (A.ulL B)]
  unfold Ym.AHp
  exact AAJ _
 have hR:Mb (ext R)=Mb R:=
  uec _ _ data.A3X
 have Rt:2*Mb (ext (A.AZE B))=Mb A.P+Mb B.next:=by
  rw[uec _ _ data.ASI];exact hD
 exact ⟨hG,S5,hY,hR,Rt⟩
lemma u1K
  (data:A.AFC B r)
  (j:ℕ) (level:4≤j) (e:K[X]) (en:e≠0)
  (Zm:B.den=e^(2^j))
  (AeR root:EL) (BFC:AeR^4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root^(2^(j-4)))
  (rn:root≠0) {kind:ZR} (x:L) (m:ℤ)
  (pr:AIk kind (data.pointNumbers x m)):
  ((2^j:ℕ):ℤ)*ord x root=
   4*((data.pointNumbers x m).kU+(data.pointNumbers x m).tE -
    (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE)+
    ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4)):=by
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.ASI
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (KT e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (nzK _ en))
 have cn:AeR≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[← BFC,z,zero_pow (by decide)])
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
 have zEq:((ext (KT e))^(2^(j-2)))^4=ext (KT B.den):=by
  rw[← pow_mul,pw,Zm,map_pow,map_pow]
 have hno:=M6O x (ext (A.AZE B)) (ext (A.BAv B)) (ext data.S)
  (ext (A.AHp B)) (ext (KT B.den)) ((ext (KT e))^(2^(j-2))) AeR
  Dn Vn Sn Yn zn cn zEq BFC
 have P8:ord x (upA A B j e AeR)=((2^(j-4):ℕ):ℤ)*ord x root:=by
  rw[BG0,Vj x rn]
 have Q8:((2^j:ℕ):ℤ)*ord x root=4*(4*(((2^(j-4):ℕ):ℤ)*ord x root)):=by
  have:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,← pow_add,Nat.add_sub_of_le level]
  have hZ:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast this
  rw[hZ];ring
 have hV:=pr.CNO;have hS:=pr.BTx;have CfD:=pr.det_eq
 change 4*ord x (upA A B j e AeR)=_ at hno
 rw[P8] at hno
 dsimp only[Ym.AFC.pointNumbers,Ym.AHp] at hno hV hS CfD ⊢
 linarith only[Q8,hno,hV,hS,CfD]
end GlobalBridge
end
section
lemma Jsb {kind:ZR} {n:lI}
  (pr:AIk kind n) (S0:4≤n.Np)
  (hwr:2*n.Xq+n.RE<n.Np-n.W4):
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  n.ABa<n.Np∧
  n.Ajb=n.ABa∧
  n.AI5=r∧
  0≤r∧
  ((w=2*n.Np+n.leading-r∧
   n.AGU=w-δ∧
   w≤2*r+δ-4*v∧
   w-3*δ≤2*n.tE∧
   5*w≤4*n.Np+4*r-2*n.RE+5*δ+2∧
   (δ=0→w % 2=1→w+1≤2*n.tE))∨
   (δ=1∧v=0∧w=r+1∧n.tE= -1∧r≤1∧
   0<n.leading+2*n.Np-w-r∧
   0<n.Np+n.AOs-n.ABa)):=by
 intro r w δ v
 have hG:0<n.Np:=by lia
 have hC:n.ABa<n.Np:=by
  by_contra hge
  push Not at hge
  have HsB:=(unb pr hG hge).2.2
  lia
 obtain ⟨huC,EeK,hr0,hLS,_⟩:=ukb pr hG hC
 obtain ⟨hr,_,Etr,_,_,_,B1X,CTn,hv1,_⟩:=uod pr
 have C1P:=pr.CCq
 have Bmj:=pr.Cfw
 have FRu:=pr.BJv
 have MN:n.BMB=n.leading+2*n.Np-2*w:=by
  rw[C1P];dsimp only[w];lia
 have hsh:n.BQf=r-w:=by dsimp only[w];lia
 have K4:=pr.Cwn
 have MM:=pr.DO5
 refine ⟨hC,huC,EeK,hr0,?_⟩
 by_cases EZs:w=2*n.Np+n.leading-r
 ·left
  have ha0:=pr.BL8
  have SF:5≤w:=by lia
  have CMi:n.Bra=2*w-r:=by
   have h1:=pr.XC;dsimp only[w];lia
  have Brw:w-δ≤n.AGU:=by
   have hsc:=pr.CLx
   rw[CMi,EeK] at hsc
   dsimp only[δ] at B1X ⊢
   lia
  have M9:n.ATJ>n.AI5-n.AGU:=by
   unfold lI.ATJ
   dsimp only[δ] at B1X Brw ⊢
   lia
  have hpe:=pr.EGZ M9
  have CRx:n.AGU=w-δ:=by
   dsimp only[w,δ] at EZs Brw B1X ⊢
   lia
  have EI5:w≤2*r+δ-4*v:=by
   have Abb:=pr.CQ7
   rcases CTn with hv0 | hv1'
   ·lia
   ·have ⟨Ap5,_,_,_,h3cap⟩:=hv1 hv1'
    lia
  have h2K:w-3*δ≤2*n.tE:=by
   have hdl:=pr.CcU
   have CfD:=pr.det_eq
   unfold lI.ATJ at hdl
   dsimp only[δ] at CRx ⊢
   lia
  have FnD:δ=0→w % 2=1→w+1≤2*n.tE:=by
   intro Ap5 A1z
   have hdl:=pr.CcU
   have CfD:=pr.det_eq
   unfold lI.ATJ at hdl
   dsimp only[δ] at Ap5 CRx
   rw[Ap5,CRx] at hdl
   lia
  have h5w:5*w≤4*n.Np+4*r-2*n.RE+5*δ+2:=by
   have hmp:=pr.B84
   have hcf:=pr.umD
   have hD:=pr.AmH
   have hsf:=pr.Zd
   have hml:=pr.Avg
   have Abb:=pr.CQ7
   have F1j:4*n.AXk δ≤2*r-n.AGU+2:=by
    unfold lI.AXk lI.ATJ
    dsimp only[δ] at hml ⊢
    lia
   dsimp only[w,r,δ] at hmp F1j CRx ⊢
   lia
  exact ⟨EZs,CRx,EI5,h2K,h5w,FnD⟩
 ·right
  have O0:n.tE=r-w:=by
   have:min n.tE n.BQf≤n.BMB:=K4
   have:min n.tE n.BMB≤n.BQf:=MM
   lia
  have Bds:δ=1:=by lia
  have FKZ:w=r+1:=by lia
  have FJ9:n.tE= -1:=by lia
  have hv0:v=0:=by
   rcases CTn with h | h
   ·exact h
   ·have:=(hv1 h).1;lia
  have Lx:0<n.leading+2*n.Np-w-r:=by
   have:min n.tE n.BQf≤n.BMB:=K4
   lia
  have FHx:r≤1:=by
   have Ls:kind= .one∨kind= .zero:=by
    cases kind<;>simp_all [δ,ZR.lowAllowance]
   have Bv9:0≤11+n.leading+n.RE+4*n.Akp:=by
    rcases Ls with hk | hk
    ·have:=pr.GR4 hk;lia
    ·exact pr.FkH hk
   have hS:=pr.BTx
   have CfD:=pr.det_eq
   have hff:=pr.A0I
   have hy:=pr.A1c
   have hml:=pr.Avg
   have he:=pr.A7M
   have hC0:=pr.A1b
   dsimp only[δ] at Bds
   lia
  exact ⟨Bds,hv0,FKZ,FJ9,FHx,Lx,hLS⟩
end
end ProximityPrize.SubmissionBinaryLower.ube
end UnitTDich60
