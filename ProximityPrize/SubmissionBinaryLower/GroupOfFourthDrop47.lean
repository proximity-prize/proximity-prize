import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
structure Caps (t l v D u T e:ℤ):Prop where
 t0:0≤t
 l0:0≤l
 v0:0≤v
 D0:0≤D
 u0:0≤u
 T0:0≤T
 high:3*v≤e
 short:1000*t+1289*l≤310550346+1210*v
 syz:D+2*(l+u)+T≤2*t+4*l-4*v-5
 raw:e≤3*t-2097156+2*(D+2*(l+u)+T)
structure Site (d h e n l u a r A B y s:ℤ):Prop where
 d0:0≤d
 d2:d%2=0
 hk:d+2*u-2*l≤2*h
 e0:0≤e
 node:0≤n∧n≤1
 low:0≤l
 off:0≤u
 disj:l+u≤n
 a0:0≤a
 r0:0 ≤ r
 A0:0≤A
 B0:0≤B
 diff:d+2*(u+l)+a+h-1≤2*A
 value:4*A=e+3*n+2*h-y
 common:0< d → r≤1
 offR:0< u → 0< d → r=0
 pole:0< d → a<2*(d-r) → y=a+4*(r-d)
 out:u=1 → d=0 → a=0 → y=0
 odd:0< d → r=1 → 1≤ a
 even:0< d → r=0 → a≠1
 op:2*a-2+n-4*(n-u-l)≤e
 s0:0 ≤ s
 marked:n=1 → l=0 → 1≤ a → 1≤ s
variable {F:Type*} [Field F]
local notation "K" => BinaryIRSProfile.Field
noncomputable def mult (x:F) (p:F[X]):ℤ:=p.rootMultiplicity x
theorem mult_nonneg (x:F) (p:F[X]):0 ≤ mult x p:=Int.natCast_nonneg _
theorem mult_ord (x:F) (p:F[X]) :
  mult x p=ord x (algebraMap F[X] (FractionRing F[X]) p) :=
 (ord_algebraMap x p).symm
theorem mult_mul (x:F) {p q:F[X]} (pn:p≠0) (qn:q≠0) :
  mult x (p*q)=mult x p+mult x q:=by
 simp only[mult,rootMultiplicity_mul (mul_ne_zero pn qn),Nat.cast_add]
theorem mult_pow (x:F) {p:F[X]} (pn:p≠0) (k:ℕ) :
  mult x (p^k)=k*mult x p:=by
 rw[mult_ord,map_pow,ord_pow x ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr pn) k,← mult_ord]
theorem mult_C (x c:F):mult x (C c)=0:=by
 simp[mult,rootMultiplicity_C]
theorem mult_triangle (x:F) {p q r:F[X]} (pn:p≠0) (qn:q≠0) (rn:r≠0)
  (eq:p=q+r) :
  min (mult x q) (mult x r) ≤ mult x p ∧
  (mult x q≠mult x r → mult x p=min (mult x q) (mult x r)):=by
 let f:=algebraMap F[X] (FractionRing F[X])
 have nz (a:F[X]) (h:a≠0):f a≠0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr h
 have eg:f p=f q+f r:=by rw[eq,map_add]
 rw[mult_ord,mult_ord,mult_ord]
 change min (ord x (f q)) (ord x (f r))≤ord x (f p)∧_
 have lt:=ord_triangle_of_add x (nz _ qn) (nz _ rn) (nz _ pn) eg.symm
 dsimp only[f] at lt ⊢
 omega
namespace Caps
variable {t l v D u T e:ℤ}
private theorem unpack (b:Caps t l v D u T e) :
  0≤ t∧0≤ l∧0≤ v∧0≤ D∧0≤ u∧0≤ T∧3*v≤ e ∧
  1000*t+1289*l≤310550346+1210*v∧D+2*(l+u)+T≤2*t+4*l-4*v-5 ∧
  e≤3*t-2097156+2*(D+2*(l+u)+T) :=
 ⟨b.t0,b.l0,b.v0,b.D0,b.u0,b.T0,b.high,b.short,b.syz,b.raw⟩
theorem smallWr (b:Caps t l v D u T e)
  (sh63:1000*t+1276*l≤310835552+1186*v)
  (_top:2*T≤ t+l) {g j p:ℤ}
  (dg:g≤ t+l-2*T) (dj:j≤ D+2*(l+u)+2*t-1048576)
  (dp:2*p≤ max (t+2*g+e) (2*t+2*l+2*j)):3*p+3*e<3*D+6*u+9*v:=by
 have:=unpack b
 omega
theorem zeroG_large (b:Caps t l v D u T e)
  (sh63:1000*t+1276*l≤310835552+1186*v) {a h:ℤ}
  (cross:1000*t+1200*l≤291000000+1090*v+68*e)
  (ad:a≤ t) (ee:e≤2*a+t-2097156+2*(D+2*(l+u)+T))
  (hd:D+2*u+2*v≤ h) (hh:2*h≤ a+e) :
  0< T∧t< a+2*T∧3*2097152+2*t-5-T<2*a+4*1048575+4*T:=by
 have:=unpack b
 omega
end Caps
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
namespace Site
variable {d h e n l u a r A B y s:ℤ}
theorem first (p:Site d h e n l u a r A B y s) (w:ℤ)
  (wn:0≤ w) (lo:A+B-1≤ w):d+2*u≤2*w:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,_,_,_,_,_⟩:=p
 by_cases dd:0< d
 ·have c:=co dd
  specialize pole dd
  have rr:0< u → r=0:=fun h => off h dd
  clear co off out
  omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have h:=out uu de
   omega
  ·omega
end Site
section
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma sum_antidiagonal_symm_char2 (n:ℕ) (f:ℕ → F[X]) :
  (∑ ij∈_root_.Finset.HasAntidiagonal.antidiagonal n,f ij.1*f ij.2) =
   if n % 2=0 then (f (n/2)) ^ 2 else 0:=by
 classical
 let s:=_root_.Finset.HasAntidiagonal.antidiagonal n
 let swap:ℕ × ℕ → ℕ × ℕ:=fun ij => (ij.2,ij.1)
 have hswap_mem:∀ ij∈s,swap ij∈s:=by
  intro ij hij
  rw[_root_.Finset.HasAntidiagonal.mem_antidiagonal] at hij ⊢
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
  ·have a:=(Finset.mem_filter.mp h).2; omega
  ·have a:=(Finset.mem_filter.mp h).2; omega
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
 have hhi_eq:(∑ ij∈hi,f ij.1*f ij.2) = ∑ ij∈lo,f ij.1*f ij.2:=by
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
 have hsum_split:(∑ ij∈s,f ij.1*f ij.2) = ∑ ij∈eqSet,f ij.1*f ij.2:=by
  rw[← hcov,Finset.sum_union hdisj2,Finset.sum_union hdisj1,hhi_eq,
   CharTwo.add_self_eq_zero,zero_add]
 rw[hsum_split]
 by_cases hev:n % 2=0
 ·rw[ite_eq_left hev]
  have heq_single:eqSet={(n/2,n/2)}:=by
   ext ⟨a,b⟩
   simp only[eqSet,s,Finset.mem_filter,_root_.Finset.HasAntidiagonal.mem_antidiagonal,Finset.mem_singleton,
    Prod.mk.injEq]
   constructor
   ·rintro ⟨h1,h2⟩; omega
   ·rintro ⟨rfl,rfl⟩; omega
  rw[heq_single,Finset.sum_singleton,sq]
 ·rw[ite_eq_right hev]
  have heq_empty:eqSet = ∅:=by
   ext ⟨a,b⟩
   simp only[eqSet,s,Finset.mem_filter,_root_.Finset.HasAntidiagonal.mem_antidiagonal,Finset.notMem_empty,
    iff_false]
   rintro ⟨h1,h2⟩
   omega
  rw[heq_empty,Finset.sum_empty]
theorem hasseDeriv_sq_even (k:ℕ) (p:F[X]) :
  hasseDeriv (2*k) (p ^ 2)=(hasseDeriv k p) ^ 2:=by
 rw[sq,hasseDeriv_mul]
 have h:=sum_antidiagonal_symm_char2 (2*k) (fun i => hasseDeriv i p)
 rw[h]
 have hev:(2*k) % 2=0:=by omega
 rw[ite_eq_left hev,Nat.mul_div_cancel_left k (by decide:0<2)]
theorem hasseDeriv_sq_odd (k:ℕ) (p:F[X]) :
  hasseDeriv (2*k+1) (p ^ 2)=0:=by
 rw[sq,hasseDeriv_mul]
 have h:=sum_antidiagonal_symm_char2 (2*k+1) (fun i => hasseDeriv i p)
 rw[h]
 have hodd:(2*k+1) % 2≠0:=by omega
 rw[ite_eq_right hodd]
theorem hasseDeriv_pow_two_pow_mul (m k:ℕ) (p:F[X]) :
  hasseDeriv (k*2 ^ m) (p ^ (2 ^ m))=(hasseDeriv k p) ^ (2 ^ m):=by
 induction m generalizing k with
 | zero => simp
 | succ m ih =>
  have hpow:2 ^ (m+1)=2*2 ^ m:=by ring
  have hpow':p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[← pow_mul,mul_comm,hpow]
  have hidx:k*2 ^ (m+1)=2*(k*2 ^ m):=by ring
  rw[hpow',hidx,hasseDeriv_sq_even,ih k,← pow_mul,mul_comm (2 ^ m) 2,← hpow]
theorem hasseDeriv_pow_two_pow_of_not_dvd (m n:ℕ) (h:¬ (2 ^ m∣n)) (p:F[X]) :
  hasseDeriv n (p ^ (2 ^ m))=0:=by
 induction m generalizing n with
 | zero => exact (h (one_dvd n)).elim
 | succ m ih =>
  have hpow':p ^ (2 ^ (m+1))=(p ^ (2 ^ m)) ^ 2:=by
   rw[← pow_mul,Nat.pow_succ]
  rw[hpow']
  by_cases hev:n % 2=0
  ·obtain ⟨k,rfl⟩:∃ k,n=2*k:=⟨n/2,by omega⟩
   rw[hasseDeriv_sq_even]
   have hnd:¬ (2 ^ m∣k):=by
    intro hd
    apply h
    obtain ⟨q,rfl⟩:=hd
    exact ⟨q,by ring⟩
   rw[ih k hnd,zero_pow (by decide)]
  ·obtain ⟨k,rfl⟩:∃ k,n=2*k+1:=⟨n/2,by omega⟩
   exact hasseDeriv_sq_odd k _
omit [CharP F 2] in
theorem natDegree_hasseDeriv_le_sub (k:ℕ) (p:F[X]) :
  (hasseDeriv k p).natDegree≤p.natDegree-k:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[hasseDeriv_coeff]
 have hgt:p.natDegree<n+k:=by omega
 rw[coeff_eq_zero_of_natDegree_lt hgt,mul_zero]
omit [CharP F 2] in
theorem natDegree_hasseDeriv_le (k:ℕ) (p:F[X]) :
  (hasseDeriv k p).natDegree≤p.natDegree :=
 (natDegree_hasseDeriv_le_sub k p).trans (Nat.sub_le _ _)
theorem hasseDeriv_X_pow_two_pow (r m:ℕ) (hm:0 < m) :
  hasseDeriv m ((X:F[X]) ^ (2 ^ r))=if m=2 ^ r then 1 else 0:=by
 by_cases heq:m=2 ^ r
 ·subst heq
  rw[ite_eq_left rfl]
  have h1:=hasseDeriv_pow_two_pow_mul r 1 (X:F[X])
  rw[one_mul,hasseDeriv_one,derivative_X,one_pow] at h1
  exact h1
 ·rw[ite_eq_right heq]
  by_cases hlt:m<2 ^ r
  ·apply hasseDeriv_pow_two_pow_of_not_dvd r m _ (X:F[X])
   intro hd
   have hle:=Nat.le_of_dvd hm hd
   omega
  ·have hgt:((X:F[X]) ^ (2 ^ r)).natDegree < m:=by
    rw[natDegree_X_pow]
    omega
   exact hasseDeriv_eq_zero_of_lt_natDegree _ _ hgt
theorem hasseDeriv_linearized_eq_C (M:F[X])
  (hlin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0 < m) :
  hasseDeriv m M=C (M.coeff m):=by
 conv_lhs => rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum]
 have hterm:∀ n∈M.support,
   hasseDeriv m (C (M.coeff n)*(X:F[X]) ^ n)=if m=n then C (M.coeff n) else 0:=by
  intro n hn
  obtain ⟨r,rfl⟩:=hlin n (mem_support_iff.mp hn)
  rw[← smul_eq_C_mul,map_smul,hasseDeriv_X_pow_two_pow r m hm]
  split_ifs with h
  ·rw[smul_eq_C_mul,mul_one]
  ·rw[smul_zero]
 rw[Finset.sum_congr rfl hterm]
 by_cases hmem:m∈M.support
 ·rw[Finset.sum_eq_single m]
  ·simp
  ·intro n _ hne; simp[Ne.symm hne]
  ·intro hm'; exact (hm' hmem).elim
 ·rw[Finset.sum_eq_zero]
  ·rw[notMem_support_iff.mp hmem,map_zero]
  ·intro n hn
   have hne:m≠n:=fun h => hmem (h ▸ hn)
   simp[hne]
theorem hasseDeriv_linearized_natDegree_le_zero (M:F[X])
  (hlin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2 ^ r) (m:ℕ) (hm:0 < m) :
  (hasseDeriv m M).natDegree≤0:=by
 rw[hasseDeriv_linearized_eq_C M hlin m hm,natDegree_C]
noncomputable def hasseD (i:ℕ) (J E:F[X]):F[X] :=
 E*hasseDeriv i J+J*hasseDeriv i E
theorem hasseD_pow_locator_identity (M J E source:F[X]) (m i:ℕ) :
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
 rw[hasseDeriv_pow_two_pow_mul m i J] at h1
 have hprod:hasseDeriv (i*ℓ) (M*E ^ ℓ) =
   ∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ:=by
  rw[hasseDeriv_mul]
  have hzero:∀ ij∈_root_.Finset.HasAntidiagonal.antidiagonal (i*ℓ),¬ (ℓ∣ij.2) →
    hasseDeriv ij.1 M*hasseDeriv ij.2 (E ^ ℓ)=0:=by
   intro ij _ hnd
   rw[hasseDeriv_pow_two_pow_of_not_dvd m ij.2 hnd E,mul_zero]
  have hstep_dvd:∀ a b:ℕ,a+b=i*ℓ → ℓ∣b → ∃ q,q ≤ i∧b=q*ℓ∧a=(i-q)*ℓ:=by
   intro a b hab hd
   obtain ⟨q,rfl⟩:=hd
   have hqle:q ≤ i:=by
    have hle:ℓ*q≤ℓ*i:=by rw[mul_comm ℓ i]; omega
    exact Nat.le_of_mul_le_mul_left hle hℓpos
   refine ⟨q,hqle,mul_comm ℓ q, ?_⟩
   rw[Nat.sub_mul]
   have:q*ℓ ≤ i*ℓ:=Nat.mul_le_mul_right ℓ hqle
   have hcomm:ℓ*q=q*ℓ:=mul_comm ℓ q
   omega
  rw[← Finset.sum_filter_of_ne (p:=fun ij => ℓ∣ij.2)]
  ·refine Finset.sum_bij (fun ij _ => ij.1/ℓ) ?_ ?_ ?_ ?_
   ·intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij
    rw[_root_.Finset.HasAntidiagonal.mem_antidiagonal] at ha
    obtain ⟨q,hqle,_,ha1⟩:=hstep_dvd ij.1 ij.2 ha hd
    rw[Finset.mem_range,ha1,Nat.mul_div_cancel _ hℓpos]
    omega
   ·intro a ha b hb hab
    have ⟨haa,hda⟩:=Finset.mem_filter.mp ha
    have ⟨hbb,hdb⟩:=Finset.mem_filter.mp hb
    rw[_root_.Finset.HasAntidiagonal.mem_antidiagonal] at haa hbb
    obtain ⟨qa,hqale,ha2,ha1⟩:=hstep_dvd a.1 a.2 haa hda
    obtain ⟨qb,hqble,hb2,hb1⟩:=hstep_dvd b.1 b.2 hbb hdb
    rw[ha1,hb1,Nat.mul_div_cancel _ hℓpos,Nat.mul_div_cancel _ hℓpos] at hab
    have hqeq:qa=qb:=by omega
    exact Prod.ext (by rw[ha1,hb1,hqeq]) (by rw[ha2,hb2,hqeq])
   ·intro k hk
    rw[Finset.mem_range] at hk
    refine ⟨(k*ℓ,(i-k)*ℓ), ?_, ?_⟩
    ·rw[Finset.mem_filter,_root_.Finset.HasAntidiagonal.mem_antidiagonal]
     refine ⟨?_,⟨i-k,by ring⟩⟩
     rw[← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    ·exact Nat.mul_div_cancel k hℓpos
   ·intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij
    rw[_root_.Finset.HasAntidiagonal.mem_antidiagonal] at ha
    obtain ⟨q,hqle,h2eq,h1eq⟩:=hstep_dvd ij.1 ij.2 ha hd
    have hdiv:ij.1/ℓ=i-q:=by rw[h1eq,Nat.mul_div_cancel _ hℓpos]
    have hsub:i-(i-q)=q:=by omega
    rw[hdiv,hsub,← h1eq,h2eq,hasseDeriv_pow_two_pow_mul m q E]
  ·intro ij hij hne
   by_contra hnd
   exact hne (hzero ij hij hnd)
 have hsplit_sum :
   (∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ) =
    M*(hasseDeriv i E) ^ ℓ +
    ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ:=by
  rw[Finset.sum_range_succ']
  simp only[zero_mul,hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero,add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
  ·intro k hk; rw[Finset.mem_range] at hk; rw[Finset.mem_Icc]; omega
  ·intro a _ b _ hab; omega
  ·intro k hk; rw[Finset.mem_Icc] at hk; exact ⟨k-1,Finset.mem_range.mpr (by omega),by omega⟩
  ·intro k _; rfl
 rw[hprod,hsplit_sum] at h1
 have hDpow:(hasseD i J E) ^ ℓ =
   E ^ ℓ*(hasseDeriv i J) ^ ℓ+(hasseDeriv i E) ^ ℓ*J ^ ℓ:=by
  unfold hasseD
  rw[add_pow_char_pow _ _ 2 m,mul_pow,mul_pow,mul_comm (J ^ ℓ)]
 rw[hDpow,h1,hloc]
 linear_combination
  CharTwo.two_eq_zero (R:=F[X])*(M*E ^ ℓ*(hasseDeriv i E) ^ ℓ)
theorem hasseD_degree_cap (M J E source:F[X]) (j i:ℕ)
  (hlin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2 ^ r)
  (hloc:J ^ (2 ^ (j+2))=M*E ^ (2 ^ (j+2))+source) :
  4*(2 ^ j*(hasseD i J E).natDegree) ≤ max (8*(2 ^ j*E.natDegree)) (4*(2 ^ j*E.natDegree)+source.natDegree):=by
 let ℓ:=2 ^ (j+2)
 have hℓ:ℓ=4*2 ^ j:=by unfold ℓ; rw[pow_add]; ring
 have hid:=hasseD_pow_locator_identity M J E source (j+2) i hloc
 change (hasseD i J E) ^ ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E) ^ ℓ).natDegree=ℓ*(hasseD i J E).natDegree :=
  natDegree_pow _ _
 have hdeg1:(E ^ ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E ^ ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (E ^ ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow]; exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i E) ^ ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E) ^ ℓ*source).natDegree
    ≤ ((hasseDeriv i E) ^ ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree :=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have hdeg_sum :
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=hasseDeriv_linearized_natDegree_le_zero M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E) ^ ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow]; exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add]; exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3 :
   (E ^ ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E ^ ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E) ^ ℓ).natDegree :=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow]; exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E) ^ ℓ).natDegree ≤ max (2*(ℓ*E.natDegree)) (ℓ*E.natDegree+source.natDegree):=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E ^ ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E) ^ ℓ*source)).trans (max_le hdeg1 hdeg2)
  exact max_le (ha.trans (by omega)) (hdeg3.trans (by omega))
 rw[hdeg_lhs,hℓ] at htot
 have hl1:4*(2 ^ j*(hasseD i J E).natDegree)=4*2 ^ j*(hasseD i J E).natDegree:=by ring
 have hl3:4*(2 ^ j*E.natDegree)=4*2 ^ j*E.natDegree:=by ring
 have hl2:8*(2 ^ j*E.natDegree)=2*(4*2 ^ j*E.natDegree):=by ring
 omega
theorem order43_frob (P U:F[X]) (k i:ℕ) (hi:i≤2 ^ k) :
  hasseDeriv i (P ^ (2 ^ k)*U) =
   P ^ (2 ^ k)*hasseDeriv i U +
    if i=2 ^ k then P.derivative ^ (2 ^ k)*U else 0:=by
 have hp:0<2 ^ k:=by positivity
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 rw[Finset.sum_range_succ']
 simp only[hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero]
 rw[add_comm]
 congr 1
 split_ifs with h
 ·rw[Finset.sum_eq_single_of_mem (i-1) (Finset.mem_range.mpr (by omega))]
  ·have h1:i-1+1=1*2 ^ k:=by omega
   rw[h1,hasseDeriv_pow_two_pow_mul,hasseDeriv_one,one_mul,h,Nat.sub_self,
    hasseDeriv_zero,LinearMap.id_apply]
  ·intro a ha han
   have hh:=Finset.mem_range.mp ha
   rw[hasseDeriv_pow_two_pow_of_not_dvd k (a+1)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),zero_mul]
 ·apply Finset.sum_eq_zero
  intro a ha
  have hh:=Finset.mem_range.mp ha
  rw[hasseDeriv_pow_two_pow_of_not_dvd k (a+1)
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),zero_mul]
theorem order43_step (x:F) (J E:F[X]) (hn:J≠0) (hu:E.eval x≠0)
  (k:ℕ) (hd:2 ^ k∣J.rootMultiplicity x) (hz:hasseD (2 ^ k) J E=0) :
  2 ^ (k+1)∣J.rootMultiplicity x:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu':U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff hn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=(dvd_iff_isRoot.mpr (show IsRoot U x from h))
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=hd
 by_contra hb
 have ho:d % 2=1:=by
  by_contra hc
  apply hb
  refine ⟨d/2, ?_⟩
  rw[hd,pow_succ,mul_assoc]
  exact congrArg (fun a:ℕ => 2 ^ k*a) (show d=2*(d/2) by omega)
 let T:=X-C x
 let A:=T ^ (d/2)
 have heq:J=A ^ (2 ^ (k+1))*(T ^ (2 ^ k)*U):=by
  change J=(T ^ (d/2)) ^ (2 ^ (k+1))*(T ^ (2 ^ k)*U)
  rw[← mul_assoc,← pow_mul,← pow_add]
  have hh:d/2*2 ^ (k+1)+2 ^ k=J.rootMultiplicity x:=by
   rw[hd,pow_succ]
   calc
    _=2 ^ k*(2*(d/2)+1):=by ring
    _=_:=congrArg (fun a:ℕ => 2 ^ k*a) (by omega)
  rw[hh]
  exact hU
 have hnA:A ^ (2 ^ (k+1))≠0:=by
  intro hc
  rw[heq,hc,zero_mul] at hn
  contradiction
 have hlt:2 ^ k<2 ^ (k+1):=by
  have hp:0<2 ^ k:=by positivity
  rw[pow_succ]; omega
 unfold hasseD at hz
 rw[heq,order43_frob _ _ (k+1) _ hlt.le,ite_eq_right hlt.ne,add_zero,
  order43_frob _ _ k _ le_rfl,ite_eq_left rfl] at hz
 have ht:T.derivative=1:=by simp[T]
 rw[ht,one_pow,one_mul,mul_left_comm E,mul_assoc (A ^ _),← mul_add] at hz
 have hcancel:=(mul_eq_zero.mp hz).resolve_left hnA
 have hp:2 ^ k≠0:=by positivity
 have hx:=congrArg (eval x) hcancel
 simp[T,eval_mul,eval_pow,eval_add,eval_sub,zero_pow hp,hu,hu'] at hx
theorem order43_div (x:F) (J E:F[X]) (hn:J≠0) (hu:E.eval x≠0)
  (k:ℕ) (hz:∀ i:ℕ,i<k → hasseD (2 ^ i) J E=0) :
  2 ^ k∣J.rootMultiplicity x:=by
 induction k with
 | zero => simp
 | succ k ih => exact order43_step x J E hn hu k (ih fun i hi => hz i (by omega)) (hz k (by omega))
omit [CharP F 2] in
theorem order43_loss (x:F) (U:F[X]) (n i:ℕ) :
  (X-C x) ^ (n-i)∣hasseDeriv i ((X-C x)^n*U):=by
 induction n generalizing i with
 | zero => simp
 | succ n ih =>
  rw[pow_succ',mul_assoc]
  cases i with
  | zero => simp only[Nat.sub_zero,hasseDeriv_zero,LinearMap.id_apply,← mul_assoc,← pow_succ']; exact dvd_mul_right _ _
  | succ i =>
   rw[hasseDeriv_mul]
   apply Finset.dvd_sum
   rintro ⟨a,b⟩ hab
   have h:a+b=i+1:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hab
   change (X-C x) ^ (n+1-(i+1))∣hasseDeriv a (X-C x)*hasseDeriv b ((X-C x)^n*U)
   rcases a with _|(_|a)
   ·have hb:b=i+1:=by omega
    rw[hasseDeriv_zero,LinearMap.id_apply,hb]
    apply dvd_trans (pow_dvd_pow _ (show n+1-(i+1)≤n-(i+1)+1 by omega))
    rw[pow_succ']
    exact mul_dvd_mul dvd_rfl (ih _)
   ·have hb:b=i:=by omega
    rw[hb,Nat.succ_sub_succ_eq_sub]
    exact dvd_mul_of_dvd_right (ih _) _
   ·rw[map_sub,hasseDeriv_X _ (by omega),hasseDeriv_C _ _ (by omega)]
    simp
end CharTwoHasse
variable {F:Type*} [Field F]
theorem hasseD_loss (x:F) (A B:F[X]) (k:ℕ) (nz:hasseD k A B≠0) :
  mult x A+mult x B-k ≤ mult x (hasseD k A B):=by
 let p:=A.rootMultiplicity x
 let q:=B.rootMultiplicity x
 have ha:=pow_rootMultiplicity_dvd A x
 have hb:=pow_rootMultiplicity_dvd B x
 have bd:(X-C x)^(p+q-k)∣hasseD k A B:=by
  obtain ⟨P,hP⟩:=ha
  obtain ⟨Q,hQ⟩:=hb
  apply dvd_add
  ·have h:(X-C x)^(p-k)∣hasseDeriv k A:=by
    simpa only [p,←hP] using order43_loss x P p k
   apply dvd_trans (pow_dvd_pow _ (show p+q-k≤ q+(p-k) by omega))
   rw[pow_add]
   exact mul_dvd_mul (pow_rootMultiplicity_dvd B x) h
  ·have h:(X-C x)^(q-k)∣hasseDeriv k B:=by
    simpa only [q,←hQ] using order43_loss x Q q k
   apply dvd_trans (pow_dvd_pow _ (show p+q-k≤ p+(q-k) by omega))
   rw[pow_add]
   exact mul_dvd_mul (pow_rootMultiplicity_dvd A x) h
 have:=(le_rootMultiplicity_iff nz).mpr bd
 unfold mult
 dsimp only[p,q] at this
 omega
variable [CharP F 2]
theorem drop_bonus65 (x:F) (A B:F[X]) (nz:hasseD 2 A B≠0)
 (ha:mult x A=4):4≤mult x (hasseD 2 A B):=by
 have p:A.rootMultiplicity x=4:=by unfold mult at ha;omega
 have dv:=pow_rootMultiplicity_dvd A x
 rw[p] at dv
 have der:(X-C x)^4∣hasseDeriv 2 A:=by
  obtain ⟨P,hP⟩:=dv
  rw[hP,hasseDeriv_mul]
  apply Finset.dvd_sum
  intro i hi
  have e:=Finset.mem_antidiagonal.mp hi
  by_cases z:i.1=0
  ·rw[z,hasseDeriv_zero,LinearMap.id_apply];exact dvd_mul_right _ _
  have bad:¬ 2^2∣i.1:=by omega
  rw[show (4:ℕ)=2^2 by decide,hasseDeriv_pow_two_pow_of_not_dvd 2 i.1 bad,zero_mul]
  exact dvd_zero _
 have h:(X-C x)^4∣hasseD 2 A B:=dvd_add (dvd_mul_of_dvd_right der B) (dvd_mul_of_dvd_left dv _)
 have:=(le_rootMultiplicity_iff nz).mpr h
 unfold mult;omega
theorem order_zero (x:F) (A B:F[X]) (an:A≠0) (bn:B≠0) (k:ℕ)
  (hz:∀ i:ℕ,i<k → hasseD (2 ^ i) A B=0)
  (hB:mult x B=0) :
  mult x A % ((2^k:ℕ):ℤ)=0:=by
 have h:B.eval x≠0:=by
  intro e
  have hpos:=(rootMultiplicity_pos bn).mpr (show B.IsRoot x from e)
  unfold mult at hB
  omega
 have:=order43_div x A B an h k hz
 exact Int.emod_eq_zero_of_dvd (by exact_mod_cast this:((2^k:ℕ):ℤ)∣((A.rootMultiplicity x:ℕ):ℤ))
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401Params
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4400
section
variable {F:Type*} [Field F] [CharP F 2]
private theorem lift54 (A B J:F[X]) (bn:B≠0) (eq:J=A*B^3)
  (i:ℕ) (hi:1≤ i) (hu:i≤2)
  (low:∀j:ℕ,1≤j→j< i→hasseDeriv j J=0)
  (hz:hasseD i A B=0):hasseDeriv i J=0:=by
 have r:hasseDeriv i (B*J)=B*hasseDeriv i J+hasseDeriv i B*J:=by
  rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hi)]
  ·simp
  intro j hj jp
  rw[low (i-j) (by have:=Finset.mem_range.mp hj;omega) (by omega),mul_zero]
 have b:B*J=B^(2^2)*A:=by rw[eq];norm_num;ring
 rw[b,order43_frob _ _ _ _ (by norm_num;omega),ite_eq_right (by norm_num;omega),add_zero] at r
 have h0:B^4*hasseDeriv i A=hasseDeriv i B*J:=by
  rw[eq]
  unfold hasseD at hz
  have hh:B*hasseDeriv i A=A*hasseDeriv i B:=by
   rw[eq_neg_of_add_eq_zero_left hz,CharTwo.neg_eq]
  rw[show (4:ℕ)=3+1 by decide,pow_succ,mul_assoc,hh]
  ring
 apply (mul_eq_zero.mp _).resolve_left bn
 rw[show (2:ℕ)^2=4 by decide,h0] at r
 exact add_right_cancel (r.symm.trans (zero_add _).symm)
theorem difference60 (x:F) (A B:F[X]) (an:A≠0) (bn:B≠0)
  (d1:hasseD 1 A B=0) (d2:hasseD 2 A B=0):
  (mult x A-mult x B)%4=0:=by
 let J:=A*B^3
 have jn:J≠0:=mul_ne_zero an (pow_ne_zero _ bn)
 have der (i:ℕ) (hi:1≤ i) (hu:i≤2):hasseDeriv i J=0:=by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
   have low (j:ℕ) (a:1≤j) (b:j< i):=ih j b a (by omega)
   rcases (show i=1∨i=2 by omega) with rfl|rfl
   ·exact lift54 A B J bn rfl _ hi hu low d1
   ·exact lift54 A B J bn rfl _ hi hu low d2
 have flat:mult x J % 4=0:=by
  refine order_zero x J 1 jn one_ne_zero 2 ?_ (by simp[mult])
  intro i hi
  have hp:1≤2^i:=by exact Nat.one_le_pow _ _ (by decide)
  have hl:2^i≤2:=Nat.pow_le_pow_right (by decide:0<2) (by omega:i≤1)
  rw[hasseD,der _ hp hl,hasseDeriv_apply_one _ hp,mul_zero,mul_zero,add_zero]
 rw[show J=A*B^3 from rfl,mult_mul x an (pow_ne_zero _ bn),mult_pow x bn] at flat
 norm_num at flat
 omega
end
namespace Site
variable {d h e n l u a r A B y s v:ℤ}
def Triple54 (B u e n a v:ℤ):Prop:=
 v=0∨(v=1∧1≤B∧3+u≤e∧n=1∧1≤a)
theorem drop2 (p:Site d h e n l u a r A B y s)
  (tri:min (4*A) (n+4*B)≤a+e)
  (tr:Triple54 B u e n a v)
  (flat:B=0→A%2=0) (w:ℤ) (wn:0≤w) (lo:A+B-2≤w)
  (bonus:A=4→4≤w):
  3*(d+2*u)+5*v≤3*e+4*s+2*w+2*(h+l):=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u → r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0∨n=1 by omega) with rfl|rfl <;>
   rcases (show r=0∨r=1 by omega) with rfl|rfl <;>
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
  rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
theorem drop4 (p:Site d h e n l u a r A B y s)
  (tri:min (4*A) (n+4*B)≤a+e)
  (tr:Triple54 B u e n a v)
  (flat:(A-B)%4=0): 6*(d+2*u)+14*v≤5*A+3*B+4*e:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u → r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0∨n=1 by omega) with rfl|rfl <;>
   rcases (show r=0∨r=1 by omega) with rfl|rfl <;>
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
  rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
end Site
end
section
open Polynomial B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
local notation "K" => BinaryIRSProfile.Field
private theorem caps {t l v D u T e A B s:ℤ}
 (b:Caps t l v D u T e) (top:2*T≤t+l)
 (da:4*A+T≤2*D+4*(l+u)+4*t) (db:4*B+T≤2*D+4*(l+u)+4*t-2097152)
 (an:0≤A) (bn:0≤B) (vb:v≤B) (mark:10000000*t+13415600*l+1369100*s≤3286180000000+10668000*v):
 max (8*B) (t+e+4*B)<2*(D+2*u) ∧
 max (8*B) (t+e+4*B)<2*(3*(D+2*u)+5*v-(3*e+4*s+2*t+2*l-T-5)) ∧
 5*A+3*B+4*e<6*(D+2*u)+14*v:=by
 obtain ⟨t0,l0,v0,D0,u0,T0,h,sh,y,r⟩:=b
 refine ⟨max_lt ?_ ?_,max_lt ?_ ?_,?_⟩<;>linarith
omit [CharP F 2] [IsAlgClosed F] in
private theorem ldeg (i:K →+* F):(Ndom.map i).natDegree=2097152:=by
 rw[natDegree_map,locator_degree]
omit [CharP F 2] [IsAlgClosed F] in
private theorem map_lin (i:K →+* F) (M:K[X]) (lin:IsLinearized M)
  (n:ℕ) (nz:(M.map i).coeff n≠0): ∃ r:ℕ,n=2^r:=
 lin n (fun he=> nz (by rw[coeff_map,he,map_zero]))
omit [CharP F 2] [IsAlgClosed F] in
private theorem llin (i:K →+* F) (n:ℕ) (nz:(Ndom.map i).coeff n≠0):
  ∃ r:ℕ,n=2^r:=
 map_lin i Ndom (Eq.mp (congrArg IsLinearized subDomPoly_21)
  (subDomPoly_linearized_and_coeff1 21 le_rfl).1) n nz
omit [CharP F 2] [IsAlgClosed F] in
private theorem lower (i:K →+* F) (a E A B:F[X]) (μ:F) (bn:B≠0)
  (pell:C μ*a*E=A^4+Ndom.map i*B^4)
  {t v T D l u:ℤ} (cap:Caps t l v D u T E.natDegree)
  (ad:(a.natDegree:ℤ)≤t) (da:4*(A.natDegree:ℤ)+T≤2*D+4*(l+u)+4*t):
  4*(B.natDegree:ℤ)+T≤2*D+4*(l+u)+4*t-2097152:=by
 have ln:Ndom.map i≠0:=by
  intro e
  have:=ldeg i
  rw[e,natDegree_zero] at this
  omega
 have ee:Ndom.map i*B^4=C μ*a*E-A^4:=by rw[pell,add_sub_cancel_left]
 have bd:=(natDegree_sub_le (C μ*a*E) (A^4))
 rw[←ee,natDegree_mul ln (pow_ne_zero _ bn),ldeg,natDegree_pow,natDegree_pow] at bd
 have pc:=natDegree_mul_le (p:=C μ*a) (q:=E)
 have pd:=natDegree_mul_le (p:=C μ) (q:=a)
 rw[natDegree_C] at pd
 obtain ⟨t0,l0,v0,D0,u0,T0,h,s,y,r⟩:=cap
 omega
omit [IsAlgClosed F] in
private theorem cost (i:K →+* F) (a E A B:F[X]) (μ:F)
  (pell:C μ*a*E=A^4+Ndom.map i*B^4)
  {t:ℤ} (ad:(a.natDegree:ℤ)≤t) (k:ℕ):
  4*((hasseD k A B).natDegree:ℤ)≤max (8*(B.natDegree:ℤ)) (t+E.natDegree+4*(B.natDegree:ℤ)):=by
 have rel:A^(2^(0+2:ℕ))=Ndom.map i*B^(2^(0+2:ℕ))+C μ*a*E:=by
  rw[show 2^(0+2:ℕ)=(4:ℕ) by decide,pell,add_comm (_*B^_),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have cd:=hasseD_degree_cap _ _ _ _ 0 k (llin i) rel
 simp only[pow_zero,one_mul] at cd
 have pc:=natDegree_mul_le (p:=C μ*a) (q:=E)
 have pd:=natDegree_mul_le (p:=C μ) (q:=a)
 rw[natDegree_C] at pd
 omega
omit [CharP F 2] [IsAlgClosed F] in
private theorem sum_bound (P:F[X]) (s:Finset F):
  (∑ x∈s,mult x P)≤(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  (Int.ofNat_le.mpr (sum_multiplicities_le_degree P s))
omit [CharP F 2] in
private theorem sum_exact (P:F[X]) (s:Finset F) (ss:P.roots.toFinset ⊆ s):
  (∑ x∈s,mult x P)=(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  congrArg (fun n:ℕ=> (n:ℤ)) (sum_multiplicities_eq_degree P s ss)
omit [Field F] [CharP F 2] [IsAlgClosed F] in
private theorem sum_mark (marked s:Finset F):
  (∑ x∈s,(if x∈marked then 1 else 0:ℤ))≤(marked.card:ℤ):=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have ss:(s.filter fun x=> x∈marked) ⊆ marked:=fun x hx=> (Finset.mem_filter.mp hx).2
 have sm':=Finset.card_le_card ss
 omega
omit [CharP F 2] [IsAlgClosed F] in
private theorem site_tri (i:K →+* F) (a E A B:F[X]) (μ:F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+Ndom.map i*B^4) (x:F):
  min (4*mult x A) (mult x (Ndom.map i)+4*mult x B)≤mult x a+mult x E:=by
 have ln:Ndom.map i≠0:=by
  intro e
  have:=ldeg i
  rw[e,natDegree_zero] at this
  omega
 have cn:=C_ne_zero.mpr mn
 have hh:=(mult_triangle x (mul_ne_zero (mul_ne_zero cn aa) en) (pow_ne_zero 4 an)
  (mul_ne_zero ln (pow_ne_zero 4 bn)) pell).1
 rw[mult_mul x (mul_ne_zero cn aa) en,mult_mul x cn aa,mult_C,zero_add,
  mult_pow x an,mult_mul x ln (pow_ne_zero 4 bn),mult_pow x bn] at hh
 norm_num only [Nat.cast_ofNat] at hh
 exact hh
set_option maxHeartbeats 1950000 in
theorem impossible (i:K →+* F) (δ L O E a A B:F[X]) (μ:F) (marked:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+Ndom.map i*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T≤t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)≤t)
  (upper:4*(A.natDegree:ℤ)+T≤2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (mark:10000000*t+13415600*(L.natDegree:ℤ)+1369100*(marked.card:ℤ)≤3286180000000+10668000*v)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P→ mult x P=1∧1≤mult x B ∧
   3+mult x O≤mult x E∧mult x (Ndom.map i)=1∧1≤mult x a)
  (H₀:F[X]) (lim:2*(H₀.natDegree:ℤ)+5+T≤2*t+2*(L.natDegree:ℤ))
  (sites: ∀ x:F,∃ r y:ℤ,
   Site (mult x δ) (mult x H₀-mult x L) (mult x E) (mult x (Ndom.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)):
  False:=by
 have db:=lower i a E A B μ bn pell cap ad upper

 let s:=δ.roots.toFinset ∪ O.roots.toFinset ∪ P.roots.toFinset
 have ds:=sum_exact δ s (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
 have os:=sum_exact O s (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
 have ps:=sum_exact P s Finset.subset_union_right
 have ls:=sum_bound L s
 have es:=sum_bound E s
 have ms:=sum_mark marked s
 have su:=sum_bound A s
 have sv:=sum_bound B s
 have hx:=sum_bound H₀ s
 have vb:v≤(B.natDegree:ℤ):=by
  have k (x:F) (_:x∈s):mult x P≤mult x B:=by
   by_cases pos:0<mult x P
   ·obtain ⟨a,b,_⟩:=triple x pos;omega
   have:=mult_nonneg x B;omega
  have h:=Finset.sum_le_sum k
  rw[ps,degP] at h
  exact h.trans sv
 obtain ⟨first,second,last⟩:=caps cap top upper db (Int.natCast_nonneg _) (Int.natCast_nonneg _) vb mark
 have step1:hasseD 1 A B=0:=by
  by_contra hn
  have bd:=cost i a E A B μ pell ad 1
  have su:=sum_bound (hasseD 1 A B) s
  have est (x:F) (_:x∈s):
    mult x δ+2*mult x O≤2*mult x (hasseD 1 A B):=by
   obtain ⟨r,y,p⟩:=sites x
   exact p.first _ (mult_nonneg x _) (hasseD_loss x A B 1 hn)
  have h:=Finset.sum_le_sum est
  rw[Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ds,os] at h
  omega
 have tri (x:F):Site.Triple54 (mult x B) (mult x O) (mult x E) (mult x (Ndom.map i)) (mult x a) (mult x P) :=
  (mult_nonneg x P).eq_or_lt.imp Eq.symm (triple x)
 have step2:hasseD 2 A B=0:=by
  by_contra hn
  have bd:=cost i a E A B μ pell ad 2
  have sf:=sum_bound (hasseD 2 A B) s
  have est (x:F) (_:x∈s):
    3*(mult x δ+2*mult x O)+5*mult x P≤3*mult x E+4*(if x∈marked then 1 else 0:ℤ)+2*mult x (hasseD 2 A B)+2*mult x H₀:=by
   obtain ⟨r,y,p⟩:=sites x
   rw[show 2*mult x H₀=2*(mult x H₀-mult x L+mult x L) by ring]
   apply p.drop2 (site_tri i a E A B μ an bn aa en mn pell x) (tri x) _ _ (mult_nonneg x _) (hasseD_loss x A B 2 hn) (drop_bonus65 x A B hn)
   refine order_zero x A B an bn 1 ?_
   intro j hj
   have:j=0:=by omega
   subst j
   exact step1
  have h:=Finset.sum_le_sum est
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at h
  omega
 have est (x:F) (_:x∈s):
   6*(mult x δ+2*mult x O)+14*mult x P≤5*mult x A+3*mult x B+4*mult x E:=by
  obtain ⟨r,y,p⟩:=sites x
  exact p.drop4 (site_tri i a E A B μ an bn aa en mn pell x) (tri x) (difference60 x A B an bn step1 step2)
 have h:=Finset.sum_le_sum est
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at h
 omega
