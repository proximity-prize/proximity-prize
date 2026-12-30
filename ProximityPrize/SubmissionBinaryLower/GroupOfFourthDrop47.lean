import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ubl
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
 short:1000*t+1278*l≤317877000+1210*v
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
noncomputable def mult (x:F)(p:F[X]):ℤ:=p.rootMultiplicity x
lemma uABH (x:F)(p:F[X]):0 ≤ mult x p:=Int.natCast_nonneg _
lemma mult_ord (x:F)(p:F[X]) :
  mult x p=ord x (algebraMap F[X] (FractionRing F[X]) p) :=
 (ord_algebraMap x p).symm
lemma mult_mul (x:F) {p q:F[X]}(a:p≠0)(b:q≠0) :
  mult x (p*q)=mult x p+mult x q:=by
 simp only[mult,rootMultiplicity_mul (mul_ne_zero a b),Nat.cast_add]
lemma mult_pow (x:F) {p:F[X]}(a:p≠0)(k:ℕ) :
  mult x (p^k)=k*mult x p:=by
 rw[mult_ord,map_pow,ord_pow x ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr a) k,← mult_ord]
lemma mult_C (x c:F):mult x (C c)=0:=by simp[mult,rootMultiplicity_C]
lemma uA9H (x:F) {p q r:F[X]}(e:p≠0)(g:q≠0)(i:r≠0)(d:p=q+r) :
  min (mult x q) (mult x r) ≤ mult x p ∧
  (mult x q≠mult x r → mult x p=min (mult x q) (mult x r)):=by
 let f:=algebraMap F[X] (FractionRing F[X])
 have b (a:F[X]) (h:a≠0):f a≠0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr h
 have c:f p=f q+f r:=by rw[d,map_add]
 rw[mult_ord,mult_ord,mult_ord];change min (ord x (f q)) (ord x (f r))≤ord x (f p)∧_;have lt:=u44 x (b _ g) (b _ i) (b _ e) c.symm;dsimp only[f] at lt ⊢;omega
namespace Caps
variable {t l v D u T e:ℤ}
private lemma unpack (b:Caps t l v D u T e) :
  0≤ t∧0≤ l∧0≤ v∧0≤ D∧0≤ u∧0≤ T∧3*v≤ e ∧
  1000*t+1278*l≤317877000+1210*v∧D+2*(l+u)+T≤2*t+4*l-4*v-5 ∧
  e≤3*t-2097156+2*(D+2*(l+u)+T) :=
 ⟨b.t0,b.l0,b.v0,b.D0,b.u0,b.T0,b.high,b.short,b.syz,b.raw⟩
lemma smallWr (b:Caps t l v D u T e)(wr:1000*t+1275*l≤317987000+1200*v)(_top:2*T≤ t+l) {g j p:ℤ}(a:g≤ t+l-2*T)(c:j≤ D+2*(l+u)+2*t-1048576)(d:2*p≤ max (t+2*g+e) (2*t+2*l+2*j)):p<D+2*u+2*v:=by have:=unpack b;omega
lemma uD2C (b:Caps t l v D u T e)(d:1000*t+1266*l≤318269000+1186*v) {a h:ℤ}(c:1000*t+1177*l≤292500000+1094*v+83*e)(f:a≤ t)(g:e≤2*a+t-2097156+2*(D+2*(l+u)+T))(i:D+2*u+2*v≤ h)(j:2*h≤ a+e) :
  0< T∧t< a+2*T∧3*2097152+2*t-5-T<2*a+4*1048575+4*T:=by
 have:=unpack b;omega
end Caps
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
namespace Site
variable {d h e n l u a r A B y s:ℤ}
lemma first (p:Site d h e n l u a r A B y s)(w:ℤ)(j:0≤ w)(g:A+B-1≤ w):d+2*u≤2*w:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,_,_,_,_,_⟩:=p
 by_cases b:0< d
 .have c:=co b
  specialize pole b;have i:0< u → r=0:=fun h=>off h b
  clear co off out;omega
 .have f:d=0:=by omega
  by_cases uu:u=1
  .have h:=out uu f
   omega
  .omega
end Site
section
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma uAPs (n:ℕ)(f:ℕ → F[X]) :
  (∑ ij∈_root_.Finset.HasAntidiagonal.antidiagonal n,f ij.1*f ij.2) =
   if n % 2=0 then (f (n/2)) ^ 2 else 0:=by
 classical
 let s:=_root_.Finset.HasAntidiagonal.antidiagonal n;let d:ℕ × ℕ → ℕ × ℕ:=fun ij=>(ij.2,ij.1)
 have j:∀ ij∈s,d ij∈s:=by
  intro ij hij;rw[_root_.Finset.HasAntidiagonal.mem_antidiagonal] at hij ⊢;dsimp only[d];omega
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
   simp only[c,s,Finset.mem_filter,_root_.Finset.HasAntidiagonal.mem_antidiagonal,Finset.mem_singleton,
    Prod.mk.injEq]
   constructor
   .rintro ⟨h1,h2⟩;omega
   .rintro ⟨rfl,rfl⟩;omega
  rw[l,Finset.sum_singleton,sq]
 .rw[ite_eq_right k]
  have o:c = ∅:=by
   ext ⟨a,b⟩
   simp only[c,s,Finset.mem_filter,_root_.Finset.HasAntidiagonal.mem_antidiagonal,Finset.notMem_empty,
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
  have l:∀ ij∈_root_.Finset.HasAntidiagonal.antidiagonal (i*ℓ),¬ (ℓ∣ij.2) →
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
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij;rw[_root_.Finset.HasAntidiagonal.mem_antidiagonal] at ha;obtain ⟨q,e,_,ha1⟩:=d ij.1 ij.2 ha hd;rw[Finset.mem_range,ha1,Nat.mul_div_cancel _ c];omega
   .intro a ha b hb hab
    have ⟨haa,hda⟩:=Finset.mem_filter.mp ha;have ⟨hbb,hdb⟩:=Finset.mem_filter.mp hb;rw[_root_.Finset.HasAntidiagonal.mem_antidiagonal] at haa hbb;obtain ⟨qa,hqale,ha2,ha1⟩:=d a.1 a.2 haa hda;obtain ⟨qb,hqble,hb2,hb1⟩:=d b.1 b.2 hbb hdb;rw[ha1,hb1,Nat.mul_div_cancel _ c,Nat.mul_div_cancel _ c] at hab;have f:qa=qb:=by omega
    exact Prod.ext (by rw[ha1,hb1,f]) (by rw[ha2,hb2,f])
   .intro k hk
    rw[Finset.mem_range] at hk;refine ⟨(k*ℓ,(i-k)*ℓ),?_,?_⟩
    .rw[Finset.mem_filter,_root_.Finset.HasAntidiagonal.mem_antidiagonal]
     refine ⟨?_,⟨i-k,by ring⟩⟩
     rw[← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    .exact Nat.mul_div_cancel k c
   .intro ij hij
    have ⟨ha,hd⟩:=Finset.mem_filter.mp hij;rw[_root_.Finset.HasAntidiagonal.mem_antidiagonal] at ha;obtain ⟨q,e,h2eq,h1eq⟩:=d ij.1 ij.2 ha hd;have n:ij.1/ℓ=i-q:=by rw[h1eq,Nat.mul_div_cancel _ c]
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
  4*(2 ^ j*(hasseD i J E).natDegree) ≤ max (8*(2 ^ j*E.natDegree)) (4*(2 ^ j*E.natDegree)+source.natDegree):=by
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
 have m:((hasseD i J E) ^ ℓ).natDegree ≤ max (2*(ℓ*E.natDegree)) (ℓ*E.natDegree+source.natDegree):=by
  rw[a]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E ^ ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E) ^ ℓ*source)).trans (max_le d e)
  exact max_le (ha.trans (by omega)) (f.trans (by omega))
 rw[b,o] at m
 have s:4*(2 ^ j*(hasseD i J E).natDegree)=4*2 ^ j*(hasseD i J E).natDegree:=by ring
 have v:4*(2 ^ j*E.natDegree)=4*2 ^ j*E.natDegree:=by ring
 have t:8*(2 ^ j*E.natDegree)=2*(4*2 ^ j*E.natDegree):=by ring
 omega
lemma u2a (P U:F[X])(k i:ℕ)(c:i≤2 ^ k) :
  hasseDeriv i (P ^ (2 ^ k)*U) =
   P ^ (2 ^ k)*hasseDeriv i U +
    if i=2 ^ k then P.derivative ^ (2 ^ k)*U else 0:=by
 have d:0<2 ^ k:=by positivity
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk];rw[Finset.sum_range_succ'];simp only[hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero];rw[add_comm];congr 1;split_ifs with h
 .rw[Finset.sum_eq_single_of_mem (i-1) (Finset.mem_range.mpr (by omega))]
  .have h1:i-1+1=1*2 ^ k:=by omega
   rw[h1,uyv,hasseDeriv_one,one_mul,h,Nat.sub_self,
    hasseDeriv_zero,LinearMap.id_apply]
  .intro a ha han
   have b:=Finset.mem_range.mp ha
   rw[unl k (a+1)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),zero_mul]
 .apply Finset.sum_eq_zero
  intro a ha;have b:=Finset.mem_range.mp ha
  rw[unl k (a+1)
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),zero_mul]
lemma u7w (x:F)(J E:F[X])(g:J≠0)(o:E.eval x≠0)(k:ℕ)(b:2 ^ k∣J.rootMultiplicity x)(c:hasseD (2 ^ k) J E=0) :
  2 ^ (k+1)∣J.rootMultiplicity x:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have m:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff g x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=(dvd_iff_isRoot.mpr (show IsRoot U x from h))
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,b⟩:=b
 by_contra hb
 have ho:d % 2=1:=by
  by_contra hc
  apply hb
  refine ⟨d/2,?_⟩
  rw[b,pow_succ,mul_assoc]
  exact congrArg (fun a:ℕ=>2 ^ k*a) (show d=2*(d/2) by omega)
 let T:=X-C x
 let A:=T ^ (d/2)
 have e:J=A ^ (2 ^ (k+1))*(T ^ (2 ^ k)*U):=by
  change J=(T ^ (d/2)) ^ (2 ^ (k+1))*(T ^ (2 ^ k)*U)
  rw[← mul_assoc,← pow_mul,← pow_add]
  have n:d/2*2 ^ (k+1)+2 ^ k=J.rootMultiplicity x:=by
   rw[b,pow_succ]
   calc
    _=2 ^ k*(2*(d/2)+1):=by ring
    _=_:=congrArg (fun a:ℕ=>2 ^ k*a) (by omega)
  rw[n]
  exact hU
 have l:A ^ (2 ^ (k+1))≠0:=by
  intro hc
  rw[e,hc,zero_mul] at g
  contradiction
 have f:2 ^ k<2 ^ (k+1):=by
  have i:0<2 ^ k:=by positivity
  rw[pow_succ];omega
 unfold hasseD at c
 rw[e,u2a _ _ (k+1) _ f.le,ite_eq_right f.ne,add_zero,
  u2a _ _ k _ le_rfl,ite_eq_left rfl] at c
 have ht:T.derivative=1:=by simp[T]
 rw[ht,one_pow,one_mul,mul_left_comm E,mul_assoc (A ^ _),← mul_add] at c
 have j:=(mul_eq_zero.mp c).resolve_left l
 have i:2 ^ k≠0:=by positivity
 have p:=congrArg (eval x) j
 simp[T,eval_mul,eval_pow,eval_add,eval_sub,zero_pow i,o,m] at p
lemma uAV1 (x:F)(J E:F[X])(b:J≠0)(c:E.eval x≠0)(k:ℕ)(a:∀ i:ℕ,i<k → hasseD (2 ^ i) J E=0) :
  2 ^ k∣J.rootMultiplicity x:=by
 induction k with
 | zero=>simp
 | succ k ih=>exact u7w x J E b c k (ih fun i hi=>a i (by omega)) (a k (by omega))
omit [CharP F 2] in
lemma u0x (x:F)(U:F[X])(n i:ℕ) :
  (X-C x) ^ (n-i)∣hasseDeriv i ((X-C x)^n*U):=by
 induction n generalizing i with
 | zero=>simp
 | succ n ih =>
  rw[pow_succ',mul_assoc]
  cases i with
  | zero=>simp only[Nat.sub_zero,hasseDeriv_zero,LinearMap.id_apply,← mul_assoc,← pow_succ'];exact dvd_mul_right _ _
  | succ i =>
   rw[hasseDeriv_mul];apply Finset.dvd_sum;rintro ⟨a,b⟩ hab;have h:a+b=i+1:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hab;change (X-C x) ^ (n+1-(i+1))∣hasseDeriv a (X-C x)*hasseDeriv b ((X-C x)^n*U);rcases a with _|(_|a)
   .have c:b=i+1:=by omega
    rw[hasseDeriv_zero,LinearMap.id_apply,c];apply dvd_trans (pow_dvd_pow _ (show n+1-(i+1)≤n-(i+1)+1 by omega))
    rw[pow_succ'];exact mul_dvd_mul dvd_rfl (ih _)
   .have c:b=i:=by omega
    rw[c,Nat.succ_sub_succ_eq_sub];exact dvd_mul_of_dvd_right (ih _) _
   .rw[map_sub,hasseDeriv_X _ (by omega),hasseDeriv_C _ _ (by omega)]
    simp
end CharTwoHasse
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4400
namespace Site
variable {d h e n l u a r A B y s v:ℤ}
def u3k (B u e n a v:ℤ):Prop:=
 v=0∨(v=1∧1≤B∧3+u≤e∧n=1∧1≤a)
/-- Retain the order of A and charge marked points only where the pole needs it. -/
lemma uASW (p:Site d h e n l u a r A B y s)(b:u3k B u e n a v):
  5*(d+2*u)+10*v ≤ 4*A+4*e+2*s:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 .have c:=co dd
  specialize pole dd;specialize odd dd;specialize ev dd;have i:0<u → r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0∨n=1 by omega) with rfl|rfl <;>
   rcases (show r=0∨r=1 by omega) with rfl|rfl <;>
   rcases b with hv|⟨hv,he,hn,hn',ha⟩<;>omega
 .have f:d=0:=by omega
  by_cases uu:u=1
  .have g:=out uu f
   rcases b with hv|⟨hv,he,hn,hn',ha⟩<;>omega
  rcases b with hv|⟨hv,he,hn,hn',ha⟩<;>omega
end Site
end
section
open Polynomial ubl ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
local notation "K" => BinaryIRSProfile.Field
private lemma caps66 {t l v D u T e A s:ℤ}(b:Caps t l v D u T e)(c:4*A+3*T≤2*D+4*(l+u)+4*t)(a:26*t+30*l+2*s≤8388648+30*v):
 4*A+4*e+2*s<5*(D+2*u)+10*v:=by
 obtain ⟨t0,l0,v0,D0,u0,T0,h,sh,y,r⟩:=b;linarith only[y,r,c,a]
omit [CharP F 2] [IsAlgClosed F] in
private lemma sum_bound (P:F[X])(s:Finset F):
  (∑ x∈s,mult x P)≤(P.natDegree:ℤ):=by
 simpa only[mult,Nat.cast_sum] using
  (Int.ofNat_le.mpr (uj9 P s))
omit [CharP F 2] in
private lemma sum_exact (P:F[X])(s:Finset F)(a:P.roots.toFinset ⊆ s):
  (∑ x∈s,mult x P)=(P.natDegree:ℤ):=by
 simpa only[mult,Nat.cast_sum] using
  congrArg (fun n:ℕ=> (n:ℤ)) (ujo P s a)
omit [Field F] [CharP F 2] [IsAlgClosed F] in
private lemma sum_mark (a s:Finset F):
  (∑ x∈s,(if x∈a then 1 else 0:ℤ))≤(a.card:ℤ):=by rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one];have b:(s.filter fun x=> x∈a) ⊆ a:=fun x hx=> (Finset.mem_filter.mp hx).2;have c:=Finset.card_le_card b;omega
set_option maxHeartbeats 1950000 in
lemma impossible (i:K →+* F)(δ L O E a A B:F[X])(μ:F)(b:Finset F)(m:A≠0)(n:B≠0)(k:a≠0)(o:E≠0)(q:μ≠0)(j:C μ*a*E=A^4+Ndom.map i*B^4)
  {t v T:ℤ}(cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)(top:2*T≤t+(L.natDegree:ℤ))(l:(a.natDegree:ℤ)≤t)(upper:4*(A.natDegree:ℤ)+3*T≤2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)(f:26*t+30*(L.natDegree:ℤ)+2*(b.card:ℤ)≤8388648+30*v)(P:F[X])(e:(P.natDegree:ℤ)=v)(c:∀x:F,0<mult x P→ mult x P=1∧1≤mult x B ∧
   3+mult x O≤mult x E∧mult x (Ndom.map i)=1∧1≤mult x a)(d: ∀ x:F,∃ h r y:ℤ,
   Site (mult x δ) h (mult x E) (mult x (Ndom.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈b then 1 else 0)):
  False:=by
 have bound:=caps66 cap upper f;let s:=δ.roots.toFinset ∪ O.roots.toFinset ∪ P.roots.toFinset;have ds:=sum_exact δ s (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left);have os:=sum_exact O s (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left);have ps:=sum_exact P s Finset.subset_union_right;have z:=sum_bound E s;have w:=sum_mark b s;have su:=sum_bound A s
 have g (x:F) (_:x∈s):
   5*(mult x δ+2*mult x O)+10*mult x P ≤
    4*mult x A+4*mult x E+2*(if x∈b then 1 else 0:ℤ):=by
  obtain ⟨h,r,y,p⟩:=d x;exact p.uASW ((uABH x P).eq_or_lt.imp Eq.symm (c x))
 have h:=Finset.sum_le_sum g;simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,e] at h;omega
