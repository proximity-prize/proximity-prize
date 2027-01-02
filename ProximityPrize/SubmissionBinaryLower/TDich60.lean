import ProximityPrize.SubmissionBinaryLower.BetaKOne42
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalNormalized6407
set_option Elab.async false
set_option linter.all false
section UnitGroupOfNativeAlphaTerminalTransportBonuses6407
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl lY Fl ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma drz(n:ℕ)(f:ℕ->F[X]):
  (∑ c∈Finset.antidiagonal n,f c.1*f c.2) =
   if n % 2=0 then (f (n/2))^2 else 0:=by
 classical
 let s:=Finset.antidiagonal n
 let g:ℕ×ℕ->ℕ×ℕ:=fun c=>(c.2,c.1)
 have k:∀ c∈s,g c∈s:=by
  intro c p
  rw[Finset.mem_antidiagonal] at p ⊢
  dsimp only[g]
  omega
 have j:∀ c,g (g c)=c:=fun⟨_,_⟩ => rfl
 let z:=s.filter (fun c=>c.1 < c.2)
 let y:=s.filter (fun c=>c.2 < c.1)
 let d:=s.filter (fun c=>c.1=c.2)
 have q:Disjoint z y:=by
  rw[Finset.disjoint_left]
  intro c u v
  have a:=(Finset.mem_filter.mp u).2
  have b:=(Finset.mem_filter.mp v).2
  omega
 have r:Disjoint (z∪y) d:=by
  rw[Finset.disjoint_left]
  intro c u v
  have e:=(Finset.mem_filter.mp v).2
  rcases Finset.mem_union.mp u with h | h
  ·have a:=(Finset.mem_filter.mp h).2;omega
  ·have a:=(Finset.mem_filter.mp h).2;omega
 have w:(z∪y)∪d=s:=by
  ext c
  simp only[z,y,d,Finset.mem_union,Finset.mem_filter]
  constructor
  ·rintro((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩)<;>exact h
  ·intro h
   rcases lt_trichotomy c.1 c.2 with u | v | B
   ·exact Or.inl (Or.inl ⟨h,u⟩)
   ·exact Or.inr ⟨h,v⟩
   ·exact Or.inl (Or.inr ⟨h,B⟩)
 have t:(∑ c∈y,f c.1*f c.2) = ∑ c∈z,f c.1*f c.2:=by
  refine Finset.sum_bij (fun c _=>g c) ?_ ?_ ?_ ?_
  ·intro c p
   have⟨hm,hlt⟩:=Finset.mem_filter.mp p
   exact Finset.mem_filter.mpr ⟨k c hm,hlt⟩
  ·intro a _ b _ A
   have:=congrArg g A
   simpa [j] using this
  ·intro c p
   have⟨hm,hlt⟩:=Finset.mem_filter.mp p
   exact⟨g c,Finset.mem_filter.mpr ⟨k c hm,hlt⟩,j c⟩
  ·intro c _
   dsimp only[g]
   ring
 have m:(∑ c∈s,f c.1*f c.2) = ∑ c∈d,f c.1*f c.2:=by
  rw[<- w,Finset.sum_union r,Finset.sum_union q,t,
   CharTwo.add_self_eq_zero,zero_add]
 rw[m]
 by_cases x:n % 2=0
 ·rw[ite_eq_left x]
  have l:d={(n/2,n/2)}:=by
   ext ⟨a,b⟩
   simp only[d,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.mem_singleton,
    Prod.mk.injEq]
   constructor
   ·rintro⟨u,v⟩;omega
   ·rintro⟨rfl,rfl⟩;omega
  rw[l,Finset.sum_singleton,sq]
 ·rw[ite_eq_right x]
  have o:d = ∅:=by
   ext ⟨a,b⟩
   simp only[d,s,Finset.mem_filter,Finset.mem_antidiagonal,Finset.notMem_empty,
    iff_false]
   rintro⟨u,v⟩
   omega
  rw[o,Finset.sum_empty]
lemma uw0(k:ℕ)(p:F[X]):
  hasseDeriv (2*k) (p^2)=(hasseDeriv k p)^2:=by
 rw[sq,hasseDeriv_mul]
 have h:=drz (2*k) (fun i=>hasseDeriv i p)
 rw[h]
 have a:(2*k) % 2=0:=by omega
 rw[ite_eq_left a,Nat.mul_div_cancel_left k (by decide:0<2)]
lemma diF(k:ℕ)(p:F[X]):
  hasseDeriv (2*k+1) (p^2)=0:=by
 rw[sq,hasseDeriv_mul]
 have h:=drz (2*k+1) (fun i=>hasseDeriv i p)
 rw[h]
 have a:(2*k+1) % 2≠0:=by omega
 rw[ite_eq_right a]
lemma uyv(m k:ℕ)(p:F[X]):
  hasseDeriv (k*2^m) (p^(2^m))=(hasseDeriv k p)^(2^m):=by
 induction m generalizing k with
 | zero=>simp
 | succ m ih =>
  have a:2^(m+1)=2*2^m:=by ring
  have b:p^(2^(m+1))=(p^(2^m))^2:=by
   rw[<- pow_mul,mul_comm,a]
  have c:k*2^(m+1)=2*(k*2^m):=by ring
  rw[b,c,uw0,ih k,<- pow_mul,mul_comm (2^m) 2,<- a]
lemma unl(m n:ℕ)(h:¬ (2^m∣n))(p:F[X]):
  hasseDeriv n (p^(2^m))=0:=by
 induction m generalizing n with
 | zero=>exact(h (one_dvd n)).elim
 | succ m ih =>
  have a:p^(2^(m+1))=(p^(2^m))^2:=by
   rw[<- pow_mul,Nat.pow_succ]
  rw[a]
  by_cases d:n % 2=0
  ·obtain⟨k,rfl⟩:∃ k,n=2*k:=⟨n/2,by omega⟩
   rw[uw0]
   have b:¬ (2^m∣k):=by
    intro c
    apply h
    obtain⟨q,rfl⟩:=c
    exact⟨q,by ring⟩
   rw[ih k b,zero_pow (by decide)]
  ·obtain⟨k,rfl⟩:∃ k,n=2*k+1:=⟨n/2,by omega⟩
   exact diF k _
omit [CharP F 2] in
lemma di7(k:ℕ)(p:F[X]):
  (hasseDeriv k p).natDegree<=p.natDegree-k:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n b
 rw[hasseDeriv_coeff]
 have a:p.natDegree<n+k:=by omega
 rw[coeff_eq_zero_of_natDegree_lt a,mul_zero]
omit [CharP F 2] in
lemma natDegree_hasseDeriv_le(k:ℕ)(p:F[X]):
  (hasseDeriv k p).natDegree<=p.natDegree:=
 (di7 k p).trans (Nat.sub_le _ _)
lemma fs6(r m:ℕ)(g:0 < m):
  hasseDeriv m ((X:F[X])^(2^r))=if m=2^r then 1 else 0:=by
 by_cases a:m=2^r
 ·subst a
  rw[ite_eq_left rfl]
  have c:=uyv r 1 (X:F[X])
  rw[one_mul,hasseDeriv_one,derivative_X,one_pow] at c
  exact c
 ·rw[ite_eq_right a]
  by_cases f:m<2^r
  ·apply unl r m _ (X:F[X])
   intro d
   have e:=Nat.le_of_dvd g d
   omega
  ·have b:((X:F[X])^(2^r)).natDegree < m:=by
    rw[natDegree_X_pow]
    omega
   exact hasseDeriv_eq_zero_of_lt_natDegree _ _ b
lemma u7Q(M:F[X])
  (c:∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)(m:ℕ)(f:0 < m):
  hasseDeriv m M=C (M.coeff m):=by
 conv_lhs=>rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum]
 have b:∀ n∈M.support,
   hasseDeriv m (C (M.coeff n)*(X:F[X])^n)=if m=n then C (M.coeff n) else 0:=by
  intro n e
  obtain⟨r,rfl⟩:=c n (mem_support_iff.mp e)
  rw[<- smul_eq_C_mul,map_smul,fs6 r m f]
  split_ifs with h
  ·rw[smul_eq_C_mul,mul_one]
  ·rw[smul_zero]
 rw[Finset.sum_congr rfl b]
 by_cases a:m∈M.support
 ·rw[Finset.sum_eq_single m]
  ·simp
  ·intro n _ hne;simp[Ne.symm hne]
  ·intro d;exact(d a).elim
 ·rw[Finset.sum_eq_zero]
  ·rw[notMem_support_iff.mp a,map_zero]
  ·intro n e
   have hne:m≠n:=fun h=>a (h ▸ e)
   simp[hne]
lemma u2G(M:F[X])
  (a:∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)(m:ℕ)(b:0 < m):
  (hasseDeriv m M).natDegree<=0:=by
 rw[u7Q M a m b,natDegree_C]
noncomputable def Ny (i:ℕ)(J E:F[X]):F[X]:=
 E*hasseDeriv i J+J*hasseDeriv i E
lemma b9O(M J E source:F[X])(m i:ℕ):
  let ℓ:=2^m
  J^ℓ=M*E^ℓ+source ->
  (Ny i J E)^ℓ =
   (E^ℓ*hasseDeriv (i*ℓ) source+(hasseDeriv i E)^ℓ*source) +
   E^ℓ*(∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ):=by
 intro ℓ j
 have c:0<ℓ:=by positivity
 have y:hasseDeriv (i*ℓ) (J^ℓ) =
   hasseDeriv (i*ℓ) (M*E^ℓ)+hasseDeriv (i*ℓ) source:=by
  rw[j,map_add]
 rw[uyv m i J] at y
 have s:hasseDeriv (i*ℓ) (M*E^ℓ) =
   ∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ:=by
  rw[hasseDeriv_mul]
  have t:∀ e∈Finset.antidiagonal (i*ℓ),¬ (ℓ∣e.2) ->
    hasseDeriv e.1 M*hasseDeriv e.2 (E^ℓ)=0:=by
   intro e _ hnd
   rw[unl m e.2 hnd E,mul_zero]
  have d:∀ a b:ℕ,a+b=i*ℓ->ℓ∣b -> ∃ q,q<=i/\b=q*ℓ/\a=(i-q)*ℓ:=by
   intro a b r u
   obtain⟨q,rfl⟩:=u
   have g:q<=i:=by
    have A:ℓ*q<=ℓ*i:=by rw[mul_comm ℓ i];omega
    exact Nat.le_of_mul_le_mul_left A c
   refine⟨q,g,mul_comm ℓ q, ?_⟩
   rw[Nat.sub_mul]
   have:q*ℓ<=i*ℓ:=Nat.mul_le_mul_right ℓ g
   have z:ℓ*q=q*ℓ:=mul_comm ℓ q
   omega
  rw[<- Finset.sum_filter_of_ne (p:=fun e=>ℓ∣e.2)]
  ·refine Finset.sum_bij (fun e _=>e.1/ℓ) ?_ ?_ ?_ ?_
   ·intro e h
    have⟨o,u⟩:=Finset.mem_filter.mp h
    rw[Finset.mem_antidiagonal] at o
    obtain⟨q,g,_,ha1⟩:=d e.1 e.2 o u
    rw[Finset.mem_range,ha1,Nat.mul_div_cancel _ c]
    omega
   ·intro a o b C r
    have⟨haa,hda⟩:=Finset.mem_filter.mp o
    have⟨hbb,hdb⟩:=Finset.mem_filter.mp C
    rw[Finset.mem_antidiagonal] at haa hbb
    obtain⟨qa,hqale,ha2,ha1⟩:=d a.1 a.2 haa hda
    obtain⟨qb,hqble,hb2,hb1⟩:=d b.1 b.2 hbb hdb
    rw[ha1,hb1,Nat.mul_div_cancel _ c,Nat.mul_div_cancel _ c] at r
    have l:qa=qb:=by omega
    exact Prod.ext (by rw[ha1,hb1,l]) (by rw[ha2,hb2,l])
   ·intro k w
    rw[Finset.mem_range] at w
    refine⟨(k*ℓ,(i-k)*ℓ), ?_, ?_⟩
    ·rw[Finset.mem_filter,Finset.mem_antidiagonal]
     refine⟨?_,⟨i-k,by ring⟩⟩
     rw[<- Nat.add_mul,Nat.add_sub_of_le (by omega)]
    ·exact Nat.mul_div_cancel k c
   ·intro e h
    have⟨o,u⟩:=Finset.mem_filter.mp h
    rw[Finset.mem_antidiagonal] at o
    obtain⟨q,g,h2eq,h1eq⟩:=d e.1 e.2 o u
    have v:e.1/ℓ=i-q:=by rw[h1eq,Nat.mul_div_cancel _ c]
    have x:i-(i-q)=q:=by omega
    rw[v,x,<- h1eq,h2eq,uyv m q E]
  ·intro e h B
   by_contra hnd
   exact B (t e h hnd)
 have f:
   (∑ k∈Finset.range (i+1),hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ) =
    M*(hasseDeriv i E)^ℓ +
    ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ:=by
  rw[Finset.sum_range_succ']
  simp only[zero_mul,hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero,add_comm]
  congr 1
  refine Finset.sum_bij (fun k _=>k+1) ?_ ?_ ?_ ?_
  ·intro k w;rw[Finset.mem_range] at w;rw[Finset.mem_Icc];omega
  ·intro a _ b _ r;omega
  ·intro k w;rw[Finset.mem_Icc] at w;exact⟨k-1,Finset.mem_range.mpr (by omega),by omega⟩
  ·intro k _;rfl
 rw[s,f] at y
 have n:(Ny i J E)^ℓ =
   E^ℓ*(hasseDeriv i J)^ℓ+(hasseDeriv i E)^ℓ*J^ℓ:=by
  unfold Ny
  rw[add_pow_char_pow _ _ 2 m,mul_pow,mul_pow,mul_comm (J^ℓ)]
 rw[n,y,j]
 linear_combination
  CharTwo.two_eq_zero (R:=F[X])*(M*E^ℓ*(hasseDeriv i E)^ℓ)
lemma eiJ(M J E source:F[X])(j i:ℕ)
  (g:∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)
  (h:J^(2^(j+2))=M*E^(2^(j+2))+source):
  4*(2^j*(Ny i J E).natDegree)<=8*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 have o:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have f:=b9O M J E source (j+2) i h
 change (Ny i J E)^ℓ=_ at f
 have a:((Ny i J E)^ℓ).natDegree=ℓ*(Ny i J E).natDegree:=
  natDegree_pow _ _
 have c:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    <= (E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _<=ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have d:((hasseDeriv i E)^ℓ*source).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    <= ((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _<=ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have b:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree <=
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k s
  have t:1<=k:=(Finset.mem_Icc.mp s).1
  have l:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have p:=u2G M g (k*ℓ) l
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    <= (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _<=0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right p _
   _<=ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have e:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree <=
    2*(ℓ*E.natDegree):=by
  calc
   _<=(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _<=ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left b _
   _=2*(ℓ*E.natDegree):=by ring
 have m:((Ny i J E)^ℓ).natDegree<=2*(ℓ*E.natDegree)+source.natDegree:=by
  rw[f]
  refine(natDegree_add_le _ _).trans ?_
  have q:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le c d)
  exact max_le (q.trans (by omega)) (e.trans (by omega))
 rw[a,o] at m
 have u:4*(2^j*(Ny i J E).natDegree)=4*2^j*(Ny i J E).natDegree:=by ring
 have v:8*(2^j*E.natDegree)=2*(4*2^j*E.natDegree):=by ring
 omega
private lemma uvl(x:F)(k:ℕ)(u:F[X]):
  ((X-C x)^(4*k)*u).derivative=(X-C x)^(4*k)*u.derivative:=by
 rw[derivative_mul,derivative_pow]
 have a:((4*k:ℕ):F[X])=0:=by
  rw[CharP.cast_eq_zero_iff F[X] 2]
  exact⟨2*k,by ring⟩
 rw[map_natCast,a,zero_mul,zero_mul,zero_mul,zero_add]
private lemma uyw(x:F)(k:ℕ)(u:F[X]):
  hasseDeriv 2 ((X-C x)^(4*k)*u)=(X-C x)^(4*k)*hasseDeriv 2 u:=by
 have d:(X-C x)^(4*k)=((X-C x)^k)^(2^2):=by
  rw[<- pow_mul];congr 1;ring
 rw[hasseDeriv_mul]
 have a:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[a]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply]
 have b:hasseDeriv 1 ((X-C x)^(4*k))=0:=by
  rw[d];exact unl 2 1 (by decide) _
 have c:hasseDeriv 2 ((X-C x)^(4*k))=0:=by
  rw[d];exact unl 2 2 (by decide) _
 rw[b,c,zero_mul,zero_mul,add_zero,add_zero]
omit [CharP F 2] in
private lemma fs7(x:F):hasseDeriv 2 (X-C x:F[X])=0:=by
 apply hasseDeriv_eq_zero_of_lt_natDegree
 rw[natDegree_X_sub_C]
 decide
omit [CharP F 2] in
private lemma cpq(x:F)(u:F[X]):
  hasseDeriv 2 ((X-C x)*u)=u.derivative+(X-C x)*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have a:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[a]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,
  fs7,zero_mul,zero_add,add_comm]
private lemma fs9(x:F):hasseDeriv 2 ((X-C x:F[X])^2)=1:=by
 have h:=uw0 1 (X-C x:F[X])
 simpa only[mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using h
private lemma efo(x:F)(u:F[X]):
  hasseDeriv 2 ((X-C x)^2*u)=u+(X-C x)^2*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have a:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[a]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,fs9,one_mul]
 have c:((X-C x:F[X])^2).derivative=0:=by
  rw[derivative_pow,derivative_X_sub_C,mul_one,map_natCast]
  have b:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
  rw[b,zero_mul]
 rw[c,zero_mul,zero_add,add_comm]
private lemma fs8(x:F)(u:F[X]):
  hasseDeriv 2 ((X-C x)^3*u) =
   (X-C x)*u+(X-C x)^2*u.derivative+(X-C x)^3*hasseDeriv 2 u:=by
 have a:(X-C x)^3*u=(X-C x)^2*((X-C x)*u):=by ring
 rw[a,efo,cpq]
 ring
omit [CharP F 2] in
private lemma u6o(x:F)(m:ℕ)(p:F[X])
  (h:(X-C x)^m∣p):(X-C x)^(m-1)∣p.derivative:=by
 rcases h with ⟨u,rfl⟩
 rw[derivative_mul,derivative_pow,derivative_X_sub_C,mul_one]
 refine dvd_add ?_ ?_
 ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
 ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
omit [CharP F 2] in
private lemma b96(x:F)(m:ℕ)(p:F[X])
  (h:(X-C x)^m∣p):(X-C x)^(m-2)∣hasseDeriv 2 p:=by
 induction m generalizing p with
 | zero=>simp
 | succ m ih =>
  rcases m with _ | m
  ·simp
  ·rcases h with ⟨u,rfl⟩
   have b:(X-C x)^(m+2)*u=(X-C x)*((X-C x)^(m+1)*u):=by ring
   rw[b,cpq]
   refine dvd_add ?_ ?_
   ·have e:=u6o x (m+1) ((X-C x)^(m+1)*u) (dvd_mul_right _ _)
    exact(pow_dvd_pow _ (by omega)).trans e
   ·have d:=ih ((X-C x)^(m+1)*u) (dvd_mul_right _ _)
    have a:=mul_dvd_mul_left (X-C x) d
    have c:(X-C x)^(m+2-2)∣(X-C x)*(X-C x)^(m+1-2):=by
     rw[<- pow_succ']
     exact pow_dvd_pow _ (by omega)
    exact c.trans a
noncomputable def agH (P Q:F[X]):F[X]:=(P*Q).derivative
noncomputable def asw (P Q:F[X]):F[X]:=hasseDeriv 2 P*Q+P*hasseDeriv 2 Q
noncomputable def al2 (J E P Q:F[X]):F[X]:=
 Ny 1 J E*(asw P Q*J*P+agH P Q*(J.derivative*P+J*P.derivative)) +
  Ny 2 J E*agH P Q*J*P
noncomputable def ajD (J E P Q:F[X]):FractionRing F[X]:=
 algebraMap F[X] (FractionRing F[X]) (al2 J E P Q) /
  (algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P)
omit [CharP F 2] in
private lemma ι_ne_zero{p:F[X]}(a:p≠0):
  (algebraMap F[X] (FractionRing F[X]) p)≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr a
omit [CharP F 2] in
lemma uw1(J E P Q:F[X])(b:J≠0)(c:P≠0):
  ajD J E P Q≠0↔al2 J E P Q≠0:=by
 unfold ajD
 have a:algebraMap F[X] (FractionRing F[X]) J*algebraMap F[X] (FractionRing F[X]) P≠0:=
  mul_ne_zero (ι_ne_zero b) (ι_ne_zero c)
 rw[div_ne_zero_iff]
 constructor
 ·intro⟨h,_⟩ hz
  exact h (by rw[hz,map_zero])
 ·intro h
  exact⟨ι_ne_zero h,a⟩
lemma diG(x:F)(P Q:F[X])(e:agH P Q≠0):
  (agH P Q).rootMultiplicity x % 2=0:=by
 have g:(agH P Q).derivative=0:=by
  unfold agH
  ext n
  simp only[coeff_derivative,coeff_zero]
  have f:2∣(n+1)*(n+2):=(Nat.even_mul_succ_self (n+1)).two_dvd
  have j:(((n+1)*(n+2):ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr f
  have c:((n+1:ℕ):F)*((n+2:ℕ):F)=0:=by
   simpa only[Nat.cast_mul] using j
  have a:((n+1:ℕ):F)+1=((n+2:ℕ):F):=by push_cast;ring
  have b:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
  rw[a,b,mul_assoc,mul_comm ((n+2:ℕ):F),c,mul_zero]
 by_contra h
 have d:(agH P Q).rootMultiplicity x % 2=1:=by omega
 exact((u4G x (agH P Q) e).1 d).1 g
omit [CharP F 2] in
private lemma uxa(x:F){P Q:F[X]}(b:P≠0)(c:Q≠0)
  (a:IsCoprime P Q):
  P.rootMultiplicity x=0\/Q.rootMultiplicity x=0:=by
 by_contra h
 push Not at h
 have d:X-C x∣P:=by
  rw[<- pow_one (X-C x),<- le_rootMultiplicity_iff b];omega
 have e:X-C x∣Q:=by
  rw[<- pow_one (X-C x),<- le_rootMultiplicity_iff c];omega
 exact(irreducible_X_sub_C x).not_isUnit (a.isUnit_of_dvd' d e)
omit [CharP F 2] in
private lemma u1c(x:F){P Q:F[X]}(b:P≠0)(c:Q≠0)
  (a:IsCoprime P Q):
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
   (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=by
 rcases uxa x b c a with h | h
 ·rw[h];simp
 ·rw[h];simp
lemma efw(x:F){P Q:F[X]}(d:P≠0)(e:Q≠0)
  (f:IsCoprime P Q)(h:agH P Q≠0):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-1:ℤ)<=((agH P Q).rootMultiplicity x:ℤ) - |b|) /\
  (b % 2=0->0<=((agH P Q).rootMultiplicity x:ℤ) - |b|):=by
 intro b
 have c:=u1c x d e f
 have a:=eiA x (P*Q) (mul_ne_zero d e) h
 rw[rootMultiplicity_mul (mul_ne_zero d e)] at a
 have j:((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) -
   ((P.rootMultiplicity x+Q.rootMultiplicity x:ℕ):ℤ) % 2 <=
   ((agH P Q).rootMultiplicity x:ℤ):=a.1
 push_cast at j
 dsimp only[b]
 rw[c]
 refine⟨by omega, ?_⟩
 intro k
 have g:((P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ)) % 2=0:=by omega
 omega
lemma efy(x:F){P Q:F[X]}(c:agH P Q≠0):
  let ν:ℤ:=((P+Q).rootMultiplicity x:ℤ)
  ν-ν % 2<=((agH P Q).rootMultiplicity x:ℤ):=by
 intro ν
 have a:agH P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold agH
  rw[derivative_mul,derivative_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have b:(X-C x)^((P+Q).rootMultiplicity x-1)∣agH P Q:=by
  rw[a]
  refine dvd_add ?_ ?_
  ·exact dvd_mul_of_dvd_left (u6o x _ _ (pow_rootMultiplicity_dvd _ x)) _
  ·exact dvd_mul_of_dvd_left
    ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd _ x)) _
 have e:(P+Q).rootMultiplicity x-1<=(agH P Q).rootMultiplicity x:=
  (le_rootMultiplicity_iff c).mpr b
 have d:=diG x P Q c
 dsimp only[ν]
 omega
omit [CharP F 2] in
lemma diH(x:F){J E P Q:F[X]}
  (m:J≠0)(k:P≠0)(u:Q≠0)(n:IsCoprime P Q)
  (v:ajD J E P Q≠0):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-2:ℤ)<=ord x (ajD J E P Q) - |b|):=by
 intro b
 have a:al2 J E P Q≠0:=(uw1 J E P Q m k).mp v
 have j:ord x (ajD J E P Q) =
   ((al2 J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold ajD
  rw[<- map_mul,uo4 x a (mul_ne_zero m k),
   rootMultiplicity_mul (mul_ne_zero m k)]
  push_cast;ring
 have h:=u1c x k u n
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have z:(X-C x)^μ∣J:=pow_rootMultiplicity_dvd J x
 have l:(X-C x)^p∣P:=pow_rootMultiplicity_dvd P x
 have r:(X-C x)^q∣Q:=pow_rootMultiplicity_dvd Q x
 have o:(X-C x)^(p+q)∣P*Q:=by rw[pow_add];exact mul_dvd_mul l r
 have t:(X-C x)^(p+q-1)∣agH P Q:=u6o x _ _ o
 have A:(X-C x)^(p+q-2)∣asw P Q:=by
  unfold asw
  refine dvd_add ?_ ?_
  ·have e:=mul_dvd_mul (b96 x p P l) r
   rw[<- pow_add] at e
   exact(pow_dvd_pow _ (by omega)).trans e
  ·have f:=mul_dvd_mul l (b96 x q Q r)
   rw[<- pow_add] at f
   exact(pow_dvd_pow _ (by omega)).trans f
 have d:(X-C x)^(μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul z l
 have g:(X-C x)^(μ+p-1)∣J.derivative*P+J*P.derivative:=by
  rw[<- derivative_mul]
  exact u6o x _ _ d
 have c:(X-C x)^(μ+2*p+q-2)∣al2 J E P Q:=by
  unfold al2
  refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  ·have e:=mul_dvd_mul A d
   rw[<- pow_add,<- mul_assoc] at e
   exact(pow_dvd_pow _ (by omega)).trans e
  ·have f:=mul_dvd_mul t g
   rw[<- pow_add] at f
   exact(pow_dvd_pow _ (by omega)).trans f
  ·have w:(X-C x)^((p+q-1)+(μ+p))∣agH P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul t d
   have y:(X-C x)^((p+q-1)+(μ+p))∣Ny 2 J E*agH P Q*J*P:=by
    have:=dvd_mul_of_dvd_right w (Ny 2 J E)
    simpa only[mul_assoc] using this
   exact(pow_dvd_pow _ (by omega)).trans y
 have s:=(le_rootMultiplicity_iff a).mpr c
 dsimp only[b]
 rw[j,h]
 dsimp only[μ,p,q] at s
 omega
lemma i8Z(x:F){J E P Q:F[X]}
  (r:J≠0)(n:P≠0)(A:Q≠0)(s:IsCoprime P Q)
  (B:ajD J E P Q≠0):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((J.rootMultiplicity x:ℤ)-3<=ord x (ajD J E P Q) - |b|):=by
 intro b
 have a:al2 J E P Q≠0:=(uw1 J E P Q r n).mp B
 have l:ord x (ajD J E P Q) =
   ((al2 J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold ajD
  rw[<- map_mul,uo4 x a (mul_ne_zero r n),
   rootMultiplicity_mul (mul_ne_zero r n)]
  push_cast;ring
 have j:=u1c x n A s
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have g:(X-C x)^μ∣J:=pow_rootMultiplicity_dvd J x
 have o:(X-C x)^p∣P:=pow_rootMultiplicity_dvd P x
 have u:(X-C x)^q∣Q:=pow_rootMultiplicity_dvd Q x
 have t:(X-C x)^(p+q)∣P*Q:=by rw[pow_add];exact mul_dvd_mul o u
 have z:(X-C x)^(p+q-1)∣agH P Q:=u6o x _ _ t
 have D:(X-C x)^(p+q-2)∣asw P Q:=by
  unfold asw
  refine dvd_add ?_ ?_
  ·have e:=mul_dvd_mul (b96 x p P o) u
   rw[<- pow_add] at e
   exact(pow_dvd_pow _ (by omega)).trans e
  ·have f:=mul_dvd_mul o (b96 x q Q u)
   rw[<- pow_add] at f
   exact(pow_dvd_pow _ (by omega)).trans f
 have d:(X-C x)^(μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul g o
 have h:(X-C x)^(μ+p-1)∣J.derivative*P+J*P.derivative:=by
  rw[<- derivative_mul]
  exact u6o x _ _ d
 have v:(X-C x)^(μ-1)∣Ny 1 J E:=by
  unfold Ny
  rw[hasseDeriv_one]
  exact dvd_add (dvd_mul_of_dvd_right (u6o x _ _ g) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans g) _)
 have w:(X-C x)^(μ-2)∣Ny 2 J E:=by
  unfold Ny
  exact dvd_add (dvd_mul_of_dvd_right (b96 x _ _ g) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans g) _)
 have c:(X-C x)^(2*μ+2*p+q-3)∣al2 J E P Q:=by
  unfold al2
  refine dvd_add ?_ ?_
  ·have e:=mul_dvd_mul D d
   rw[<- pow_add,<- mul_assoc] at e
   have f:=mul_dvd_mul z h
   rw[<- pow_add] at f
   have m:(X-C x)^(μ+2*p+q-2)∣
      asw P Q*J*P+agH P Q*(J.derivative*P+J*P.derivative):=
    dvd_add ((pow_dvd_pow _ (by omega)).trans e) ((pow_dvd_pow _ (by omega)).trans f)
   have k:=mul_dvd_mul v m
   rw[<-pow_add] at k
   exact(pow_dvd_pow _ (by omega)).trans k
  ·have k:=mul_dvd_mul w (mul_dvd_mul z d)
   rw[<-pow_add,<-pow_add] at k
   rw[mul_assoc (Ny 2 J E*agH P Q),mul_assoc]
   exact(pow_dvd_pow _ (by omega)).trans k
 have y:=(le_rootMultiplicity_iff a).mpr c
 dsimp only[b]
 rw[l,j]
 dsimp only[μ,p,q] at y
 omega
lemma i8Y(x:F){J E P Q:F[X]}
  (w:J≠0)(f:P≠0)(H:Q≠0)(g:IsCoprime P Q)
  (S:ajD J E P Q≠0)
  (h4:4∣((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  (J.rootMultiplicity x:ℤ)-2<=ord x (ajD J E P Q)-|b|:=by
 intro b
 have a:al2 J E P Q≠0:=(uw1 J E P Q w f).mp S
 have r:ord x (ajD J E P Q) =
   ((al2 J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold ajD
  rw[<- map_mul,uo4 x a (mul_ne_zero w f),
   rootMultiplicity_mul (mul_ne_zero w f)]
  push_cast;ring
 have n:=u1c x f H g
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have h:4∣p/\4∣q:=by
  rcases uxa x f H g with s | t
  ·refine⟨by dsimp only[p];rw[s];exact dvd_zero 4, ?_⟩
   dsimp only[p,q] at s ⊢
   omega
  ·refine⟨?_,by dsimp only[q];rw[t];exact dvd_zero 4⟩
   dsimp only[p,q] at t ⊢
   omega
 obtain⟨kp,hkp⟩:=h.1
 obtain⟨kq,hkq⟩:=h.2
 obtain⟨U,hPU⟩:(X-C x)^p∣P:=pow_rootMultiplicity_dvd P x
 obtain⟨V,hQV⟩:(X-C x)^q∣Q:=pow_rootMultiplicity_dvd Q x
 have m:(X-C x)^p∣P.derivative:=by
  rw[hPU,hkp,uvl];exact dvd_mul_right _ _
 have z:(X-C x)^q∣Q.derivative:=by
  rw[hQV,hkq,uvl];exact dvd_mul_right _ _
 have y:(X-C x)^p∣hasseDeriv 2 P:=by
  rw[hPU,hkp,uyw];exact dvd_mul_right _ _
 have A:(X-C x)^q∣hasseDeriv 2 Q:=by
  rw[hQV,hkq,uyw];exact dvd_mul_right _ _
 have v:(X-C x)^p∣P:=⟨U,hPU⟩
 have O:(X-C x)^q∣Q:=⟨V,hQV⟩
 have R:(X-C x)^(p+q)∣agH P Q:=by
  unfold agH;rw[derivative_mul,pow_add]
  exact dvd_add (mul_dvd_mul m O) (mul_dvd_mul v z)
 have T:(X-C x)^(p+q)∣asw P Q:=by
  unfold asw;rw[pow_add]
  exact dvd_add (mul_dvd_mul y O) (mul_dvd_mul v A)
 have e:(X-C x)^μ∣J:=pow_rootMultiplicity_dvd J x
 have k:(X-C x)^(μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul e v
 have j:(X-C x)^(μ-1+p)∣J.derivative*P:=by
  rw[pow_add];exact mul_dvd_mul (u6o x μ J e) v
 have l:(X-C x)^(μ+p)∣J*P.derivative:=by
  rw[pow_add];exact mul_dvd_mul e m
 have B:(X-C x)^(μ-1)∣Ny 1 J E:=by
  unfold Ny
  rw[hasseDeriv_one]
  exact dvd_add (dvd_mul_of_dvd_right (u6o x _ _ e) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans e) _)
 have D:(X-C x)^(μ-2)∣Ny 2 J E:=by
  unfold Ny
  exact dvd_add (dvd_mul_of_dvd_right (b96 x _ _ e) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans e) _)
 have d:(X-C x)^(μ+p-1)∣J.derivative*P+J*P.derivative:=by
  exact dvd_add ((pow_dvd_pow _ (by omega)).trans j) ((pow_dvd_pow _ (by omega)).trans l)
 have c:(X-C x)^(2*μ+2*p+q-2)∣al2 J E P Q:=by
  unfold al2
  refine dvd_add ?_ ?_
  ·have M:=mul_dvd_mul T k
   rw[<- pow_add,<- mul_assoc] at M
   have N:=mul_dvd_mul R d
   rw[<- pow_add] at N
   have u:(X-C x)^(μ+2*p+q-1)∣
      asw P Q*J*P+agH P Q*(J.derivative*P+J*P.derivative):=
    dvd_add ((pow_dvd_pow _ (by omega)).trans M) ((pow_dvd_pow _ (by omega)).trans N)
   have o:=mul_dvd_mul B u
   rw[<-pow_add] at o
   exact(pow_dvd_pow _ (by omega)).trans o
  ·have o:=mul_dvd_mul D (mul_dvd_mul R k)
   rw[<-pow_add,<-pow_add] at o
   rw[mul_assoc (Ny 2 J E*agH P Q),mul_assoc]
   exact(pow_dvd_pow _ (by omega)).trans o
 have G:=(le_rootMultiplicity_iff a).mpr c
 dsimp only[b]
 rw[r,n]
 dsimp only[μ,p,q] at G
 omega
lemma u0Q(x:F){J E P Q:F[X]}
  (B:J≠0)(k:P≠0)(T:Q≠0)(l:IsCoprime P Q)
  (Rn:ajD J E P Q≠0)
  (h4:4∣((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  ((-1:ℤ)<=ord x (ajD J E P Q) - |b|) /\
  (J.rootMultiplicity x=0->0<=ord x (ajD J E P Q) - |b|):=by
 intro b
 have a:al2 J E P Q≠0:=(uw1 J E P Q B k).mp Rn
 have f:ord x (ajD J E P Q) =
   ((al2 J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold ajD
  rw[<- map_mul,uo4 x a (mul_ne_zero B k),
   rootMultiplicity_mul (mul_ne_zero B k)]
  push_cast;ring
 have e:=u1c x k T l
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have o:4∣p/\4∣q:=by
  rcases uxa x k T l with v | w
  ·refine⟨by dsimp only[p];rw[v];exact dvd_zero 4, ?_⟩
   dsimp only[p,q] at v ⊢
   omega
  ·refine⟨?_,by dsimp only[q];rw[w];exact dvd_zero 4⟩
   dsimp only[p,q] at w ⊢
   omega
 obtain⟨kp,hkp⟩:=o.1
 obtain⟨kq,hkq⟩:=o.2
 obtain⟨U,hPU⟩:(X-C x)^p∣P:=pow_rootMultiplicity_dvd P x
 obtain⟨V,hQV⟩:(X-C x)^q∣Q:=pow_rootMultiplicity_dvd Q x
 have h:(X-C x)^p∣P.derivative:=by
  rw[hPU,hkp,uvl];exact dvd_mul_right _ _
 have R:(X-C x)^q∣Q.derivative:=by
  rw[hQV,hkq,uvl];exact dvd_mul_right _ _
 have O:(X-C x)^p∣hasseDeriv 2 P:=by
  rw[hPU,hkp,uyw];exact dvd_mul_right _ _
 have S:(X-C x)^q∣hasseDeriv 2 Q:=by
  rw[hQV,hkq,uyw];exact dvd_mul_right _ _
 have g:(X-C x)^p∣P:=⟨U,hPU⟩
 have W:(X-C x)^q∣Q:=⟨V,hQV⟩
 have A:(X-C x)^(p+q)∣agH P Q:=by
  unfold agH;rw[derivative_mul,pow_add]
  exact dvd_add (mul_dvd_mul h W) (mul_dvd_mul g R)
 have i:(X-C x)^(p+q)∣asw P Q:=by
  unfold asw;rw[pow_add]
  exact dvd_add (mul_dvd_mul O W) (mul_dvd_mul g S)
 have N:(X-C x)^μ∣J:=pow_rootMultiplicity_dvd J x
 have s:(X-C x)^(μ+p)∣J*P:=by rw[pow_add];exact mul_dvd_mul N g
 have r:(X-C x)^(μ-1+p)∣J.derivative*P:=by
  rw[pow_add];exact mul_dvd_mul (u6o x μ J N) g
 have t:(X-C x)^(μ+p)∣J*P.derivative:=by
  rw[pow_add];exact mul_dvd_mul N h
 have c:(X-C x)^(μ-1+2*p+q)∣al2 J E P Q:=by
  unfold al2
  refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
  ·have m:=mul_dvd_mul i s
   rw[<- pow_add,<- mul_assoc] at m
   exact(pow_dvd_pow _ (by omega)).trans m
  ·have z:=mul_dvd_mul A (dvd_add r ((pow_dvd_pow _ (by omega)).trans t))
   rw[<- pow_add] at z
   exact(pow_dvd_pow _ (by omega)).trans z
  ·have G:(X-C x)^((p+q)+(μ+p))∣agH P Q*(J*P):=by
    rw[pow_add];exact mul_dvd_mul A s
   have M:(X-C x)^((p+q)+(μ+p))∣Ny 2 J E*agH P Q*J*P:=by
    have:=dvd_mul_of_dvd_right G (Ny 2 J E)
    simpa only[mul_assoc] using this
   exact(pow_dvd_pow _ (by omega)).trans M
 have d:=(le_rootMultiplicity_iff a).mpr c
 dsimp only[b]
 refine⟨?_, ?_⟩
 ·rw[f,e];dsimp only[μ,p,q] at d;omega
 ·intro y
  have j:(X-C x)^(2*p+q)∣al2 J E P Q:=by
   unfold al2
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have m:=mul_dvd_mul i g
    rw[<- pow_add] at m
    have D:(X-C x)^(p+q+p)∣asw P Q*J*P:=by
     rw[mul_right_comm];exact dvd_mul_of_dvd_left m J
    exact(pow_dvd_pow _ (by omega)).trans D
   ·have z:(X-C x)^p∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_right g _) (dvd_mul_of_dvd_right h _)
    have n:=mul_dvd_mul A z
    rw[<- pow_add] at n
    exact(pow_dvd_pow _ (by omega)).trans n
   ·have G:(X-C x)^(p+q+p)∣Ny 2 J E*agH P Q*J*P:=by
     have:=mul_dvd_mul A g
     rw[<- pow_add] at this
     have H:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left this J) (Ny 2 J E)
     simpa only[mul_assoc,mul_left_comm,mul_comm] using H
    exact(pow_dvd_pow _ (by omega)).trans G
  have u:=(le_rootMultiplicity_iff a).mpr j
  rw[f,e]
  dsimp only[μ,p,q] at u y ⊢
  omega
lemma diI(x:F){J E P Q:F[X]}
  (D:J≠0)(o:P≠0)(U:Q≠0)(p:IsCoprime P Q)
  (V:ajD J E P Q≠0)
  (r:J.rootMultiplicity x=1)
  (z:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))
  (v:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=1):
  0<=ord x (ajD J E P Q) -
   |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have b:al2 J E P Q≠0:=(uw1 J E P Q D o).mp V
 have m:Q.rootMultiplicity x=0:=by
  rcases uxa x o U p with wb | m
  ·omega
  ·exact m
 have A:P.rootMultiplicity x % 4=1:=by omega
 let k:=P.rootMultiplicity x/4
 have f:P.rootMultiplicity x=4*k+1:=by omega
 set π:F[X]:=X-C x
 have g:π.derivative=1:=derivative_X_sub_C x
 have h:∀ u:F[X],(π^(4*k)*u).derivative=π^(4*k)*u.derivative:=
  uvl x k
 have j:∀ u:F[X],hasseDeriv 2 (π^(4*k)*u)=π^(4*k)*hasseDeriv 2 u:=
  uyw x k
 have d:∀ u:F[X],hasseDeriv 2 (π*u)=u.derivative+π*hasseDeriv 2 u:=
  cpq x
 obtain⟨J₀,hJ_eq⟩:π∣J:=by
  have:=pow_rootMultiplicity_dvd J x;rwa [r,pow_one] at this
 obtain⟨P₀,hP_eq⟩:π^(4*k+1)∣P:=by
  have:=pow_rootMultiplicity_dvd P x;rwa [f] at this
 have a:P=π^(4*k)*(π*P₀):=by rw[hP_eq];ring
 have q:J.derivative=J₀+π*J₀.derivative:=by
  rw[hJ_eq,derivative_mul,g,one_mul]
 have M:hasseDeriv 2 J=J₀.derivative+π*hasseDeriv 2 J₀:=by
  rw[hJ_eq,d]
 have s:P.derivative=π^(4*k)*(P₀+π*P₀.derivative):=by
  rw[a,h,derivative_mul,g,one_mul]
 have O:hasseDeriv 2 P=π^(4*k)*(P₀.derivative+π*hasseDeriv 2 P₀):=by
  rw[a,j,d]
 have G:Ny 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold Ny;rw[hasseDeriv_one,q,hJ_eq];ring
 have H:Ny 2 J E=E*J₀.derivative+π*(E*hasseDeriv 2 J₀+J₀*hasseDeriv 2 E):=by
  unfold Ny;rw[M,hJ_eq];ring
 have i:agH P Q=π^(4*k)*(P₀*Q+π*(P₀.derivative*Q+P₀*Q.derivative)):=by
  unfold agH;rw[derivative_mul,s,a];ring
 have W:asw P Q=π^(4*k)*(P₀.derivative*Q+π*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q)):=by
  unfold asw;rw[O,a];ring
 have e:J.derivative*P+J*P.derivative =
   π^(4*k+2)*(J₀.derivative*P₀+J₀*P₀.derivative):=by
  rw[q,s,hJ_eq,a]
  linear_combination CharTwo.two_eq_zero (R:=F[X])*(π^(4*k+1)*J₀*P₀)
 have N:J*P=π^(4*k+2)*(J₀*P₀):=by
  rw[hJ_eq,a];ring
 let S:=E*J₀.derivative+J₀*E.derivative
 let T:=E*hasseDeriv 2 J₀+J₀*hasseDeriv 2 E
 let n:=P₀.derivative*Q+P₀*Q.derivative
 let B:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q
 let l:=J₀.derivative*P₀+J₀*P₀.derivative
 have c:al2 J E P Q =
   π^(8*k+3)*(
    (E*J₀)*(B*(J₀*P₀)+n*l) +
    S*((P₀.derivative*Q+π*B)*(J₀*P₀)+(P₀*Q+π*n)*l) +
    (E*J₀.derivative)*(n*(J₀*P₀)) +
    T*((P₀*Q+π*n)*(J₀*P₀))):=by
  unfold al2
  rw[mul_assoc (asw P Q) J P,mul_assoc (Ny 2 J E*agH P Q) J P,
   G,H,i,W,e,N]
  dsimp only[S,T,n,B,l]
  linear_combination
   CharTwo.two_eq_zero (R:=F[X]) *
    (π^(8*k+2)*(E*J₀^2*P₀*P₀.derivative*Q +
     E*J₀*J₀.derivative*P₀^2*Q))
 have w:π^(8*k+3)∣al2 J E P Q:=⟨_,c⟩
 have wa:8*k+3<=(al2 J E P Q).rootMultiplicity x:=
  (le_rootMultiplicity_iff b).mpr w
 have y:ord x (ajD J E P Q) =
   ((al2 J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold ajD
  rw[<- map_mul,uo4 x b (mul_ne_zero D o),
   rootMultiplicity_mul (mul_ne_zero D o)]
  push_cast;ring
 have t:=u1c x o U p
 rw[y,t,r,m,f]
 omega
lemma hNK(x:F){J E P Q:F[X]}
  (Jn:J≠0)(En:E≠0)(T:P≠0)(Qn:Q≠0)(U:IsCoprime P Q)
  (W:J.rootMultiplicity x=1)(wc:E.rootMultiplicity x=0)
  (S:0<(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))
  (z:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=2 \/
       ((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) % 4=3):
  ajD J E P Q≠0:=by
 rw[uw1 J E P Q Jn T]
 have O:Q.rootMultiplicity x=0:=by
  rcases uxa x T Qn U with wd | O
  ·omega
  ·exact O
 set π:F[X]:=X-C x
 have q:π≠0:=X_sub_C_ne_zero x
 have m:π.derivative=1:=derivative_X_sub_C x
 have e:π.eval x=0:=by simp[π]
 obtain⟨J₀,hJ_eq,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
 rw[W,pow_one] at hJ_eq
 have f:J₀.eval x≠0:=fun h=>hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have s:E.eval x≠0:=fun h=>by
  have:1<=E.rootMultiplicity x:=
   (le_rootMultiplicity_iff En).mpr (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have v:Q.eval x≠0:=fun h=>by
  have:1<=Q.rootMultiplicity x:=
   (le_rootMultiplicity_iff Qn).mpr (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain⟨P₀,hP_eq,hP₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P T x
 have g:P₀.eval x≠0:=fun h=>hP₀_ndvd (dvd_iff_isRoot.mpr h)
 have d:(E*J₀^2*P₀^2*Q).eval x≠0:=by
  simp only[eval_mul,eval_pow]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero s (pow_ne_zero 2 f))
   (pow_ne_zero 2 g)) v
 have G:J.derivative=J₀+π*J₀.derivative:=by
  rw[hJ_eq,derivative_mul,m,one_mul]
 have N:Ny 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold Ny;rw[hasseDeriv_one,G,hJ_eq];ring
 let k:=P.rootMultiplicity x/4
 have n:∀ u:F[X],(π^(4*k)*u).derivative=π^(4*k)*u.derivative:=
  uvl x k
 have o:∀ u:F[X],hasseDeriv 2 (π^(4*k)*u)=π^(4*k)*hasseDeriv 2 u:=
  uyw x k
 rcases z with wa | wb
 ·have l:P.rootMultiplicity x=4*k+2:=by omega
  rw[l] at hP_eq
  have a:P=π^(4*k)*(π^2*P₀):=by rw[hP_eq];ring
  have t:P.derivative=π^(4*k+2)*P₀.derivative:=by
   rw[a,n,derivative_mul,derivative_pow,m,mul_one,map_natCast]
   have V:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
   rw[V,zero_mul,zero_mul,zero_add]
   ring
  have M:hasseDeriv 2 P=π^(4*k)*(P₀+π^2*hasseDeriv 2 P₀):=by
   rw[a,o,efo]
  have hW:agH P Q=π^(4*k+2)*(P₀.derivative*Q+P₀*Q.derivative):=by
   unfold agH;rw[derivative_mul,t,a];ring
  have hT:asw P Q=π^(4*k)*(P₀*Q+π^2*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q)):=by
   unfold asw;rw[M,a];ring
  have H:J*P=π^(4*k+3)*(J₀*P₀):=by rw[hJ_eq,a];ring
  have b:J.derivative*P+J*P.derivative =
    π^(4*k+2)*(J₀*P₀+π*(J₀.derivative*P₀+J₀*P₀.derivative)):=by
   rw[G,t,hJ_eq,a];ring
  let A:=E*J₀.derivative+J₀*E.derivative
  let D:=P₀.derivative*Q+P₀*Q.derivative
  let B:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q
  let r:=J₀.derivative*P₀+J₀*P₀.derivative
  let j:=
   (E*J₀)*(π*B*(J₀*P₀)) +
   A*((P₀*Q+π^2*B)*(J₀*P₀)) +
   (E*J₀+π*A)*(D*(J₀*P₀+π*r)) +
   π*(Ny 2 J E*D*(J₀*P₀))
  have i:al2 J E P Q=π^(8*k+3)*(E*J₀^2*P₀^2*Q+π*j):=by
   unfold al2
   rw[N,hT,hW,b,mul_assoc (π^(4*k)*_),mul_assoc (Ny 2 J E*_),H]
   dsimp only[j,A,D,B,r]
   ring
  intro c
  rw[i] at c
  have y:=(mul_eq_zero.mp c).resolve_left (pow_ne_zero _ q)
  have w:=congrArg (Polynomial.eval x) y
  rw[eval_add,eval_mul (p:=π),e,zero_mul,add_zero,eval_zero] at w
  exact d w
 ·have l:P.rootMultiplicity x=4*k+3:=by omega
  rw[l] at hP_eq
  have a:P=π^(4*k)*(π^3*P₀):=by rw[hP_eq];ring
  have t:P.derivative=π^(4*k+2)*(P₀+π*P₀.derivative):=by
   rw[a,n,derivative_mul,derivative_pow,m,mul_one,map_natCast]
   have h3:((3:ℕ):F[X])=1:=by
    have V:(2:F[X])=0:=CharTwo.two_eq_zero
    push_cast;linear_combination V
   rw[h3,one_mul]
   ring
  have M:hasseDeriv 2 P=π^(4*k+1)*(P₀+π*P₀.derivative+π^2*hasseDeriv 2 P₀):=by
   rw[a,o,fs8]
   ring
  have hW:agH P Q=π^(4*k+2)*(P₀*Q+π*(P₀.derivative*Q+P₀*Q.derivative)):=by
   unfold agH;rw[derivative_mul,t,a];ring
  have hT:asw P Q=π^(4*k+1) *
    (P₀*Q+π*(P₀.derivative*Q+π*(hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q))):=by
   unfold asw;rw[M,a];ring
  have H:J*P=π^(4*k+4)*(J₀*P₀):=by rw[hJ_eq,a];ring
  have b:J.derivative*P+J*P.derivative =
    π^(4*k+4)*(J₀.derivative*P₀+J₀*P₀.derivative):=by
   rw[G,t,hJ_eq,a]
   linear_combination CharTwo.two_eq_zero (R:=F[X])*(π^(4*k+3)*J₀*P₀)
  let A:=E*J₀.derivative+J₀*E.derivative
  let D:=P₀.derivative*Q+P₀*Q.derivative
  let B:=hasseDeriv 2 P₀*Q+P₀*hasseDeriv 2 Q
  let r:=J₀.derivative*P₀+J₀*P₀.derivative
  let j:=
   (E*J₀)*((P₀.derivative*Q+π*B)*(J₀*P₀)) +
   A*((P₀*Q+π*(P₀.derivative*Q+π*B))*(J₀*P₀)) +
   (E*J₀+π*A)*((P₀*Q+π*D)*r) +
   Ny 2 J E*(P₀*Q+π*D)*(J₀*P₀)
  have i:al2 J E P Q=π^(8*k+5)*(E*J₀^2*P₀^2*Q+π*j):=by
   unfold al2
   rw[N,hT,hW,b,mul_assoc (π^(4*k+1)*_),mul_assoc (Ny 2 J E*_),H]
   dsimp only[j,A,D,B,r]
   ring
  intro c
  rw[i] at c
  have y:=(mul_eq_zero.mp c).resolve_left (pow_ne_zero _ q)
  have w:=congrArg (Polynomial.eval x) y
  rw[eval_add,eval_mul (p:=π),e,zero_mul,add_zero,eval_zero] at w
  exact d w
lemma u2H(x:F){J E P Q:F[X]}
  (q:J≠0)(p:P≠0)(B:Q≠0)(r:IsCoprime P Q)
  (D:ajD J E P Q≠0)
  (H:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0):
  let ν:=(P+Q).rootMultiplicity x
  (1<=ν->(ν:ℤ)-2<=ord x (ajD J E P Q)) /\
  (4<=ν->3<=ord x (ajD J E P Q)):=by
 intro ν
 have a:al2 J E P Q≠0:=(uw1 J E P Q q p).mp D
 have n:P.rootMultiplicity x=0/\Q.rootMultiplicity x=0:=by
  rcases uxa x p B r with M | N<;>exact⟨by omega,by omega⟩
 have f:ord x (ajD J E P Q) =
   ((al2 J E P Q).rootMultiplicity x:ℤ)-(J.rootMultiplicity x:ℤ):=by
  unfold ajD
  rw[<- map_mul,uo4 x a (mul_ne_zero q p),
   rootMultiplicity_mul (mul_ne_zero q p),n.1]
  push_cast;ring
 have d:agH P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
  unfold agH;rw[derivative_mul,derivative_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
 have c:asw P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
  unfold asw;rw[map_add]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
 let μ:=J.rootMultiplicity x
 have g:(X-C x)^μ∣J:=pow_rootMultiplicity_dvd J x
 have k:(X-C x)^(μ-1)∣J.derivative:=u6o x μ J g
 have l:(X-C x)^ν∣P+Q:=pow_rootMultiplicity_dvd (P+Q) x
 constructor
 ·intro A
  have z:(X-C x)^(ν-1)∣agH P Q:=by
   rw[d]
   exact dvd_add
    (dvd_mul_of_dvd_left (u6o x ν (P+Q) l) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans l) _)
  have G:(X-C x)^(ν-2)∣asw P Q:=by
   rw[c]
   exact dvd_add
    (dvd_mul_of_dvd_left (b96 x ν (P+Q) l) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 2)).trans l) _)
  have e:(X-C x)^(μ+ν-2)∣al2 J E P Q:=by
   unfold al2
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have j:=dvd_mul_of_dvd_left (mul_dvd_mul G g) P
    rw[<- pow_add] at j
    exact(pow_dvd_pow _ (by omega)).trans j
   ·have s:(X-C x)^(μ-1)∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_left k _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans g) _)
    have b:=mul_dvd_mul z s
    rw[<- pow_add] at b
    exact(pow_dvd_pow _ (by omega)).trans b
   ·have t:(X-C x)^((ν-1)+μ)∣agH P Q*J:=by
     rw[pow_add];exact mul_dvd_mul z g
    have u:(X-C x)^((ν-1)+μ)∣Ny 2 J E*agH P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right t (Ny 2 J E)) P
     simpa only[mul_assoc] using this
    exact(pow_dvd_pow _ (by omega)).trans u
  have h:=(le_rootMultiplicity_iff a).mpr e
  rw[f];dsimp only[μ,ν] at h ⊢;omega
 ·intro o
  obtain⟨U,hU⟩:(X-C x)^4∣P+Q:=(pow_dvd_pow _ o).trans l
  have v:(X-C x)^4∣(P+Q).derivative:=by
   rw[hU,show (4:ℕ)=4*1 by decide,uvl]
   exact dvd_mul_right _ _
  have w:(X-C x)^4∣hasseDeriv 2 (P+Q):=by
   rw[hU,show (4:ℕ)=4*1 by decide,uyw]
   exact dvd_mul_right _ _
  have m:(X-C x)^4∣agH P Q:=by
   rw[d]
   exact dvd_add (dvd_mul_of_dvd_left v _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have y:(X-C x)^4∣asw P Q:=by
   rw[c]
   exact dvd_add (dvd_mul_of_dvd_left w _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have e:(X-C x)^(μ+3)∣al2 J E P Q:=by
   unfold al2
   refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
   ·have j:=dvd_mul_of_dvd_left (mul_dvd_mul y g) P
    rw[<- pow_add] at j
    exact(pow_dvd_pow _ (by omega)).trans j
   ·have s:(X-C x)^(μ-1)∣J.derivative*P+J*P.derivative:=
     dvd_add (dvd_mul_of_dvd_left k _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans g) _)
    have b:=mul_dvd_mul m s
    rw[<- pow_add] at b
    exact(pow_dvd_pow _ (by omega)).trans b
   ·have t:(X-C x)^(4+μ)∣agH P Q*J:=by
     rw[pow_add];exact mul_dvd_mul m g
    have u:(X-C x)^(4+μ)∣Ny 2 J E*agH P Q*J*P:=by
     have:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right t (Ny 2 J E)) P
     simpa only[mul_assoc] using this
    exact(pow_dvd_pow _ (by omega)).trans u
  have h:=(le_rootMultiplicity_iff a).mpr e
  rw[f];dsimp only[μ] at h ⊢;omega
lemma hNM(x:F){J E P Q:F[X]}
  (O:J≠0)(V:E≠0)(t:P≠0)(W:Q≠0)(v:IsCoprime P Q)
  (u:agH P Q≠0)(i:ajD J E P Q=0)
  (y:J.rootMultiplicity x=1)(wa:E.rootMultiplicity x=0)
  (wb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0):
  let ν:=(P+Q).rootMultiplicity x
  (1<=ν->2<=((agH P Q).rootMultiplicity x:ℤ)) /\
  (4<=ν->6<=((agH P Q).rootMultiplicity x:ℤ)):=by
 intro ν
 have c:al2 J E P Q=0:=by
  by_contra N
  exact(uw1 J E P Q O t).mpr N i
 have T:P.rootMultiplicity x=0/\Q.rootMultiplicity x=0:=by
  rcases uxa x t W v with wc | wd<;>exact⟨by omega,by omega⟩
 set π:F[X]:=X-C x
 have k:π≠0:=X_sub_C_ne_zero x
 have n:π.derivative=1:=derivative_X_sub_C x
 have e:π.eval x=0:=by simp[π]
 obtain⟨J₀,hJ_eq,hJ₀_ndvd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J O x
 rw[y,pow_one] at hJ_eq
 have a:J₀.eval x≠0:=fun h=>hJ₀_ndvd (dvd_iff_isRoot.mpr h)
 have f:E.eval x≠0:=fun h=>by
  have:1<=E.rootMultiplicity x:=
   (le_rootMultiplicity_iff V).mpr (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have g:P.eval x≠0:=fun h=>by
  have:1<=P.rootMultiplicity x:=
   (le_rootMultiplicity_iff t).mpr (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have o:J.derivative=J₀+π*J₀.derivative:=by
  rw[hJ_eq,derivative_mul,n,one_mul]
 have w:Ny 1 J E=E*J₀+π*(E*J₀.derivative+J₀*E.derivative):=by
  unfold Ny;rw[hasseDeriv_one,o,hJ_eq];ring
 let s:=E*J₀.derivative+J₀*E.derivative
 have j:∀ m:ℕ,π^m∣asw P Q->π^m∣agH P Q->π^(m+1)∣agH P Q:=by
  intro m D H
  obtain⟨W₀,hW_eq⟩:=H
  obtain⟨T₀,hT_eq⟩:=D
  have d:al2 J E P Q =
    π^m*(E*J₀^2*P*W₀ +
     π*((E*J₀+π*s)*(T₀*J₀*P+W₀*(J₀.derivative*P+J₀*P.derivative)) +
      s*(W₀*J₀*P)+Ny 2 J E*W₀*J₀*P)):=by
   unfold al2
   rw[w,hW_eq,hT_eq,o]
   conv_lhs =>
    arg 1;arg 2;arg 1;arg 1;arg 2
    rw[hJ_eq]
   conv_lhs =>
    arg 1;arg 2;arg 2;arg 2;arg 2;arg 1
    rw[hJ_eq]
   conv_lhs =>
    arg 2;arg 1;arg 2
    rw[hJ_eq]
   dsimp only[s]
   ring
  rw[c] at d
  have q:=(mul_eq_zero.mp d.symm).resolve_left (pow_ne_zero m k)
  have l:=congrArg (Polynomial.eval x) q
  rw[eval_add,eval_mul (p:=π),e,zero_mul,add_zero,eval_zero] at l
  have b:W₀.eval x=0:=by
   rw[eval_mul] at l
   rcases mul_eq_zero.mp l with h1 | h2
   ·exfalso
    simp only[eval_mul,eval_pow] at h1
    exact mul_ne_zero (mul_ne_zero f (pow_ne_zero 2 a)) g h1
   ·exact h2
  obtain⟨W₁,hW₁⟩:=dvd_iff_isRoot.mpr b
  refine⟨W₁, ?_⟩
  rw[hW_eq,hW₁];ring
 have S:=diG x P Q u
 constructor
 ·intro _
  have h1:π^1∣agH P Q:=j 0 (by simp) (by simp)
  have M:1<=(agH P Q).rootMultiplicity x:=(le_rootMultiplicity_iff u).mpr h1
  omega
 ·intro r
  have hS:π^4∣P+Q:=(pow_dvd_pow _ r).trans (pow_rootMultiplicity_dvd (P+Q) x)
  obtain⟨U,hU⟩:=hS
  have z:π^4∣(P+Q).derivative:=by
   rw[hU,show (4:ℕ)=4*1 by decide,uvl]
   exact dvd_mul_right _ _
  have A:π^4∣hasseDeriv 2 (P+Q):=by
   rw[hU,show (4:ℕ)=4*1 by decide,uyw]
   exact dvd_mul_right _ _
  have G:π^4∣agH P Q:=by
   have hW_eq:agH P Q=(P+Q).derivative*Q+(P+Q)*Q.derivative:=by
    unfold agH;rw[derivative_mul,derivative_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*Q.derivative)
   rw[hW_eq]
   exact dvd_add (dvd_mul_of_dvd_left z _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have B:π^4∣asw P Q:=by
   have hT_eq:asw P Q=hasseDeriv 2 (P+Q)*Q+(P+Q)*hasseDeriv 2 Q:=by
    unfold asw;rw[map_add]
    linear_combination -CharTwo.two_eq_zero (R:=F[X])*(Q*hasseDeriv 2 Q)
   rw[hT_eq]
   exact dvd_add (dvd_mul_of_dvd_left A _) (dvd_mul_of_dvd_left ⟨U,hU⟩ _)
  have h5:π^5∣agH P Q:=j 4 B G
  have M:5<=(agH P Q).rootMultiplicity x:=(le_rootMultiplicity_iff u).mpr h5
  omega
omit [CharP F 2] in
lemma mGN(J E P Q:F[X])
  (l:J≠0)(m:P≠0)(n:ajD J E P Q≠0):
  jO (ajD J E P Q) <=
   max ((Ny 1 J E).natDegree:ℤ) ((Ny 2 J E).natDegree:ℤ) +
    (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
 have e:al2 J E P Q≠0:=(uw1 J E P Q l m).mp n
 have k:jO (ajD J E P Q) =
   ((al2 J E P Q).natDegree:ℤ)-((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  unfold ajD
  rw[<- map_mul,ufz (ι_ne_zero e) (ι_ne_zero (mul_ne_zero l m)),
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul l m]
  push_cast;ring
 rw[k]
 let j:=max (Ny 1 J E).natDegree (Ny 2 J E).natDegree
 have f:(asw P Q).natDegree<=P.natDegree+Q.natDegree:=by
  unfold asw
  refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·exact natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_hasseDeriv_le 2 P) _)
  ·exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_hasseDeriv_le 2 Q) _)
 have g:(agH P Q).natDegree<=P.natDegree+Q.natDegree:=by
  unfold agH
  exact(natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have d:(J*P).natDegree<=J.natDegree+P.natDegree:=natDegree_mul_le
 have a:(J.derivative*P+J*P.derivative).natDegree<=J.natDegree+P.natDegree:=by
  rw[<- derivative_mul]
  exact(natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 have c:(al2 J E P Q).natDegree<=j+(P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
  unfold al2
  refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·refine natDegree_mul_le.trans ?_
   have o:(Ny 1 J E).natDegree<=j:=le_max_left _ _
   have p:(asw P Q*J*P+agH P Q*(J.derivative*P+J*P.derivative)).natDegree <=
     (P.natDegree+Q.natDegree)+(J.natDegree+P.natDegree):=by
    refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·rw[mul_assoc]
     exact natDegree_mul_le.trans (Nat.add_le_add f d)
    ·exact natDegree_mul_le.trans (Nat.add_le_add g a)
   omega
  ·have o:(Ny 2 J E).natDegree<=j:=le_max_right _ _
   have p:(Ny 2 J E*agH P Q*J*P).natDegree <=
     (Ny 2 J E).natDegree+(agH P Q).natDegree+(J*P).natDegree:=by
    rw[mul_assoc (Ny 2 J E*agH P Q)]
    exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
   omega
 have h:((al2 J E P Q).natDegree:ℤ) <=
   (j:ℤ)+((P.natDegree:ℤ)+(Q.natDegree:ℤ))+((J.natDegree:ℤ)+(P.natDegree:ℤ)):=by
  exact_mod_cast c
 have b:(j:ℤ)=max ((Ny 1 J E).natDegree:ℤ) ((Ny 2 J E).natDegree:ℤ):=by
  dsimp only[j];push_cast;rfl
 linarith only[h,b]
omit [CharP F 2] in
lemma hVV[IsAlgClosed F](J E P Q:F[X])
  (j:J≠0)(h:P≠0)(k:Q≠0)(g:IsCoprime P Q)
  (l:ajD J E P Q≠0)(S:Finset F)
  (d:HQ (ajD J E P Q)⊆S)
  (b:P.roots.toFinset⊆S)(c:Q.roots.toFinset⊆S):
  (∑ x∈S,(ord x (ajD J E P Q) -
    |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|)) <=
   max ((Ny 1 J E).natDegree:ℤ) ((Ny 2 J E).natDegree:ℤ):=by
 rw[Finset.sum_sub_distrib,Fh _ S d]
 have a:
   (∑ x∈S, |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|) =
    (P.natDegree:ℤ)+(Q.natDegree:ℤ):=by
  have e:∀ x∈S,
    |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
     (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=
   fun x _=>u1c x h k g
  rw[Finset.sum_congr rfl e,Finset.sum_add_distrib,<- Nat.cast_sum,<- Nat.cast_sum,
   ujo P S b,ujo Q S c]
 rw[a]
 have f:=mGN J E P Q j h l
 linarith only[f]
noncomputable def bsq (a:F)(J E b:F[X]):F[X]:=
 Ny 1 J E*((J*b).derivative+C a*(J*b))+Ny 2 J E*(J*b)
lemma in5{a:F}{J E b:F[X]}(e:Ny 1 J E≠0)(yn:b≠0)
 (d:2*(Ny 1 J E).natDegree+b.natDegree<J.natDegree):
 bsq a J E b≠0:=by
 intro z
 have c:J∣(Ny 1 J E)^2*b:=by
  refine⟨Ny 1 J E*(E.derivative*b-E*b.derivative-E*C a*b)-
   E*Ny 2 J E*b,?_⟩
  unfold bsq at z
  unfold Ny at z ⊢
  rw[hasseDeriv_one,derivative_mul] at z
  rw[hasseDeriv_one]
  linear_combination E*z
 have f:=natDegree_le_of_dvd c (mul_ne_zero (pow_ne_zero 2 e) yn)
 rw[natDegree_mul (pow_ne_zero 2 e) yn,natDegree_pow] at f
 omega
lemma ikz(a:F)(J E b:F[X]):
 (bsq a J E b).natDegree<=
   max (Ny 1 J E).natDegree (Ny 2 J E).natDegree+J.natDegree+b.natDegree:=by
 have d:(J*b).natDegree<=J.natDegree+b.natDegree:=natDegree_mul_le
 have h:((J*b).derivative+C a*(J*b)).natDegree<=J.natDegree+b.natDegree:=by
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans d)) ?_
  apply natDegree_mul_le.trans
  rw[natDegree_C,zero_add];exact d
 unfold bsq
 apply(natDegree_add_le _ _).trans
 apply max_le<;>apply natDegree_mul_le.trans<;>omega
private lemma idk(x a:F)(J E b:F[X])
 (l:X-C x∣J)(m:X-C x∣b)
 (d:hasseDeriv 2 b+C a*b.derivative=0):
 (X-C x)^3∣bsq a J E b:=by
 obtain⟨j,rfl⟩:=l
 obtain⟨y,rfl⟩:=m
 let t:=X-C x
 have e:(t^2).derivative=0:=by
  rw[pow_two,derivative_mul,show t.derivative=1 from derivative_X_sub_C x,
    one_mul,mul_one,<-two_mul,CharTwo.two_eq_zero,zero_mul]
 have n:y.derivative.eval x+a*y.eval x=0:=by
  rw[cpq,derivative_mul,derivative_X_sub_C] at d
  have h:=congrArg (Polynomial.eval x) d
  simpa using h
 let v:=Ny 1 (t*j) E*((j*y).derivative+C a*(j*y))+Ny 2 (t*j) E*(j*y)
 have k:v.eval x=0:=by
  unfold v t Ny
  rw[hasseDeriv_one,cpq,derivative_mul,derivative_mul,derivative_X_sub_C]
  simp only[eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,eval_one,
    zero_mul,mul_zero,one_mul,zero_add,add_zero]
  linear_combination E.eval x*(j.eval x)^2*n+
   E.eval x*j.eval x*j.derivative.eval x*y.eval x*CharTwo.two_eq_zero (R:=F)
 have f:t∣v:=dvd_iff_isRoot.mpr k
 change t^3∣bsq a (t*j) E (t*y)
 have g:t*j*(t*y)=t^2*(j*y):=by ring
 unfold bsq
 rw[g,derivative_mul,e,zero_mul,zero_add]
 have c:t^3∣t^2*v:=by rw[pow_succ];exact mul_dvd_mul_left _ f
 convert c using 1
 unfold v
 ring
lemma idj{a:F}{J E c:F[X]}(x:F)
 (o:bsq a J E c≠0)(s:hasseDeriv 2 c+C a*c.derivative=0)
 (u:c.rootMultiplicity x<=1):
 let μ:ℤ:=J.rootMultiplicity x
 let e:ℤ:=c.rootMultiplicity x
 let n:ℤ:=((bsq a J E c).rootMultiplicity x:ℤ)-μ-e
 (μ=0 -> -e<=n)/\(μ=1->2*e-1<=n)/\(2<=μ->μ-2<=n):=by
 intro μ e n
 have g:=pow_rootMultiplicity_dvd J x
 have m:=pow_rootMultiplicity_dvd c x
 refine⟨by unfold n;omega,?_,?_⟩
 ·intro h
  by_cases t:c.rootMultiplicity x=0
  ·unfold n e;omega
  have p:X-C x∣J:=by rw[show J.rootMultiplicity x=1 by unfold μ at h;omega,pow_one] at g;exact g
  have q:X-C x∣c:=by rw[show c.rootMultiplicity x=1 by omega,pow_one] at m;exact m
  have z:=(le_rootMultiplicity_iff o).mpr (idk x a J E c p q s)
  unfold n e;omega
 intro h
 let r:=J.rootMultiplicity x
 let b:=c.rootMultiplicity x
 have v:2<=r:=by unfold μ at h;unfold r;omega
 have f:(X-C x)^(r+b)∣J*c:=by rw[pow_add];exact mul_dvd_mul g m
 have j:(X-C x)^(r-1)∣Ny 1 J E:=by
  unfold Ny
  rw[hasseDeriv_one]
  exact dvd_add (dvd_mul_of_dvd_right (u6o x r J g) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le r 1)).trans g) _)
 have k:(X-C x)^(r-2)∣Ny 2 J E:=by
  unfold Ny
  exact dvd_add (dvd_mul_of_dvd_right (b96 x r J g) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le r 2)).trans g) _)
 have d:(X-C x)^(r+b-1)∣(J*c).derivative+C a*(J*c):=
  dvd_add (u6o x (r+b) _ f)
   (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le (r+b) 1)).trans f) _)
 have l:2*r+b-2<=(bsq a J E c).rootMultiplicity x:=by
  rw[le_rootMultiplicity_iff o]
  unfold bsq
  apply dvd_add
  ·rw[show 2*r+b-2=r-1+(r+b-1) by omega,pow_add]
   exact mul_dvd_mul j d
  rw[show 2*r+b-2=r-2+(r+b) by omega,pow_add]
  exact mul_dvd_mul k f
 unfold n μ e
 unfold r b at l
 omega
lemma utr[PerfectRing F 2](a:FractionRing F[X])(z:a≠0):
  let P:=(ratModel a).num
  let Q:=(ratModel a).denom
  P≠0/\Q≠0/\IsCoprime P Q /\
  (∀ x:F,ord x a=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)) /\
  (rationalDerivative a≠0 ->
   agH P Q≠0 /\
   ∀ x:F,ord x (rationalDerivative a/a) =
    ((agH P Q).rootMultiplicity x:ℤ) - |ord x a|) /\
  (rationalDerivative a=0 -> ∀ x:F,ord x a % 2=0) /\
  (a+1≠0 -> ∀ x:F,ord x a=0 ->
   ord x (a+1)=((P+Q).rootMultiplicity x:ℤ)):=by
 intro P Q
 have l:ratModel a≠0:=(_root_.map_ne_zero ratModel).mpr z
 have k:P≠0:=RatFunc.num_ne_zero l
 have f:Q≠0:=(ratModel a).denom_ne_zero
 have g:IsCoprime P Q:=(ratModel a).isCoprime_num_denom
 have b:a=algebraMap F[X] (FractionRing F[X]) P /
   algebraMap F[X] (FractionRing F[X]) Q:=by
  apply ratModel.injective
  rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
  exact(ratModel a).num_div_denom.symm
 have e:∀ x:F,ord x a=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ):=
  fun _=>rfl
 refine⟨k,f,g,e, ?_, ?_, ?_⟩
 ·intro u
  have c:rationalDerivative a =
    algebraMap F[X] (FractionRing F[X]) (agH P Q) /
     (algebraMap F[X] (FractionRing F[X]) Q)^2:=by
   rw[b,uv8 P Q (ι_ne_zero f)]
   rfl
  have p:agH P Q≠0:=by
   intro w
   apply u
   rw[c,w,map_zero,zero_div]
  refine⟨p,fun x => ?_⟩
  have h:rationalDerivative a/a =
    algebraMap F[X] (FractionRing F[X]) (agH P Q) /
     algebraMap F[X] (FractionRing F[X]) (P*Q):=by
   rw[c,b,map_mul]
   field_simp[ι_ne_zero k,ι_ne_zero f]
  rw[h,uo4 x p (mul_ne_zero k f),
   rootMultiplicity_mul (mul_ne_zero k f),e x,u1c x k f g]
  push_cast;ring
 ·intro q x
  have c:rationalDerivative a =
    algebraMap F[X] (FractionRing F[X]) (agH P Q) /
     (algebraMap F[X] (FractionRing F[X]) Q)^2:=by
   rw[b,uv8 P Q (ι_ne_zero f)]
   rfl
  have t:(P*Q).derivative=0:=by
   rw[q] at c
   have s:algebraMap F[X] (FractionRing F[X]) (agH P Q)=0:=
    (div_eq_zero_iff.mp c.symm).resolve_right (pow_ne_zero 2 (ι_ne_zero f))
   have o:agH P Q=0:=
    (IsFractionRing.injective F[X] (FractionRing F[X])) (by rw[s,map_zero])
   exact o
  by_contra r
  have m:(P*Q).rootMultiplicity x % 2=1:=by
   rw[rootMultiplicity_mul (mul_ne_zero k f)]
   rw[e x] at r
   omega
  exact((u4G x (P*Q) (mul_ne_zero k f)).1 m).1 t
 ·intro v x s
  have d:a+1 =
    algebraMap F[X] (FractionRing F[X]) (P+Q) /
     algebraMap F[X] (FractionRing F[X]) Q:=by
   rw[b,map_add]
   field_simp[ι_ne_zero f]
  have j:P+Q≠0:=by
   intro w;apply v;rw[d,w,map_zero,zero_div]
  have n:Q.rootMultiplicity x=0:=by
   rcases uxa x k f g with y | n
   ·rw[e x] at s;omega
   ·exact n
  rw[d,uo4 x j f,n,Nat.cast_zero,sub_zero]
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma hR6(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(u:A.tA B=J^(2^j))(t:B.den=e^(2^j))
  (i:ℕ):
  4*(2^j*(Ny i J e).natDegree) <=
   8*B.den.natDegree+(Kr (C A.eta) B.num B.den).natDegree:=by
 let b:=Kr (C A.eta) B.num B.den
 let a:=(C A.gamma)^4*b
 have f:b≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have v:a.natDegree=b.natDegree:=by
  unfold a
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) f,natDegree_pow,natDegree_C]
  omega
 have d:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have m:J^(2^(j+2))=jF*e^(2^(j+2))+a:=by
  have o:jF*B.den^4=a+(A.tA B)^4:=B.amW
  rw[u,t,<- pow_mul,<- pow_mul,<- d] at o
  linear_combination -o-a*CharTwo.two_eq_zero (R:=K[X])
 have l:∀ n:ℕ,jF.coeff n≠0 -> ∃ r:ℕ,n=2^r:=by
  have⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have g:=eiJ jF J e a j i l m
 have k:B.den.natDegree=2^j*e.natDegree:=by rw[t,natDegree_pow]
 rw[k,<- v]
 exact g
lemma u09(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(P:J≠0)(M:e≠0)(S:(J*e).derivative≠0)
  (W:A.tA B=J^(2^j))(G:B.den=e^(2^j))
  (b:Finset L):
  4*(∑ x∈b,uf0 j J x) <=
   4*(B.den.natDegree:ℤ)+((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ)^j
 let d:=Kr (C A.eta) B.num B.den
 let a:=(C A.gamma)^4*d
 have u:d≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:a.natDegree=d.natDegree:=by
  unfold a
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) u,natDegree_pow,natDegree_C]
  omega
 have l:(2:ℕ)^(j+2)=H*4:=by unfold H;rw[pow_add];rfl
 have V:a=jF*e^(2^(j+2))+J^(2^(j+2)):=by
  have w:jF*B.den^4=a+(A.tA B)^4:=B.amW
  rw[W,G,<- pow_mul,<- pow_mul,<- l] at w
  linear_combination -w-(J^(2^(j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain⟨low,high,lo,hi,lin,split⟩:=usP (j+2) (by omega)
 have y:=edX (j+2) jF low high J e a ⟨lo,hi⟩ M lin split V
 have v:B.den.natDegree=H*e.natDegree:=by rw[G,natDegree_pow]
 have r:4*(H*(J*e).derivative.natDegree)<=4*B.den.natDegree+d.natDegree:=by
  have N:4*H*(a.natDegree/(2^(j+2)))<=a.natDegree:=by
   have D:4*H=2^(j+2):=by rw[l,mul_comm]
   rw[D]
   exact Nat.mul_div_le _ _
  have g:=Nat.mul_le_mul_left (4*H) y
  rw[Nat.mul_add] at g
  have i:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have F:4*H*e.natDegree=4*B.den.natDegree:=by rw[v];ring
  rw[i,F] at g
  omega
 have n:Function.Injective jK:=(algebraMap K L).injective
 have O:=(Polynomial.map_ne_zero_iff n).mpr P
 have U:=(Polynomial.map_ne_zero_iff n).mpr M
 have o:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[<- Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[o];exact(Polynomial.map_ne_zero_iff n).mpr S
 have f:=cNf (J.map jK) (e.map jK) O U nz b
 rw[o,natDegree_map_eq_of_injective n] at f
 have k:
   (∑ x∈b,uf0 j J x) =
    ((H:ℤ)*(∑ x∈b,(((J.map jK).rootMultiplicity x:ℤ) -
     ((J.map jK).rootMultiplicity x:ℤ) % 2))):=by
  unfold uf0
  rw[<- Finset.mul_sum]
 rw[k]
 have m:4*((H:ℤ)*((J*e).derivative.natDegree:ℤ)) <=
   4*(B.den.natDegree:ℤ)+(d.natDegree:ℤ):=by
  exact_mod_cast r
 have t:4*((H:ℤ)*(∑ x∈b,(((J.map jK).rootMultiplicity x:ℤ) -
   ((J.map jK).rootMultiplicity x:ℤ) % 2))) <=
   4*((H:ℤ)*((J*e).derivative.natDegree:ℤ)):=by
  have z:(0:ℤ)<=4*(H:ℤ):=by positivity
  have h:=mul_le_mul_of_nonneg_left f z
  linarith only[h]
 exact t.trans m
lemma bcN(i:ℕ)(J e:K[X]):
  Ny i (J.map jK) (e.map jK)=(Ny i J e).map jK:=by
 unfold Ny
 rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hasseDeriv_map,hasseDeriv_map]
lemma di9(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(O:J≠0)
  (N:A.tA B=J^(2^j))(M:B.den=e^(2^j))
  (a:EL)(S:a≠0)
  (D:ajD (J.map jK) (e.map jK) (ratModel a).num (ratModel a).denom≠0)
  (b:Finset L)
  (g:HQ (ajD (J.map jK) (e.map jK) (ratModel a).num (ratModel a).denom)⊆b)
  (c:HQ a⊆b):
  4*((2^j:ℕ):ℤ) *
   (∑ x∈b,(ord x (ajD (J.map jK) (e.map jK) (ratModel a).num (ratModel a).denom) -
    |ord x a|)) <=
   8*(B.den.natDegree:ℤ)+((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
 let r:=J.map jK
 let t:=e.map jK
 let P:=(ratModel a).num
 let Q:=(ratModel a).denom
 have o:Function.Injective jK:=(algebraMap K L).injective
 have z:r≠0:=(Polynomial.map_ne_zero_iff o).mpr O
 have w:=utr a S
 obtain⟨hPn,hQn,hcop,hord,_,_,_⟩:=w
 have d:P.roots.toFinset⊆b:=Finset.subset_union_left.trans c
 have f:Q.roots.toFinset⊆b:=Finset.subset_union_right.trans c
 have l:=hVV r t P Q z hPn hQn hcop D b g d f
 have k:(∑ x∈b,(ord x (ajD r t P Q) - |ord x a|)) =
   ∑ x∈b,(ord x (ajD r t P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|):=by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw[hord x]
 rw[k]
 have m:=hR6 A B j J e N M 1
 have n:=hR6 A B j J e N M 2
 have G:(Ny 1 r t).natDegree=(Ny 1 J e).natDegree:=by
  rw[bcN,natDegree_map_eq_of_injective o]
 have H:(Ny 2 r t).natDegree=(Ny 2 J e).natDegree:=by
  rw[bcN,natDegree_map_eq_of_injective o]
 rw[G,H] at l
 have y:(0:ℤ)<=4*((2^j:ℕ):ℤ):=by positivity
 have v:=mul_le_mul_of_nonneg_left l y
 have u:4*((2^j:ℕ):ℤ) *
   max ((Ny 1 J e).natDegree:ℤ) ((Ny 2 J e).natDegree:ℤ) <=
   8*(B.den.natDegree:ℤ)+((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  rcases le_total ((Ny 1 J e).natDegree:ℤ) ((Ny 2 J e).natDegree:ℤ) with h | h
  ·rw[max_eq_right h,mul_assoc];exact_mod_cast n
  ·rw[max_eq_left h,mul_assoc];exact_mod_cast m
 exact v.trans u
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.ufC
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY ubl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
private lemma iNK(D:kA):
  (@Finset.filter I (fun i:I=>D.k i=1) (fun _=>Classical.propDecidable _) Finset.univ).card=D.n1:=by
 unfold kA.n1
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter]
private lemma iJa(D:kA):
  (@Finset.filter I (fun i:I=>D.k i=0) (fun _=>Classical.propDecidable _) Finset.univ).card=D.n0:=by
 unfold kA.n0
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter]
noncomputable def cMs (D:kA)(x:L):ℤ:=
 -13*PA D x+28*u5m (fun i=>D.k i=1) x+
  30*u5m (fun i=>D.k i=0) x
lemma mKo(D:kA)(cap:∀ i,D.k i<=3)(s:Finset L)
  (b:uil D⊆s)
  (a:uwH (fun i=>D.k i=1)⊆s)
  (c:uwH (fun i=>D.k i=0)⊆s):
  (∑ x∈s,cMs D x)=
   -13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ):=by
 unfold cMs
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum]
 rw[uo9 D cap s b,hTn _ _ a,hTn _ _ c,iNK,iJa]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
end UnitGroupOfNativeAlphaTerminalTransportBonuses6407
section UnitTDich60
namespace ProximityPrize.SubmissionBinaryLower.jZ
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
section
private lemma m1k(j:ℕ):((2^j:ℕ):ℤ) % 3≠0:=by
 induction j with
 | zero=>decide
 | succ j ih=>
  rw[pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  omega
lemma hTg(r H:ℤ)(a:H % 3≠0):
 (3*r-2*H) % 3≠0:=by omega
lemma ayb(j:ℕ)(e:4<=j):
  let H:ℤ:=((2^j:ℕ):ℤ)
  16<=H/\16∣H/\H % 3≠0/\(H=16\/H=32\/64<=H):=by
 intro H
 have c:(16:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) e
 have b:(16:ℕ)∣2^j:=by
  have:2^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,<- pow_add,Nat.add_sub_of_le e]
  exact⟨2^(j-4),this⟩
 have a:j=4\/j=5\/6<=j:=by omega
 refine⟨by dsimp only[H];exact_mod_cast c,by dsimp only[H];exact_mod_cast b,
  m1k j, ?_⟩
 rcases a with rfl | rfl | f
 ·left;decide
 ·right;left;decide
 ·right;right
  have d:(64:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) f
  dsimp only[H];exact_mod_cast d
lemma unj(H G c:ℤ)(r:16<=H)(k:0<=G)
  (e:H∣G)(f:c=G-H*((G/H) % 2)):
  0<=c/\(G=0\/G=H\/2*H<=G) /\
  (2*H<=G->2*G<=3*c/\15*G+12*H<=30*c):=by
 obtain⟨q,rfl⟩:=e
 have a:0<H:=by linarith only[r]
 have l:0<=q:=by nlinarith only[a,k]
 have g:H*q/H=q:=Int.mul_ediv_cancel_left q (ne_of_gt a)
 rw[g] at f
 have b:q % 2=0\/q % 2=1:=by omega
 refine⟨?_, ?_, ?_⟩
 ·rcases b with h | h
  ·rw[f,h];nlinarith only[a,l]
  ·have m:1<=q:=by omega
   rw[f,h];nlinarith only[a,m]
 ·have n:q=0\/q=1\/2<=q:=by omega
  rcases n with rfl | rfl | o
  ·left;ring
  ·right;left;ring
  ·right;right;nlinarith only[a,o]
 ·intro j
  have s:2<=q:=by nlinarith only[a,j]
  have d:q=2\/q=3\/4<=q:=by omega
  rcases d with rfl | rfl | p
  ·rw[f];norm_num;constructor<;>linarith only[a]
  ·rw[f];norm_num;constructor<;>linarith only[a]
  ·rcases b with h | h<;>rw[f,h]<;>constructor<;>nlinarith only[a,p]
lemma uod{a:oY}{n:TerminalPointNumbers}
  (b:aaH a n):
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=a.qW
  let v:=a.RO
  r=n.firstCoefficient+2*n.crossPolynomial /\
  0<=n.wronskianOrder /\
  -δ<=n.determinantRoot /\
  2*w-r-6*δ<=4*n.determinantRoot /\
  (2*w>r+2*δ->2*w-r+n.wronskianOrder-6*δ<=4*n.determinantRoot) /\
  (δ=0->n.finalSource=1->1<=r) /\
  (δ=0\/δ=1) /\
  (v=0\/v=1) /\
  (v=1→δ=0/\n.leading=1/\w+4<=2*n.determinantRoot /\
   1<=r/\n.effectivePole+4<=2*n.wronskianOrder) /\
  (0<n.secondNumerator→δ=1->n.finalSource=1):=by
 intro r w δ v
 have O:r=n.firstCoefficient+2*n.crossPolynomial:=by
  have P:=b.D_eq;have H:=b.second_factor;dsimp only[r];omega
 have t:0<=n.wronskianOrder:=by
  have y:=b.effective_pole_nonneg;have z:=b.effective_pole_cap;omega
 have M:n.effectivePole<=2*n.GP:=by
  unfold TerminalPointNumbers.GP;omega
 have A:n.effectivePole-2*δ<=2*n.determinantRoot:=by
  have y:=b.determinant_lower;have z:=b.det_eq;dsimp only[δ];omega
 have h: -δ<=n.determinantRoot:=by
  have:=b.effective_pole_nonneg;omega
 have j:n.shiftedLoss=2*w-r:=by
  have y:=b.Di;have z:=b.amv;dsimp only[w,r];omega
 have d:2*w>r+2*δ ->
   2*w-r+n.wronskianOrder-6*δ<=4*n.determinantRoot:=by
  intro hgt
  have x:=b.aJQ
  rw[j] at x
  dsimp only[δ] at hgt ⊢
  have:2*w-r-2*a.qW<=2*n.effectivePole-n.wronskianOrder:=by
   omega
  omega
 have f:2*w-r-6*δ<=4*n.determinantRoot:=by
  by_cases hgt:2*w>r+2*δ
  ·have:=d hgt;omega
  ·omega
 have l:δ=0\/δ=1:=by cases a<;>simp[δ,oY.qW]
 have p:v=0\/v=1:=by cases a<;>simp[v,oY.RO]
 have o:δ=0->n.finalSource=1->1<=r:=by
  intro hδ0 o
  have S:=b.uiX
  have H:=b.second_factor
  have G:=b.cross_polynomial_nonneg
  dsimp only[δ] at hδ0
  omega
 have q:v=1→δ=0/\n.leading=1/\w+4<=2*n.determinantRoot /\
   1<=r/\n.effectivePole+4<=2*n.wronskianOrder:=by
  intro q
  have c:a = .three:=by cases a<;>simp_all [v,oY.RO]
  have hδ0:δ=0:=by subst c;rfl
  have u:=b.three_leading c
  have N:=b.three_middle c
  have C:=b.three_resultant c
  have Q:=b.S_eq
  have B:=b.det_eq
  have R:=b.second_source_simple
  have J:=b.first_factor
  have T:=b.first_source_simple
  have G:=b.cross_polynomial_nonneg
  have m:=b.three_effective_pole_cap c
  dsimp only[w]
  refine⟨hδ0,u, ?_, ?_,m⟩
  ·omega
  ·omega
 have e:0<n.secondNumerator→δ=1->n.finalSource=1:=by
  intro g D
  have k:a.isNode=1:=by
   cases a<;>simp_all [δ,oY.qW,oY.isNode]
  have s:=b.originY1 k
  rw[ite_eq_left g] at s
  exact s
 exact⟨O,t,h,f,d,o,l,p,q,e⟩
lemma ul6{b:oY}{n:TerminalPointNumbers}
  (a:aaH b n)(N:n.secondNumerator=0):
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=b.qW
  let v:=b.RO
  0<=n.firstCoefficient /\
  0<=r /\
  (δ=1->n.finalSource=0) /\
  w<=r+δ /\
  (w<0 -> -w<=n.determinantRoot) /\
  (v=1->2<=r/\w<=0/\(w<0->1-w<=n.determinantRoot)):=by
 intro r w δ v
 obtain⟨hr,_,hK_lo,_,_,_,hδ01,_,hv1,_⟩:=uod a
 have c:δ=1->b.isNode=1:=by
  cases b<;>simp[δ,oY.qW,oY.isNode]
 have h:δ=1->n.finalSource=0:=by
  intro g
  have s:=a.originY1 (c g)
  rw[N] at s
  simpa using s
 have T:0<=n.firstCoefficient:=by
  have wo:=a.uiX
  have J:=a.second_factor
  rcases hδ01 with hδ0 | g
  ·omega
  ·have P:=h g
   omega
 have wd:=a.cross_polynomial_nonneg
 have wp:=a.first_numerator_nonneg
 have wg:=a.leading_nonneg
 have wj:=a.middle_lower
 have wi:=a.first_factor
 have hy:=a.first_source_simple
 have he:=a.second_source_simple
 have m:=a.polar_triangle
 have o:=a.root_triangle
 have D:=a.polar_eq
 have wa:=a.w_eq
 have wc:=a.amv
 have wn:n.shiftedRoot=n.firstCoefficient+n.firstNumerator+n.crossPolynomial-w:=by
  dsimp only[w];omega
 have V:n.polarOrder=n.leading-2*w:=by
  rw[D];dsimp only[w];omega
 have W:0<=r:=by omega
 have B:w<=r+δ:=by
  by_contra Q
  push Not at Q
  rcases hδ01 with hδ0 | g
  ·have we:0<=n.determinantRoot:=by omega
   have j:n.polarOrder<n.determinantRoot:=by omega
   have y:n.shiftedRoot<=n.polarOrder:=by
    have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=m
    omega
   have d:n.firstNumerator=0/\n.crossPolynomial=0/\n.middle=0 /\
     n.initialSource=1/\w=r+1:=by omega
   have S:=a.middle_plane
   have wh:=a.umD
   have J:=a.second_factor
   have hD:=a.D_eq
   have M:=a.wronskian
   have R:=a.effective_pole_nonneg
   have u:0<=n.GP:=by unfold TerminalPointNumbers.GP;omega
   have l:2*n.HG δ<=r+1:=by
    unfold TerminalPointNumbers.HG
    dsimp only[δ] at hδ0 ⊢
    rw[hδ0,d.2.2.1,M,d.1]
    have:n.firstCoefficient=r:=by omega
    omega
   dsimp only[w,δ] at d hδ0 l ⊢
   rw[hδ0] at S l
   omega
  ·have wf: -1<=n.determinantRoot:=by omega
   have k:n.leading<=2*n.firstCoefficient+1+(if 0<n.firstNumerator then 1 else 0):=by
    have wb:=a.originY (c g)
    split_ifs at wb ⊢<;>omega
   have j:n.polarOrder<n.determinantRoot:=by
    split_ifs at k<;>omega
   have x:n.polarOrder<n.shiftedRoot:=by
    split_ifs at k<;>omega
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=m
   omega
 have t:w<0 -> -w<=n.determinantRoot:=by
  intro C
  have:min n.polarOrder n.shiftedRoot<=n.determinantRoot:=o
  omega
 have A:v=1->2<=r/\w<=0/\(w<0->1-w<=n.determinantRoot):=by
  intro hv
  have e:b = .three:=by cases b<;>simp_all [v,oY.RO]
  have p:b.isNode=1:=by subst e;rfl
  have hδ0:δ=0:=by subst e;rfl
  have P:n.finalSource=0:=by
   have s:=a.originY1 p;rw[N] at s;simpa using s
  have O:=a.three_leading e
  have wk:=a.three_middle e
  have J:=a.second_factor
  have wm:2<=n.firstCoefficient:=by omega
  have i:2<=r:=by omega
  have f:n.effectivePole=0:=by
   by_contra wl
   have z:0<n.effectivePole:=by have:=a.effective_pole_nonneg;omega
   have G:=a.quartic_first z
   have H:=a.quartic_limit
   rw[p,N] at G H
   dsimp only[δ] at hδ0
   rw[hδ0] at G H
   omega
  have F:w<=0:=by
   have U:=a.polar_lower
   have u:n.GP=0:=by unfold TerminalPointNumbers.GP;rw[f];decide
   have M:=a.wronskian
   dsimp only[δ] at hδ0
   rw[u,f,hδ0,O] at U
   dsimp only[w]
   omega
  have q:w<0->1-w<=n.determinantRoot:=by
   intro C
   have:min n.polarOrder n.shiftedRoot<=n.determinantRoot:=o
   omega
  exact⟨i,F,q⟩
 exact⟨T,W,h,B,t,A⟩
lemma unb{d:oY}{n:TerminalPointNumbers}
  (a:aaH d n)(v:0<n.secondNumerator)
  (u:n.secondNumerator<=n.crossPolynomial):
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=d.qW
  n.secondNumerator<=n.firstNumerator /\
  2*n.secondNumerator-δ<=r /\
  w<=r:=by
 intro r w δ
 obtain⟨hr,_,hK_lo,_,_,_,hδ01,_,_,_⟩:=uod a
 have t:n.secondDenominator=0:=by
  rcases a.coprime_second with h | h<;>lia
 have q:=a.cross_upper_first
 have s:=a.first_denominator_nonneg
 have k:n.secondNumerator<=n.firstNumerator:=by lia
 have y:=a.uiX
 have c:2*n.secondNumerator-δ<=r:=by dsimp only[δ];lia
 have e:w<=r:=by
  by_contra g
  push Not at g
  have f:=a.polar_eq
  have l:=a.w_eq
  have m:=a.amv
  have o:=a.first_factor
  have z:=a.first_source_simple
  have x:=a.middle_lower
  have b:=a.polar_triangle
  have j:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
   rw[f];dsimp only[w];lia
  have p:n.shiftedRoot=n.firstCoefficient+n.firstNumerator+n.crossPolynomial-w:=by
   dsimp only[w];lia
  have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=b
  dsimp only[δ] at hδ01 hK_lo c ⊢
  lia
 exact⟨k,c,e⟩
lemma ukb{a:oY}{n:TerminalPointNumbers}
  (b:aaH a n)(q:0<n.secondNumerator)
  (p:n.crossPolynomial<n.secondNumerator):
  let r:=2*n.terminalDenominator+n.finalSource
  let v:=a.RO
  n.firstNumerator=n.crossPolynomial /\
  n.wronskianOrder=r /\
  0<=r /\
  0<n.secondNumerator+n.firstDenominator-n.crossPolynomial /\
  (v=1->2<=r):=by
 intro r v
 obtain⟨hr,hθ0,_,_,_,_,_,_,hv1,_⟩:=uod b
 have o:n.secondDenominator=0:=by
  rcases b.coprime_second with h | h<;>omega
 have g:=b.cross_low
 have k:=b.cross_upper_first
 have m:=b.first_denominator_nonneg
 have d:n.firstNumerator=n.crossPolynomial:=by omega
 have c:n.wronskianOrder=r:=by have:=b.wronskian;omega
 have e:v=1->2<=r:=by
  intro l
  have f:=(hv1 l).2.2.2.2
  have j:=b.effective_pole_nonneg
  omega
 exact⟨d,c,by omega,by omega,e⟩
lemma uwK{c:oY}{n:TerminalPointNumbers}
  (a:aaH c n)(wb:8<=n.secondNumerator)
  (wj:2*n.terminalDenominator+n.finalSource<n.secondNumerator-n.firstDirection):
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=c.qW
  let v:=c.RO
  n.crossPolynomial<n.secondNumerator /\
  n.firstNumerator=n.crossPolynomial /\
  n.wronskianOrder=r /\
  0<=r /\
  ((w=2*n.secondNumerator+n.leading-r /\
   n.effectivePole=w-δ /\
   w<=2*r+δ-4*v /\
   w-3*δ<=2*n.determinantRoot /\
   5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2 /\
   (δ=0->w % 2=1->w+1<=2*n.determinantRoot)) \/
   (δ=1/\v=0/\w=r+1/\n.determinantRoot=-1/\r<=1 /\
   0<n.leading+2*n.secondNumerator-w-r /\
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial)):=by
 intro r w δ v
 have U:0<n.secondNumerator:=by lia
 have T:n.crossPolynomial<n.secondNumerator:=by
  by_contra D
  push Not at D
  have F:=(unb a U D).2.2
  lia
 obtain⟨huC,hθr,hr0,hLS,_⟩:=ukb a U T
 obtain⟨hr,_,hK_lo,_,_,_,hδ01,hv01,hv1,_⟩:=uod a
 have H:=a.polar_eq
 have S:=a.w_eq
 have W:=a.amv
 have Q:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  rw[H];dsimp only[w];lia
 have wh:n.shiftedRoot=r-w:=by dsimp only[w];lia
 have d:=a.polar_triangle
 have q:=a.shift_triangle
 refine⟨T,huC,hθr,hr0, ?_⟩
 by_cases k:w=2*n.secondNumerator+n.leading-r
 ·left
  have wc:=a.leading_nonneg
  have wi:9<=w:=by lia
  have x:n.shiftedLoss=2*w-r:=by
   have h1:=a.Di;dsimp only[w];lia
  have j:w-δ<=n.effectivePole:=by
   have R:=a.aJQ
   rw[x,hθr] at R
   dsimp only[δ] at hδ01 ⊢
   lia
  have o:n.GP>n.wronskianOrder-n.effectivePole:=by
   unfold TerminalPointNumbers.GP
   dsimp only[δ] at hδ01 j ⊢
   lia
  have wf:=a.polar_exact o
  have b:n.effectivePole=w-δ:=by
   dsimp only[w,δ] at k j hδ01 ⊢
   lia
  have y:w<=2*r+δ-4*v:=by
   have C:=a.effective_pole_cap
   rcases hv01 with hv0 | J
   ·lia
   ·have⟨l,_,_,_,h3cap⟩:=hv1 J
    lia
  have M:w-3*δ<=2*n.determinantRoot:=by
   have m:=a.determinant_lower
   have s:=a.det_eq
   unfold TerminalPointNumbers.GP at m
   dsimp only[δ] at b ⊢
   lia
  have f:δ=0->w % 2=1->w+1<=2*n.determinantRoot:=by
   intro l V
   have m:=a.determinant_lower
   have s:=a.det_eq
   unfold TerminalPointNumbers.GP at m
   dsimp only[δ] at l b
   rw[l,b] at m
   lia
  have N:5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2:=by
   have P:=a.middle_plane
   have wd:=a.umD
   have hD:=a.D_eq
   have wg:=a.second_factor
   have G:=a.middle_lower
   have C:=a.effective_pole_cap
   have B:4*n.HG δ<=2*r-n.effectivePole+2:=by
    unfold TerminalPointNumbers.HG TerminalPointNumbers.GP
    dsimp only[δ] at G ⊢
    lia
   dsimp only[w,r,δ] at P B b ⊢
   lia
  exact⟨k,b,y,M,N,f⟩
 ·right
  have A:n.determinantRoot=r-w:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=d
   have:min n.determinantRoot n.polarOrder<=n.shiftedRoot:=q
   lia
  have t:δ=1:=by lia
  have z:w=r+1:=by lia
  have u:n.determinantRoot=-1:=by lia
  have hv0:v=0:=by
   rcases hv01 with h | h
   ·exact h
   ·have:=(hv1 h).1;lia
  have g:0<n.leading+2*n.secondNumerator-w-r:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=d
   lia
  have p:r<=1:=by
   have e:c = .one\/c = .zero:=by
    cases c<;>simp_all [δ,oY.qW]
   have i:0<=11+n.leading+n.finalSource+4*n.resultantDirection:=by
    rcases e with O | O
    ·have:=a.one_resultant O;lia
    ·exact a.zero_resultant O
   have hS:=a.S_eq
   have s:=a.det_eq
   have we:=a.first_factor
   have hy:=a.first_source_simple
   have G:=a.middle_lower
   have he:=a.second_source_simple
   have wa:=a.cross_polynomial_nonneg
   dsimp only[δ] at t
   lia
  exact⟨t,hv0,z,u,p,g,hLS⟩
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK(f:K[X])(h:f≠0):ji f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
noncomputable def upA (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(e:K[X])(a:EL):EL:=
 (ext (ji e))^(2^(j-2))*(ext (A.aeo B)*ext (A.apl B))/a
lemma ehJ
  (data:A.OR B r)
  (j:ℕ)(V:4<=j)(e:K[X])(en:e≠0)
  (F:B.den=e^(2^j))
  (h b:EL)(N:h^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (v:upA A B j e h=b^(2^(j-4)))
  (rn:b≠0)(J:b+1≠0)(x:L)
  (m:ℤ)
  (we:(data.Em x m).secondDenominator=0)
  (wf:0<(data.Em x m).leading+2*(data.Em x m).secondNumerator -
   ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
   (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource))
  (wg:0<(data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
   (data.Em x m).crossPolynomial):
  ord x b=0 /\
  0<((ratModel b).num+(ratModel b).denom).rootMultiplicity x /\
  4*min ((data.Em x m).leading+2*(data.Em x m).secondNumerator -
    ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
    (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource))
   ((data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
    (data.Em x m).crossPolynomial) <=
   ((2^j:ℕ):ℤ)*(((ratModel b).num+(ratModel b).denom).rootMultiplicity x:ℤ):=by
 let u:=upA A B j e h
 have a (w:E)(wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=a _ data.abU
 have i:=a _ data.aMX
 have W:=a _ data.aL9
 have Yn:=a _ (A.ulL B)
 have zn:(ext (ji e))^(2^(j-2))≠0:=pow_ne_zero _ (a _ (nzK _ en))
 have cn:h≠0:=fun z=>mul_ne_zero (mul_ne_zero i W) Yn
  (by rw[<- N,z,zero_pow (by decide)])
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
 have wi:((ext (ji e))^(2^(j-2)))^4=ext (ji B.den):=by
  rw[<- pow_mul,pw,F,map_pow,map_pow]
 have l:ext (A.aeo B)=ext B.next*ext (A.arz B):=by
  unfold CQ.aeo;rw[map_mul]
 let c:E:=ji B.den*((ji (C A.gamma))^2*ji (D.gj 2)) *
  (A.bcW B)^2*data.S/((A.apl B)^2*A.Rq B)
 let d:E:=ji (A.tA B)*ji A.lU.den/(A.arz B)
 have wb:(u+1)^4=ext c+ext d:=by
  have O:=congrArg ext data.fz9
  simp only[map_mul,map_add,map_pow] at O
  have wh:=mLq (ext (A.aeo B)) (ext (A.apl B))
   (ext data.S) (ext (A.Rq B)) (ext (ji B.den))
   ((ext (ji e))^(2^(j-2)))
   (ext ((ji (C A.gamma))^2*ji (D.gj 2))) (ext (A.bcW B))
   (ext (ji (A.tA B))) (ext (ji A.lU.den))
   (ext B.next) (ext (A.arz B)) h
   i W Yn (a _ B.next_ne) (a _ data.aOH) wi N l
   (by simpa only[CQ.OR.bcM,
     CQ.OR.bF2,map_mul,map_pow,map_div₀] using O)
  simpa only[u,upA,c,d,map_mul,map_pow,map_div₀] using wh
 have wd:u+1=(b+1)^(2^(j-4)):=by
  dsimp only[u];rw[v,add_pow_char_pow _ _ 2 (j-4),one_pow]
 have n:u+1≠0:=by rw[wd];exact pow_ne_zero _ J
 have o:c≠0:=
  div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nzK _ B.abU)
   (mul_ne_zero (pow_ne_zero _ (nzK _ (C_ne_zero.mpr A.gamma_ne))) (nzK _ D.GV)))
   (pow_ne_zero _ data.bYG)) data.aL9)
   (mul_ne_zero (pow_ne_zero _ data.aMX) (A.ulL B))
 have s:d≠0:=
  div_ne_zero (mul_ne_zero (nzK _ data.secondG_ne) (nzK _ A.lU.abU)) data.aOH
 have H:ext c+ext d≠0:=by rw[<- wb];exact pow_ne_zero 4 n
 have y:ord x (ext c) =
   (data.Em x m).leading+2*(data.Em x m).secondNumerator -
   ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
   (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource):=by
  have T:c=data.bcM/(A.apl B*data.S*A.Rq B):=by
   dsimp only[c];unfold CQ.OR.bcM;field_simp
  have h4:=(data.fAh x).1
  have hV:ord x (ext (A.apl B)) =
    ord x (ext A.adO)-2*ord x (ext (A.aeo B)):=by
   unfold CQ.apl
   rw[map_div₀,map_pow,Xq x (a _ data.root_ne) (pow_ne_zero 2 Dn),tI x Dn]
   push_cast;ring
  have hS:ord x (ext data.S) =
    2*ord x (ext A.adO)+ord x (ext R)-ord x (ext (ji (A.tA B))):=by
   have h1:=congrArg (ord x) (congrArg ext data.R_eq)
   have h2:=congrArg (ord x) (congrArg ext data.det)
   have Q:ext data.S=ext (PE p q r)*ext data.direction:=by
    unfold CQ.OR.S;rw[map_mul]
   have h3:=congrArg (ord x) Q
   rw[map_mul,sC x (a _ (nzK _ data.secondG_ne)) (a _ data.direction_ne)] at h1
   rw[map_pow,tI x (a _ data.root_ne)] at h2
   rw[sC x (a _ data.bis) (a _ data.direction_ne)] at h3
   push_cast at h2
   linarith only[h1,h2,h3]
  rw[T,map_div₀,map_mul,map_mul,
   Xq x (a _ data.fGe) (mul_ne_zero (mul_ne_zero i W) Yn),
   sC x (mul_ne_zero i W) Yn,sC x i W]
  dsimp only[CQ.OR.Em,CQ.Rq] at we ⊢
  linarith only[h4,hV,hS,we]
 have G:ord x (ext d) =
   (data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
   (data.Em x m).crossPolynomial:=by
  dsimp only[d]
  rw[map_div₀,map_mul,
   Xq x (mul_ne_zero (a _ (nzK _ data.secondG_ne)) (a _ (nzK _ A.lU.abU)))
    (a _ data.aOH),
   sC x (a _ (nzK _ data.secondG_ne)) (a _ (nzK _ A.lU.abU))]
  rfl
 have f:min (ord x (ext c)) (ord x (ext d))<=ord x ((u+1)^4):=by
  rw[wb];exact ulG x (a _ o) (a _ s) H
 have g:4*ord x ((u+1)^4)=((2^j:ℕ):ℤ)*ord x (b+1):=by
  rw[tI x n,wd,tI x J]
  have wc:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,<- pow_add,Nat.add_sub_of_le V]
  have U:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast wc
  rw[U];ring
 have k:0<ord x (b+1):=by
  have t:0 < min (ord x (ext c)) (ord x (ext d)):=by
   rw[lt_min_iff,y,G];exact⟨wf,wg⟩
  have P:(0:ℤ)<((2^j:ℕ):ℤ):=by positivity
  nlinarith only[t,f,g,P]
 have wa:ord x b=0:=by
  have T:(1:EL)+(b+1)=b:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have ha:=uiJ x (one_ne_zero:(1:EL)≠0) J (by simpa only[ord_one] using k)
  rw[T,ord_one] at ha
  exact ha.2
 have M:ord x (b+1)=(((ratModel b).num+(ratModel b).denom).rootMultiplicity x:ℤ):=
  (utr b rn).2.2.2.2.2.2 J x wa
 rw[M] at g k
 rw[y,G] at f
 exact⟨wa,by omega,by linarith only[f,g]⟩
lemma utx(data:A.OR B r)
  (c:D.gj 1≠0)(h:q≠0)
  (g:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  jO (ext (ji (A.tA B)))=524288+(B.den.natDegree:ℤ) /\
  2*jO (ext A.adO)=jO (PE p q r) /\
  jO (ext (A.Rq B))=((Kr (C A.eta) B.num B.den).natDegree:ℤ) /\
  jO (ext R)=jO R /\
  2*jO (ext (A.aeo B))=jO A.P+jO B.next:=by
 have d:jO (ext (ji (A.tA B)))=524288+(B.den.natDegree:ℤ):=by
  rw[uec _ _ (nzK _ data.secondG_ne),spatialDegree_algebraMap,
   (A.uln B c width).2]
  push_cast;ring
 obtain⟨_,hD,hK⟩:=data.elq c h g width
 have b:2*jO (ext A.adO)=jO (PE p q r):=by
  rw[uec _ _ data.root_ne];omega
 have f:jO (ext (A.Rq B))=((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[uec _ _ (A.ulL B)]
  unfold CQ.Rq
  exact spatialDegree_algebraMap _
 have e:jO (ext R)=jO R:=
  uec _ _ data.am0
 have a:2*jO (ext (A.aeo B))=jO A.P+jO B.next:=by
  rw[uec _ _ data.abU];exact hD
 exact⟨d,b,f,e,a⟩
lemma u1K
  (data:A.OR B r)
  (j:ℕ)(n:4<=j)(e:K[X])(H:e≠0)
  (o:B.den=e^(2^j))
  (a b:EL)(k:a^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (f:upA A B j e a=b^(2^(j-4)))
  (N:b≠0){p:oY}(x:L)(m:ℤ)
  (q:aaH p (data.Em x m)):
  ((2^j:ℕ):ℤ)*ord x b =
   4*((data.Em x m).secondDenominator+(data.Em x m).determinantRoot -
    (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource) +
    ((data.Em x m).secondNumerator-(data.Em x m).firstDirection)):=by
 have c (w:E)(wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have D:=c _ data.abU
 have u:=c _ data.aMX
 have t:=c _ data.aL9
 have v:=c _ (A.ulL B)
 have O:(ext (ji e))^(2^(j-2))≠0:=pow_ne_zero _ (c _ (nzK _ H))
 have G:a≠0:=fun z=>mul_ne_zero (mul_ne_zero u t) v
  (by rw[<- k,z,zero_pow (by decide)])
 have M:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
 have s:((ext (ji e))^(2^(j-2)))^4=ext (ji B.den):=by
  rw[<- pow_mul,M,o,map_pow,map_pow]
 have g:=hTI x (ext (A.aeo B)) (ext (A.apl B)) (ext data.S)
  (ext (A.Rq B)) (ext (ji B.den)) ((ext (ji e))^(2^(j-2))) a
  D u t v O G s k
 have d:ord x (upA A B j e a)=((2^(j-4):ℕ):ℤ)*ord x b:=by
  rw[f,tI x N]
 have h:((2^j:ℕ):ℤ)*ord x b=4*(4*(((2^(j-4):ℕ):ℤ)*ord x b)):=by
  have:(2:ℕ)^j=16*2^(j-4):=by
   rw[show (16:ℕ)=2^4 by decide,<- pow_add,Nat.add_sub_of_le n]
  have J:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast this
  rw[J];ring
 have C:=q.V_eq;have y:=q.S_eq;have l:=q.det_eq
 change 4*ord x (upA A B j e a)=_ at g
 rw[d] at g
 dsimp only[CQ.OR.Em,CQ.Rq] at g C y l ⊢
 linarith only[h,g,C,y,l]
end GlobalBridge
end
section
lemma fwM{c:oY}{n:TerminalPointNumbers}
  (a:aaH c n)(wb:4<=n.secondNumerator)
  (wj:2*n.terminalDenominator+n.finalSource<n.secondNumerator-n.firstDirection):
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=c.qW
  let v:=c.RO
  n.crossPolynomial<n.secondNumerator /\
  n.firstNumerator=n.crossPolynomial /\
  n.wronskianOrder=r /\
  0<=r /\
  ((w=2*n.secondNumerator+n.leading-r /\
   n.effectivePole=w-δ /\
   w<=2*r+δ-4*v /\
   w-3*δ<=2*n.determinantRoot /\
   5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2 /\
   (δ=0->w % 2=1->w+1<=2*n.determinantRoot)) \/
   (δ=1/\v=0/\w=r+1/\n.determinantRoot=-1/\r<=1 /\
   0<n.leading+2*n.secondNumerator-w-r /\
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial)):=by
 intro r w δ v
 have U:0<n.secondNumerator:=by lia
 have T:n.crossPolynomial<n.secondNumerator:=by
  by_contra D
  push Not at D
  have F:=(unb a U D).2.2
  lia
 obtain⟨huC,hθr,hr0,hLS,_⟩:=ukb a U T
 obtain⟨hr,_,hK_lo,_,_,_,hδ01,hv01,hv1,_⟩:=uod a
 have H:=a.polar_eq
 have S:=a.w_eq
 have W:=a.amv
 have Q:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  rw[H];dsimp only[w];lia
 have wh:n.shiftedRoot=r-w:=by dsimp only[w];lia
 have d:=a.polar_triangle
 have q:=a.shift_triangle
 refine⟨T,huC,hθr,hr0, ?_⟩
 by_cases k:w=2*n.secondNumerator+n.leading-r
 ·left
  have wc:=a.leading_nonneg
  have wi:5<=w:=by lia
  have x:n.shiftedLoss=2*w-r:=by
   have h1:=a.Di;dsimp only[w];lia
  have j:w-δ<=n.effectivePole:=by
   have R:=a.aJQ
   rw[x,hθr] at R
   dsimp only[δ] at hδ01 ⊢
   lia
  have o:n.GP>n.wronskianOrder-n.effectivePole:=by
   unfold TerminalPointNumbers.GP
   dsimp only[δ] at hδ01 j ⊢
   lia
  have wf:=a.polar_exact o
  have b:n.effectivePole=w-δ:=by
   dsimp only[w,δ] at k j hδ01 ⊢
   lia
  have y:w<=2*r+δ-4*v:=by
   have C:=a.effective_pole_cap
   rcases hv01 with hv0 | J
   ·lia
   ·have⟨l,_,_,_,h3cap⟩:=hv1 J
    lia
  have M:w-3*δ<=2*n.determinantRoot:=by
   have m:=a.determinant_lower
   have s:=a.det_eq
   unfold TerminalPointNumbers.GP at m
   dsimp only[δ] at b ⊢
   lia
  have f:δ=0->w % 2=1->w+1<=2*n.determinantRoot:=by
   intro l V
   have m:=a.determinant_lower
   have s:=a.det_eq
   unfold TerminalPointNumbers.GP at m
   dsimp only[δ] at l b
   rw[l,b] at m
   lia
  have N:5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*δ+2:=by
   have P:=a.middle_plane
   have wd:=a.umD
   have hD:=a.D_eq
   have wg:=a.second_factor
   have G:=a.middle_lower
   have C:=a.effective_pole_cap
   have B:4*n.HG δ<=2*r-n.effectivePole+2:=by
    unfold TerminalPointNumbers.HG TerminalPointNumbers.GP
    dsimp only[δ] at G ⊢
    lia
   dsimp only[w,r,δ] at P B b ⊢
   lia
  exact⟨k,b,y,M,N,f⟩
 ·right
  have A:n.determinantRoot=r-w:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=d
   have:min n.determinantRoot n.polarOrder<=n.shiftedRoot:=q
   lia
  have t:δ=1:=by lia
  have z:w=r+1:=by lia
  have u:n.determinantRoot=-1:=by lia
  have hv0:v=0:=by
   rcases hv01 with h | h
   ·exact h
   ·have:=(hv1 h).1;lia
  have g:0<n.leading+2*n.secondNumerator-w-r:=by
   have:min n.determinantRoot n.shiftedRoot<=n.polarOrder:=d
   lia
  have p:r<=1:=by
   have e:c = .one\/c = .zero:=by
    cases c<;>simp_all [δ,oY.qW]
   have i:0<=11+n.leading+n.finalSource+4*n.resultantDirection:=by
    rcases e with O | O
    ·have:=a.one_resultant O;lia
    ·exact a.zero_resultant O
   have hS:=a.S_eq
   have s:=a.det_eq
   have we:=a.first_factor
   have hy:=a.first_source_simple
   have G:=a.middle_lower
   have he:=a.second_source_simple
   have wa:=a.cross_polynomial_nonneg
   dsimp only[δ] at t
   lia
  exact⟨t,hv0,z,u,p,g,hLS⟩
