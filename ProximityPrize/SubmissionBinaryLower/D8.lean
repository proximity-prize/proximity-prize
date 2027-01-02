import ProximityPrize.SubmissionBinaryLower.Degree74
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.DE.H74
open Polynomial ukp u3V
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation "φ" => (iterateFrobenius F[X] 2 6)
lemma height81[PerfectRing F 2] [IsAlgClosed F]{A B:F[X][X]}{M l:F[X]}{m:ℕ}
 (f:A≠0)(u:B≠0)(k:IsRelPrime A B)
 (O:A.natDegree<=8)(db:B.natDegree<=8)
 (b:wdegBi 0 A<=m)(c:wdegBi 0 B<=m)
 {z:F}(I:derivative l=C z)(N:z≠0)
 (p:M≠0)(J:M∣eval₂ φ l A)(K:M∣eval₂ φ l B):
 M.natDegree<=(A.natDegree+B.natDegree)*m:=by
 let R:=resultant A B A.natDegree B.natDegree
 have r:R≠0:=by
  apply u8Z A B f u
  intro q b c
  have L:q≠0:=by
   rintro rfl
   exact(Polynomial.map_ne_zero_iff (IsFractionRing.injective F[X] (RatFunc F))).mpr f (zero_dvd_iff.mp b)
  obtain⟨g,gp,gn,gd,ga⟩:=u4M q L
  have E:=k (gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans b))
    (gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans c))
  exact ga.isUnit (E.map (Polynomial.mapRingHom _))
 have D:M∣R:=by
  apply(IsAlgClosed.splits _).dvd_of_roots_le_roots p
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,le_rootMultiplicity_iff r]
  let s:=M.rootMultiplicity x
  let w:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
  have o:w^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
  have n:(derivative l).eval x≠0:=by rw[I,eval_C];exact N
  have a:(Polynomial.X-C x)^s∣M:=(le_rootMultiplicity_iff p).mp le_rfl
  have e:=fT0 o n (a.trans J)
  have h:=fT0 o n (a.trans K)
  have H:s<=A.natDegree+B.natDegree:=by
   by_contra! t
   have v:C (Polynomial.X-C x)∣A:=fTZ (w:=C w) (fun j G=>e j oT oT)
   have y:C (Polynomial.X-C x)∣B:=fTZ (w:=C w) (fun j G=>h j oT oT)
   exact not_isUnit_X_sub_C x (isUnit_C.mp (k v y))
  unfold R
  rw[<-resultant_taylor A B (C w),natDegree_taylor,natDegree_taylor]
  exact jbE H (fun i d=>e i d oT) (fun i d=>h i d oT)
 have q:=urX 0 m m A.natDegree B.natDegree A B b c le_rfl le_rfl
 apply(natDegree_le_of_dvd D r).trans
 apply q.trans
 rw[add_mul];omega
open Fq A67

variable {l y:F[X]} [PerfectRing F 2]
def ix81(i:ℕ):ℕ:=idx i+i/8*4
lemma ix81inj{i j:ℕ}(a:i<=15)(b:j<=15)(d:ix81 i=ix81 j):i=j:=by
 have f (i:ℕ)(h:i<=15):ix81 i=idx (i%8)+i/8*4:=by interval_cases i<;>rfl
 rw[f i a,f j b] at d
 have m (i:ℕ):idx i%8=0:=by unfold idx;omega
 have:=m (i%8);have:=m (j%8)
 have t:=iWv (i:=i%8) (j:=j%8) oT oT (by omega)
 omega
lemma ix81small{i:ℕ}(a:i<=15):ix81 i<64:=by unfold ix81 idx;omega
structure XBasis81 (l y:F[X]) extends Basis l y where
 k:F
 j:F
 m:F[X]
 v:F[X]
 dU:u.natDegree=4
 dm:m.natDegree=2
 dv:v.natDegree<=4
 ex:r=C k*u+m
 ex2:u^2=C j*z+v
def trail81:List BF64:=[iU 7181534212408379125,iU 13377579506078358169]
def rest81:List BF64:=[iU 16672829341805161595,iU 972650022811318609,iU 11436641939057773237]
private lemma r81:b4=plus (Fq.scale (iU 13334034352358164329) b0) trail81:=by decide+kernel
private lemma u81:Fq.sq b0=plus (Fq.scale (iU 3643631694359979927) b8) rest81:=by decide+kernel
def xb81(η:BF64 →+* F):XBasis81 (linear η ueg) (linear η akR) where
 toBasis:=basis η
 k:=η (iU 13334034352358164329)
 j:=η (iU 3643631694359979927)
 m:=linear η trail81
 v:=linear η rest81
 dU:=Kt η b0 2 oQ (by decide+kernel)
 dm:=Kt η trail81 1 oQ (by decide+kernel)
 dv:=ujC η rest81 2 oQ
 ex:=by change linear η b4=C _*linear η b0+_;unfold linear;rw[r81,afO,amJ];rfl
 ex2:=by change (linear η b0)^2=C _*linear η b8+_;unfold linear;rw[<-lsq,u81,afO,amJ];rfl
namespace XBasis81
variable (s:XBasis81 l y)
include s
lemma us:Slot l 8 s.u:=by
 have h:=((s.toBasis.zs.mul s.toBasis.zs).bv9 s.toBasis.zs oQ s.d).bv9 s.toBasis.ts oQ s.c
 rw[<-pow_two,s.top] at h
 convert h using 1
 ring
lemma un:s.u≠0:=by intro h;have:=s.dU;rw[h,natDegree_zero] at this;omega
lemma coord81(i:ℕ)(o:i<=15):
 ∃p,Slot l i p/\p≠0/\p.natDegree=ix81 i:=by
 by_cases j:i<=7
 ·obtain⟨p,h,n,g,_⟩:=s.toBasis.coord i j
  exact⟨p,h,n,by unfold ix81;omega⟩
 obtain⟨p,h,n,g,_⟩:=s.toBasis.coord (i-8) oT
 refine⟨p*s.u,by simpa only[Nat.sub_add_cancel (show 8<=i by omega)] using h.mul s.us,mul_ne_zero n s.un,?_⟩
 rw[natDegree_mul n s.un,g,s.dU]
 unfold ix81 idx
 omega
lemma slots81{A:F[X][X]}(m:A≠0)(cap:A.natDegree<=15):
 let n:=eval₂ φ l A
 n≠0/\(∃i ≤A.natDegree,n.natDegree%64=ix81 i) /\
 Wt (n.natDegree+32*A.natDegree) A /\
 64*A.leadingCoeff.natDegree+ix81 A.natDegree<=n.natDegree:=by
 generalize h:A.natDegree=v at cap ⊢
 induction v using Nat.strong_induction_on generalizing A with
 | ind v ih=>
  intro n
  obtain⟨p,⟨P,mp,dp,wp,ep⟩,pn,pd⟩:=s.coord81 v cap
  let c:=A.leadingCoeff
  have k:c≠0:=leadingCoeff_ne_zero.mpr m
  let Q:=C c*P
  let R:=A-Q
  let w:=c^64*p
  have O:w≠0:=mul_ne_zero (pow_ne_zero _ k) pn
  have D:w.natDegree=64*c.natDegree+ix81 v:=by
   unfold w;rw[natDegree_mul (pow_ne_zero _ k) pn,natDegree_pow,pd]
  have x:w.natDegree%64=ix81 v:=by rw[D];have:=ix81small cap;omega
  have N:Q≠0:=mul_ne_zero (C_ne_zero.mpr k) mp.ne_zero
  have J:Q.natDegree=v:=by
   unfold Q;rw[natDegree_mul (C_ne_zero.mpr k) mp.ne_zero,natDegree_C,dp,zero_add]
  have G:Wt (w.natDegree+32*v) Q:=by
   exact((Wt.cons c).mul wp).inc oT
  have I:eval₂ φ l Q=w:=by
   unfold Q;rw[eval₂_mul,ep,eval₂_C,iterateFrobenius_def];rfl
  have g:A=R+Q:=(sub_add_cancel A Q).symm
  by_cases r:R=0
  ·have e:A=Q:=by rw[r,zero_add] at g;exact g
   change _/\_/\_/\64*c.natDegree+ix81 v<=n.natDegree
   have fresh81_Xw:n=w:=by unfold n;rw[e,I]
   rw[fresh81_Xw]
   exact⟨O,⟨v,le_rfl,x⟩,(by rw[e];exact G),D.ge⟩
  have o:R.natDegree<v:=by
   rw[<-h]
   apply natDegree_lt_natDegree r
   apply degree_sub_lt_left _ m
   ·unfold Q;rw[leadingCoeff_mul,leadingCoeff_C,mp.leadingCoeff,mul_one]
   rw[degree_eq_natDegree m,degree_eq_natDegree N,h,J]
  let t:=eval₂ φ l R
  obtain⟨tn,⟨i,iv,ri⟩,tw,tc⟩:=ih _ o r rfl oT
  have E:n=t+w:=by unfold n;rw[g,eval₂_add,I]
  have M:t.natDegree≠w.natDegree:=by
   intro d
   have u:ix81 i=ix81 v:=ri.symm.trans ((congrArg (·%64) d).trans x)
   have K:=ix81inj (iv.trans (o.le.trans cap)) cap u
   omega
  have q:n.natDegree=max t.natDegree w.natDegree:=by rw[E,aJ9 M]
  have L:n≠0:=by intro z;rw[z,natDegree_zero] at q;omega
  refine⟨L,?_,?_,?_⟩
  ·obtain le|le:=le_total t.natDegree w.natDegree
   ·exact⟨v,le_rfl,by rw[q,max_eq_right le,x]⟩
   exact⟨i,iv.trans o.le,by rw[q,max_eq_left le];exact ri⟩
  ·change Wt (t.natDegree+32*R.natDegree) R at tw
   rw[g];exact(tw.inc oT).add (G.inc oT)
  
  change 64*c.natDegree+ix81 v<=n.natDegree
  omega
lemma residue81{p:F[X]}(h:Span l 15 p):p.natDegree%4=0:=by
 obtain⟨A,ha,rfl⟩:=h
 by_cases a:A=0
 ·simp[a]
 obtain⟨i,iv,ri⟩:=(s.slots81 a ha).2.1
 unfold ix81 idx at ri
 omega
lemma decomp81{A:F[X][X]}(f:A≠0)(d:A.natDegree<=8):
 let n:=eval₂ φ l A
 (∃U V,Span l 15 U/\V.natDegree<=n.natDegree/\(y-s.m)*n=U+V)/\
 (n.natDegree<184->A.natDegree=8->(A.coeff 7).natDegree<=max A.leadingCoeff.natDegree 1):=by
 intro n
 have hm:y-s.m=C s.e*l+C s.f*s.t+C s.g*s.z+C s.k*s.u:=by
  have a:=congrArg (fun t=>t-s.m) s.high
  rw[s.ex] at a
  exact a.trans (by ring)
 have hs:Span l 8 (y-s.m):=by
  rw[hm]
  exact((((Span.lx l).sc s.e).add (s.toBasis.ts.span.sc s.f)).add
    (s.toBasis.zs.span.sc s.g)).add (s.us.span.sc s.k)
 by_cases x:A.natDegree<=7
 ·exact⟨⟨_,0,(hs.mul (show Span l 7 n from ⟨_,x,rfl⟩)).inc oQ,by simp,by simp⟩,by omega⟩
 have v:A.natDegree=8:=by omega
 obtain⟨P,mp,dp,wp,ep⟩:=s.us
 let c:=A.leadingCoeff
 have k:c≠0:=leadingCoeff_ne_zero.mpr f
 let Q:=C c*P
 let R:=A-Q
 have N:Q≠0:=mul_ne_zero (C_ne_zero.mpr k) mp.ne_zero
 have J:Q.natDegree=8:=by
  unfold Q;rw[natDegree_mul (C_ne_zero.mpr k) mp.ne_zero,natDegree_C,dp,zero_add]
 have I:eval₂ φ l Q=c^64*s.u:=by
  unfold Q;rw[eval₂_mul,ep,eval₂_C,iterateFrobenius_def];rfl
 have g:A=R+Q:=(sub_add_cancel A Q).symm
 have D:R.natDegree<=7:=by
  by_cases r:R=0
  ·simp[r]
  have p:R.natDegree<A.natDegree:=by
   apply natDegree_lt_natDegree r
   apply degree_sub_lt_left _ f
   ·unfold Q;rw[leadingCoeff_mul,leadingCoeff_C,mp.leadingCoeff,mul_one]
   rw[degree_eq_natDegree f,degree_eq_natDegree N,v,J]
  omega
 let t:=eval₂ φ l R
 have E:n=t+c^64*s.u:=by unfold n;rw[g,eval₂_add,I]
 have q:64*c.natDegree+4<=n.natDegree:=by
  have B:=(s.slots81 f oT).2.2.2
  rw[v] at B;exact B
 constructor
 ·have a:Span l 7 t:=⟨_,D,rfl⟩
  have h:Span l 15 ((y-s.m)*t):=(hs.mul a).inc oQ
  have b:=(((Span.lx l).sc s.e).add (s.toBasis.ts.span.sc s.f)).add (s.toBasis.zs.span.sc s.g)
  have H:=((b.mul s.us.span).add ((s.toBasis.zs.span.sc s.j).sc s.k))
  refine⟨_,c^64*(C s.k*s.v),(h.add ((Span.block l c).mul H)).inc oQ,natDegree_mul_le.trans ?_,?_⟩
  ·rw[natDegree_pow];have:=natDegree_C_mul_le s.k s.v;have:=s.dv;omega
  rw[E,hm]
  linear_combination c^64*C s.k*s.ex2
 intro a _
 have B:(R.coeff 7).natDegree<=1:=by
  by_cases h:R.natDegree<7
  ·rw[coeff_eq_zero_of_natDegree_lt h];simp
  have h':R.natDegree=7:=by omega
  have r:R≠0:=by intro z;rw[z,natDegree_zero] at h';omega
  have u:=(s.slots81 r oT).2.2.2
  rw[h'] at u
  change 64*R.leadingCoeff.natDegree+56<=t.natDegree at u
  have z:t.natDegree<=n.natDegree:=by
   have J:=(natDegree_sub_le n (c^64*s.u))
   change (n-c^64*s.u).natDegree<=_ at J
   have K:(c^64*s.u).natDegree<=n.natDegree:=by rw[natDegree_mul (pow_ne_zero _ k) s.un,natDegree_pow,s.dU];exact q
   rw[show n-c^64*s.u=t by rw[E,add_sub_cancel_right],max_eq_left K] at J
   exact J
  rw[<-h',coeff_natDegree];omega
 have U:(Q.coeff 7).natDegree<=A.leadingCoeff.natDegree:=by
  have h:(P.coeff 7).natDegree=0:=by
   by_cases u:P.coeff 7=0
   ·simp[u]
   have:=wp.coeff u;omega
  unfold Q;rw[coeff_C_mul];exact natDegree_mul_le.trans (by rw[h,add_zero])
 rw[show A.coeff 7=R.coeff 7+Q.coeff 7 by rw[<-coeff_add,<-g]]
 exact(natDegree_add_le _ _).trans (max_le (B.trans (le_max_right _ _)) (U.trans (le_max_left _ _)))
lemma jump81{A B:F[X][X]}{p e:F[X]}(a:A≠0)(u:A.natDegree<=8)(db:B.natDegree<=8)
 (v:e≠0)(h:p*eval₂ φ l A=e*(y*eval₂ φ l A+eval₂ φ l B)):
 e.natDegree+2=p.natDegree \/ ∃i:ℕ,1<=i/\e.natDegree+4*i=p.natDegree:=by
 let n:=eval₂ φ l A
 let t:=eval₂ φ l B
 have nn:=(s.slots81 a oT).1
 change n≠0 at nn
 obtain⟨U,V,hu,hv,rel⟩:=(s.decomp81 a u).1
 have G:=s.residue81 (show Span l 15 n from ⟨A,oT,rfl⟩)
 have E:=s.residue81 ((hu.add (show Span l 15 t from ⟨B,oT,rfl⟩)).inc (by decide))
 have L:s.m≠0:=by intro z;have:=s.dm;rw[z,natDegree_zero] at this;omega
 have H:(s.m*n+V).natDegree=2+n.natDegree:=by
  have D:(s.m*n).natDegree=2+n.natDegree:=by rw[natDegree_mul L nn,s.dm]
  change V.natDegree<=n.natDegree at hv
  rw[natDegree_add_eq_left_of_natDegree_lt (show V.natDegree<(s.m*n).natDegree by omega),D]
 change (y-s.m)*n=U+V at rel
 have q:y*n+t=s.m*n+V+(U+t):=by linear_combination rel
 have g:(y*n+t).natDegree=max (2+n.natDegree) (U+t).natDegree:=by
  rw[q,aJ9 oT,H]
 have w:y*n+t≠0:=by intro z;rw[z,natDegree_zero] at g;omega
 change p*n=e*(y*n+t) at h
 have K:p≠0:=left_ne_zero_of_mul (h.symm ▸ mul_ne_zero v w)
 have d:=congrArg Polynomial.natDegree h
 rw[natDegree_mul K nn,natDegree_mul v w] at d
 by_cases c:e.natDegree+2=p.natDegree
 ·exact Or.inl c
 right
 exact⟨(p.natDegree-e.natDegree)/4,by omega,by omega⟩
end XBasis81
local notation "ι" => (algebraMap F[X] (RatFunc F))
lemma topHom81{A:F[X][X]}{p e:F[X]}{d:ℕ}(l:p.natDegree=e.natDegree+d)
 (k:A≠0)(o:p≠0)
 (cap:∀i,i<A.natDegree->(A.coeff i).natDegree<A.leadingCoeff.natDegree+(A.natDegree-i)*d):
 hom A p e≠0/\(hom A p e).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d:=by
 unfold hom
 rw[Finset.sum_range_succ,show form A p e A.natDegree=A.leadingCoeff*p^A.natDegree by simp[form]]
 have n:=mul_ne_zero (leadingCoeff_ne_zero.mpr k) (pow_ne_zero A.natDegree o)
 have b:(A.leadingCoeff*p^A.natDegree).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d:=by
  rw[natDegree_mul (leadingCoeff_ne_zero.mpr k) (pow_ne_zero _ o),natDegree_pow,l];ring
 by_cases g:A.natDegree=0
 ·rw[g,Finset.range_zero,Finset.sum_empty,zero_add]
  rw[g] at n b
  exact⟨n,b⟩
 have a:(∑j∈Finset.range A.natDegree,form A p e j).natDegree<(A.leadingCoeff*p^A.natDegree).natDegree:=by
  have f:=cap 0 oT
  rw[tsub_zero] at f
  apply lt_of_le_of_lt _ (show (A.leadingCoeff*p^A.natDegree).natDegree-1<(A.leadingCoeff*p^A.natDegree).natDegree by omega)
  apply natDegree_sum_le_of_forall_le
  intro i q
  have m:=Finset.mem_range.mp q
  have c:=cap i m
  have:=Nat.mul_le_mul_right d m.le
  rw[Nat.sub_mul] at c
  apply(f1O l m.le).trans;omega
 rw[natDegree_add_eq_right_of_natDegree_lt a]
 exact⟨by intro e;have h:=natDegree_add_eq_right_of_natDegree_lt a;rw[e,natDegree_zero] at h;omega,b⟩
lemma size81[IsAlgClosed F](η:BF64 →+* F)
 {A B:F[X][X]}{p e:F[X]}
 (lo:64<=max p.natDegree e.natDegree)(o:1<=e.natDegree\/65<=p.natDegree)(u0:max p.natDegree e.natDegree<=70)
 (f:A≠0)(w:B≠0)(co:IsRelPrime A B)
 (R:A.natDegree<=8)(db:B.natDegree<=8)
 (g:e≠0)(P:IsCoprime e p)
 (I:eval₂ ι (ι p/ι e) A*ι (linear η aph)=eval₂ ι (ι p/ι e) B)
 (b:p*eval₂ φ (linear η ueg) A=e*(linear η akR*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):
 False:=by
 let l:=linear η ueg
 let y:=linear η akR
 let s:=xb81 η
 let N:=eval₂ φ l A
 let T:=eval₂ φ l B
 let m:=max (agy 0 A) (agy 0 B)
 have D:agy 0 A<=m:=le_max_left _ _
 have E:agy 0 B<=m:=le_max_right _ _
 have x:=R
 have q:=db
 have nz:=(s.slots81 f oT).1
 have v:=(s.slots81 f oT).2.2.1
 have L:=(s.slots81 w oT).2.2.1
 change Wt (N.natDegree+32*A.natDegree) A at v
 change Wt (T.natDegree+32*B.natDegree) B at L
 have bM0:=s.jump81 f x q g b
 have S:e.natDegree+2<=p.natDegree:=by rcases bM0 with h|⟨i,_,_⟩<;>omega
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at S;omega
 change p*N=e*(y*N+T) at b
 obtain⟨M,em⟩:=P.dvd_of_dvd_mul_left (show e∣p*N from ⟨_,b⟩)
 have V:M≠0:=by intro z;rw[z,mul_zero] at em;exact nz em
 have wm:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ g
  rw[em] at b
  linear_combination -b
 have c:N.natDegree=e.natDegree+M.natDegree:=by rw[em,natDegree_mul g V]
 obtain⟨k,kn,dk⟩:=u1v η
 have U:M.natDegree<=(A.natDegree+B.natDegree)*m:=
  height81 f w co x q D E dk kn V (by change M∣N;rw[em];exact dvd_mul_left ..)
   (by change M∣T;rw[wm];exact dvd_mul_left ..)
 have u:T.natDegree<=max (p.natDegree+M.natDegree) (32+N.natDegree):=by
  have eq:T=p*M-y*N:=by rw[em,wm];ring
  rw[eq]
  have dy:y.natDegree=32:=(unt η).dy
  exact(natDegree_sub_le _ _).trans (max_le_max natDegree_mul_le (natDegree_mul_le.trans (by rw[dy])))
 have G:64*m<=max (N.natDegree+32*A.natDegree) (max (p.natDegree+M.natDegree) (32+N.natDegree)+32*B.natDegree):=by
  have aa:=gzz v;have O:=gzz L
  unfold m
  obtain r|r:=le_total (agy 0 A) (agy 0 B)
  ·rw[max_eq_right r]
   exact le_max_of_le_right (O.trans (Nat.add_le_add_right u _))
  rw[max_eq_left r];exact le_max_of_le_left aa
 have m7:m<=7:=by
  have:=U.trans (Nat.mul_le_mul_right m (show A.natDegree+B.natDegree<=16 by omega))
  clear * - G c S u0 R db this
  omega
 have small:N.natDegree<184:=by
  have:=U.trans (Nat.mul_le_mul (show A.natDegree+B.natDegree<=16 by omega) m7)
  clear * - c u0 this
  omega
 let d:=p.natDegree-e.natDegree
 have C:p.natDegree=e.natDegree+d:=by unfold d;omega
 have Q:2<=d:=by omega
 have t:=homogenize g I
 have lg:∀i,i<A.natDegree->(A.coeff i).natDegree<A.leadingCoeff.natDegree+(A.natDegree-i)*d:=by
  intro i a
  have γ:=Nat.mul_le_mul_left (A.natDegree-i) Q
  by_cases z:A.coeff i=0
  ·rw[z,natDegree_zero];omega
  have ε:=v.coeff z
  by_cases r:4<=d
  ·have:=Nat.mul_le_mul_left (A.natDegree-i) r
   omega
  by_cases h:A.natDegree=8
  ·have H:=(s.decomp81 f R).2 small h
   by_cases i7:i=7
   ·subst i;omega
   omega
  by_cases h':B.natDegree=8
  ·have:=(natDegree_le_of_dvd (first g P (by omega) t) (leadingCoeff_ne_zero.mpr w)).trans (bAS E _)
   omega
  rcases s.toBasis.bM0 f oT oT g b with j|⟨j,_,_⟩<;>omega
 obtain⟨ag,ad⟩:=topHom81 C f pn lg
 have hd:=i88 g (bHJ η) ag t ad
 have J:=E.trans m7
 have O:=i6e C (bAS J)
 have k:=Nat.mul_le_mul_right d q
 have dg:64<=d:=by omega
 have da:A.natDegree=0:=by
  by_contra! j
  have:=Nat.mul_le_mul_right d (show 1<=A.natDegree by omega)
  clear * - hd O k dg C u0 this
  omega
 have bd:B.natDegree=8:=by
  by_contra j
  have:=Nat.mul_le_mul_right d (show B.natDegree<=7 by omega)
  clear * - hd O C u0 this
  omega
 have nm:N.natDegree<64:=by
  rw[da,bd] at U;norm_num at U;clear * - U m7 C dg u0 c;omega
 have nz0:N.natDegree=0:=by
  have a:=(s.slots81 f oT).2.1
  obtain⟨i,iv,ri⟩:=a
  have i0:i=0:=by omega
  rw[i0] at ri
  change N.natDegree%64=0 at ri
  omega
 rcases bM0 with j|⟨i,ij,h⟩
 ·omega
 have p8:p.natDegree=68:=by clear * - u0 c nz0 o h dg C;omega
 rw[da,bd] at hd
 have fresh81_lgB:∀i,i<B.natDegree->(B.coeff i).natDegree<(B.natDegree-i)*d:=by
  intro i a
  have:=Nat.mul_le_mul_right d (show 1<=B.natDegree-i by omega)
  have:=bAS J i
  omega
 obtain⟨_,bd'⟩:=gbV C w pn fresh81_lgB
 rw[bd] at bd'
 have K:A.leadingCoeff.natDegree<=7:=bAS (D.trans m7) _
 norm_num at hd
 omega
lemma cancel81[IsAlgClosed F](η:BF64 →+* F)
 {A B:F[X][X]}{p e:F[X]}
 (lo:64<=max p.natDegree e.natDegree)(o0:1<=e.natDegree\/65<=p.natDegree)(u0:max p.natDegree e.natDegree<=70)
 (g:A.natDegree<=8)(db:B.natDegree<=8)
 (o:e≠0)(m:IsCoprime e p)
 (c:eval₂ ι (ι p/ι e) A≠0)(d:eval₂ φ (linear η ueg) A≠0)
 (a:eval₂ ι (ι p/ι e) A*ι (linear η aph)=eval₂ ι (ι p/ι e) B)
 (b:p*eval₂ φ (linear η ueg) A=e*(linear η akR*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):False:=by
 have f:A≠0:=by intro z;rw[z,eval₂_zero] at c;exact c rfl
 have l:B≠0:=by
  intro z;rw[z,eval₂_zero] at a
  have q:ι (linear η aph)=0:=(mul_eq_zero.mp a).resolve_left c
  have r:linear η aph=0:=(IsFractionRing.injective F[X] (RatFunc F)) (q.trans (map_zero ι).symm)
  have:=bHJ η;rw[r,natDegree_zero] at this;omega
 obtain⟨P,Q,G,co,ga,gb⟩:=UniqueFactorizationMonoid.exists_reduced_factors A f B
 rw[<-ga] at g c d
 rw[<-gb] at db
 rw[<-ga,<-gb,eval₂_mul,eval₂_mul] at b a
 rw[eval₂_mul] at c d
 have h:G≠0:=by intro z;rw[z,zero_mul] at ga;exact f ga.symm
 have j:P≠0:=by intro z;rw[z,mul_zero] at ga;exact f ga.symm
 have k:Q≠0:=by intro z;rw[z,mul_zero] at gb;exact l gb.symm
 rw[natDegree_mul h j] at g;rw[natDegree_mul h k] at db
 apply size81 η lo o0 u0 j k co oT oT o m
 ·apply mul_left_cancel₀ (left_ne_zero_of_mul c)
  rw[<-mul_assoc];exact a
 apply mul_left_cancel₀ (left_ne_zero_of_mul d)
 linear_combination b
