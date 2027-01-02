import ProximityPrize.SubmissionBinaryLower.SeedCoordinates
import ProximityPrize.SubmissionBinaryLower.ScaledShearRank6407
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uf8
open Polynomial ubi ubw ucq
open ucK u3T uck uoH
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
abbrev aCU (wY W s q T:ℕ):=bh2 (width (wY:=wY) (W:=W) (s:=s) q T)
local notation "CP" => ContactPoly (Polynomial K)
noncomputable def read (wY W s q T:ℕ) (p:CP) (j:aCU wY W s q T):K:=
 (coord p j.1).coeff j.2.val
lemma u5N {wY W s q T:ℕ} (a:0< wY) (u:aCU wY W s q T->K):
  read wY W s q T (source q T u)=u:=by
 funext j
 unfold read source
 rw[coord_sum a]
 exact cLk _ _ _ _
private lemma wi (wY W s q T:ℕ) (p g:CP):
  read wY W s q T (p+g)=read wY W s q T p+read wY W s q T g:=by
 funext j
 simp[read,coord]
private lemma we (wY W s q T:ℕ) (a:K) (p:CP):
  read wY W s q T (cC (C a)*p)=a • read wY W s q T p:=by
 funext j
 simp[read,coord,cC,coeff_C_mul]
noncomputable def multiples (f:CP) (wY W s q T:ℕ):
  (aCU wY (W-wdeg wY f) (s-f.natDegree) q (T-mixed q f)->K)→ₗ[K] (aCU wY W s q T->K) where
 toFun u:=read wY W s q T (f*source q (T-mixed q f) u)
 map_add' u v:=by rw[cbY,mul_add,wi]
 map_smul' a u:=by
  rw[cMh,mul_left_comm f _ _,we];rfl
lemma mgT [CharP K 2] (f:CP) (wY W s q T:ℕ) (g:0< wY)
  (e:Irreducible f) (l:0< f.natDegree) (m:contactDeriv f=0)
  (b:Irreducible (adY f))
  (u:aCU wY W s q T->K) (a:u ∉ LinearMap.range (multiples f wY W s q T)):
  resultant f (source q T u) f.natDegree s≠0:=by
 classical
 let G:=source q T u
 obtain⟨gD,gs,gW,gT⟩:=unI g u
 have k:read wY W s q T G=u:=u5N g u
 have d:G≠0:=by
  intro h
  have n:u=0:=by rw[<-k,h];funext j;simp[read,coord]
  exact a (n ▸ Submodule.zero_mem _)
 apply cL7 f G f.natDegree s b rfl l gs d
 rintro⟨c,h⟩
 obtain⟨p,hp,pD,ps,pW,pT⟩:=fnm e l d m gD q T wY W s gs gW gT ⟨c,h⟩
 obtain⟨v,hv⟩:=eh2 g p pD ps pW pT
 apply a
 refine⟨v,?_⟩
 change read wY W s q T (f*source q (T-mixed q f) v)=u
 rw[hv,<-hp,k]
end uf8
namespace ucz
open Polynomial ubi ubw uck
open ukq urm fl0 uf8
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K]
def alw {m s:ℕ} (q T:ℕ) (j:IL m s):=T+1-q*akE j.1
abbrev FC (m s q T:ℕ):=bh2 (alw (m:=m) (s:=s) q T)
abbrev afD (K:Type*) (w W s q T:ℕ):=aCU w W s q T->K
abbrev Aux (K:Type*) {ι:Type*} (m k:ι->ℕ) (s d q T H:ℕ):=
 (i:ι)->FC (m i-k i) (s-d) q (T-H)->K
abbrev Rows (K:Type*) {ι:Type*} (m:ι->ℕ) (s q T:ℕ):=
 (i:ι)->FC (m i) s q T->K
noncomputable def f2y {α:Type*} [Fintype α] (l:α->ℕ) (entry:α->K[X]):
  (bh2 l->K)→ₗ[K] K[X] where
 toFun u:= ∑ j,decode l u j*entry j
 map_add' u v:=by simp only[dxF,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by simp only[ees,mul_assoc,<- Finset.mul_sum,Polynomial.smul_eq_C_mul];rfl
variable {ι:Type*} {w W WF s d q T H:ℕ}
variable (m k:ι->ℕ) (x:ι->K) (y:ι->K[X]) (fc:KerDIdx w WF d->K[X])
noncomputable def primary:
  (afD K w W s q T×Aux K m k s d q T H)→ₗ[K] Rows K m s q T:=
 LinearMap.pi fun i=>LinearMap.pi fun r=>
  (lcoeff K r.2.val).comp
   (((f2y (width q T) (fun e:KerDIdx w W s=>ugP (m i) s (C (x i)) (y i) e.1 r.1)).comp
     (LinearMap.fst K _ _)) -
    ((f2y (alw q (T-H)) (fun a:IL (m i-k i) (s-d)=>
     uhA (C (x i)) (y i) fc a.1 r.1)).comp
     ((LinearMap.proj i).comp (LinearMap.snd K _ _))))
noncomputable def localized {l t:ℕ} (x:K) (y:K[X])
  (p:KerDIdx w l t->K[X]):LocalPoly (Polynomial K):=
 ∑ e,locC (p e)*udF (C x) y e.1
noncomputable def akf {m s:ℕ} (p:IL m s->K[X]):LocalPoly (Polynomial K):=
 ∑ j,locC (p j)*SI j.1
lemma uyy [CharP K 2] (h:0< w) (c:d<=s) (b:H<=T)
  (l:∀ i,(y i).natDegree<=q)
  (f:ucK.mixed q (∑ e,cC (fc e)*ucS e.1)<=H)
  (u:afD K w W s q T×Aux K m k s d q T H)
  (g:primary m k x y fc u=0) (i:ι):
  twOrdGE (localized (x i) (y i) (decode (width q T) u.1) -
   localized (x i) (y i) fc*akf (decode (alw q (T-H)) (u.2 i))) (m i):=by
 apply lrk h c (x i) (y i) (l i) b fc _ _ f
 ·exact fun e=>u0F (fun j:KerDIdx w W s=>q*grade j.1) T u.1 e
 ·exact fun e=>u0F (fun j:IL (m i-k i) (s-d)=>q*akE j.1) (T-H) (u.2 i) e
 ·intro j n o
  have a:n<alw q T j:=by unfold alw;omega
  exact congrFun (congrFun g i) ⟨j,n,a⟩
lemma fln {α:Type*} (l:α->ℕ) (i:α):decode (K:=K) l 0 i=0:=by
 unfold decode
 change ((degreeLTEquiv K (l i)).symm 0).val=0
 simp
lemma brp [CharP K 2] (C:0< w) (o:d<=s) (n:H<=T)
  (D:∀ i,(y i).natDegree<=q)
  (t:ucK.mixed q (∑ e,cC (fc e)*ucS e.1)<=H)
  (l:∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (c:∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) fc) a b≠0)
  (u:afD K w W s q T×Aux K m k s d q T H)
  (z:primary m k x y fc u=0) (E:u.1=0):u.2=0:=by
 funext i r
 have g:=uyy m k x y fc C o n D t u z i
 rw[E] at g
 have v:localized (x i) (y i) (decode (width (wY:=w) (W:=W) (s:=s) q T) (0:aCU w W s q T->K))=0:=by
  simp[localized,fln,locC]
 rw[v] at g
 have f:=uxQ (u3K (A:=Polynomial K) (m i)) g
 rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at f
 have h:=l3E (decode (alw q (T-H)) (u.2 i)) (l i) (c i) f r.1
 have j:=congrArg (fun p:K[X]=>p.coeff r.2.val) h
 cases r
 simpa only[cLk,coeff_zero,Pi.zero_apply] using j
end ProximityPrize.SubmissionBinaryLower.ucz
section
namespace ProximityPrize.SubmissionBinaryLower.dgW
open Polynomial ubi ubw ucq
open uck uf8 ucz uoH
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K ι β ε:Type*} [Field K] [CharP K 2] [Fintype ι] [Fintype β] [Fintype ε]
variable {w W WF s d q T H:ℕ}
lemma interpolate (A:0< w) (G:d<=s) (E:H<=T)
  (m k:ι->ℕ) (x:ι->K) (y:ι->K[X]) (I:∀ i,(y i).natDegree<=q)
  (h:KerDIdx w WF d->K[X]) (F:ContactPoly (Polynomial K))
  (L:F=∑ e,cC (h e)*ucS e.1) (height:ucK.mixed q F<=H)
  (r:Irreducible F) (M:0< F.natDegree) (J:contactDeriv F=0)
  (n:Irreducible (adY F))
  (D:∀ i,twOrdGE (localized (x i) (y i) h) (k i))
  (f:∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) h) a b≠0)
  (extra:((afD K w W s q T×Aux K m k s d q T H)×(β->K))→ₗ[K] (ε->K))
  (c:∀ z,extra ((0,0),z)=0->z=0)
  (g:(∑ i,Fintype.card (FC (m i) s q T))+Fintype.card ε +
    Fintype.card (aCU w (W-wdeg w F) (s-F.natDegree) q (T-ucK.mixed q F)) <
    Fintype.card (aCU w W s q T) +
    (∑ i,Fintype.card (FC (m i-k i) (s-d) q (T-H)))+Fintype.card β):
  ∃ (u:afD K w W s q T) (v:Aux K m k s d q T H) (z:β->K),
   extra ((u,v),z)=0/\resultant F (source q T u) F.natDegree s≠0 /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u) -
     localized (x i) (y i) h*akf (decode (alw q (T-H)) (v i))) (m i)) /\
   contactDeriv (source q T u)=0/\(source q T u).natDegree<=s /\
    wdeg w (source q T u)<=W/\ucK.mixed q (source q T u)<=T:=by
 classical
 let l:=((primary m k x y h).comp (LinearMap.fst K _ (β->K))).prod extra
 let t:=(LinearMap.fst K (afD K w W s q T) (Aux K m k s d q T H)).comp (LinearMap.fst K _ (β->K))
 have p:=L ▸ height
 have j:∀ a,l a=0->t a=0->a=0:=by
  rintro⟨⟨u,v⟩,z⟩ hz hu
  have C:primary m k x y h (u,v)=0:=congrArg Prod.fst hz
  have N:extra ((u,v),z)=0:=congrArg Prod.snd hz
  change u=0 at hu
  have P:v=0:=brp m k x y h A G E I p D f (u,v) C hu
  subst u;subst v
  have O:=c z N
  subst z;rfl
 have o:Module.finrank K (Rows K m s q T×(ε->K)) +
   Module.finrank K (afD K w (W-wdeg w F) (s-F.natDegree) q (T-ucK.mixed q F)) <
   Module.finrank K ((afD K w W s q T×Aux K m k s d q T H)×(β->K)):=by
  simpa only[Rows,afD,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype] using g
 obtain⟨⟨⟨u,v⟩,z⟩,hz,hout⟩:=co5 l t (multiples F w W s q T) j o
 have C:primary m k x y h (u,v)=0:=congrArg Prod.fst hz
 exact⟨u,v,z,congrArg Prod.snd hz,mgT F w W s q T A r M J n u hout,
  uyy m k x y h A G E I p (u,v) C,unI A u⟩
end ProximityPrize.SubmissionBinaryLower.dgW
end
section
namespace ProximityPrize.SubmissionBinaryLower.unw
open ubi ubw uck uf8
open ucz ukq
open scoped BigOperators
set_option maxHeartbeats 2200000
lemma gck {α:Type*} [Fintype α] (v:α->ℕ) (q T:ℕ)
  (cap:∀ a,q*v a<=T+1):
  Fintype.card (bh2 (fun a=>T+1-q*v a))+q*(∑ a,v a)=
   Fintype.card α*(T+1):=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 rw[Finset.mul_sum,<-Finset.sum_add_distrib]
 calc
  _= ∑ _:α,(T+1):=
     Finset.sum_congr rfl (fun i _=>Nat.sub_add_cancel (cap i))
  _=_:=by simp
def cth (w W s:ℕ):=
 ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,
  if k+r<=s/\k*(w-1)+r*w<=W then
   let a:=W-(k*(w-1)+r*w)
   let n:=a/(2*w)
   k*((n+1)*(a/2+1)-w*n*(n+1)/2)
  else 0
lemma iIa (wY W s:ℕ) (j:0< wY):
  (∑ e∈ulV wY W s,e.1)=cth wY W s:=by
 unfold ulV cth
 rw[Finset.sum_biUnion]
 ·apply Finset.sum_congr rfl;intro k _
  rw[Finset.sum_biUnion]
  ·apply Finset.sum_congr rfl;intro r _
   by_cases g:k+r<=s
   ·simp only[g, ↓reduceIte,true_and]
    by_cases d:k*(wY-1)+r*wY<=W
    ·simp only[d, ↓reduceIte]
     rw[Finset.sum_biUnion]
     ·trans∑b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        k*((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      ·apply Finset.sum_congr rfl;intro b _
       rw[Finset.sum_image]
       ·simp[Finset.sum_const,smul_eq_mul,mul_comm]
       ·intro n _ o _ h;exact(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      ·rw[<-Finset.mul_sum,eia wY (W-(k*(wY-1)+r*wY)) j]
     ·intro p _ q _ f
      dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x a c
      simp only[Finset.mem_image] at a c
      rcases a with ⟨_,_,rfl⟩;rcases c with ⟨_,_,h⟩
      exact f (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    ·simp[d]
   ·simp[g]
  ·intro l _ m _ f
   dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x a c
   split_ifs at a<;>[skip;simp at a;simp at a]
   split_ifs at c<;>[skip;simp at c;simp at c]
   simp only[Finset.mem_biUnion,Finset.mem_image] at a c
   rcases a with ⟨_,_,_,_,rfl⟩;rcases c with ⟨_,_,_,_,h⟩
   exact f (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 ·intro t _ u _ f
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x a c
  simp only[Finset.mem_biUnion] at a c
  rcases a with ⟨l,_,a⟩;rcases c with ⟨m,_,c⟩
  split_ifs at a<;>[skip;simp at a;simp at a]
  split_ifs at c<;>[skip;simp at c;simp at c]
  simp only[Finset.mem_biUnion,Finset.mem_image] at a c
  rcases a with ⟨_,_,_,_,rfl⟩;rcases c with ⟨_,_,_,_,h⟩
  exact f (Prod.mk.inj h).1.symm
lemma fsh (w W s:ℕ) (a:0< w):
  (∑ e:KerDIdx w W s,grade e.1)=cMD w W s+cth w W s:=by
 rw[Finset.sum_coe_sort]
 simp only[grade,Finset.sum_add_distrib]
 rw[<-mfd w W s a,<-iIa w W s a]
 simp only[yWeightSum,Finset.sum_add_distrib]
lemma u7P (w W s:ℕ) (f:1< w) (e:KerDIdx w W s):
  grade e.1<=W/(w-1):=by
 rcases e with ⟨⟨k,r,b,a⟩,d⟩
 have c:=((uew w W s oT k r b a).mp d).2.2
 apply(Nat.le_div_iff_mul_le (by omega:0< w-1)).mpr
 change (2*b+r+k)*(w-1)<=W
 have h:=Nat.mul_le_mul_left (2*b+r) (Nat.sub_le w 1)
 nlinarith only[h,c]
lemma egn (m s:ℕ) (e:IL m s):akE e.1<=s+2*m:=by
 rcases e with ⟨⟨u,j,a,b⟩,c⟩
 have h:=(ujg m s u j a b).mp c
 change u+j+2*b<=s+2*m;omega
lemma izo (w W s q T:ℕ) (b:1< w) (a:q*(W/(w-1))<=T+1):
  Fintype.card (aCU w W s q T)+q*(∑ e:KerDIdx w W s,grade e.1)=
   udw w W s*(T+1):=by
 have h:=gck (fun e:KerDIdx w W s=>grade e.1) q T
  (fun e=>(Nat.mul_le_mul_left q (u7P w W s b e)).trans a)
 rwa [u3u _ _ _ oT] at h
lemma iGC (m s q T:ℕ) (a:q*(s+2*m)<=T+1):
  Fintype.card (FC m s q T)+q*(∑ e:IL m s,akE e.1)=rankKerD m s*(T+1):=by
 have h:=gck (fun e:IL m s=>akE e.1) q T
  (fun e=>(Nat.mul_le_mul_left q (egn m s e)).trans a)
 rwa [u3v] at h
end ProximityPrize.SubmissionBinaryLower.unw
end
namespace ProximityPrize.SubmissionBinaryLower.ul7
open Polynomial ubi ucq
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*}
local notation "B" => BiPoly K
section Parity
variable [CommRing K] [IsDomain K]
noncomputable def als (a b v:B):B:=b*KN v+a*v.derivative
private lemma wf (a b p q:B):
  als a b (p+q)=als a b p+als a b q:=by
 simp only[als,aEX,derivative_add];ring
private lemma R (a b p q:B):
  als a b (p*q)=als a b p*q+p*als a b q:=by
 simp only[als,ar0,derivative_mul];ring
private lemma wg (a b:B):als a b 1=0:=by
 have h:KN (1:B)=0:=by ext j;simp[coeff_dXBi,coeff_one];split_ifs<;>simp
 simp[als,h]
private lemma wd (a b v h:B) (c:als a b v=h*v) (n:ℕ):
  als a b (v^n)=(n:B)*h*v^n:=by
 induction n with
 | zero=>simp[wg]
 | succ n ih=>rw[pow_succ,R,ih,c,Nat.cast_succ];ring
private lemma wh (a b:B) (v:ℕ->B) (n:ℕ):
  als a b (∑ j∈Finset.range n,v j)= ∑ j∈Finset.range n,als a b (v j):=by
 induction n with
 | zero=>
  have h:KN (0:B)=0:=by ext j;simp[coeff_dXBi]
  simp[als,h]
 | succ n ih=>rw[Finset.sum_range_succ,Finset.sum_range_succ,wf,ih]
private lemma wj (a b:ℕ->B) (n:ℕ) (c:a 0=0) (e:b n=0)
  (h:∀ j< n,a (j+1)=-b j):
  (∑ j∈Finset.range (n+1),(a j+b j))=0:=by
 rw[Finset.sum_add_distrib,Finset.sum_range_succ' a,Finset.sum_range_succ b,c,e,add_zero,add_zero]
 rw[Finset.sum_congr rfl (fun j d=>h j (Finset.mem_range.mp d)),Finset.sum_neg_distrib,neg_add_cancel]
variable [CharP K 2]
lemma dtP (F G:ContactPoly K) (s:ℕ) (H:F.natDegree<=1)
  (I:G.natDegree<=s) (m:contactDeriv F=0) (o:contactDeriv G=0):
  als (F.coeff 0) (F.coeff 1) (resultant F G 1 s)=
   (s:B)*KN (F.coeff 1)*resultant F G 1 s:=by
 classical
 let a:=F.coeff 0
 let b:=F.coeff 1
 let h:=KN b
 have r:KN a=0:=by
  simpa [a,uhv] using congrArg (fun p:ContactPoly K=>p.coeff 0) m
 have u:a.derivative=h:=by
  have E:h+a.derivative=0:=by
   simpa [h,b,a,uhv] using congrArg (fun p:ContactPoly K=>p.coeff 1) m
  have l:(2:B)=0:=CharP.cast_eq_zero _ 2
  linear_combination E-h*l
 have z:b.derivative=0:=by
  have k:=congrArg (fun p:ContactPoly K=>p.coeff 2) m
  have A:=coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
  have x:KN (0:B)=0:=by ext j;simp[coeff_dXBi]
  simpa [b,uhv,A,x] using k
 have C:als a b a=h*a:=by simp[als,r,u];ring
 have D:als a b b=h*b:=by simp[als,z,h];ring
 let p (j:ℕ):=b*KN (G.coeff j)*a^j*b^(s-j)
 let t (j:ℕ):=a*(G.coeff j).derivative*a^j*b^(s-j)
 have d:KN (G.coeff 0)=0:=by
  simpa [uhv] using congrArg (fun v:ContactPoly K=>v.coeff 0) o
 have q:(G.coeff s).derivative=0:=by
  have k:=congrArg (fun v:ContactPoly K=>v.coeff (s+1)) o
  have f:=coeff_eq_zero_of_natDegree_lt (show G.natDegree< s+1 by omega)
  have x:KN (0:B)=0:=by ext j;simp[coeff_dXBi]
  simpa [uhv,f,x] using k
 have c:(∑ j∈Finset.range (s+1),(p j+t j))=0:=by
  apply wj _ _ _ (by simp[p,d]) (by simp[t,q])
  intro j y
  have k:KN (G.coeff (j+1))+(G.coeff j).derivative=0:=by
   simpa [uhv] using congrArg (fun v:ContactPoly K=>v.coeff (j+1)) o
  have f:KN (G.coeff (j+1))=-(G.coeff j).derivative:=eq_neg_of_add_eq_zero_left k
  dsimp[p,t]
  rw[f,show s-j=(s-(j+1))+1 by omega,pow_succ,pow_succ];ring
 rw[unr]
 change als a b (∑ j∈Finset.range (s+1),G.coeff j*a^j*b^(s-j))=
  (s:B)*h*∑ j∈Finset.range (s+1),G.coeff j*a^j*b^(s-j)
 rw[wh,Finset.mul_sum]
 have e (j:ℕ) (y:j∈Finset.range (s+1)):
   als a b (G.coeff j*a^j*b^(s-j))=
    (p j+t j)+(s:B)*h*(G.coeff j*a^j*b^(s-j)):=by
  have w:j<=s:=by simpa using y
  rw[R,R,wd _ _ _ _ C,wd _ _ _ _ D]
  have g:((s-j:ℕ):B)+(j:B)=(s:B):=by
   simpa only[Nat.cast_add] using congrArg (fun n:ℕ=>(n:B)) (Nat.sub_add_cancel w)
  dsimp[p,t,als]
  linear_combination h*G.coeff j*a^j*b^(s-j)*g
 rw[Finset.sum_congr rfl e,Finset.sum_add_distrib,c,zero_add]
lemma iz4 {a b π φ d:B} (g:Prime π) (c:¬ π∣als a b π)
  (h:als a b φ=d*φ) (j:ℕ) (l:π^(2*j+1)∣φ):
  π^(2*j+2)∣φ:=by
 obtain⟨u,hu⟩:=l
 have f:(2:B)=0:=CharP.cast_eq_zero _ 2
 have m:als a b (π^(2*j))=0:=by
  rw[show 2*j=j+j by omega,pow_add,R]
  linear_combination als a b (π^j)*π^j*f
 rw[hu,pow_succ,R,R,m,zero_mul,zero_add] at h
 have e:als a b π*u=π*(d*u-als a b u):=by
  apply mul_left_cancel₀ (pow_ne_zero (2*j) g.ne_zero)
  linear_combination h
 have k:π∣als a b π*u:=⟨_,e⟩
 obtain⟨v,hv⟩:=(g.dvd_or_dvd k).resolve_left c
 refine⟨v,?_⟩
 rw[hu,hv,show 2*j+2=(2*j+1)+1 by omega,pow_succ];ring
lemma mjr (F G:ContactPoly K) (x:K) (s j:ℕ)
  (g:F.natDegree<=1) (h:G.natDegree<=s)
  (e:contactDeriv F=0) (f:contactDeriv G=0)
  (c:¬ C ((Polynomial.X:Polynomial K)-C x)∣F.coeff 1)
  (l:C ((Polynomial.X:Polynomial K)-C x)^(2*j+1)∣resultant F G 1 s):
  C ((Polynomial.X:Polynomial K)-C x)^(2*j+2)∣resultant F G 1 s:=by
 have n:Prime (C ((Polynomial.X:Polynomial K)-C x):B):=Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C x)
 have d:KN (C ((Polynomial.X:Polynomial K)-C x):B)=1:=by
  apply Polynomial.ext
  intro k
  by_cases m:k=0
  ·subst k;simp[coeff_dXBi]
  ·simp[coeff_dXBi,coeff_C,coeff_one,m]
 apply iz4 n (a:=F.coeff 0) (b:=F.coeff 1) _ (dtP F G s g h e f) j l
 simpa only[als,d,derivative_C,mul_one,mul_zero,add_zero] using c
end Parity
section WitnessRoots
variable [Field K]
end WitnessRoots
section RegularFibres
variable [CommRing K] [IsDomain K] [CharP K 2]
lemma mkC (F G:ContactPoly K) (s J:ℕ)
  (c:(F.coeff 0).natDegree<=5) (d:(F.coeff 1).natDegree<=4)
  (e:∀ j ≤ s,G.coeff j≠0->(G.coeff j).natDegree+j<=J):
  (resultant F G 1 s).natDegree<=J+4*s:=by
 rw[unr]
 refine(natDegree_sum_le _ _).trans (Finset.sup_le fun j g=> ?_)
 dsimp only[Function.comp_apply]
 by_cases b:G.coeff j=0
 ·simp[b]
 ·have a:j<=s:=by simpa only[Finset.mem_range,Nat.lt_succ_iff] using g
  have f:=e j a b
  have k:(F.coeff 0^j).natDegree<=j*5:=natDegree_pow_le.trans (Nat.mul_le_mul_left j c)
  have l:(F.coeff 1^(s-j)).natDegree<=(s-j)*4:=natDegree_pow_le.trans (Nat.mul_le_mul_left _ d)
  have h:=natDegree_mul_le (p:=G.coeff j) (q:=F.coeff 0^j)
  exact natDegree_mul_le.trans oT
end RegularFibres
section WitnessEvaluation
variable [Field K] [CharP K 2]
omit [CharP K 2] in
private lemma wc (G:ContactPoly K) (P:Polynomial K) (s:ℕ) (a:G.natDegree<=s):
  ubw.evalContact G P=
   ∑ j∈Finset.range (s+1),(G.coeff j).eval P*P.derivative^j:=by
 unfold ubw.evalContact
 rw[Polynomial.eval_map]
 exact Polynomial.eval₂_eq_sum_range' (evalRingHom P) (Nat.lt_succ_of_le a) P.derivative
lemma uzM (F G:ContactPoly K) (P:Polynomial K) (s:ℕ)
  (d:F.natDegree<=1) (e:G.natDegree<=s)
  (a:ubw.evalContact F P=0):
  (resultant F G 1 s).eval P=
   ((F.coeff 1).eval P)^s*ubw.evalContact G P:=by
 rw[wc F P 1 d] at a
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one] at a
 have c:(F.coeff 0).eval P=(F.coeff 1).eval P*P.derivative:=by
  have b:(2:Polynomial K)=0:=CharP.cast_eq_zero _ 2
  linear_combination a-((F.coeff 1).eval P*P.derivative)*b
 rw[unr,wc G P s e,Finset.mul_sum]
 rw[<-coe_evalRingHom,map_sum]
 refine Finset.sum_congr rfl fun j f=> ?_
 simp only[map_mul,map_pow,coe_evalRingHom,c,mul_pow]
 have h:((F.coeff 1).eval P)^j*((F.coeff 1).eval P)^(s-j)=((F.coeff 1).eval P)^s:=by
  rw[<-pow_add];congr 1;have:=Finset.mem_range.mp f;omega
 linear_combination (G.coeff j).eval P*P.derivative^j*h
lemma hAP (F G:ContactPoly K) (P:Polynomial K) (x:K) (s b:ℕ)
  (e:F.natDegree<=1) (g:G.natDegree<=s) (d:ubw.evalContact F P=0)
  (a:IsCoprime ((Polynomial.X:Polynomial K)-C x) ((F.coeff 1).eval P))
  (j:C ((Polynomial.X:Polynomial K)-C x)^(2*b)∣resultant F G 1 s):
  ((Polynomial.X:Polynomial K)-C x)^(2*b)∣ubw.evalContact G P:=by
 obtain⟨Q,hQ⟩:=j
 have h:=congrArg (fun f:B=>f.eval P) hQ
 simp only[eval_mul,eval_pow,eval_C,uzM F G P s e g d] at h
 have c:IsCoprime (((Polynomial.X:Polynomial K)-C x)^(2*b)) (((F.coeff 1).eval P)^s):=a.pow
 exact c.dvd_of_dvd_mul_left ⟨_,h⟩
end WitnessEvaluation
end ul7
namespace DG
open Polynomial ubi ubw ucq
open ucK uck ucz uf8
open ufW Fa
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
private lemma S {F:ContactPoly (Polynomial K)} {q h:ℕ}
  (g:mixed q F<=h) (k:ℕ):ah1 0 q 1 h (F.coeff k):=by
 intro a b l f
 let p:=((F.coeff k).coeff b).coeff a
 have c:p.coeff l≠0:=f
 have j:p≠0:=fun e=>c (by simp[e])
 have m:=le_natDegree_of_ne_zero c
 have d:=(ujW q h F).mp g k b a j
 change p.natDegree+q*(b+k)<=_ at d
 simp only[zero_mul,zero_add,one_mul];rw[Nat.mul_add] at d;omega
private lemma V {q h:ℕ} {p:BiPoly (Polynomial K)} (a:ah1 0 q 1 h p) (b:ℕ):
  ah1 0 q 1 (b*h) (p^b):=by
 induction b with
 | zero=>
  intro i j l f
  by_cases d:j=0<;>by_cases c:i=0<;>by_cases e:l=0<;>
   simp_all [c3,coeff_one]
 | succ b ih=>
  simpa only[Nat.succ_mul,pow_succ] using ih.mul a
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial K))):=AddMonoidAlgebra.commRing
lemma uv9 (F G:ContactPoly (Polynomial K)) (q H T s:ℕ)
  (c:mixed q F<=H) (e:mixed q G<=T):
  ah1 (F:=K) 0 q 1 (T+s*H) (show BiPoly (Polynomial K) from Polynomial.resultant F G 1 s):=by
 rw[unr]
 intro a b l d
 rw[cxj] at d
 obtain⟨j,hj,hc⟩:=Finset.exists_ne_zero_of_sum_ne_zero d
 have f:=(S e j).mul (V (S c 0) j)
 have g:=(f.mul (V (S c 1) (s-j))) a b l hc
 have:j+(s-j)=s:=Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
 rw[<-this,Nat.add_mul];omega
def start (m s i:ℕ):=2*m+3*s-2*i
abbrev Slice (m s b J:ℕ):=Σ i:Fin b,Fin (J+4*s-start m s i+1)
abbrev acV (m s b J cap:ℕ):=Slice m s b J×Fin (cap+1)
variable {w W s q T:ℕ}
noncomputable def phi (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (u:afD K w W s q T):BiPoly (Polynomial K):=
 uiq x y (resultant F (source q T u) 1 s)
lemma eyN (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (u v:afD K w W s q T):
  phi F x y (u+v)=phi F x y u+phi F x y v:=by
 simp only[phi,cbY,unr,coeff_add,add_mul,Finset.sum_add_distrib,map_add]
lemma esz (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (c:K) (u:afD K w W s q T):
  phi F x y (c • u)=c • phi F x y u:=by
 unfold phi
 rw[cMh]
 simp only[unr,cC,coeff_C_mul,mul_assoc,<- Finset.mul_sum,map_mul,u7h]
 rw[Algebra.smul_def];rfl
noncomputable def equations (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (m b J cap:ℕ):afD K w W s q T→ₗ[K] (acV m s b J cap->K) where
 toFun u r:=c3 (phi F x y u) (2*r.1.1.val) (start m s r.1.1+r.1.2.val) r.2.val
 map_add' u v:=by funext r;simp only[eyN,bQr,Pi.add_apply]
 map_smul' c u:=by funext r;simp only[esz,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
lemma dti (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (m b J H:ℕ)
  (r:0< w) (t:y.natDegree<=q) (f:mixed q F<=H) (u:afD K w W s q T)
  (p:equations F x y m b J (T+s*H) u=0)
  (i j:ℕ) (g:i< b) (v:2*m+3*s<=2*i+j) (d:j<=J+4*s):
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 ext l
 have a:start m s i<=j:=by unfold start;omega
 have h:j-start m s i<J+4*s-start m s i+1:=by omega
 by_cases k:l< T+s*H+1
 ·have e:=congrFun p (⟨⟨⟨i,g⟩,⟨j-start m s i,h⟩⟩,⟨l,k⟩⟩:acV m s b J (T+s*H))
  change (((phi F x y u).coeff (start m s i+(j-start m s i))).coeff (2*i)).coeff l=0 at e
  simpa only[Nat.add_sub_of_le a,coeff_zero] using e
 ·rw[coeff_zero]
  by_contra n
  have o:=uv9 F (source q T u) q H T s f (unI r u).2.2.2
  have c:=ut7.uw4 _ x y q (T+s*H) o t (2*i) j l n
  simp only[zero_mul,zero_add,one_mul] at c
  omega
lemma aUG (m s b J cap:ℕ) (c:2*m<=J+s) (a:b<=m):
  Fintype.card (acV m s b J cap)=(b*(J+s-2*m+1)+b*(b-1))*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 congr 1
 calc
  _= ∑ i:Fin b,(J+4*s-start m s i+1):=Finset.sum_congr rfl (fun i _=>Fintype.card_fin _)
  _= ∑ i∈Finset.range b,(J+4*s-start m s i+1):=Fin.sum_univ_eq_sum_range (fun i:ℕ=>J+4*s-start m s i+1) b
  _=_:=uoH.hQY J s m b c a
abbrev aap (m s b J q cap:ℕ):=
 Σ p:Slice m s b J,Fin (cap + 1-q * (start m s p.1 + p.2))
noncomputable def bly (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (m b J cap:ℕ):afD K w W s q T→ₗ[K] (aap m s b J q cap->K) where
 toFun u r:=c3 (phi F x y u) (2 * r.1.1.val) (start m s r.1.1 + r.1.2.val) r.2.val
 map_add' u v:=by funext r;simp only[eyN,bQr,Pi.add_apply]
 map_smul' c u:=by funext r;simp only[esz,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
lemma cpS (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (m b J H:ℕ)
  (t:0 < w) (v:y.natDegree<=q) (g:mixed q F<=H) (u:afD K w W s q T)
  (r:bly F x y m b J (T + s * H) u=0)
  (i j:ℕ) (h:i < b) (z:2 * m + 3 * s<=2 * i + j) (e:j<=J + 4 * s):
  ((phi F x y u).coeff j).coeff (2 * i)=0:=by
 ext l
 have a:start m s i<=j:=by unfold start;omega
 have k:j-start m s i < J + 4 * s-start m s i + 1:=by omega
 by_cases n:l < T + s * H + 1-q * j
 · have c:start m s i + (j-start m s i)=j:=Nat.add_sub_of_le a
   have f:=congrFun r (⟨⟨⟨i,h⟩,⟨j-start m s i,k⟩⟩,⟨l,by simpa only[c] using n⟩⟩ :
     aap m s b J q (T + s * H))
   change (((phi F x y u).coeff (start m s i + (j-start m s i))).coeff (2 * i)).coeff l=0 at f
   simpa only[c,coeff_zero] using f
 · rw[coeff_zero]
   by_contra o
   have p:=uv9 F (source q T u) q H T s g (unI t u).2.2.2
   have d:=ut7.uw4 _ x y q (T + s * H) p v (2 * i) j l o
   simp only[zero_mul,zero_add,one_mul] at d
   omega
def usd (m s b J:ℕ):ℕ:=
 let a:=J + s-2 * m + 1
 3 * b * a * (J + 2 * m + 7 * s) + 3 * b * (b-1) * (4 * m + 6 * s-1)-2 * b * (b-1) * (2 * b-1)
private lemma wk (a L:ℕ):
  2 * ∑ t∈Finset.range L,(a + t)=L * (2 * a + L-1):=by
 induction L with
 | zero=>simp
 | succ k ih=>
   rw[Finset.sum_range_succ,Nat.mul_add,ih]
   cases k with
   | zero=>simp
   | succ k' =>
    have b:2 * a + (k' + 1)-1=2 * a + k':=by omega
    have c:2 * a + (k' + 1 + 1)-1=2 * a + k' + 1:=by omega
    rw[b,c]
    ring
private lemma wl (m s b J:ℕ) (x:2 * m<=J + s) (z:b<=m):
  6 * ∑ i∈Finset.range b, ∑ t∈Finset.range (J + 4 * s-start m s i + 1),(start m s i + t)=
    usd m s b J:=by
 induction b with
 | zero=>simp[usd]
 | succ k ih=>
   have w:k<=m:=by omega
   rw[Finset.sum_range_succ,Nat.mul_add,ih w]
   have v:=wk (start m s k) (J + 4 * s-start m s k + 1)
   have y:start m s k=2 * m + 3 * s-2 * k:=rfl
   have r:2 * k<=2 * m + 3 * s:=by omega
   have u:start m s k<=J + 4 * s:=by omega
   have l:6 * ∑ t∈Finset.range (J + 4 * s-start m s k + 1),(start m s k + t)=
     3 * (J + 4 * s-start m s k + 1) * (start m s k + (J + 4 * s)):=by
    have:2 * start m s k + (J + 4 * s-start m s k + 1)-1=start m s k + (J + 4 * s):=by omega
    rw[this] at v
    linarith
   rw[l]
   unfold usd
   dsimp only
   have f:(k + 1)-1=k:=by omega
   have e:J + s-2 * m + 1 + 2 * k=J + 4 * s-start m s k + 1:=by omega
   have d:J + 2 * m + 7 * s-2 * k=start m s k + (J + 4 * s):=by omega
   cases k with
   | zero=>
     simp only[Nat.zero_sub,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,
       Nat.zero_add,Nat.mul_one] at e d ⊢
     rw[<- e, <- d,Nat.sub_zero]
     ring
   | succ k' =>
     have c:2 * (k' + 1) * ((k' + 1)-1) * (2 * (k' + 1)-1) <=
       3 * (k' + 1) * (J + s-2 * m + 1) * (J + 2 * m + 7 * s) +
       3 * (k' + 1) * ((k' + 1)-1) * (4 * m + 6 * s-1):=by
      have p:2 * (k' + 1)-1<=4 * m + 6 * s-1:=by omega
      have q:2 * (k' + 1) * ((k' + 1)-1) * (2 * (k' + 1)-1) <=
        3 * (k' + 1) * ((k' + 1)-1) * (4 * m + 6 * s-1):=by
       gcongr;norm_num
      omega
     have a:2 * (k' + 1 + 1) * (k' + 1) * (2 * (k' + 1 + 1)-1) <=
       3 * (k' + 1 + 1) * (J + s-2 * m + 1) * (J + 2 * m + 7 * s) +
       3 * (k' + 1 + 1) * (k' + 1) * (4 * m + 6 * s-1):=by
      have p:2 * (k' + 1 + 1)-1<=4 * m + 6 * s-1:=by omega
      have q:2 * (k' + 1 + 1) * (k' + 1) * (2 * (k' + 1 + 1)-1) <=
        3 * (k' + 1 + 1) * (k' + 1) * (4 * m + 6 * s-1):=by
       gcongr;norm_num
      omega
     have n:1<=4 * m + 6 * s:=by omega
     have o:2 * (k' + 1)<=J + 2 * m + 7 * s:=by omega
     rw[<- e, <- d,f]
     zify [c,a,n,o,x]
     have g:((k' + 1-1:ℕ):ℤ)=k':=by omega
     have h:((2 * (k' + 1)-1:ℕ):ℤ)=2 * k' + 1:=by omega
     have j:((2 * (k' + 1 + 1)-1:ℕ):ℤ)=2 * k' + 3:=by omega
     rw[g,h,j]
     ring
lemma uvV (m s b J q cap:ℕ) (j:2 * m<=J + s) (h:b<=m)
  (d:q * (J + 4 * s)<=cap + 1):
  6 * Fintype.card (aap m s b J q cap) + q * usd m s b J=
    6 * ((b * (J + s-2 * m + 1) + b * (b-1)) * (cap + 1)):=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 rw[Fintype.sum_sigma]
 have a:
   (∑ i:Fin b, ∑ t:Fin (J + 4 * s-start m s i + 1),(cap + 1-q * (start m s i + t))) +
   q * (∑ i:Fin b, ∑ t:Fin (J + 4 * s-start m s i + 1),(start m s i + t))=
   (∑ i:Fin b, ∑ _t:Fin (J + 4 * s-start m s i + 1),(cap + 1)):=by
  rw[Finset.mul_sum, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw[Finset.mul_sum, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro t _
  have f:start m s i + t.val<=J + 4 * s:=by have:=t.isLt;unfold start at *;omega
  have k:q * (start m s i + t.val)<=cap + 1:=(Nat.mul_le_mul_left q f).trans d
  omega
 have e:(∑ i:Fin b, ∑ _t:Fin (J + 4 * s-start m s i + 1),(cap + 1))=
   (b * (J + s-2 * m + 1) + b * (b-1)) * (cap + 1):=by
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul, <- Finset.sum_mul]
  rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=>J + 4 * s-start m s i + 1) b]
  change (∑ i∈Finset.range b,(J + 4 * s-(2 * m + 3 * s-2 * i) + 1)) * (cap + 1)=_
  rw[uoH.hQY J s m b j h]
 have c:(∑ i:Fin b, ∑ t:Fin (J + 4 * s-start m s i + 1),(start m s i + t))=
   ∑ i∈Finset.range b, ∑ t∈Finset.range (J + 4 * s-start m s i + 1),(start m s i + t):=by
  rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=> ∑ t:Fin (J + 4 * s-start m s i + 1),(start m s i + t)) b]
  apply Finset.sum_congr rfl;intro i _
  exact Fin.sum_univ_eq_sum_range (fun t:ℕ=>start m s i + t) _
 have g:=congrArg (6 * ·) a
 rw[Nat.mul_add,e,c, <- Nat.mul_assoc,Nat.mul_comm 6 q,Nat.mul_assoc,
   wl m s b J j h] at g
 exact g
end ProximityPrize.SubmissionBinaryLower.DG
section
namespace ProximityPrize.SubmissionBinaryLower.ug8
open Polynomial ufW ubi ubw uck uf8
open ucz LA Sc ukL
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Nu K):=AddMonoidAlgebra.commRing
abbrev bEZ (K:Type*) (s J T H d b:ℕ):=LA.Aux K b (bHG s J T H d)
abbrev Eqs (K:Type*) (s J T H b:ℕ):=LA.Aux K b (bHm s J T H)
noncomputable def alc {w W s q T:ℕ} (x:K) (y:K[X]):
  afD K w W s q T→ₗ[K] (Nu K)[X] where
 toFun u:=localized x y (decode (width q T) u)
 map_add' u v:=by simp only[localized,dxF,locC,map_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  simp only[localized,ees,locC,map_mul,mul_assoc,<-Finset.mul_sum]
  rw[Algebra.smul_def];rfl
variable {U:Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b:ℕ}
noncomputable def quotient (i:ℕ):(U×bEZ K s J T H d b)→ₗ[K] Nu K:=
 if hi:i< b then
  (aHy (bHG s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
noncomputable def aiJ (F:(Nu K)[X]) (a L:Nu K) (g:U→ₗ[K] (Nu K)[X]):
  (U×bEZ K s J T H d b)→ₗ[K] Eqs K s J T H b:=
 equations F a L (g.comp (LinearMap.fst K _ _)) quotient b (bHm s J T H)
lemma uBCb (u:U×bEZ K s J T H d b) (i:ℕ) (a:i< b):
  Pl (quotient i u) (s+3*i) (J+5*i-d) (T+i*H-H):=by
 apply(awo _ _ _ _).mp
 rw[quotient,dite_eq_left a]
 change aHy (bHG s J T H d i) (u.2 ⟨i,a⟩)∈supp (bHG s J T H d i)
 exact u6f _ _
lemma ej5 (F:(Nu K)[X]) (a L:Nu K) (g:U→ₗ[K] (Nu K)[X])
  (v:U×bEZ K s J T H d b) (l:H<=T) (o:d<=J)
  (h:∀ j,Pl (F.coeff (j+1)) (3*(j+1)) 5 H)
  (n:Pl a 0 5 0) (m:Pl L 0 d H)
  (k:∀ j,Pl ((g v.1).coeff j) (s+3*j) J T)
  (zero:aiJ F a L g v=0):ato F a L b (g v.1):=
 by
  let e:=g.comp (LinearMap.fst K U (bEZ K s J T H d b))
  let f:=quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have c:=covered F a L e f v s J T H d b l o h n m k (uBCb v)
  exact ftv F a L e f b (bHm s J T H) v c zero
lemma ej0 (F:(Nu K)[X]) (a L:Nu K) (g:U→ₗ[K] (Nu K)[X])
  (v:U×bEZ K s J T H d b) (o:H<=T) (r:d<=J) (e:L≠0)
  (m:∀ j,Pl (F.coeff (j+1)) (3*(j+1)) 5 H)
  (q:Pl a 0 5 0) (p:Pl L 0 d H)
  (n:∀ j,Pl ((g v.1).coeff j) (s+3*j) J T)
  (zero:aiJ F a L g v=0) (t:g v.1=0):v.2=0:=by
 funext i c
 let l:=g.comp (LinearMap.fst K U (bEZ K s J T H d b))
 let h:=quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
 have f:=covered F a L l h v s J T H d b o r m q p n (uBCb v)
 have w:=hUN F a L e l h b (bHm s J T H) v f zero t i.val i.isLt
 have u:aHy (bHG s J T H d i) (v.2 i)=0:=by
  simpa only[h,quotient,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using w
 have k:=congrArg (a6r (bHG s J T H d i)) u
 rw[fqZ,map_zero] at k
 exact congrFun k c
end ProximityPrize.SubmissionBinaryLower.ug8
end
section
namespace ProximityPrize.SubmissionBinaryLower.ukd
open Polynomial ufW ubi ubw uck ucz
open LA Sc ug8
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Nu K):=AddMonoidAlgebra.commRing
private lemma wa {α:Type*} (B:Finset α) {r w z:ℕ} (p:α->Nu K)
  (h:∀ i∈B,Pl (p i) r w z):Pl (∑ i∈B,p i) r w z:=by
 apply(awo _ _ _ _).mp
 intro a b l d
 rw[cxj]
 exact Finset.sum_eq_zero (fun i c=>(awo _ _ _ _).mpr (h i c) a b l d)
def auG (p:(Nu K)[X]) (r w z:ℕ):Prop:=
 ∀ j,Pl (p.coeff j) (r+2*j) w z
private lemma wb {r w z:ℕ} {p:Nu K}
  (h:∀ a b l,c3 p a b l≠0->a<=r/\b<=w/\l<=z):Pl p r w z:=
 ⟨fun a b l c=>by simpa using (h a b l c).1,
  fun a b l c=>by simpa using (h a b l c).2.1,
  fun a b l c=>by simpa using (h a b l c).2.2⟩
lemma term (t w r:ℕ) (p:K[X]) (c:ℕ) (g:r<=c+2*t):
  auG (monomial t (monomial w (monomial r p))) c w p.natDegree:=by
 intro j;apply wb
 intro a b l h
 by_cases e:t=j<;>by_cases f:w=b<;>by_cases d:r=a<;>
  simp[c3,coeff_monomial,Finsupp.single_apply,e,f,d] at h
 exact⟨by omega,by omega,le_natDegree_of_ne_zero h⟩
lemma auG.mono {p:(Nu K)[X]} {r w z a b c:ℕ} (h:auG p r w z)
  (f:r<=a) (d:w<=b) (e:z<=c):auG p a b c:=
 fun j=>(h j).mono oT d e
lemma auG.add {p h:(Nu K)[X]} {r w z:ℕ} (e:auG p r w z) (d:auG h r w z):
  auG (p+h) r w z:=by
 intro j;rw[coeff_add];apply(awo _ _ _ _).mp
 intro a b l c
 rw[bQr,(awo _ _ _ _).mpr (e j) a b l c,(awo _ _ _ _).mpr (d j) a b l c,add_zero]
lemma auG.mul {p h:(Nu K)[X]} {r w z a b c:ℕ} (e:auG p r w z) (d:auG h a b c):
  auG (p*h) (r+a) (w+b) (z+c):=by
 intro j;rw[coeff_mul];apply wa
 intro u f
 have g:=Finset.HasAntidiagonal.mem_antidiagonal.mp f
 exact((e u.1).mul (d u.2)).mono oT le_rfl le_rfl
lemma const (p:K[X]):auG (locC p) 0 0 p.natDegree:=by
 simpa only[locC,monomial_zero_left] using term 0 0 0 p 0 oT
lemma auG.pow {p:(Nu K)[X]} {r w z:ℕ} (a:auG p r w z) (i:ℕ):
  auG (p^i) (i*r) (i*w) (i*z):=by
 induction i with
 | zero=>simpa [locC] using const (1:K[X])
 | succ i ih=>simpa only[pow_succ,Nat.succ_mul] using ih.mul a
lemma dw7:auG (adW:LocalPoly (Polynomial K)) 1 0 0:=by
 simpa [adW,monomial_zero_left,monomial_one_one_eq_X] using term 0 0 1 (1:K[X]) 1 oQ
lemma aOD:auG (aee:LocalPoly (Polynomial K)) 0 1 0:=by
 simpa [aee,monomial_zero_left,monomial_one_one_eq_X] using term 0 1 0 (1:K[X]) 0 oQ
lemma aBS:auG (ags:LocalPoly (Polynomial K)) 0 0 0:=by
 simpa [ags,monomial_zero_left,monomial_one_one_eq_X] using term 1 0 0 (1:K[X]) 0 oQ
lemma hyN:auG (localU:LocalPoly (Polynomial K)) 0 2 0:=by
 unfold localU
 apply auG.add (by simpa using (aOD (K:=K)).pow 2)
 have a:=term 1 0 2 (1:K[X]) 0 oQ
 convert a.mono le_rfl (by decide:0<=2) (by simp) using 1
 simp only[adW,ags,<-C_mul_X_pow_eq_monomial,map_one,one_mul,pow_zero,pow_one,mul_one,map_pow]
 exact mul_comm _ _
lemma basis (x:K) (y:K[X]) (q:ℕ) (d:y.natDegree<=q) (k r b a:ℕ):
  auG (udF (C x) y (k,r,b,a)) (k+r) (2*b+r) (q*(2*b+r)):=by
 have g:auG (locC (C x)) 0 0 0:=by simpa using const (C x)
 have h:auG (locC ((C x)^2)) 0 0 0:=by simpa [<-map_pow] using const (C (x^2))
 have j:(y^2).natDegree<=2*q:=natDegree_pow_le.trans (Nat.mul_le_mul_left 2 d)
 have f:auG (locC y+locC (C x)*adW+aee) 1 1 q:=
  (((const y).mono oQ oQ d).add ((g.mul dw7).mono oQ oQ oT)).add
   (aOD.mono oQ le_rfl oT)
 have e:auG (locC (y^2)+localU) 0 2 (2*q):=
  ((const _).mono le_rfl oQ j).add (hyN.mono le_rfl le_rfl oT)
 have c:=((((dw7 (K:=K)).pow k).mul (f.pow r)).mul ((h.add aBS).pow a)).mul (e.pow b)
 unfold udF
 convert c using 1<;>simp<;>ring
lemma sum (x:K) (y:K[X]) (q:ℕ) (o:y.natDegree<=q) {w W s J T:ℕ} (n:0< w)
  (f:KerDIdx w W s->K[X])
  (d:∀ e,f e≠0->(f e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T)
  (c:∀ e,f e≠0->2*e.1.2.2.1+e.1.2.1<=J):
  auG (localized x y f) s J T:=by
 intro i
 unfold localized
 rw[finsetSum_coeff]
 apply wa
 intro e _
 by_cases g:f e=0
 ·rw[g];simp only[locC,map_zero,zero_mul,coeff_zero]
  exact wb (fun a b l m=>False.elim (m (fnn a b l)))
 rcases e with ⟨⟨k,r,b,a⟩,j⟩
 have h:=((uew w W s n k r b a).mp j).2.1
 exact(((const _).mul (basis x y q o k r b a) i).mono oT (by simpa using c _ g) (d _ g))
end ProximityPrize.SubmissionBinaryLower.ukd
end
section
namespace ProximityPrize.SubmissionBinaryLower.umH
open Polynomial ubi ubw ucK uck uf8
open ucz LA Sc ug8 ukd
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [CharP K 2]
lemma ekS {w W s q T:ℕ} (d:1< w) (x:K) (y:K[X]) (f:y.natDegree<=q)
  (u:afD K w W s q T) (j:ℕ):
  Pl ((alc x y u).coeff j) (s+3*j) (W/(w-1)) T:=by
 have h:=ukd.sum (J:=W/(w-1)) (T:=T) x y q f (by omega:0< w) (decode (width q T) u)
 have g (e:KerDIdx w W s) (hn:decode (width q T) u e≠0):
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have b:=u0F (fun e:KerDIdx w W s=>q*grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*grade e.1<=T at b
  have a:2*e.1.2.2.1+e.1.2.1<=grade e.1:=by unfold grade;omega
  have:=Nat.mul_le_mul_left q a;omega
 have k (e:KerDIdx w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1<=W/(w-1):=by
  have c:=unw.u7P w W s d e
  unfold grade at c;omega
 exact(h g k j).mono oT le_rfl le_rfl
lemma fq1 {w WF q H:ℕ} (f:0< w) (x:K) (y:K[X]) (k:y.natDegree<=q)
  (a:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
  (c:F=∑ e,cC (a e)*ucS e.1) (height:mixed q F<=H)
  (b:∀ i,(F.coeff i).natDegree<=5):
  auG (localized x y a) 1 5 H:=by
 have h:=ukd.sum (J:=5) (T:=H) x y q k f a
 have m (e:KerDIdx w WF 1) (hn:a e≠0):(a e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=H:=by
  have o:=drR f a (c ▸ height) e hn
  have p:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  omega
 have n (e:KerDIdx w WF 1) (hn:a e≠0):2*e.1.2.2.1+e.1.2.1<=5:=by
  have j:coord F e=a e:=c ▸ coord_sum f a e
  have d:coord F e≠0:=j ▸ hn
  have g:(F.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)≠0:=by
   intro l;apply d;simp[coord,l]
  exact(le_natDegree_of_ne_zero g).trans (b _)
 exact h m n
lemma dtN {w WF q H:ℕ} (d:0< w) (x:K) (y:K[X]) (f:y.natDegree<=q)
  (b:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
  (c:F=∑ e,cC (b e)*ucS e.1) (height:mixed q F<=H)
  (a:∀ i,(F.coeff i).natDegree<=5) (j:ℕ):
  Pl ((localized x y b).coeff (j+1)) (3*(j+1)) 5 H:=by
 exact(fq1 d x y f b F c height a (j+1)).mono oT le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.umH
end
section
namespace ProximityPrize.SubmissionBinaryLower.flY
open Polynomial ufW LA Sc ukd
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K]
