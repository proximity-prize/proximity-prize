import ProximityPrize.SubmissionBinaryLower.PlainSharp60
set_option Elab.async false
set_option linter.all false
section UnitBlendLink60
section EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
variable {L:Type} [Field L] [CharP L 2]
variable {g:Nx L}{m:Measure L}{B:ℕ}
namespace Nx.IS
open ah4
variable (s:g.IS B)
lemma mfy(o:s.m 0=2)(k n:ℕ)(z:ℝ):
  s.aNw k n z<=5*s.kO n z+2*max 0 (min (n:ℝ) z-k):=by
 induction n with
 | zero=>simp[aNw,kO]
 | succ j ih=>
  have h:s.aNw k (j+1) z=s.aNw k j z+(alA k j:ℝ)*((s.m j:ℝ)*auY j z):=
   Finset.sum_range_succ _ _
  rw[h,s.bsH]
  by_cases q:j< k
  ·have h:min ((j+1:ℕ):ℝ) z<=k:=(min_le_left _ _).trans (by exact_mod_cast q:((j+1:ℕ):ℝ)<=k)
   have i:min (j:ℝ) z<=k:=(min_le_left _ _).trans (by exact_mod_cast q.le)
   rw[max_eq_left (sub_nonpos.mpr i)] at ih
   rw[alA,ite_eq_left q,max_eq_left (sub_nonpos.mpr h)]
   norm_num
   linarith
  have e:(k:ℝ)<=j:=by exact_mod_cast (not_lt.mp q)
  rw[alA,ite_eq_right q]
  rcases le_total z (k:ℝ) with d|f
  ·rw[min_eq_right (d.trans e)] at ih
   rw[bzZ (d.trans e),min_eq_right (d.trans (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))))]
   simpa using ih
  have a:=le_min e f
  have b:=le_min (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))) f
  rw[max_eq_right (sub_nonneg.mpr a)] at ih
  rw[max_eq_right (sub_nonneg.mpr b)]
  have c (l:ℕ):s.m l<=2:=by
   induction l with
   | zero=>omega
   | succ l ih=>simpa using (s.bpp (l+1) (Nat.succ_pos l)).trans (by simpa)
  have g:=mul_le_mul_of_nonneg_right (by exact_mod_cast c j:(s.m j:ℝ)<=2) (cTB j z)
  norm_num
  unfold auY at *
  push_cast at *
  linarith
end Nx.IS
namespace Nx.ah4
variable (p:ah4 g B)(f:agj g m)(s:g.IS B)
lemma lb9[Infinite L](e:s.m 0=2)(b:2<=s.m 1):
  2<=∑i,auY 1 (m.dist s.P (f.θ i)):=by
 have k:f.gap s 1=0:=by
  apply(f.nonneg s 1).eq_or_lt.elim Eq.symm
  intro d
  have a:=aCQ.uiW f (j:=0) {s}
   (by simp;omega) (by simp) s (fun u _=>u.hJr) d
  simp only[Nat.zero_add] at a
  have c:s∈aCQ.children 0 ({s}:Finset (g.IS B)) s:=Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,rfl⟩
  have n:=Finset.single_le_sum (f:=fun v:g.IS B=>v.m 1) (fun _ _=>Nat.zero_le _) c
  omega
 have h:=bGr f s 1
 have o:=f.nonneg s 2
 have l:s.m 1=2:=le_antisymm (by simpa [e] using s.bpp 1 (by decide)) b
 rw[k,l] at h
 simp only[agj.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
  <-Finset.sum_sub_distrib,mul_zero,add_zero] at h
 unfold auY
 norm_num at h ⊢
 linarith
lemma l8Z(e:g.asD)(c:s.m 0=2)(a:s∈p.bBw)(i:Fin 4):
 (∑j∈Finset.range B,alA 1 j*p.root m (f.θ i) j)+3*auY 1 (m.dist s.P (f.θ i))<=5*f.F i:=by
 obtain⟨t,_,best,bnd⟩:=p.cU8 f 1 i ⟨s,a⟩
 let z:=m.dist t.P (f.θ i)
 have b:m.dist s.P (f.θ i)<=z:=best s a
 by_cases d:m.dist s.P (f.θ i)<=1
 ·rw[bzZ (by simpa using d:m.dist s.P (f.θ i)<=((1:ℕ):ℝ)),mul_zero,add_zero]
  exact bnd.trans (f.edW t e i)
 have k:1<z:=(lt_of_not_ge d).trans_le b
 have key:s.key 0=t.key 0:=(s.aNN t 0).mpr
   (m.ctF (θ:=f.θ i) (j:=0) (by norm_num;linarith) (by norm_num;change 0<z;linarith))
 have l:t.m 0=2:=(s.biz t key).symm.trans c
 have h:=t.mfy l 1 B z
 have v:max 0 (min (B:ℝ) z-1)<=z-1:=max_le (by linarith) (sub_le_sub_right (min_le_right _ _) _)
 have q:t.kO B z+z-1<=f.F i:=f.axe t i (by change 0<z;linarith)
 have n:auY 1 (m.dist s.P (f.θ i))<=z-1:=by
  unfold auY
  rw[min_eq_left (by norm_num;linarith:((1:ℕ):ℝ)<=m.dist s.P (f.θ i))]
  push_cast
  linarith[min_le_right (2:ℝ) (m.dist s.P (f.θ i))]
 rw[Nat.cast_one] at h
 change _<=t.aNw 1 B z at bnd
 linarith
include f in
lemma umi[Infinite L](b:s.m 0=2)(a:2<=s.m 1)(e:s∈p.bBw)(k:0<B):
  6+(∑j∈Finset.range B,alA 1 j*∑u∈p.S j,(u.m j)^2)<=5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 have c:(∑u∈p.S 0,(u.m 0:ℝ))<=5:=by
  have h:(∑u∈p.S 0,u.m 0)<=5:=by
   have u:=IS.bOX p.hp (p.S 0) (p.row 0).inj
   unfold aUM at u;split_ifs at u<;>omega
  exact_mod_cast h
 have h:=p.cVo f 1 p.dqR
 rw[p.cU7 f 1 (by decide),ite_eq_left k,<-Finset.sum_mul] at h
 have v:=mul_le_mul_of_nonneg_right c f.zero
 have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.l8Z f s p.hp b e i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum] at q
 have d:=lb9 f s b a
 have t:6+(∑j∈Finset.range B,alA 1 j*p.E j)<=5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
  rw[f.many]
  unfold agj.F at q
  linarith
 unfold E at t
 exact_mod_cast t
end Nx.ah4
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end EarlierProof
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Ew Ew.afk Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]{I:Type}
section
variable [Fintype I]
lemma eC3(P Q:I->L[X])(M:I->ℕ)(c:I->ℝ)(b:ℕ)(a:∀i,M i<=b):
 (∑i,c i*(∑j,kernel P Q M i j*c j)) = ∑n∈Finset.range b,kO (TG P Q M n) c Finset.univ:=by
 have d (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (TG P Q M n) c i:=by
  rw[<-Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if TG P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (a i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>d i,Finset.sum_comm]
 rfl
lemma fxP{A:Type}(S:Finset A)(r:I->I->Prop) [DecidableRel r]
 (D:∀{i j},r i j->r j i)(E:∀{i j k},r i j->r j k->r i k)
 (c a:I->ℝ)(u:A->ℝ)(m:Finset I)(t:∀i∈m,∀j,r i j->j∈m)
 (R:I->A->Prop)
 (b:∀i∈m,a i≠0->r i i/\∃x∈S,R i x/\u x=a i/\∀j,r i j->a j=a i)
 (e:∀i∈m,∀j∈m,a i≠0->a j≠0-> ∀x∈S,R i x->R j x->r i j):
 0<=(∑x∈S,(u x)^2)+2*(∑i∈m,c i*a i)+kO r c m:=by
 classical
 induction m using Finset.strongInductionOn generalizing S with
 | _ m ih =>
 by_cases h:∃i∈m,a i≠0
 ·obtain⟨i,n,ai⟩:=h
  obtain⟨ii,x,hx,ix,eq,w⟩:=b i n ai
  have C:m.filter (fun j=>¬r i j) ⊂ m:=
   ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f n)).2 ii⟩
  have d:=ih _ C (S.erase x) (cqk r E D i m t) (by
   intro j o q
   obtain⟨hz,o⟩:=Finset.mem_filter.mp o
   obtain⟨jj,y,B,jy,ey,z⟩:=b j hz q
   exact⟨jj,y,Finset.mem_erase.mpr ⟨fun g=>o (e i n j hz ai q x hx ix (g ▸ jy)),B⟩,jy,ey,z⟩)
    (fun j o k H q G y B=>e j (C.1 o) k (C.1 H) q G y (Finset.mem_of_mem_erase B))
  have v:(∑j∈m.filter (r i),c j*a j)=row r c i*a i:=by
   have p:m.filter (r i)=Finset.univ.filter (r i):=by
    ext j;simp only[Finset.mem_filter,Finset.mem_univ,true_and]
    exact⟨fun l=>l.2,fun l=>⟨t i n j l,l⟩⟩
   rw[p,row,<-Finset.sum_filter,Finset.sum_mul]
   exact Finset.sum_congr rfl fun j o=>by rw[w _ (Finset.mem_filter.mp o).2]
  rw[cVj r c D E m t i n,<-Finset.sum_filter_add_sum_filter_not m (r i) (fun j=>c j*a j),v,
   <-Finset.add_sum_erase S _ hx,eq]
  linarith only[d,sq_nonneg (row r c i+a i)]
 push Not at h
 rw[Finset.sum_eq_zero (s:=m) (f:=fun i=>c i*a i) (fun i n=>by rw[h i n,mul_zero])]
 exact add_nonneg (by positivity) (bdZ r c D E m t)
end
namespace a2E
variable {g:Nx L}{B:ℕ}(p:g.ah4 B)
section
def aXG(w j:ℕ)(s:g.IS B):ℕ:=2*s.m j+(if j=0/\s.P.eval 0=0 then w else 0)
def MS(w:ℕ)(p:g.ah4 B):ℕ:=∑j∈Finset.range B,∑s∈p.S j,(aXG w j s)^2
lemma abl{w j:ℕ}{s t:g.IS B}(e:s.key j=t.key j):aXG w j s=aXG w j t:=by
 rw[aXG,aXG,s.biz t e]
 by_cases z:j=0
 ·subst j
  simp only[Nx.IS.key0,List.cons.injEq,and_true] at e
  rw[e]
 simp[z]
lemma iOl{w:ℕ}(b:∀s:g.IS B,s.P.eval 0=0->w≠0->0<s.m 0){j:ℕ}(s:g.IS B)
 (u:aXG w j s≠0):0<s.m j:=by
 unfold aXG at u
 split at u
 ·obtain⟨rfl,z⟩:=‹j=0/\s.P.eval 0=0›
  by_cases a:w=0
  ·omega
  exact b _ z a
 omega
lemma won{w:ℕ}(d:∀s:g.IS B,s.P.eval 0=0->w≠0->0<s.m 0)(s:g.IS B):
 (∑j∈Finset.range B,aXG w j s)=2*s.r+(if s.P.eval 0=0 then w else 0):=by
 have b (n:ℕ):(∑j∈Finset.range n,s.m j)=s.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,s.step]
 simp only[aXG,Finset.sum_add_distrib,<-Finset.mul_sum,b,s.full]
 by_cases c:0<B
 ·simp[ite_and,Finset.sum_ite_eq',c]
 have z:=s.rc
 have u:=s.leR (0+1)
 have e:=s.step 0
 rw[s.zero] at e
 have q:=d s
 have a:Finset.range B=∅:=by rw[show B=0 by omega];rfl
 rw[a,Finset.sum_empty]
 split
 ·rename_i h
  specialize q h
  by_cases a:w=0
  ·omega
  have:=q a;omega
 omega
include p in
lemma aqQ[Fintype I](s:I->g.IS B)(P Q:I->L[X])(M k:I->ℕ)(w:ℕ)
 (u:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
 (v:∀s:g.IS B,s.P.eval 0=0->w≠0->0<s.m 0)
 (d:∀i l j,j<B->((s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l))
 (o:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then w else 0))(cap:∀i,k i<=M i):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) (MS w p):=by
 intro c
 let b:=B+∑i,M i
 have C (i:I):M i<=b:=Nat.le_add_left_of_le (Finset.single_le_sum
   (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 rw[eC3 P Q M c b C]
 have h (j:ℕ)(hj:j∈Finset.range B):0<=
    (∑t∈p.S j,(aXG w j t:ℝ)^2)+2*(∑i,c i*(aXG w j (s i):ℝ))+kO (TG P Q M j) c Finset.univ:=by
  have e:=Finset.mem_range.mp hj
  have akD (i:I)(z:(aXG w j (s i):ℝ)≠0):0<(s i).m j/\j<M i:=by
   have q:=iOl v (s i) (j:=j) (by exact_mod_cast z)
   have f:=(bhM.akD (s i) _ q).trans ((s i).leR _)
   have h:=cap i
   rw[o] at h
   exact⟨q,by omega⟩
  refine fxP (p.S j) (TG P Q M j) (swap P Q M j) (merge P Q M j u) c
    (fun i=>(aXG w j (s i):ℝ)) (fun t=>(aXG w j t:ℝ)) _ (fun _ _ _ _=>Finset.mem_univ _)
    (fun i t=>(s i).key j=t.key j) ?_ ?_
  ·intro i _ z
   obtain⟨q,m⟩:=akD i z
   obtain⟨t,ht,n⟩:=(p.row j).cover _ q
   refine⟨⟨m,m,(d i i j e).mp rfl⟩,t,ht,n.symm,by rw[abl n],?_⟩
   intro l E
   rw[abl ((d i l j e).mpr E.2.2)]
  intro i _ l _ x A t _ n D
  exact⟨(akD i x).2,(akD l A).2,(d i l j e).mp (n.trans D.symm)⟩
 have a:=Finset.sum_nonneg h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_comm (s:=Finset.range B)
    (f:=fun j i=>c i*(aXG w j (s i):ℝ))] at a
 have G (i:I):(∑j∈Finset.range B,c i*(aXG w j (s i):ℝ))=c i*(k i:ℝ):=by
  rw[<-Finset.mul_sum,o,<-won v,Nat.cast_sum]
 simp_rw[G] at a
 unfold MS
 push_cast
 refine a.trans (add_le_add_right ?_ _)
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right B _))
  (fun j _ _=>bdZ (TG P Q M j) c (swap P Q M j) (merge P Q M j u) _ (fun _ _ _ _=>Finset.mem_univ _))
end
section
def bjQ(FU:Bool)(n:ℕ):ℕ:=if FU=false\/n=0 then 0 else if n<=2 then 2 else if n=5 then 6 else 4
def ail(FU:Bool)(n:ℕ):ℕ:=if FU=false\/n=0 then 0 else if n<=2 then 12 else if n=3 then 56 else if n=4 then 74 else if n=5 then 156 else 16+16*n
def core(p:g.ah4 B):ℕ:=∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2
variable {FU off:Bool}{n:ℕ}(u:asa.inputs g FU n off)
include u in
lemma may(s:g.IS B)(z:s.P.eval 0=0)(b:bjQ FU n≠0):0<s.m 0:=by
 have a:FU=true/\n≠0:=by cases FU<;>simp[bjQ] at b ⊢<;>split_ifs at b<;>simp_all
 rw[(u.2.2.2 a.1).1.first s z]
 exact Nat.pos_of_ne_zero a.2
lemma i5X(w:ℕ):MS w p=4*core p+
  ∑s∈p.S 0,if s.P.eval 0=0 then 4*s.m 0*w+w^2 else 0:=by
 have b (s:g.IS B)(j:ℕ):(aXG w j s)^2=4*(s.m j)^2+
      (if j=0 then if s.P.eval 0=0 then 4*s.m 0*w+w^2 else 0 else 0):=by
  unfold aXG
  split_ifs<;>simp_all<;>ring
 simp only[MS,core,b,Finset.sum_add_distrib,<-Finset.mul_sum]
 by_cases f:0<B
 ·congr 1
  rw[Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr f)]
  ·simp
  intro j _ e;simp[e]
 have d:p.S 0=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro s c
  have a:=(bhM.akD s 0 ((p.row 0).pos _ c)).trans ((s.leR _).trans s.rc)
  omega
 have h:Finset.range B=∅:=by rw[show B=0 by omega];rfl
 simp[d,h]
open Nx.ah4
variable {m:Measure L}(F:agj g m)
include F in
lemma basic[Infinite L]:core p<=(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 apply(Nat.mul_le_mul_left_iff (show 0<5 by decide)).mp
 apply le_trans _ (p.ehS F)
 rw[core,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro j _
 exact Nat.mul_le_mul_right _ (by unfold alA;split<;>decide)
include F u in
lemma reduced[Infinite L](s:g.IS B)(o:s∈p.S 0)(a:s.P.eval 0=0)
 (r:FU=true)(q:n=3):
 core p+2<=(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 subst n FU
 have A:aj1 true s.P=true:=by simp[aj1,a]
 have k:=cQa u s A (bhz u s A)
 have d:=(u.2.2.2 rfl).1
 have z:=p.hHL F s k o a d.pf d.ph
 have l:1<B:=by have:=k.bds.1;have:=s.rc;omega
 have v:(∑t∈p.uwh s,(t.m 1)^2)<=∑t∈p.S 1,(t.m 1)^2:=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
 have b:5*core p+(∑t∈p.S 1,(t.m 1)^2) <=
   ∑j∈Finset.range B,alA 1 j*(∑t∈p.S j,(t.m j)^2):=by
  rw[core,Finset.mul_sum]
  let c:=fun j=>∑t∈p.S j,(t.m j)^2
  have e:(∑j∈Finset.range B,if j=1 then c j else 0)=c 1:=by simp[l]
  change (∑j∈Finset.range B,5*c j)+c 1<=_
  rw[<-e,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change 5*c j+_<=_*c j
  unfold alA
  split_ifs<;>omega
 omega
include F u in
lemma cost[Infinite L](d:¬(FU=true/\n=2))(c:¬(FU=true/\n=4)):MS (bjQ FU n) p<=
     4*(resultant g.f g.h 5 4).rootMultiplicity 0+ail FU n:=by
 have b:=basic p F
 rw[i5X]
 by_cases a:∃s∈p.S 0,s.P.eval 0=0
 ·obtain⟨s,hs,h⟩:=a
  rw[Finset.sum_eq_single_of_mem s hs,if_pos h]
  ·cases FU
   ·simp[bjQ,ail];omega
   rw[(u.2.2.2 rfl).1.first s h]
   have m:n≠4:=fun e=>c ⟨rfl,e⟩
   have l:n≠2:=fun e=>d ⟨rfl,e⟩
   by_cases e:n=3
   ·have:=reduced p u F s hs h rfl e
    rw[e];norm_num[ail,bjQ];omega
   simp only[ail,bjQ,Bool.true_eq_false,false_or]
   split_ifs<;>omega
  intro t j k
  apply if_neg
  intro z
  exact k ((p.row 0).inj j hs (by simp only[t.key0,s.key0,z,h]))
 push Not at a
 rw[Finset.sum_eq_zero (fun t j=>if_neg (a _ j))]
 omega
end
section
open Nx.ah4
variable {off:Bool}(w:aw0 g B true 2 off)
def aZi(j:ℕ)(s:g.IS B):ℕ:=
 2*s.m j+(if j<=1/\s.P.eval 0=0 then 1 else 0)
def cPz:ℕ:=∑j∈Finset.range B,∑s∈w.all j,(aZi j s)^2
lemma fNX{j:ℕ}{s t:g.IS B}(e:s.key j=t.key j):
 aZi j s=aZi j t:=by
 rw[aZi,aZi,s.biz t e,aw0.ccN e]
include w in
lemma iFE(s:g.IS B):
 (∑j∈Finset.range B,aZi j s)=2*s.r+(if s.P.eval 0=0 then 2 else 0):=by
 have b (n:ℕ):(∑j∈Finset.range n,s.m j)=s.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,s.step]
 simp only[aZi,Finset.sum_add_distrib,<-Finset.mul_sum,b,s.full]
 by_cases a:s.P.eval 0=0
 ·have step:2<=B:=by
   have:=(w.u.2.2.2 rfl).1.first s a
   have:=s.step 0
   have:=s.leR (0+1)
   have:=s.rc
   omega
  have h (j:ℕ):(if j<=1/\s.P.eval 0=0 then 1 else 0:ℕ)=
    (if j=0 then 1 else 0)+(if j=1 then 1 else 0):=by simp only[a,and_true];split_ifs<;>omega
  simp_rw[h,Finset.sum_add_distrib]
  simp[Finset.sum_ite_eq',a,show 0<B by omega,show 1<B by omega]
 simp[a]
lemma ioj(j:ℕ):
 (∑s∈w.all j,(aZi j s)^2) =
 4*(∑s∈w.p.S j,(s.m j)^2)+
   ∑s∈w.apI j,if j<=1 then 4*s.m j+1 else 0:=by
 have r (s:g.IS B):(aZi j s)^2 =
   4*(s.m j)^2+(if aj1 true s.P=true then (if j<=1 then 4*s.m j+1 else 0) else 0):=by
  simp only[aZi,aj1,Bool.true_and,decide_eq_true_eq]
  by_cases h:j<=1<;>by_cases k:s.P.eval 0=0<;>simp[h,k]<;>ring
 simp only[aw0.apI,Finset.sum_filter,r,Finset.sum_add_distrib,<-Finset.mul_sum]
 have e:(∑s∈w.all j,(s.m j)^2)=∑s∈w.p.S j,(s.m j)^2:=by
  rw[aw0.all,Finset.sum_union (w.ckf j),Finset.sum_eq_zero
   (s:=w.added j) (f:=fun s=>(s.m j)^2) (fun s h=>by rw[(w.zero j s h).1];decide),add_zero]
 rw[e]
def cPL:ℕ:=if 1<B/\0<(∑s∈w.p.S 1,(s.m 1)^2) then (if ∃u∈w.apI 1,2<=u.m 1 then 2 else 1) else 0
lemma ido(j:ℕ)(q:j∈Finset.range B):
 (∑s∈w.apI j,if j<=1 then 4*s.m j+1 else 0)<=
    (if j=0 then 9 else 0)+(if j=1 then 3+4*cPL w else 0):=by
 have z:∀s∈w.apI j,s.P.eval 0=0:=by
  intro s b
  simpa [aj1] using (Finset.mem_filter.mp b).2
 have d:Set.InjOn (fun s:g.IS B=>s.key j) ↑(w.apI j):=by
  intro s b t e
  exact w.unique _ (Finset.mem_filter.mp b).1 (Finset.mem_filter.mp e).1
 rcases lt_trichotomy j 1 with k|rfl|k
 ·obtain rfl:j=0:=by omega
  by_cases o:(w.apI 0).Nonempty
  ·obtain⟨s,b⟩:=o
   rw[Finset.sum_eq_single_of_mem s b]
   ·rw[(w.u.2.2.2 rfl).1.first s (z _ b)]
    norm_num
   intro t e h
   exact(h (d e b (by simp[Nx.IS.key0,z _ b,z _ e]))).elim
  simp[Finset.not_nonempty_iff_eq_empty.mp o]
 ·have c:=Nx.hSI (w.u.2.2.2 rfl).1 (w.apI 1) z d
  simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at c
  simp only[le_refl,ite_true,one_ne_zero,ite_false,zero_add,Finset.sum_add_distrib,
   <-Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one]
  by_cases s:(w.apI 1).Nonempty
  ·have card:=Finset.card_pos.mpr s
   by_cases a:∃u∈w.apI 1,0<u.m 1
   ·obtain⟨u,l,pos⟩:=a
    have r:u∈w.p.S 1:=(Finset.mem_union.mp (Finset.mem_filter.mp l).1).resolve_right
     (fun h=>pos.ne' (w.zero 1 u h).1)
    have A:0<(∑s∈w.p.S 1,(s.m 1)^2):=
     (pow_pos pos 2).trans_le (Finset.single_le_sum (f:=fun s:g.IS B=>(s.m 1)^2)
       (fun _ _=>Nat.zero_le _) r)
    rw[cPL,if_pos ⟨Finset.mem_range.mp q,A⟩]
    split
    ·omega
    next small =>
     push Not at small
     have n:(∑v∈w.apI 1,v.m 1)<=(w.apI 1).card:=by
      simpa using Finset.sum_le_sum (s:=w.apI 1) (f:=fun v=>v.m 1) (g:=fun _=>1)
       (fun v x=>show v.m 1<=1 by have:=small v x;omega)
     omega
   push Not at a
   have C:(∑s∈w.apI 1,s.m 1)=0:=Finset.sum_eq_zero fun u l=>by have:=a u l;omega
   omega
  simp[Finset.not_nonempty_iff_eq_empty.mp s]
 simp[not_le.mpr k]
lemma iyW[Infinite L]{m:Measure L}(F:agj g m):
 cPz w<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+12:=by
 let R:=(resultant g.f g.h 5 4).rootMultiplicity 0
 let a (j:ℕ):=∑s∈w.p.S j,(s.m j)^2
 have o:(∑j∈Finset.range B,if j=1 then a j else 0)=(if 1<B then a 1 else 0):=by
  simp[Finset.sum_ite_eq']
 have c:5*core w.p+(if 1<B then a 1 else 0)<=
   ∑j∈Finset.range B,alA 1 j*∑u∈w.p.S j,(u.m j)^2:=by
  rw[core,Finset.mul_sum,<-o,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change 5*a j+_<=_*a j
  unfold alA
  split_ifs<;>omega
 have b:=c.trans (w.p.ehS F)
 have k:core w.p+cPL w<=R:=by
  change 5*core w.p+(if 1<B then a 1 else 0)<=5*R at b
  unfold cPL
  change core w.p+(if 1<B/\0<a 1 then (if ∃u∈w.apI 1,2<=u.m 1 then 2 else 1) else 0)<=R
  split
  next test =>
   split
   next EV =>
    obtain⟨s,hs,sl⟩:=EV
    have l:s∈w.p.S 1:=(Finset.mem_union.mp (Finset.mem_filter.mp hs).1).resolve_right
     (fun h=>by have:=(w.zero 1 s h).1;omega)
    have d:s.P.eval 0=0:=by simpa[aj1] using (Finset.mem_filter.mp hs).2
    have e:s.m 0=2:=(w.u.2.2.2 rfl).1.first s d
    have q:s∈w.p.bBw:=Finset.mem_biUnion.mpr ⟨1,Finset.mem_range.mpr test.1,l⟩
    have n:=w.p.umi F s e sl q (by omega)
    have r:4<=a 1:=by
     have v:=Finset.single_le_sum (f:=fun u:g.IS B=>(u.m 1)^2) (fun _ _=>Nat.zero_le _) l
     exact le_trans (show 4<=(s.m 1)^2 by simpa using Nat.pow_le_pow_left sl 2) v
    change 6+_<=5*R at n
    simp only[if_pos test.1] at c
    omega
   rw[if_pos test.1] at b
   omega
  split at b<;>omega
 have u:=Finset.sum_le_sum (ido w)
 rw[Finset.sum_add_distrib] at u
 simp only[Finset.sum_ite_eq',Finset.mem_range] at u
 unfold cPz
 simp only[ioj,Finset.sum_add_distrib,<-Finset.mul_sum]
 unfold core at k
 change _<=4*R+12
 unfold cPL at *
 split_ifs at *<;>omega
lemma ioi[Fintype I](s:I->g.IS B)(P Q:I->L[X])(M k:I->ℕ)
 (C:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
 (q:∀i l j,j<B->((s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l))
 (A:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then 2 else 0))(cap:∀i,k i<=M i)
 (v:w.cover (Finset.univ.image s)):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) (cPz w):=by
 intro c
 let b:=B+∑i,M i
 have G (i:I):M i<=b:=Nat.le_add_left_of_le (Finset.single_le_sum
   (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 rw[eC3 P Q M c b G]
 have h (j:ℕ)(hj:j∈Finset.range B):0<=
    (∑t∈w.all j,(aZi j t:ℝ)^2)+2*(∑i,c i*(aZi j (s i):ℝ))+kO (TG P Q M j) c Finset.univ:=by
  have e:=Finset.mem_range.mp hj
  have akD (i:I)(z:(aZi j (s i):ℝ)≠0):
      (∃t∈w.all j,t.key j=(s i).key j)/\j<M i:=by
   have h:=cap i
   rw[A] at h
   by_cases o:0<(s i).m j
   ·obtain⟨t,ht,n⟩:=(w.p.row j).cover _ o
    have f:=(bhM.akD (s i) _ o).trans ((s i).leR _)
    exact⟨⟨t,Finset.mem_union_left _ ht,n⟩,by omega⟩
   have a:aZi j (s i)≠0:=by exact_mod_cast z
   unfold aZi at a
   split at a
   case isFalse=>omega
   rename_i x
   have first:=(w.u.2.2.2 rfl).1.first (s i) x.2
   have key:aj1 true (s i).P=true:=by simp[aj1,x.2]
   have N:j=1:=by by_contra R;rw[show j=0 by omega] at o;omega
   obtain⟨t,ht,n⟩:=v (s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
     j (by omega) key (.inr ⟨N,.inr rfl⟩)
   rw[if_pos x.2] at h
   exact⟨⟨t,Finset.mem_union_right _ ht,n⟩,by omega⟩
  refine fxP (w.all j) (TG P Q M j) (swap P Q M j) (merge P Q M j C) c
    (fun i=>(aZi j (s i):ℝ)) (fun t=>(aZi j t:ℝ)) _ (fun _ _ _ _=>Finset.mem_univ _)
    (fun i t=>(s i).key j=t.key j) ?_ ?_
  ·intro i _ z
   obtain⟨⟨t,ht,n⟩,m⟩:=akD i z
   refine⟨⟨m,m,(q i i j e).mp rfl⟩,t,ht,n.symm,by rw[fNX n],?_⟩
   intro l J
   rw[fNX ((q i l j e).mpr J.2.2)]
  intro i _ l _ D E t _ n H
  exact⟨(akD i D).2,(akD l E).2,(q i l j e).mp (n.trans H.symm)⟩
 have d:=Finset.sum_nonneg h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_comm (s:=Finset.range B)
    (f:=fun j i=>c i*(aZi j (s i):ℝ))] at d
 have O (i:I):(∑j∈Finset.range B,c i*(aZi j (s i):ℝ))=c i*(k i:ℝ):=by
  rw[<-Finset.mul_sum,A,<-iFE w,Nat.cast_sum]
 simp_rw[O] at d
 unfold cPz
 push_cast
 refine d.trans (add_le_add_right ?_ _)
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right B _))
  (fun j _ _=>bdZ (TG P Q M j) c (swap P Q M j) (merge P Q M j C) _ (fun _ _ _ _=>Finset.mem_univ _))
end
section
open Nx.ah4
variable {off:Bool}(w:aw0 g B true 4 off)
def aZp(j:ℕ)(s:g.IS B):ℕ:=
 2*s.m j+(if j<=1/\s.P.eval 0=0 then (if j=0 then 3 else 1) else 0)
def cQN:ℕ:=∑j∈Finset.range B,∑s∈w.all j,(aZp j s)^2
lemma fTK{j:ℕ}{s t:g.IS B}(e:s.key j=t.key j):
 aZp j s=aZp j t:=by
 rw[aZp,aZp,s.biz t e,aw0.ccN e]
include w in
lemma iX4(s:g.IS B):
 (∑j∈Finset.range B,aZp j s)=2*s.r+(if s.P.eval 0=0 then 4 else 0):=by
 have b (n:ℕ):(∑j∈Finset.range n,s.m j)=s.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,s.step]
 simp only[aZp,Finset.sum_add_distrib,<-Finset.mul_sum,b,s.full]
 by_cases a:s.P.eval 0=0
 ·have step:2<=B:=by
   have:=(w.u.2.2.2 rfl).1.first s a
   have:=s.step 0
   have:=s.leR (0+1)
   have:=s.rc
   omega
  have h (j:ℕ):(if j<=1/\s.P.eval 0=0 then (if j=0 then 3 else 1) else 0:ℕ)=
    (if j=0 then 3 else 0)+(if j=1 then 1 else 0):=by simp only[a,and_true];split_ifs<;>omega
  simp_rw[h,Finset.sum_add_distrib]
  simp[Finset.sum_ite_eq',a,show 0<B by omega,show 1<B by omega]
 simp[a]
lemma iAM(j:ℕ):
 (∑s∈w.all j,(aZp j s)^2) =
 4*(∑s∈w.p.S j,(s.m j)^2)+
   ∑s∈w.apI j,if j<=1 then (if j=0 then 12*s.m j+9 else 4*s.m j+1) else 0:=by
 have r (s:g.IS B):(aZp j s)^2 =
   4*(s.m j)^2+(if aj1 true s.P=true then (if j<=1 then (if j=0 then 12*s.m j+9 else 4*s.m j+1) else 0) else 0):=by
  simp only[aZp,aj1,Bool.true_and,decide_eq_true_eq]
  by_cases e:j=0<;>by_cases h:j<=1<;>by_cases k:s.P.eval 0=0<;>simp[e,h,k]<;>ring
 simp only[aw0.apI,Finset.sum_filter,r,Finset.sum_add_distrib,<-Finset.mul_sum]
 have e:(∑s∈w.all j,(s.m j)^2)=∑s∈w.p.S j,(s.m j)^2:=by
  rw[aw0.all,Finset.sum_union (w.ckf j),Finset.sum_eq_zero
   (s:=w.added j) (f:=fun s=>(s.m j)^2) (fun s h=>by rw[(w.zero j s h).1];decide),add_zero]
 rw[e]
lemma imu(j:ℕ)(l:j∈Finset.range B):
 (∑s∈w.apI j,if j<=1 then (if j=0 then 12*s.m j+9 else 4*s.m j+1) else 0)<=
    (if j=0 then 57 else 0)+(if j=1 then 17 else 0):=by
 have z:∀s∈w.apI j,s.P.eval 0=0:=by
  intro s b
  simpa [aj1] using (Finset.mem_filter.mp b).2
 have c:Set.InjOn (fun s:g.IS B=>s.key j) ↑(w.apI j):=by
  intro s b t d
  exact w.unique _ (Finset.mem_filter.mp b).1 (Finset.mem_filter.mp d).1
 rcases lt_trichotomy j 1 with k|rfl|k
 ·obtain rfl:j=0:=by omega
  by_cases f:(w.apI 0).Nonempty
  ·obtain⟨s,b⟩:=f
   rw[Finset.sum_eq_single_of_mem s b]
   ·rw[(w.u.2.2.2 rfl).1.first s (z _ b)]
    norm_num
   intro t d h
   exact(h (c d b (by simp[Nx.IS.key0,z _ b,z _ d]))).elim
  simp[Finset.not_nonempty_iff_eq_empty.mp f]
 ·have a:=Nx.hWx (w.u.2.2.2 rfl).1 (w.apI 1) z c
  simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at a
  simp only[le_refl,ite_true,one_ne_zero,ite_false,zero_add,Finset.sum_add_distrib,
   <-Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one]
  by_cases s:(w.apI 1).Nonempty
  ·have e:=Finset.card_pos.mpr s
   split at a<;>omega
  simp[Finset.not_nonempty_iff_eq_empty.mp s]
 simp[not_le.mpr k]
lemma iOp[Infinite L]{m:Measure L}(F:agj g m):
 cQN w<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+74:=by
 have k:=basic w.p F
 have u:=Finset.sum_le_sum (imu w)
 rw[Finset.sum_add_distrib] at u
 simp only[Finset.sum_ite_eq',Finset.mem_range] at u
 unfold cQN
 simp only[iAM,Finset.sum_add_distrib,<-Finset.mul_sum]
 unfold core at k
 split_ifs at u<;>omega
lemma iAL[Fintype I](s:I->g.IS B)(P Q:I->L[X])(M k:I->ℕ)
 (C:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
 (q:∀i l j,j<B->((s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l))
 (A:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then 4 else 0))(cap:∀i,k i<=M i)
 (v:w.cover (Finset.univ.image s)):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) (cQN w):=by
 intro c
 let b:=B+∑i,M i
 have G (i:I):M i<=b:=Nat.le_add_left_of_le (Finset.single_le_sum
   (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 rw[eC3 P Q M c b G]
 have h (j:ℕ)(hj:j∈Finset.range B):0<=
    (∑t∈w.all j,(aZp j t:ℝ)^2)+2*(∑i,c i*(aZp j (s i):ℝ))+kO (TG P Q M j) c Finset.univ:=by
  have e:=Finset.mem_range.mp hj
  have akD (i:I)(z:(aZp j (s i):ℝ)≠0):
      (∃t∈w.all j,t.key j=(s i).key j)/\j<M i:=by
   have h:=cap i
   rw[A] at h
   by_cases o:0<(s i).m j
   ·obtain⟨t,ht,n⟩:=(w.p.row j).cover _ o
    have f:=(bhM.akD (s i) _ o).trans ((s i).leR _)
    exact⟨⟨t,Finset.mem_union_left _ ht,n⟩,by omega⟩
   have a:aZp j (s i)≠0:=by exact_mod_cast z
   unfold aZp at a
   split at a
   case isFalse=>omega
   rename_i x
   have first:=(w.u.2.2.2 rfl).1.first (s i) x.2
   have key:aj1 true (s i).P=true:=by simp[aj1,x.2]
   have N:j=1:=by by_contra R;rw[show j=0 by omega] at o;omega
   obtain⟨t,ht,n⟩:=v (s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
     j (by omega) key (.inr ⟨N,.inl rfl⟩)
   rw[if_pos x.2] at h
   exact⟨⟨t,Finset.mem_union_right _ ht,n⟩,by omega⟩
  refine fxP (w.all j) (TG P Q M j) (swap P Q M j) (merge P Q M j C) c
    (fun i=>(aZp j (s i):ℝ)) (fun t=>(aZp j t:ℝ)) _ (fun _ _ _ _=>Finset.mem_univ _)
    (fun i t=>(s i).key j=t.key j) ?_ ?_
  ·intro i _ z
   obtain⟨⟨t,ht,n⟩,m⟩:=akD i z
   refine⟨⟨m,m,(q i i j e).mp rfl⟩,t,ht,n.symm,by rw[fTK n],?_⟩
   intro l J
   rw[fTK ((q i l j e).mpr J.2.2)]
  intro i _ l _ D E t _ n H
  exact⟨(akD i D).2,(akD l E).2,(q i l j e).mp (n.trans H.symm)⟩
 have d:=Finset.sum_nonneg h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_comm (s:=Finset.range B)
    (f:=fun j i=>c i*(aZp j (s i):ℝ))] at d
 have O (i:I):(∑j∈Finset.range B,c i*(aZp j (s i):ℝ))=c i*(k i:ℝ):=by
  rw[<-Finset.mul_sum,A,<-iX4 w,Nat.cast_sum]
 simp_rw[O] at d
 unfold cQN
 push_cast
 refine d.trans (add_le_add_right ?_ _)
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right B _))
  (fun j _ _=>bdZ (TG P Q M j) c (swap P Q M j) (merge P Q M j C) _ (fun _ _ _ _=>Finset.mem_univ _))
end
end a2E
namespace a2E
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {g:Nx L}{B:ℕ}
lemma compat(s:I->g.IS B)(P Q:I->L[X])(y:I->Fr)(z:L[X])
 (f:∀i,(Q i).eval 0≠0)(d:∀i,φ (Q i)*y i=φ (P i))
 (c:∀i,high (8*B+100) (y i-φ (z+(s i).P)))
 (i l:I)(j:ℕ)(m:j<B):
 (s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l:=by
 have a:=((c i).sub (c l)).down (show j+1<=8*B+100 by omega)
 have u:high (j+1) ((y i-y l)-φ ((s i).P-(s l).P)):=by
  convert a using 1
  simp only[map_add,map_sub]
  ring
 have k:φ (P i*Q l-Q i*P l)=φ (Q i*Q l)*(y i-y l):=by
  rw[map_sub,map_mul,map_mul,map_mul,<-d,<-d];ring
 rw[(s i).aNN,<-CharTwo.sub_eq_add]
 constructor
 ·intro e
  have h:=u.add (aTm e)
  rw[sub_add_cancel] at h
  apply a1F
  rw[k]
  exact((high.basic _).mul h).down (by omega)
 intro e
 have b:high (j+1) (y i-y l):=by
  apply aGk (Q:=Q i*Q l) (by rw[eval_mul];exact mul_ne_zero (f _) (f _))
  rw[<-k];exact aTm e
 have t:=b.sub u
 rw[sub_sub_cancel] at t
 exact a1F t
lemma span[Fintype I] [Infinite L]{FU t:Bool}{n:ℕ}
 (u:asa.inputs g FU n t)(s:I->g.IS B)(P Q:I->L[X])(y:I->Fr)(z:L[X])
 (j:∀i,(Q i).eval 0≠0)(e:∀i,φ (Q i)*y i=φ (P i))
 (d:∀i,high (8*B+100) (y i-φ (z+(s i).P)))
 (M k:I->ℕ)(q:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then bjQ FU n else 0))
 (cap:∀i,k i<=M i)(b:ℝ)
 (top:4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+ail FU n<=b):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) b:=by
 have⟨an,hp,rn,_⟩:=u
 obtain⟨m,mz⟩:=uqR L
 obtain⟨F⟩:=dhJ g m mz an rn
 let p:=g.cBE B hp
 by_cases o:FU=true/\n=2
 ·obtain⟨rfl,rfl⟩:=o
  obtain⟨w,_,cov⟩:=aw0.eyY p u (Finset.univ.image s)
  have l:(cPz w:ℝ)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+12:=
   by exact_mod_cast iyW w F
  intro c
  refine le_trans (ioi w s P Q M k (fun i=>Or.inr (j i))
   (compat s P Q y z j e d) q cap cov c) ?_
  norm_num[ail] at top
  exact add_le_add_left (add_le_add_left (l.trans top) _) _
 by_cases a:FU=true/\n=4
 ·obtain⟨rfl,rfl⟩:=a
  obtain⟨w,_,cov⟩:=aw0.eyY p u (Finset.univ.image s)
  have l:(cQN w:ℝ)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+74:=
   by exact_mod_cast iOp w F
  intro c
  refine le_trans (iAL w s P Q M k (fun i=>Or.inr (j i))
   (compat s P Q y z j e d) q cap cov c) ?_
  norm_num[ail] at top
  exact add_le_add_left (add_le_add_left (l.trans top) _) _
 have l:(MS (bjQ FU n) p:ℝ)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+ail FU n:=
  by exact_mod_cast cost p u F o a
 intro c
 refine le_trans (aqQ p s P Q M k _ (fun i=>Or.inr (j i)) (may u)
  (compat s P Q y z j e d) q cap c) ?_
 exact add_le_add_left (add_le_add_left (l.trans top) _) _
end a2E
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end UnitBlendLink60
section UnitBlendStamp60
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])}(NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])}(N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
open Gy.Push
open Gy.Push.a2E
def uma(D:kA)(i:I):ℕ:=if D.k i=0 then 0 else if D.k i=1 then 2 else if D.k i=3 then 6 else 4
def u5u(D:kA)(i:I):ℕ:=if D.k i=0 then 0 else if D.k i=1 then 12 else
 if D.k i=3 then 156 else if utl D i then 74 else 56
def uvq(D:kA):L->ℕ:=Function.extend x (uma D) (fun _=>0)
def ur3(D:kA):L->ℕ:=Function.extend x (u5u D) (fun _=>0)
def u3w(D:kA):L->L:=Function.extend x (y D) (fun _=>0)
def aUr(v:L):K[X]→+*L[X]:=(Xd v).comp (mapRingHom ι)
lemma fwB(j:I)(m:ℕ)(u:K[X]):
  X^m∣aUr (x j) u↔(X-C (BinaryIRSProfile.domain j))^m∣u:=by
 change X^m∣taylor (ι (BinaryIRSProfile.domain j)) (u.map ι)↔_
 rw[uqU,<-Polynomial.map_dvd_map' ι (x:=(X-C (BinaryIRSProfile.domain j))^m)]
 simp only[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
lemma fzV(D:kA)(v:L):
 (h D).map (Xd v)=C (aUr v (D.gj 2))*X^4+C (aUr v (D.gj 1))*X^2+C (aUr v (D.gj 0)):=by
 rw[TK.h,ugW.h0]
 simp only[Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,aUr,
  RingHom.comp_apply]
lemma nvm(j:I)(a:Oi (sh D j) 5):X∣aUr (x j) (D.gj 2):=by
 let v:=x j
 let z:=y D j
 let c:=D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0
 have e:aUr v (C (D.y j))=C z:=by
  change taylor _ ((C (D.y j)).map ι)=_
  rw[map_C,taylor_C]
 have q:sh D j=C (aUr v (D.gj 2))*X^4+C (aUr v (D.gj 1))*X^2+C (aUr v c):=by
  rw[sh,fzT,fzV]
  simp only[add_comp,mul_comp,pow_comp,X_comp,C_comp]
  change C (aUr v (D.gj 2))*(C (C z)+X)^4+C (aUr v (D.gj 1))*(C (C z)+X)^2+C (aUr v (D.gj 0))=_
  unfold c
  rw[show (C (C z)+X:BiPoly L)^4=C (C z)^4+X^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq]
  simp only[_root_.map_add,_root_.map_mul,_root_.map_pow,e]
  ring
 have b:(sh D j).coeff 4=aUr v (D.gj 2):=by rw[q];simp[coeff_C_mul_X_pow,coeff_C]
 rw[<-pow_one (X:L[X]),<-b,X_pow_dvd_iff]
 intro i d
 exact a i 4 (by omega)
lemma gaj(j:I)(a:Oi (sh D j) 4):utl D j:=by
 let v:=x j
 let z:=y D j
 let c:=D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0
 have e:aUr v (C (D.y j))=C z:=by
  change taylor _ ((C (D.y j)).map ι)=_
  rw[map_C,taylor_C]
 have q:sh D j=C (aUr v (D.gj 2))*X^4+C (aUr v (D.gj 1))*X^2+C (aUr v c):=by
  rw[sh,fzT,fzV]
  simp only[add_comp,mul_comp,pow_comp,X_comp,C_comp]
  change C (aUr v (D.gj 2))*(C (C z)+X)^4+C (aUr v (D.gj 1))*(C (C z)+X)^2+C (aUr v (D.gj 0))=_
  unfold c
  rw[show (C (C z)+X:BiPoly L)^4=C (C z)^4+X^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq]
  simp only[_root_.map_add,_root_.map_mul,_root_.map_pow,e]
  ring
 have f:(sh D j).coeff 2=aUr v (D.gj 1):=by rw[q];simp[coeff_C_mul_X_pow,coeff_C]
 have d:(sh D j).coeff 0=aUr v c:=by rw[q];simp[coeff_C_mul_X_pow]
 constructor
 ·rw[<-fwB,<-f,X_pow_dvd_iff];intro i b;exact a i 2 (by omega)
 ·change (X-C (BinaryIRSProfile.domain j))^4∣c
  rw[<-fwB,<-d,X_pow_dvd_iff];intro i b;exact a i 0 (by omega)
lemma mGU(B:adH D)(S:pX D)(k:∀i,D.k i<=3)(v:L)
  (g:Nx L)(H:g.a≠0)(M:g.asD)(N:resultant g.f g.h 5 4≠0)
  (t:aNq g.f (tU v (u3w D v) (f D)))(r:aNq g.h (tU v (u3w D v) (h D))):
  ∃(FU:Bool)(n:ℕ)(o:Bool),asa.inputs g FU n o /\
     uvq D v=bjQ FU n/\ail FU n<=ur3 D v /\
     (uvq D v=0\/uvq D v=2\/uvq D v=4/\X∣aUr v (D.gj 1)\/uvq D v=6/\X∣aUr v (D.gj 2)/\X∣aUr v (D.gj 1)) /\
     (0<uvq D v->FU=true/\uvq D v<=n+1/\(uvq D v=5->5<=n)):=by
 by_cases e:∃i:I,x i=v
 ·obtain⟨i,rfl⟩:=e
  have u:u3w D (x i)=y D i:=aer.extend_apply _ _ _
  rw[u] at t r
  rw[show uvq D (x i)=uma D i from aer.extend_apply _ _ _,
      show ur3 D (x i)=u5u D i from aer.extend_apply _ _ _]
  obtain⟨n,a,b,c,l,w⟩:=fTx B S i (k i) g t r
  refine⟨true,n,decide (i∈off S),⟨H,M,N,fun _=>⟨a,b,c⟩⟩,?_⟩
  have top:=a.top
  by_cases P:D.k i<=1
  ·obtain⟨m,s,p,q,d⟩:=B.low i P
   have W:n=m:=by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    ·exact a.ex.elim (fun e=>e ((t.ord (by omega:n+1<=8)).mpr fun i j C=>p i j (by omega)))
       (fun e=>e ((r.ord (by omega:n+1<=8)).mpr fun i j C=>q i j (by omega)))
    exact d.elim (fun e=>e ((t.ord (by omega:m+1<=8)).mp fun i j C=>a.pf i j (by omega)))
     (fun e=>e ((r.ord (by omega:m+1<=8)).mp fun i j C=>a.ph i j (by omega)))
   simp only[uma,u5u,bjQ,ail];split_ifs<;>simp_all<;>omega
  have F:=w (by omega)
  have J:X∣aUr (x i) (D.gj 1):=by
   rw[<-pow_one (X:L[X]),fwB]
   exact(pow_dvd_pow _ (by omega:1<=2*D.k i-3)).trans (ujA.ul2 (D:=D) i)
  by_cases A:D.k i=3
  ·obtain⟨ph,_,aWx⟩:=B.three i A
   have U:5<=n:=by
    by_contra! V
    have pf:=(t.ord (by decide:5<=8)).mpr (fUp ph aWx)
    have R:=(r.ord (by decide:5<=8)).mpr ph
    exact a.ex.elim (fun e=>e (fun j k O=>pf j k (by omega))) (fun e=>e (fun j k O=>R j k (by omega)))
   have G:n=5:=by omega
   have E:=nvm i ph
   simp[G,uma,u5u,A,ail,bjQ,J,E]
  have Q:n≠5:=by
   intro eq
   obtain⟨_,_,_,_,ex⟩:=B.two i (by have:=k i;omega)
   subst n
   exact ex.elim (fun h=>h ((t.ord (by decide:5<=8)).mp a.pf)) (fun h=>h ((r.ord (by decide:5<=8)).mp a.ph))
  have eq:uma D i=4:=by unfold uma;split_ifs<;>omega
  rw[eq]
  refine⟨by simp[bjQ,Q,show n≠0 by omega,show ¬n<=2 by omega],?_,.inr (.inr (.inl ⟨rfl,J⟩)),fun _=>⟨rfl,by omega,by omega⟩⟩
  have z:n>=4->utl D i:=by
   intro T
   exact gaj i ((r.ord (by decide:4<=8)).mp fun i j C=>a.ph i j (by omega))
  simp only[u5u,ail]
  split_ifs<;>first |omega| exact False.elim ((by assumption:¬utl D i) (z (by omega)))
 refine⟨false,0,false,⟨H,M,N,by intro h;contradiction⟩,?_⟩
 simp[uvq,ur3,Function.extend_apply' _ _ _ e,bjQ,ail]
