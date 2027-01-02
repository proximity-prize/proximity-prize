import ProximityPrize.SubmissionBinaryLower.FlexFanInputs68
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
namespace aiO
variable {g B:L[X][X]}{d e:ℕ}{P Q:I->L[X]}{a p k M:I->ℕ}{w V c:ℕ}
lemma fxc[Infinite L]{D b extra:ℕ}(v:aiO g B d e P Q a k M)(n:∀i,0< M i)
  (pm:∀i,p i<=M i)(o:KO g d P Q p w)
  (ks:∀i,k i=a i+(3*D+extra))
  {f:L[X][X]}(fd:f.natDegree<=5)(fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i+D)∣form f 5 (P i) (Q i))(cl:bzr P Q p b)
  (η:ℝ)(le:0<=6*η):
  ∃R T H U:ℝ,H<=w/\U<=1/\T<=(b:ℝ)+1/\H<=R/\U<=T/\3*R+3*(D:ℝ)*T<=15 /\0<=R /\
   ((KO f 5 P Q p 4\/(D=1/\KO g d P Q p 3))->H+D*U<=4) /\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2+6*η*H-(3*(D:ℝ)+extra)*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have A:0< R:=by unfold R;positivity
 have O (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have E:kernel P Q M =
   fun i j=>(aaY.aeH m).d (v.tag m n i) (v.tag m n j):=by
  ext i j;exact(v.depth m n i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(aaY.aeH m).d (v.tag m n i) (h.points R A j):=v.exacts m n h A O i
 obtain⟨F⟩:=b05 m (show f≠0 by intro z;apply fp;rw[z,Polynomial.map_zero]) fd
 have bf:(aaY.aeH m).bBx (v.tag m n) (fun i=>(a i:ℝ)+D) (F.points R A):=by
  intro u
  refine⟨F.points R A,?_,le_rfl⟩
  rw[<-F.ceL fd fp]
  intro i _
  have cap:(a i:ℝ)+D<=(M i:ℝ):=by
   have:=v.cap i
   rw[ks] at this
   exact_mod_cast (by omega:a i+D<=M i)
  apply F.lower (v.tag m n i) (a0H (v.qn i)) _ A cap (cap.trans (O i))
  have r0:=bzW m (pay i)
  rw[aGb] at r0
  push_cast at r0
  exact r0
 obtain⟨l,ln,lv,lu,lc⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m n) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R A) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.bhI m n h r A O) (v.bcF m n h A O)
 obtain⟨t,tn,tv,tu,tc⟩:=(aaY.aeH m).edv (v.tag m n) bf
 have pu (i:I):(p i:ℝ)<=1:=by
  rcases o with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split<;>norm_num
 have bd (s:I->ℝ)(sn:∀i,0<=s i):∑i,s i*p i<=∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i<=(w:ℝ):=by
  simpa using o.upper v m n h A (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i<=(1:ℝ):=by
  rcases o with q|⟨T,_,_,E⟩
  ·simp[q]
  let s:aaY m:=⟨⟨ι T,ι 1,af2.Bk m _,af2.Bk m _,
    Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  apply le_trans _ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm,E]
  apply mul_le_mul_of_nonneg_right _ (tn i)
  split
  case isFalse=>simpa using (aaY.aeH m).nn s (v.tag m n i)
  rename_i e
  have wa:(1:ℝ)<=(M i:ℝ):=by exact_mod_cast n i
  rw[Nat.cast_one]
  apply(aaY.spec _ _ _).mpr
  refine⟨le_rfl,wa,?_⟩
  change af2 m (ι T*ι (Q i)-ι 1*ι (P i)) 1
  rw[<-map_mul,<-map_mul,<-map_sub]
  have S:X^1∣T*Q i-1*P i:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
   exact sub_eq_zero.mpr e.symm
  simpa using bzW m S
 have N:=o.covered v.pq pm η
 rw[E] at N ⊢
 have wb:∑i,t i<=(b:ℝ)+1:=by
  have gr:=cl.gram v.pq n 0 (-1) t
  rw[E] at gr
  have vt (i:I):(∑j,(aaY.aeH m).d (v.tag m n i) (v.tag m n j)*t j)=1:=tv i
  simp only[vt,mul_one,zero_mul,zero_add,mul_neg,Finset.sum_neg_distrib,Nat.cast_one] at gr
  linarith only[gr]
 let G:ℝ:=(resultant g B d e).rootMultiplicity 0
 have J:(∑i,(3*(a i:ℝ)+3*D+0*p i)*l i)<=G-(extra:ℝ)*∑i,l i:=by
  rw[le_sub_iff_add_le,Finset.mul_sum,<-Finset.sum_add_distrib]
  apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have E:=(OT h r v.bd v.rn).2
  rw[Fintype.card_fin] at E ⊢
  unfold G
  linarith only[E]
 have W:(∑i,(3*(a i:ℝ)+3*D+0*p i)*t i)<=15:=by
  rw[Fintype.card_fin] at tc
  norm_num at tc
  convert mul_le_mul_of_nonneg_left tc (by norm_num:(0:ℝ)<=3) using 1
  ·rw[Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i _=>by ring)
  norm_num
 have a0:=hKp (D:=fun i j=>(aaY.aeH m).d (v.tag m n i) (v.tag m n j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=3*(D:ℝ)) (c:=0)
  (fun _ _=>aaY.sym _ _) lv tv J W le N
 refine⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,lh,th,wb,bd l ln,bd t tn,by simpa using a0.1,Finset.sum_nonneg (fun i _=>ln i),?_,?_⟩
 ·intro tt
  rcases tt with tf|⟨hd,tg⟩
  ·let y:=v.tag m n
   let w:I->ℝ:=fun i=>l i+D*t i
   have ww (i:I):0<=w i:=add_nonneg (ln i) (mul_nonneg (by positivity) (tn i))
   have K (i:I):a i+D<=M i:=by have:=v.cap i;rw[ks] at this;omega
   have wv (i:I):(aaY.aeH m).run y w (y i)=((a i+D:ℕ):ℝ):=by
    rw[Nat.cast_add,<-lv i,<-mul_one (D:ℝ),<-tv i]
    simp only[aXj.run,w,y,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>by ring)
   have C:=v.ei4 m n A O fd pay tf K ww wv
   simpa only[w,add_mul,Finset.sum_add_distrib,Nat.cast_ofNat,Finset.mul_sum,mul_assoc] using C
  have b3:∑i,l i*p i<=(3:ℝ):=by
   simpa using tg.upper v m n h A (u:=0) le_rfl ln (by rw[add_zero];exact lu)
  rw[hd,Nat.cast_one];linarith only[th,b3]
 intro z l0
 change _-G-_<=_
 linarith only[a0.2 z l0]
end aiO
variable {h H B f:L[X][X]}{e:ℕ}{P Q:I->L[X]}{a p:I->ℕ}{x:L}
variable [Infinite L] [Nonempty I]
lemma cLx{d w b D:ℕ}(hd:D<=d)(dp:0<d)(q:(D=1/\d=1/\w<=4)\/(D=d/\(d=2/\w=2\/2<=d/\(d=2->w≠2))))(v:Wall h B e P Q a)
  (J:h=C (X^d)*H)(pr:H.map (evalRingHom 0)≠0)
  (y:bAL h B e P Q a)(L:∀i,(Q i).eval 0≠0)
  (lo:13<=e)(he:e<=15)
  (E:KO H 4 P Q p w)(cl:bzr P Q p b)
  (fd:f.natDegree<=5)(fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (s:Prop)(test:d=1->¬s->KO f 5 P Q p 4\/KO H 4 P Q p 3)(z:d=3->KO f 5 P Q p 4):
  umF h B e P Q a p 0<=(if d=1/\s then (if e=14 then 182/5 else if e=13 then 24 else 37) else (if e=13 then 269/20 else if e=14 then (if d=1 then 468/25 else 387/20) else 27)*(d:ℝ))-
    (if 3<=d then (if e=13 then 51/4 else if e=14 then 16 else 27)/3*4 else if d=2/\w=2 then (if e=13 then 269/20 else if e=14 then 18 else 27) else 0):=by
 obtain⟨_,eq,rc⟩:=v.reduce J
 have K (i:I):0<ad6 a p 0 1 i:=by unfold ad6;omega
 have pm (i:I):p i<=ad6 a p 0 1 i:=by unfold ad6 aoi;omega
 have zf:=(cvB (p:=p) (c:=3*D+1) v J pr y L dp (by omega)).fxc (D:=D) (extra:=1)
  K pm E (fun _=>rfl) fd fp (fun i=>dvd_trans (pow_dvd_pow _ (show avW a d i+D<=a i by have:=eq i;omega)) (pay i))
  cl (ue3 e) (by unfold ue3;split_ifs<;>norm_num)
 obtain⟨R,T,A,U,hu,hz,_,ar,tu,hr,rn,sharp,paid⟩:=zf
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have F:(∑i,(a i:ℝ))=∑i,((avW a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at F
 unfold umF
 simp only[F,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
 have V:=div_mul_cancel₀ (UT e) n
 rw[mul_add,show 6*(UT e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*d)=6*UT e*d by rw[<-mul_assoc,mul_assoc 6 _ _,V]]
 have r (l0:ℝ):=paid (UT e/Fintype.card I) l0
 simp only[V] at r
 set M:ℝ:=6*(UT e/(Fintype.card I:ℝ))*(∑i,(avW a d i:ℝ))+6*(UT e/(Fintype.card I:ℝ))*ue3 e*(∑i,(p i:ℝ))-
   ((resultant H B 4 e).rootMultiplicity 0:ℝ)-3*(UT e/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel P Q (ad6 a p 0 1) i j)
 have t:6*(UT e/(Fintype.card I:ℝ))*(∑i,(avW a d i:ℝ))+6*UT e*(d:ℝ)+6*(UT e/(Fintype.card I:ℝ))*ue3 e*(∑i,(p i:ℝ))+
   29-3*(ue3 e+3)^2-(((resultant H B 4 e).rootMultiplicity 0:ℝ)+(d:ℝ)*(e:ℝ))-3*(UT e/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel P Q (ad6 a p 0 1) i j)=
   M+6*UT e*(d:ℝ)+29-3*(ue3 e+3)^2-(d:ℝ)*(e:ℝ):=by dsimp only[M];ring
 rw[t]
 have g:∀l0:ℝ,M<=3*(ue3 e)^2+6*ue3 e*A-(3*(D:ℝ)+1)*R+6*l0*(R-UT e+ue3 e*U)+3*l0^2*T:=r
 clear t r paid F V n K pm
 clear_value M
 rcases q with ⟨rfl,rfl,l⟩|⟨rfl,l⟩
 ·by_cases m:s
  case neg=>
   have N:=sharp ((test rfl m).imp_right (fun tg=>⟨rfl,tg⟩))
   norm_num at N
   rcases(show e=13\/e=14\/e=15 by omega) with rfl|rfl|rfl
   ·have h:=g 1;norm_num[UT,ue3,m] at h hr ⊢;linarith only[h,N,hr,rn,ar,hz]
   ·have h:=g (67/50);norm_num[UT,ue3,m] at h hr ⊢;linarith only[h,N,hr,rn,ar,hz]
   ·have h:=g 1;norm_num[UT,ue3,m] at h hr ⊢;linarith only[h,N,hr,rn,ar,hz]
  have W:A<=4:=hu.trans (by exact_mod_cast l)
  rcases(show e=13\/e=14\/e=15 by omega) with rfl|rfl|rfl
  ·have h:=g (3/2);norm_num[UT,ue3,m] at h hr ⊢;linarith only[h,W,ar,hz,hr,tu]
  ·have h:=g (1623/1000);norm_num[UT,ue3,m] at h hr ⊢;linarith only[h,W,ar,hz,hr,tu]
  ·have h:=g (89/50);norm_num[UT,ue3,m] at h hr ⊢;linarith only[h,W,ar,hz,hr,tu]
 rcases l with ⟨rfl,rfl⟩|l
 ·rcases(show e=13\/e=14\/e=15 by omega) with rfl|rfl|rfl
  ·have h:=g (221/100);norm_num[UT,ue3] at h hu hr ⊢;linarith only[h,hu,ar,hz,hr,tu]
  ·have h:=g (49/20);norm_num[UT,ue3] at h hu hr ⊢;linarith only[h,hu,ar,hz,hr,tu]
  ·have h:=g (139/50);norm_num[UT,ue3] at h hu hr ⊢;linarith only[h,hu,ar,hz,hr,tu]
 obtain⟨l,not2⟩:=l
 have h1:¬(D=1/\s):=by omega
 have h2:¬(D=2/\w=2):=by omega
 rw[if_neg h1,if_neg h2,if_neg (show D≠1 by omega)]
 have h:=g D
 have nn:(2:ℝ)<=D:=by exact_mod_cast l
 have S:(0:ℝ)<=D:=by positivity
 have u:=mul_le_mul_of_nonneg_left hr S
 have x:=mul_le_mul_of_nonneg_left tu S
 by_cases O:3<=D
 ·rw[if_pos O]
  have G:(3:ℝ)<=D:=by exact_mod_cast O
  rcases(show e=13\/e=14\/e=15 by omega) with rfl|rfl|rfl
  ·have du:=mul_le_mul_of_nonneg_left hz S
   rcases show D=3\/4<=D by omega with rfl|o
   ·norm_num[UT,ue3] at h u x du hr ⊢;linarith only[h,ar,hr,u,x,du,rn]
   have k:(4:ℝ)<=D:=by exact_mod_cast o
   norm_num[UT,ue3] at h ⊢;linarith only[h,ar,hr,u,x,k,rn]
  ·rcases show D=3\/4<=D by omega with rfl|o
   ·have a4:=sharp (.inl (z rfl));norm_num at a4
    have h':=g (357/100);norm_num[UT,ue3] at h' hr ⊢;linarith only[h',ar,hr,tu,hz,rn,a4]
   have k:(4:ℝ)<=D:=by exact_mod_cast o
   norm_num[UT,ue3] at h ⊢;linarith only[h,ar,hr,u,x,G,rn,k]
  ·norm_num[UT,ue3] at h ⊢;linarith only[h,ar,hr,u,x,G,rn]
 rw[if_neg O]
 have wa:D=2:=by omega
 subst D
 rcases(show e=13\/e=14\/e=15 by omega) with rfl|rfl|rfl
 ·norm_num[UT,ue3] at h hr u x ⊢;linarith only[h,ar,hr,u,x,nn,rn]
 ·have b':=g (2623/1000);norm_num[UT,ue3] at b' hr ⊢;linarith only[b',ar,hr,tu,rn,hz]
 ·norm_num[UT,ue3] at h hr u x ⊢;linarith only[h,ar,hr,u,x,nn,rn]
lemma mE6{a b c:L[X]}{x:L}(g:h=C a*X^4+C b*X^2+C c)
 (f:X^1∣b->¬X^3∣h.eval (C x)):
 ∃T:L[X],T.eval 0=x/\¬X^3∣h.eval T:=by
 by_cases d:X^3∣h.eval (C x)
 case neg=>exact⟨C x,eval_C,d⟩
 refine⟨C x+X,by simp,fun e=>f ?_ d⟩
 rw[dIe g] at e
 have q:(X:L[X])^3∣b*X^2:=by
  have j:(X:L[X])^3∣a*X^4:=dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3<=4)) _
  exact(dvd_add_right j).mp ((dvd_add_right d).mp e)
 rw[show (3:ℕ)=1+2 by decide,pow_add] at q
 exact(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
lemma hOy{x:L}{w d:ℕ}{z:ℝ}
  (v:Wall h B e P Q a)
  (m:h=C (X^d)*H)(E:H.map (evalRingHom 0)≠0)
  (c:bAL h B e P Q a)
  (l:∀i,(Q i).eval 0≠0)(o:0< d)(q:13<=e)(top:e<=15)
  (n:Prop)(j:KO H 4 P Q p w)(T:w=4\/w=2)(M:1<d->w=4->n)
  (r:bIo P Q p H x d)(U:z=UT e)
  (t:f.natDegree<=5)(y:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (k:Prop)(test:d=1->¬k->KO f 5 P Q p 4\/KO H 4 P Q p 3)(g:d=3->KO f 5 P Q p 4):
  umF h B e P Q a p 0<=aq5 e+ax5 e d k n:=by
 obtain⟨v',eq,_⟩:=v.reduce m
 have S:(13:ℝ)<=e:=by exact_mod_cast q
 have A:=u80 (e:=e) top
 have K:(13:ℝ)-(e:ℝ)<=aq5 e:=le_max_left _ _
 rcases r.eyc v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨I,⟨u⟩,s⟩
 ·have b:=cLx (D:=1) le_rfl o (.inl ⟨rfl,rfl,by omega⟩) v m E c l q top j u.some t y pay k test g
  norm_num[ax5] at b ⊢
  split_ifs at b ⊢<;>linarith only[b,A]
 ·have b:=cLx (D:=1) le_rfl o (.inl ⟨rfl,rfl,by omega⟩) v m E c l q top j u t y pay k test g
  norm_num[ax5] at b ⊢
  split_ifs at b ⊢<;>linarith only[b,A]
 ·have R:(2:ℝ)<=d:=by exact_mod_cast show 2<=d by omega
  subst z
  rcases T with rfl|rfl
  ·have J:3<=d\/d=2:=by omega
   obtain J|rfl:=J
   ·have b:=cLx (D:=d) le_rfl o (.inr ⟨rfl,.inr ⟨by omega,by omega⟩⟩) v m E c l q top j u t y pay k test g
    simp only[if_pos J,I,false_and,if_false] at b
    norm_num[ax5,o.ne',I,M (by omega) rfl]
    split_ifs at b ⊢<;>linarith only[b,A,R]
   have b:=cLx (D:=2) le_rfl o (.inr ⟨rfl,.inr ⟨by decide,by decide⟩⟩) v m E c l q top j u t y pay k test g
   norm_num[ax5,M (by omega) rfl] at b ⊢
   linarith only[b,A]
  by_cases N:d=2
  ·subst d
   have b:=cLx (D:=2) le_rfl o (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩) v m E c l q top j u t y pay k test g
   norm_num[ax5] at b ⊢
   split_ifs at b ⊢<;>linarith only[b,A]
  have G:3<=d:=by omega
  have b:=cLx (D:=d) le_rfl o (.inr ⟨rfl,.inr ⟨by omega,by omega⟩⟩) v m E c l q top j u t y pay k test g
  simp only[if_pos G,I,false_and,if_false] at b
  norm_num[ax5,o.ne',I,N] at b ⊢
  have O:(3:ℝ)<=d:=by exact_mod_cast G
  split_ifs at b ⊢<;>linarith only[b,A,O]
section
variable {h H B f:L[X][X]}{e:ℕ}{P Q:I->L[X]}{a p:I->ℕ}{x:L}
variable [Infinite L] [Nonempty I]
lemma hOd{b:ℕ}(v:Wall h B e P Q a)
  (l:h=C (X^1)*H)(N:H.map (evalRingHom 0)≠0)
  (k:bAL h B e P Q a)(q:∀i,(Q i).eval 0≠0)(lo:13<=e)(he:e<=15)
  (o:KO H 4 P Q p 2)(S:bzr P Q p b)
  (F:f.natDegree<=5)(fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  umF h B e P Q a p 0<=(13:ℝ)-(e:ℝ)-bY1 e:=by
 obtain⟨v',eq,rc⟩:=v.reduce l
 have E (i:I):0<ad6 a p 0 1 i:=by unfold ad6;omega
 have M (i:I):p i<=ad6 a p 0 1 i:=by unfold ad6 aoi;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have O:(∑i,(a i:ℝ))=∑i,((avW a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at O
 unfold umF
 simp only[O,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (UT e) n
 by_cases K:B.map (evalRingHom 0)≠0
 ·have s:aEi H B 4 e P Q (avW a 1) (fun i=>avW a 1 i+4):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain⟨A,deg,pay⟩:=k y
   refine⟨_,deg,by rw[add_sub_cancel_left,l];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun J=>False.elim ((not_lt.mpr v'.hd.ge) J),?_⟩
   ·simp[l]
   intro j g
   have w:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at g
    rw[div_mul_eq_mul_div,g,mul_div_cancel_left₀ _ (q i)]
   apply dvd_trans _ (pay j w)
   apply pow_dvd_pow
   have:=eq j
   dsimp only
   omega
  have t:=(cvB (p:=p) (c:=4) v l N k q (by decide) le_rfl).fO6
    (V:=4) (c:=0) E M o (fun _=>by simp) (fun _=>⟨K,s⟩)
    (ue3 e) (UT e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  rw[mul_add,show 6*(UT e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*UT e by rw[mul_assoc,d]]
  rw[mul_add,show 6*(UT e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((4:ℕ):ℝ)/3))=8*UT e by
    rw[<-mul_assoc,mul_assoc 6,d];norm_num;ring] at t
  set r:ℝ:=6*(UT e/(Fintype.card I:ℝ))*(∑i,(avW a 1 i:ℝ))+6*(UT e/(Fintype.card I:ℝ))*ue3 e*(∑i,(p i:ℝ))-
    ((resultant H B 4 e).rootMultiplicity 0:ℝ)-3*(UT e/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel P Q (ad6 a p 0 1) i j)
  have m:6*(UT e/(Fintype.card I:ℝ))*(∑i,(avW a 1 i:ℝ))+6*UT e+6*(UT e/(Fintype.card I:ℝ))*ue3 e*(∑i,(p i:ℝ))+
    29-3*(ue3 e+3)^2-(((resultant H B 4 e).rootMultiplicity 0:ℝ)+(e:ℝ))-3*(UT e/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel P Q (ad6 a p 0 1) i j)=
    r+6*UT e+29-3*(ue3 e+3)^2-(e:ℝ):=by dsimp only[r];ring
  have x:r+8*UT e-3*(ue3 e)^2+(((0:ℕ):ℝ)-6*ue3 e)*(((2:ℕ):ℝ)+((4:ℕ):ℝ)/3)<=((4:ℕ):ℝ)/3*(e:ℝ):=by
    dsimp only[r];linarith only[t]
  simp only[add_zero];rw[m];clear m t;clear_value r
  rcases(show e=13\/e=14\/e=15 by omega) with rfl|rfl|rfl<;>(norm_num[UT,ue3,bY1] at x ⊢;linarith only[x])
 have W:C X∣B:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,<-coe_evalRingHom,<-coeff_map,not_ne_iff.mp K,coeff_zero]
 obtain⟨B',be⟩:=W
 have rn:=v'.rn
 rw[be,resultant_C_mul_right] at rn
 have G:resultant H B' 4 e≠0:=by intro z;simp[z] at rn
 have rd:(resultant H B 4 e).rootMultiplicity 0=(resultant H B' 4 e).rootMultiplicity 0+4:=by
  rw[be,resultant_C_mul_right]
  simpa [mul_comm] using fuj G 4
 have bd:B'.natDegree<=e:=by
  have b:=v.bd
  rwa [be,natDegree_C_mul X_ne_zero] at b
 have st:aiO H B' 4 e P Q (avW a 1) (fun i=>avW a 1 i+3) (ad6 a p 0 1):=by
  refine⟨v'.hd.le,v'.hn,bd,G,Or.inl N,v'.qn,v'.pq,v'.fn,v'.eq,?_,?_⟩
  ·intro i
   unfold ad6 aoi
   have:=eq i
   omega
  intro i
  let y:=(P i).eval 0/(Q i).eval 0
  obtain⟨A,deg,pay⟩:=k y
  have L:B+h*A=C X*(B'+H*A):=by rw[be,l,pow_one];ring
  rw[L,natDegree_C_mul X_ne_zero] at deg
  refine⟨_,deg,by rw[add_sub_cancel_left];exact dvd_mul_right _ _,
   fun J=>False.elim ((not_lt.mpr v'.hd.ge) J),?_⟩
  intro j g
  have w:(P j).eval 0=y*(Q j).eval 0:=by
   unfold y
   rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at g
   rw[div_mul_eq_mul_div,g,mul_div_cancel_left₀ _ (q i)]
  have u:=pay j w
  rw[L,fqN,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at u
  apply dvd_trans _ u
  apply pow_dvd_pow
  have:=eq j
  dsimp only
  omega
 obtain⟨R,T,Ht,U,hu,hz,_,ha81,_,hr,_,_,paid⟩:=
   st.fxc (D:=1) (extra:=0) E M o (fun _=>rfl)
     F fp (fun i=>by simpa only[eq i] using pay i)
     S (ue3 e) (by unfold ue3;split_ifs<;>norm_num)
 have t:=paid (UT e/Fintype.card I) (if e=13 then 71/75 else 1)
 rw[rd,Nat.cast_add]
 rw[mul_add,show 6*(UT e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*UT e by rw[mul_assoc,d]]
 norm_num at hu hr
 set r:ℝ:=6*(UT e/(Fintype.card I:ℝ))*(∑i,(avW a 1 i:ℝ))+6*(UT e/(Fintype.card I:ℝ))*ue3 e*(∑i,(p i:ℝ))-
   ((resultant H B' 4 e).rootMultiplicity 0:ℝ)-3*(UT e/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel P Q (ad6 a p 0 1) i j)
 have m:6*(UT e/(Fintype.card I:ℝ))*(∑i,(avW a 1 i:ℝ))+6*UT e+6*(UT e/(Fintype.card I:ℝ))*ue3 e*(∑i,(p i:ℝ))+
   29-3*(ue3 e+3)^2-(((resultant H B' 4 e).rootMultiplicity 0:ℝ)+(4:ℕ)+(e:ℝ))-3*(UT e/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel P Q (ad6 a p 0 1) i j)=
   r+6*UT e+29-3*(ue3 e+3)^2-4-(e:ℝ):=by dsimp only[r];push_cast;ring
 simp only[add_zero];rw[m];change r<=_ at t;rw[d] at t;clear m;clear_value r
 rcases(show e=13\/e=14\/e=15 by omega) with rfl|rfl|rfl<;>(norm_num[UT,ue3,bY1] at t ⊢;linarith only[t,hu,hz,hr,ha81])
variable {w d:ℕ}{z:ℝ}
lemma l9x{x:L}
  (v:Wall h B e P Q a)
  (k:h=C (X^d)*H)(n:H.map (evalRingHom 0)≠0)
  (b:bAL h B e P Q a)
  (j:∀i,(Q i).eval 0≠0)(y:0< d)(m:13<=e)
  (g:KO H 4 P Q p w)(D:w+d=3)
  (l:bIo P Q p H x d)(t:z=UT e)(top:e<=15)
  (o:f.natDegree<=5)(q:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  umF h B e P Q a p 0<=aq5 e-bY1 e:=by
 obtain⟨v',eq,_⟩:=v.reduce k
 have r:(13:ℝ)<=e:=by exact_mod_cast m
 apply le_trans _ (sub_le_sub (show (13:ℝ)-(e:ℝ)<=aq5 e from le_max_left _ _) le_rfl)
 rcases l.eyc v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨A,⟨u⟩,s⟩
 ·obtain rfl:w=2:=by omega
  exact hOd v k n b j m top g u.some o q pay
 ·obtain rfl:w=2:=by omega
  exact hOd v k n b j m top g u o q pay
 ·refine(lWJ (c:=7) v k n b j y (by omega) g u _ (22/5) z t rfl
    (by unfold ue3;split_ifs<;>norm_num) (Or.inr fun i h=>by rw[s] at h;omega)).trans ?_
  rcases show d=2\/d=3 by omega with rfl|rfl<;>subst z
  all_goals first
   | rw[show w=1 by omega];interval_cases e<;>norm_num[UT,ue3,bY1]
   | rw[show w=0 by omega];interval_cases e<;>norm_num[UT,ue3,bY1]
