import ProximityPrize.SubmissionBinaryLower.FlexFanInputs68
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
namespace AqX
variable {g B:L[X][X]} {d e:ℕ} {P Q:I->L[X]} {a p k M:I->ℕ} {w V c:ℕ}
theorem IEu [Infinite L] {D b extra:ℕ} (v:AqX g B d e P Q a k M) (pos:∀i,0<M i)
  (pm:∀i,p i<=M i) (AUK:ABt g d P Q p w)
  (ks:∀i,k i=a i+(3*D+extra))
  {f:L[X][X]} (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (KX:∀i,X^(a i+D)∣form f 5 (P i) (Q i)) (cl:DnF P Q p b)
  (η:ℝ) (le:0<=6*η):
  ∃R T H U:ℝ,H<=w/\U<=1/\T<=(b:ℝ)+1/\H<=R/\U<=T/\3*R+3*(D:ℝ)*T<=15/\0<=R/\
   ((ABt f 5 P Q p 4\/(D=1/\ABt g d P Q p 3))->H+D*U<=4)/\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2+6*η*H-(3*(D:ℝ)+extra)*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=C6U m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0<R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M=
   fun i j=>(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(AOX.AaP m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨F⟩:=Eq2 m (show f≠0 by intro z;apply fp;rw[z,Polynomial.map_zero]) fd
 have bf:(AOX.AaP m).D2n (v.tag m pos) (fun i=>(a i:ℝ)+D) (F.points R rp):=by
  intro u
  refine ⟨F.points R rp,?_,le_rfl⟩
  rw[<-F.FH6 fd fp]
  intro i _
  have Kw:(a i:ℝ)+D<=(M i:ℝ):=by
   have:=v.Kw i
   rw[ks] at this
   exact_mod_cast (by omega:a i+D<=M i)
  apply F.lower (v.tag m pos i) (Clk (v.qn i)) _ rp Kw (Kw.trans (mr i))
  have r0:=DnU m (KX i)
  rw[B1A] at r0
  push_cast at r0
  exact r0
 obtain ⟨l,ln,lv,lu,lc⟩:=(AOX.AaP m).DD0 (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.DPE m pos h r rp mr) (v.DPF m pos h rp mr)
 obtain ⟨t,tn,tv,tu,tc⟩:=(AOX.AaP m).HCn (v.tag m pos) bf
 have pu (i:I):(p i:ℝ)<=1:=by
  rcases AUK with q|⟨T,_,_,q⟩
  .simp[q]
  rw[q];split<;>norm_num
 have bd (s:I->ℝ) (sn:∀i,0<=s i):∑i,s i*p i<=∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i<=(w:ℝ):=by
  simpa using AUK.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i<=(1:ℝ):=by
  rcases AUK with q|⟨T,_,_,eq⟩
  .simp[q]
  let s:AOX m:=⟨⟨ι T,ι 1,Aeo.OJ m _,Aeo.OJ m _,
    Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  apply le_trans _ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm,eq]
  apply mul_le_mul_of_nonneg_right _ (tn i)
  split
  case isFalse=>simpa using (AOX.AaP m).nn s (v.tag m pos i)
  rename_i e
  have one:(1:ℝ)<=(M i:ℝ):=by exact_mod_cast pos i
  rw[Nat.cast_one]
  apply (AOX.spec _ _ _).mpr
  refine ⟨le_rfl,one,?_⟩
  change Aeo m (ι T*ι (Q i)-ι 1*ι (P i)) 1
  rw[<-map_mul,<-map_mul,<-map_sub]
  have dvd:X^1∣T*Q i-1*P i:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
   exact sub_eq_zero.mpr e.symm
  simpa using DnU m dvd
 have cov:=AUK.covered v.pq pm η
 rw[eq] at cov ⊢
 have two:∑i,t i<=(b:ℝ)+1:=by
  have gr:=cl.gram v.pq pos 0 (-1) t
  rw[eq] at gr
  have vt (i:I):(∑j,(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j)*t j)=1:=tv i
  simp only[vt,mul_one,zero_mul,zero_add,mul_neg,Finset.sum_neg_distrib,Nat.cast_one] at gr
  linarith only[gr]
 let res:ℝ:=(resultant g B d e).rootMultiplicity 0
 have AAO:(∑i,(3*(a i:ℝ)+3*D+0*p i)*l i)<=res-(extra:ℝ)*∑i,l i:=by
  rw[le_sub_iff_add_le,Finset.mul_sum,<-Finset.sum_add_distrib]
  apply le_trans _ (lc.trans _)
  .apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(AFp h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  unfold res
  linarith only[eq]
 have ect:(∑i,(3*(a i:ℝ)+3*D+0*p i)*t i)<=15:=by
  rw[Fintype.card_fin] at tc
  norm_num at tc
  convert mul_le_mul_of_nonneg_left tc (by norm_num:(0:ℝ)<=3) using 1
  .rw[Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i _=>by ring)
  norm_num
 have a0:=Js1 (D:=fun i j=>(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=3*(D:ℝ)) (c:=0)
  (fun _ _=>AOX.sym _ _) lv tv AAO ect le cov
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,lh,th,two,bd l ln,bd t tn,by simpa using a0.1,Finset.sum_nonneg (fun i _=>ln i),?_,?_⟩
 .intro tt
  rcases tt with tf|⟨hd,tg⟩
  .let y:=v.tag m pos
   let w:I->ℝ:=fun i=>l i+D*t i
   have ww (i:I):0<=w i:=add_nonneg (ln i) (mul_nonneg (by positivity) (tn i))
   have O7 (i:I):a i+D<=M i:=by have:=v.Kw i;rw[ks] at this;omega
   have wv (i:I):(AOX.AaP m).run y w (y i)=((a i+D:ℕ):ℝ):=by
    rw[Nat.cast_add,<-lv i,<-mul_one (D:ℝ),<-tv i]
    simp only[Cc5.run,w,y,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>by ring)
   have bound:=v.IEq m pos rp mr fd KX tf O7 ww wv
   simpa only[w,add_mul,Finset.sum_add_distrib,Nat.cast_ofNat,Finset.mul_sum,mul_assoc] using bound
  have b3:∑i,l i*p i<=(3:ℝ):=by
   simpa using tg.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
  rw[hd,Nat.cast_one];linarith only[th,b3]
 intro z l0
 change _-res-_<=_
 linarith only[a0.2 z l0]
end AqX
variable {h H B f:L[X][X]} {e:ℕ} {P Q:I->L[X]} {a p:I->ℕ} {x:L}
variable [Infinite L] [Nonempty I]
theorem F9r {d w b D:ℕ} (hd:D<=d) (dp:0<d) (q:(D=1/\d=1/\w<=4)\/(D=d/\(d=2/\w=2\/2<=d/\(d=2->w≠2)))) (v:Cjw h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:DoA h B e P Q a) (unit:∀i,(Q i).eval 0≠0)
  (lo:13<=e) (he:e<=15)
  (AUK:ABt H 4 P Q p w) (cl:DnF P Q p b)
  (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (KX:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (AY9:Prop) (test:d=1->¬AY9->ABt f 5 P Q p 4\/ABt H 4 P Q p 3) (AYb:d=3->ABt f 5 P Q p 4):
  umF h B e P Q a p 0<=(if d=1/\AY9 then (if e=14 then 182/5 else if e=13 then 36 else 37) else (if e=13 then 69/4 else if e=14 then (if d=1 then 468/25 else 387/20) else 27)*(d:ℝ))-
    (if 3<=d then (if e=13 then 69/4 else if e=14 then 16 else 27)/3*4 else if d=2/\w=2 then (if e=13 then 69/4 else if e=14 then 18 else 27) else 0):=by
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pos (i:I):0<AW3 a p 0 1 i:=by unfold AW3;omega
 have pm (i:I):p i<=AW3 a p 0 1 i:=by unfold AW3 AzB;omega
 have zf:=(FGt (p:=p) (c:=3*D+1) v fac pr fixed unit dp (by omega)).IEu (D:=D) (extra:=1)
  pos pm AUK (fun _=>rfl) fd fp (fun i=>dvd_trans (pow_dvd_pow _ (show BIo a d i+D<=a i by have:=eq i;omega)) (KX i))
  cl (ue3 e) (by unfold ue3;split_ifs<;>norm_num)
 obtain ⟨R,T,A,U,hu,hz,_,ar,tu,hr,rn,WW,RA⟩:=zf
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((BIo a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
 have dz:=div_mul_cancel₀ (ueJ e) n
 rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*d)=6*ueJ e*d by rw[<-mul_assoc,mul_assoc 6 _ _,dz]]
 rcases q with ⟨rfl,rfl,l⟩|⟨rfl,l⟩
 .by_cases Qm:AY9
  case neg=>
   have b4:=WW ((test rfl Qm).imp_right (fun tg=>⟨rfl,tg⟩))
   norm_num at b4
   have h:=RA (ueJ e/Fintype.card I) (if e=14 then 67/50 else 1)
   rw[dz] at h
   interval_cases e<;>norm_num[ueJ,ue3,Qm] at h hr ⊢<;>linarith only[h,b4,hr,rn,ar,hz]
  have h:=RA (ueJ e/Fintype.card I) (if e=13 then 3/2 else if e=14 then 1623/1000 else 89/50)
  rw[dz] at h
  have h4:A<=4:=hu.trans (by exact_mod_cast l)
  interval_cases e<;>norm_num[ueJ,ue3,Qm] at h hr ⊢<;>linarith only[h,h4,ar,hz,hr,tu]
 rcases l with ⟨rfl,rfl⟩|l
 .have h:=RA (ueJ e/Fintype.card I) (if e=13 then 221/100 else if e=14 then 49/20 else 139/50)
  rw[dz] at h
  interval_cases e<;>norm_num[ueJ,ue3] at h hu hr ⊢<;>linarith only[h,hu,ar,hz,hr,tu]
 obtain ⟨l,not2⟩:=l
 have h1:¬(D=1/\AY9):=by omega
 have h2:¬(D=2/\w=2):=by omega
 rw[if_neg h1,if_neg h2,if_neg (show D≠1 by omega)]
 have h:=RA (ueJ e/Fintype.card I) D
 rw[dz] at h
 have nn:(2:ℝ)<=D:=by exact_mod_cast l
 have dn:(0:ℝ)<=D:=by positivity
 have dr:=mul_le_mul_of_nonneg_left hr dn
 have dt:=mul_le_mul_of_nonneg_left tu dn
 by_cases dl:3<=D
 .rw[if_pos dl]
  by_cases he13:e=13
  .subst e
   have du:=mul_le_mul_of_nonneg_left hz dn
   rcases show D=3 \/4<=D by omega with rfl|ZU
   .have a4:=WW (.inl (AYb rfl))
    norm_num at a4
    norm_num[ueJ,ue3] at h dr dt du hr ⊢
    linarith only[h,ar,hr,dr,dt,du,rn,a4]
   have K4:(4:ℝ)<=D:=by exact_mod_cast ZU
   norm_num[ueJ,ue3] at h ⊢
   linarith only[h,ar,hr,dr,dt,K4,rn]
  by_cases A5B:e=14/\D=3
  .obtain ⟨rfl,rfl⟩:=A5B
   have a4:=WW (.inl (AYb rfl))
   norm_num at a4
   have h:=RA (ueJ 14/Fintype.card I) (357/100)
   rw[dz] at h
   norm_num[ueJ,ue3] at h hr ⊢
   linarith only[h,ar,hr,tu,hz,rn,a4]
  have K3:(3:ℝ)<=D:=by exact_mod_cast dl
  have K2:(if e=14 then (4:ℝ) else 3)<=D:=by split<;>exact_mod_cast (by omega)
  interval_cases e<;>norm_num[ueJ,ue3] at h ⊢<;>(first | contradiction | linarith only[h,ar,hr,dr,dt,K3,rn] | (rw[if_pos rfl] at K2;linarith only[h,ar,hr,dr,dt,K3,rn,K2]))
 rw[if_neg dl]
 by_cases he:e=14
 .have hl:D=2:=by omega
  subst D e
  have b:=RA (ueJ 14/Fintype.card I) (2623/1000)
  rw[dz] at b
  norm_num[ueJ,ue3] at b hr ⊢
  linarith only[b,ar,hr,tu,rn,hz]
 interval_cases e<;>norm_num[ueJ,ue3] at h ⊢<;>(first | contradiction | linarith only[h,ar,hr,dr,dt,nn,rn])
theorem Swo {a b c:L[X]} {x:L} (src:h=C a*X^4+C b*X^2+C c)
 (thin:X^1∣b->¬X^3∣h.eval (C x)):
 ∃T:L[X],T.eval 0=x/\¬X^3∣h.eval T:=by
 by_cases KG:X^3∣h.eval (C x)
 case neg=>exact ⟨C x,eval_C,KG⟩
 refine ⟨C x+X,by simp,fun dvd=>thin ?_ KG⟩
 rw[HbA src] at dvd
 have q:(X:L[X])^3∣b*X^2:=by
  have h4:(X:L[X])^3∣a*X^4:=dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3<=4)) _
  exact (dvd_add_right h4).mp ((dvd_add_right KG).mp dvd)
 rw[show (3:ℕ)=1+2 by decide,pow_add] at q
 exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
theorem M19 {x:L} {w d:ℕ} {z:ℝ}
  (v:Cjw h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:DoA h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0<d) (he:13<=e) (top:e<=15)
  (deep:Prop) (AUK:ABt H 4 P Q p w) (wh:w=4\/w=2) (wd:1<d->w=4->deep)
  (CXO:D2a P Q p H x d) (hz:z=ueJ e)
  (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (KX:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (AY9:Prop) (test:d=1->¬AY9->ABt f 5 P Q p 4\/ABt H 4 P Q p 3) (AYb:d=3->ABt f 5 P Q p 4):
  umF h B e P Q a p 0<=BF7 e+Ba8 e d AY9 deep:=by
 obtain ⟨v',eq,_⟩:=v.reduce fac
 have he':(13:ℝ)<=e:=by exact_mod_cast he
 have nn:=u80 (e:=e) top
 have lower:(13:ℝ)-(e:ℝ)<=BF7 e:=le_max_left _ _
 rcases CXO.Eqx v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨ne,⟨u⟩,s⟩
 .have MO:=F9r (D:=1) le_rfl lo (.inl ⟨rfl,rfl,by omega⟩) v fac pr fixed unit he top AUK u.some fd fp KX AY9 test AYb
  norm_num[Ba8] at MO ⊢
  split_ifs at MO ⊢<;>linarith only[MO,nn]
 .have MO:=F9r (D:=1) le_rfl lo (.inl ⟨rfl,rfl,by omega⟩) v fac pr fixed unit he top AUK u fd fp KX AY9 test AYb
  norm_num[Ba8] at MO ⊢
  split_ifs at MO ⊢<;>linarith only[MO,nn]
 .have dl:(2:ℝ)<=d:=by exact_mod_cast show 2<=d by omega
  subst z
  rcases wh with rfl|rfl
  .have l3:3<=d \/d=2:=by omega
   obtain l3|rfl:=l3
   .have MO:=F9r (D:=d) le_rfl lo (.inr ⟨rfl,.inr ⟨by omega,by omega⟩⟩) v fac pr fixed unit he top AUK u fd fp KX AY9 test AYb
    simp only[if_pos l3,ne,false_and,if_false] at MO
    norm_num[Ba8,lo.ne',ne,wd (by omega) rfl]
    split_ifs at MO ⊢<;>linarith only[MO,nn,dl]
   have MO:=F9r (D:=2) le_rfl lo (.inr ⟨rfl,.inr ⟨by decide,by decide⟩⟩) v fac pr fixed unit he top AUK u fd fp KX AY9 test AYb
   norm_num[Ba8,wd (by omega) rfl] at MO ⊢
   linarith only[MO,nn]
  by_cases d2:d=2
  .subst d
   have MO:=F9r (D:=2) le_rfl lo (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩) v fac pr fixed unit he top AUK u fd fp KX AY9 test AYb
   norm_num[Ba8] at MO ⊢
   split_ifs at MO ⊢<;>linarith only[MO,nn]
  have dl3:3<=d:=by omega
  have MO:=F9r (D:=d) le_rfl lo (.inr ⟨rfl,.inr ⟨by omega,by omega⟩⟩) v fac pr fixed unit he top AUK u fd fp KX AY9 test AYb
  simp only[if_pos dl3,ne,false_and,if_false] at MO
  norm_num[Ba8,lo.ne',ne,d2] at MO ⊢
  have d3:(3:ℝ)<=d:=by exact_mod_cast dl3
  split_ifs at MO ⊢<;>linarith only[MO,nn,d3]
section
variable {h H B f:L[X][X]} {e:ℕ} {P Q:I->L[X]} {a p:I->ℕ} {x:L}
variable [Infinite L] [Nonempty I]
theorem M1r {b:ℕ} (v:Cjw h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:DoA h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13<=e) (he:e<=15)
  (AUK:ABt H 4 P Q p 2) (cl:DnF P Q p b)
  (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (KX:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  umF h B e P Q a p 0<=(13:ℝ)-(e:ℝ):=by
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<AW3 a p 0 1 i:=by unfold AW3;omega
 have pm (i:I):p i<=AW3 a p 0 1 i:=by unfold AW3 AzB;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((BIo a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (ueJ e) n
 by_cases bn:B.map (evalRingHom 0)≠0
 .have D1s:BkL H B 4 e P Q (BIo a 1) (fun i=>BIo a 1 i+4):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,KX⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   .simp[fac]
   intro j meet
   have act:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
    rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
   apply dvd_trans _ (KX j act)
   apply pow_dvd_pow
   have:=eq j
   dsimp only
   omega
  have zf:=(FGt (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).LHu
    (V:=4) (c:=0) pos pm AUK (fun _=>by simp) (fun _=>⟨bn,D1s⟩)
    (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at zf
  rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*ueJ e by rw[mul_assoc,d]]
  rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((4:ℕ):ℝ)/3))=8*ueJ e by
    rw[<-mul_assoc,mul_assoc 6,d];norm_num;ring] at zf
  interval_cases e<;>norm_num[ueJ,ue3] at zf ⊢<;>linarith only[zf]
 have dv:C X∣B:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,<-coe_evalRingHom,<-coeff_map,not_ne_iff.mp bn,coeff_zero]
 obtain ⟨B',be⟩:=dv
 have rn:=v'.rn
 rw[be,resultant_C_mul_right] at rn
 have rn':resultant H B' 4 e≠0:=by intro z;simp[z] at rn
 have rd:(resultant H B 4 e).rootMultiplicity 0=(resultant H B' 4 e).rootMultiplicity 0+4:=by
  rw[be,resultant_C_mul_right]
  simpa [mul_comm] using Jp3 rn' 4
 have bd:B'.natDegree<=e:=by
  have b:=v.bd
  rwa [be,natDegree_C_mul X_ne_zero] at b
 have st:AqX H B' 4 e P Q (BIo a 1) (fun i=>BIo a 1 i+3) (AW3 a p 0 1):=by
  refine ⟨v'.hd.le,v'.hn,bd,rn',Or.inl pr,v'.qn,v'.pq,v'.fn,v'.eq,?_,?_⟩
  .intro i
   unfold AW3 AzB
   have:=eq i
   omega
  intro i
  let y:=(P i).eval 0/(Q i).eval 0
  obtain ⟨A,deg,KX⟩:=fixed y
  have ea:B+h*A=C X*(B'+H*A):=by rw[be,fac,pow_one];ring
  rw[ea,natDegree_C_mul X_ne_zero] at deg
  refine ⟨_,deg,by rw[add_sub_cancel_left];exact dvd_mul_right _ _,
   fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
  intro j meet
  have act:(P j).eval 0=y*(Q j).eval 0:=by
   unfold y
   rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
   rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
  have u:=KX j act
  rw[ea,Jmn,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at u
  apply dvd_trans _ u
  apply pow_dvd_pow
  have:=eq j
  dsimp only
  omega
 obtain ⟨R,T,Ht,U,hu,hz,_,_,_,hr,_,_,RA⟩:=
   st.IEu (D:=1) (extra:=0) pos pm AUK (fun _=>rfl)
     fd fp (fun i=>by simpa only [eq i] using KX i)
     cl (ue3 e) (by unfold ue3;split_ifs<;>norm_num)
 have zf:=RA (ueJ e/Fintype.card I) 1
 rw[rd,Nat.cast_add]
 rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*ueJ e by rw[mul_assoc,d]]
 norm_num at hu hr
 interval_cases e<;>norm_num[ueJ,ue3] at zf ⊢<;>linarith only[zf,hu,hz,hr]
variable {w d:ℕ} {z:ℝ}
theorem SVp {x:L}
  (v:Cjw h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:DoA h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0<d) (he:13<=e)
  (AUK:ABt H 4 P Q p w) (ww:w+d=3)
  (CXO:D2a P Q p H x d) (hz:z=ueJ e) (top:e<=15)
  (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (KX:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  umF h B e P Q a p 0<=BF7 e:=by
 obtain ⟨v',eq,_⟩:=v.reduce fac
 have he':(13:ℝ)<=e:=by exact_mod_cast he
 apply le_trans _ (show (13:ℝ)-(e:ℝ)<=BF7 e from le_max_left _ _)
 rcases CXO.Eqx v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨ne,⟨u⟩,s⟩
 .obtain rfl:w=2:=by omega
  exact M1r v fac pr fixed unit he top AUK u.some fd fp KX
 .obtain rfl:w=2:=by omega
  exact M1r v fac pr fixed unit he top AUK u fd fp KX
 .refine (SK2 (c:=7) v fac pr fixed unit lo (by omega) AUK u _ (22/5) z hz rfl
    (by unfold ue3;split_ifs<;>norm_num) (Or.inr fun i h=>by rw[s] at h;omega)).trans ?_
  rcases show d=2\/d=3 by omega with rfl|rfl<;>subst z
  all_goals first
   | rw[show w=1 by omega];interval_cases e<;>norm_num[ueJ,ue3]
   | rw[show w=0 by omega];interval_cases e<;>norm_num[ueJ,ue3]
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
