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
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I->L[X]} {a p k M:I->ℕ} {w V c:ℕ}
theorem uAux [Infinite L] {D b extra:ℕ} (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i<=M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+(3*D+extra))
  {f:L[X][X]} (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i+D)∣form f 5 (P i) (Q i)) (cl:Cluster P Q p b)
  (η:ℝ) (le:0<=6*η):
  ∃R T H U:ℝ,H<=w/\U<=1/\T<=(b:ℝ)+1/\H<=R/\U<=T/\3*R+3*(D:ℝ)*T<=15/\0<=R/\
   ((Trial f 5 P Q p 4\/(D=1/\Trial g d P Q p 3))->H+D*U<=4)/\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2+6*η*H-(3*(D:ℝ)+extra)*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨F⟩:=fac_any m (show f≠0 by intro z;apply fp;rw[z,Polynomial.map_zero]) fd
 have bf:(Point.paths m).basal (v.tag m pos) (fun i=>(a i:ℝ)+D) (F.points R rp):=by
  intro u
  refine ⟨F.points R rp,?_,le_rfl⟩
  rw[←F.noCost fd fp]
  intro i _
  have cap:(a i:ℝ)+D<=(M i:ℝ):=by
   have:=v.cap i
   rw[ks] at this
   exact_mod_cast (by omega:a i+D<=M i)
  apply F.lower (v.tag m pos i) (YOL (v.qn i)) _ rp cap (cap.trans (mr i))
  have r0:=YOD m (pay i)
  rw[form_map] at r0
  push_cast at r0
  exact r0
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (v.chargeVert m pos h rp mr)
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).uARc (v.tag m pos) bf
 have pu (i:I):(p i:ℝ)<=1:=by
  rcases trial with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split <;>norm_num
 have bd (s:I->ℝ) (sn:∀i,0<=s i):∑i,s i*p i<=∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i<=(w:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i<=(1:ℝ):=by
  rcases trial with q|⟨T,_,_,eq⟩
  ·simp[q]
  let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
    Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  apply le_trans _ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm,eq]
  apply mul_le_mul_of_nonneg_right _ (tn i)
  split
  case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
  rename_i e
  have one:(1:ℝ)<=(M i:ℝ):=by exact_mod_cast pos i
  rw[Nat.cast_one]
  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,one,?_⟩
  change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 1
  rw[←map_mul,←map_mul,←map_sub]
  have dvd:X^1∣T*Q i-1*P i:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
   exact sub_eq_zero.mpr e.symm
  simpa using YOD m dvd
 have cov:=trial.covered v.pq pm η
 rw[eq] at cov ⊢
 have two:∑i,t i<=(b:ℝ)+1:=by
  have gr:=cl.gram v.pq pos 0 (-1) t
  rw[eq] at gr
  have vt (i:I):(∑j,(Point.paths m).d (v.tag m pos i) (v.tag m pos j)*t j)=1:=tv i
  simp only[vt,mul_one,zero_mul,zero_add,mul_neg,Finset.sum_neg_distrib,Nat.cast_one] at gr
  linarith only[gr]
 let res:ℝ:=(resultant g B d e).rootMultiplicity 0
 have bill:(∑i,(3*(a i:ℝ)+3*D+0*p i)*l i)<=res-(extra:ℝ)*∑i,l i:=by
  rw[le_sub_iff_add_le,Finset.mul_sum,←Finset.sum_add_distrib]
  apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  unfold res
  linarith only[eq]
 have ect:(∑i,(3*(a i:ℝ)+3*D+0*p i)*t i)<=15:=by
  rw[Fintype.card_fin] at tc
  norm_num at tc
  convert mul_le_mul_of_nonneg_left tc (by norm_num:(0:ℝ)<=3) using 1
  ·rw[Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i _=>by ring)
  norm_num
 have a0:=ko2 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=3*(D:ℝ)) (c:=0)
  (fun _ _=>Point.sym _ _) lv tv bill ect le cov
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,lh,th,two,bd l ln,bd t tn,by simpa using a0.1,Finset.sum_nonneg (fun i _=>ln i),?_,?_⟩
 ·intro tt
  rcases tt with tf|⟨hd,tg⟩
  ·let y:=v.tag m pos
   let w:I->ℝ:=fun i=>l i+D*t i
   have ww (i:I):0<=w i:=add_nonneg (ln i) (mul_nonneg (by positivity) (tn i))
   have cash (i:I):a i+D<=M i:=by have:=v.cap i;rw[ks] at this;omega
   have wv (i:I):(Point.paths m).run y w (y i)=((a i+D:ℕ):ℝ):=by
    rw[Nat.cast_add,←lv i,←mul_one (D:ℝ),←tv i]
    simp only[Paths.run,w,y,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>by ring)
   have bound:=v.uAmm m pos rp mr fd pay tf cash ww wv
   simpa only[w,add_mul,Finset.sum_add_distrib,Nat.cast_ofNat,Finset.mul_sum,mul_assoc] using bound
  have b3:∑i,l i*p i<=(3:ℝ):=by
   simpa using tg.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
  rw[hd,Nat.cast_one];linarith only[th,b3]
 intro z l0
 change _-res-_<=_
 linarith only[a0.2 z l0]
end Inputs
variable {h H B f:L[X][X]} {e:ℕ} {P Q:I->L[X]} {a p:I->ℕ} {x:L}
variable [Infinite L] [Nonempty I]
private theorem a7 {b:ℕ} (eqe:e=14) (v:Wall h B e P Q a)
  (fac:h=C (X^2)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:YOM h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13<=e) (he:e<=15)
  (trial:Trial H 4 P Q p 2) (cl:Cluster P Q p b)
  (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  umF h B e P Q a p 0<=96/5:=by
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<YOq a p 0 1 i:=by unfold YOq;omega
 have pm (i:I):p i<=YOq a p 0 1 i:=by unfold YOq YOs;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a 2 i:ℝ)+(2:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (ueJ e) n
 by_cases bn:B.map (evalRingHom 0)≠0
 ·have a8:Seal H B 4 e P Q (shade a 2) (fun i=>shade a 2 i+7):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,pay⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
   intro j meet
   have act:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
    rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
   apply dvd_trans _ (pay j act)
   apply pow_dvd_pow
   have:=eq j
   dsimp only
   omega
  have zf:=(YOW (p:=p) (c:=7) v fac pr fixed unit (by decide) le_rfl).tangentPos
    (V:=7) (c:=0) pos pm trial (fun _=>by simp) (fun _=>⟨bn,a8⟩)
    (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at zf
  rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*2)=12*ueJ e by rw[←mul_assoc,mul_assoc 6,d];ring]
  rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((7:ℕ):ℝ)/3))=14*ueJ e by
    rw[←mul_assoc,mul_assoc 6,d];norm_num;ring] at zf
  subst e;norm_num[ueJ,ue3] at zf ⊢;linarith only[zf]
 have dv:C X∣B:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,not_ne_iff.mp bn,coeff_zero]
 obtain ⟨B',be⟩:=dv
 have rn:=v'.rn
 rw[be,resultant_C_mul_right] at rn
 have rn':resultant H B' 4 e≠0:=by intro z;simp[z] at rn
 have rd:(resultant H B 4 e).rootMultiplicity 0=(resultant H B' 4 e).rootMultiplicity 0+4:=by
  rw[be,resultant_C_mul_right]
  simpa [mul_comm] using YPf rn' 4
 have bd:B'.natDegree<=e:=by
  have b:=v.bd
  rwa [be,natDegree_C_mul X_ne_zero] at b
 have st:Inputs H B' 4 e P Q (shade a 2) (fun i=>shade a 2 i+6) (YOq a p 0 1):=by
  refine ⟨v'.hd.le,v'.hn,bd,rn',Or.inl pr,v'.qn,v'.pq,v'.fn,v'.eq,?_,?_⟩
  ·intro i
   unfold YOq YOs
   have:=eq i
   omega
  intro i
  let y:=(P i).eval 0/(Q i).eval 0
  obtain ⟨A,deg,pay⟩:=fixed y
  have ea:B+h*A=C X*(B'+C X*H*A):=by rw[be,fac,pow_two,map_mul];ring
  rw[ea,natDegree_C_mul X_ne_zero] at deg
  refine ⟨_,deg,by rw[add_sub_cancel_left];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
   fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
  intro j meet
  have act:(P j).eval 0=y*(Q j).eval 0:=by
   unfold y
   rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
   rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
  have u:=pay j act
  rw[ea,YPe,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at u
  apply dvd_trans _ u
  apply pow_dvd_pow
  have:=eq j
  dsimp only
  omega
 obtain ⟨R,T,Ht,U,hu,hz,_,ar,tu,hr,a9,_,paid⟩:=
   st.uAux (D:=2) (extra:=0) pos pm trial (fun _=>rfl)
     fd fp (fun i=>by simpa only [eq i] using pay i)
     cl (ue3 e) (by unfold ue3;split_ifs<;>norm_num)
 have zf:=paid (ueJ e/Fintype.card I) (49/20)
 rw[d] at zf
 rw[rd,Nat.cast_add]
 rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*2)=12*ueJ e by rw[←mul_assoc,mul_assoc 6,d];ring]
 norm_num at hu hr
 subst e;norm_num[ueJ,ue3] at zf ⊢;linarith only[zf,hu,hz,hr,ar,tu,a9]
theorem zlT {d w b D:ℕ} (hd:D<=d) (dp:0<d) (q:(D=1/\d=1/\w<=4)\/(D=d/\(d=2/\w=2\/2<=d/\(d=2->w≠2)))) (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:YOM h B e P Q a) (unit:∀i,(Q i).eval 0≠0)
  (lo:13<=e) (he:e<=15)
  (trial:Trial H 4 P Q p w) (cl:Cluster P Q p b)
  (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (peak:Prop) (test:d=1->¬peak->Trial f 5 P Q p 4\/Trial H 4 P Q p 3) (third:d=3->Trial f 5 P Q p 4):
  umF h B e P Q a p 0<=(if d=1/\peak then (if e=14 then 37 else 37) else (if e=13 then 19 else if e=14 then 96/5 else 27)*(d:ℝ))-
    (if 3<=d then (if e=13 then 19 else if e=14 then 96/5 else 27)/3*4 else if d=2/\w=2 then (if e=13 then 19 else if e=14 then 96/5 else 27) else 0):=by
 by_cases pair:d=2/\w=2/\e=14
 ·obtain ⟨rfl,rfl,rfl⟩:=pair
  have ht:=a7 rfl v fac pr fixed unit lo he trial cl fd fp pay
  norm_num;linarith only[ht]
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pos (i:I):0<YOq a p 0 1 i:=by unfold YOq;omega
 have pm (i:I):p i<=YOq a p 0 1 i:=by unfold YOq YOs;omega
 have zf:=(YOW (p:=p) (c:=3*D+1) v fac pr fixed unit dp (by omega)).uAux (D:=D) (extra:=1)
  pos pm trial (fun _=>rfl) fd fp (fun i=>dvd_trans (pow_dvd_pow _ (show shade a d i+D<=a i by have:=eq i;omega)) (pay i))
  cl (ue3 e) (by unfold ue3;split_ifs<;>norm_num)
 obtain ⟨R,T,A,U,hu,hz,_,ar,tu,hr,rn,sharp,paid⟩:=zf
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
 have dz:=div_mul_cancel₀ (ueJ e) n
 rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*d)=6*ueJ e*d by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 rcases q with ⟨rfl,rfl,l⟩|⟨rfl,l⟩
 ·by_cases big:peak
  case neg=>
   have b4:=sharp ((test rfl big).imp_right (fun tg=>⟨rfl,tg⟩))
   norm_num at b4
   have h:=paid (ueJ e/Fintype.card I) (if e=14 then 67/50 else 1)
   rw[dz] at h
   interval_cases e<;>norm_num[ueJ,ue3,big] at h hr ⊢<;>linarith only[h,b4,hr,rn,ar,hz]
  have h:=paid (ueJ e/Fintype.card I) (if e=13 then 3/2 else if e=14 then 1623/1000 else 89/50)
  rw[dz] at h
  have h4:A<=4:=hu.trans (by exact_mod_cast l)
  interval_cases e<;>norm_num[ueJ,ue3,big] at h hr ⊢<;>linarith only[h,h4,ar,hz,hr,tu]
 rcases l with ⟨rfl,rfl⟩|l
 ·have h:=paid (ueJ e/Fintype.card I) (if e=13 then 221/100 else if e=14 then 49/20 else 139/50)
  rw[dz] at h
  interval_cases e<;>norm_num[ueJ,ue3] at h hu hr ⊢<;>first|omega|linarith only[h,hu,ar,hz,hr,tu]
 obtain ⟨l,not2⟩:=l
 have h1:¬(D=1/\peak):=by omega
 have h2:¬(D=2/\w=2):=by omega
 rw[if_neg h1,if_neg h2]
 have h:=paid (ueJ e/Fintype.card I) D
 rw[dz] at h
 have nn:(2:ℝ)<=D:=by exact_mod_cast l
 have dn:(0:ℝ)<=D:=by positivity
 have dr:=mul_le_mul_of_nonneg_left hr dn
 have dt:=mul_le_mul_of_nonneg_left tu dn
 by_cases dl:3<=D
 ·rw[if_pos dl]
  by_cases edge:e=14/\D=3
  ·obtain ⟨rfl,rfl⟩:=edge
   have a4:=sharp (.inl (third rfl))
   norm_num at a4
   have h:=paid (ueJ 14/Fintype.card I) (357/100)
   rw[dz] at h
   norm_num[ueJ,ue3] at h hr ⊢
   linarith only[h,ar,hr,tu,hz,rn,a4]
  have a9:(3:ℝ)<=D:=by exact_mod_cast dl
  have a8:(if e=14 then (4:ℝ) else 3)<=D:=by split<;>exact_mod_cast (by omega)
  interval_cases e<;>norm_num[ueJ,ue3] at h ⊢<;> (first|linarith only[h,ar,hr,dr,dt,a9,rn] | (rw[if_pos rfl] at a8;linarith only[h,ar,hr,dr,dt,a9,rn,a8]))
 rw[if_neg dl]
 by_cases he:e=14
 ·have hl:D=2:=by omega
  subst D e
  have b:=paid (ueJ 14/Fintype.card I) (2623/1000)
  rw[dz] at b
  norm_num[ueJ,ue3] at b hr ⊢
  linarith only[b,ar,hr,tu,rn,hz]
 interval_cases e<;>norm_num[ueJ,ue3] at h ⊢<;> (first|contradiction|linarith only[h,ar,hr,dr,dt,nn,rn])
theorem K89 {a b c:L[X]} {x:L} (src:h=C a*X^4+C b*X^2+C c)
 (thin:X^1∣b->¬X^3∣h.eval (C x)):
 ∃T:L[X],T.eval 0=x/\¬X^3∣h.eval T:=by
 by_cases bad:X^3∣h.eval (C x)
 case neg=>exact ⟨C x,eval_C,bad⟩
 refine ⟨C x+X,by simp,fun dvd=>thin ?_ bad⟩
 rw[YP1 src] at dvd
 have q:(X:L[X])^3∣b*X^2:=by
  have h4:(X:L[X])^3∣a*X^4:=dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3<=4)) _
  exact (dvd_add_right h4).mp ((dvd_add_right bad).mp dvd)
 rw[show (3:ℕ)=1+2 by decide,pow_add] at q
 exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
theorem K88 {x:L} {w d:ℕ} {z:ℝ}
  (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:YOM h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (he:13<=e) (top:e<=15)
  (deep:Prop) (trial:Trial H 4 P Q p w) (wh:w=4\/w=2) (wd:1<d->w=4->deep)
  (paint:Paint P Q p H x d) (hz:z=ueJ e)
  (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (peak:Prop) (test:d=1->¬peak->Trial f 5 P Q p 4\/Trial H 4 P Q p 3) (third:d=3->Trial f 5 P Q p 4):
  umF h B e P Q a p 0<=knW e+knX e d peak deep:=by
 obtain ⟨v',eq,_⟩:=v.reduce fac
 have he':(13:ℝ)<=e:=by exact_mod_cast he
 have nn:=u80 (e:=e) top
 have lower:(13:ℝ)-(e:ℝ)<=knW e:=le_max_left _ _
 rcases paint.classes v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨ne,⟨u⟩,s⟩
 ·have fee:=zlT (D:=1) le_rfl lo (.inl ⟨rfl,rfl,by omega⟩) v fac pr fixed unit he top trial u.some fd fp pay peak test third
  norm_num[knX] at fee ⊢
  split_ifs at fee ⊢<;>linarith only[fee,nn]
 ·have fee:=zlT (D:=1) le_rfl lo (.inl ⟨rfl,rfl,by omega⟩) v fac pr fixed unit he top trial u fd fp pay peak test third
  norm_num[knX] at fee ⊢
  split_ifs at fee ⊢<;>linarith only[fee,nn]
 ·have dl:(2:ℝ)<=d:=by exact_mod_cast show 2<=d by omega
  subst z
  rcases wh with rfl|rfl
  ·have l3:3<=d\/d=2:=by omega
   obtain l3|rfl:=l3
   ·have fee:=zlT (D:=d) le_rfl lo (.inr ⟨rfl,.inr ⟨by omega,by omega⟩⟩) v fac pr fixed unit he top trial u fd fp pay peak test third
    simp only[if_pos l3,ne,false_and,if_false] at fee
    norm_num[knX,lo.ne',ne,wd (by omega) rfl]
    split_ifs at fee ⊢<;>linarith only[fee,nn,dl]
   have fee:=zlT (D:=2) le_rfl lo (.inr ⟨rfl,.inr ⟨by decide,by decide⟩⟩) v fac pr fixed unit he top trial u fd fp pay peak test third
   norm_num[knX,wd (by omega) rfl] at fee ⊢
   linarith only[fee,nn]
  by_cases d2:d=2
  ·subst d
   have fee:=zlT (D:=2) le_rfl lo (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩) v fac pr fixed unit he top trial u fd fp pay peak test third
   norm_num[knX] at fee ⊢
   split_ifs at fee ⊢<;>linarith only[fee,nn]
  have a8:3<=d:=by omega
  have fee:=zlT (D:=d) le_rfl lo (.inr ⟨rfl,.inr ⟨by omega,by omega⟩⟩) v fac pr fixed unit he top trial u fd fp pay peak test third
  simp only[if_pos a8,ne,false_and,if_false] at fee
  norm_num[knX,lo.ne',ne,d2] at fee ⊢
  have d3:(3:ℝ)<=d:=by exact_mod_cast a8
  split_ifs at fee ⊢<;>linarith only[fee,nn,d3]
section
variable {h H B f:L[X][X]} {e:ℕ} {P Q:I->L[X]} {a p:I->ℕ} {x:L}
variable [Infinite L] [Nonempty I]
theorem zlU {b:ℕ} (v:Wall h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:YOM h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13<=e) (he:e<=15)
  (trial:Trial H 4 P Q p 2) (cl:Cluster P Q p b)
  (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  umF h B e P Q a p 0<=(13:ℝ)-(e:ℝ):=by
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<YOq a p 0 1 i:=by unfold YOq;omega
 have pm (i:I):p i<=YOq a p 0 1 i:=by unfold YOq YOs;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (ueJ e) n
 by_cases bn:B.map (evalRingHom 0)≠0
 ·have a8:Seal H B 4 e P Q (shade a 1) (fun i=>shade a 1 i+4):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,pay⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
   intro j meet
   have act:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
    rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
   apply dvd_trans _ (pay j act)
   apply pow_dvd_pow
   have:=eq j
   dsimp only
   omega
  have zf:=(YOW (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).tangentPos
    (V:=4) (c:=0) pos pm trial (fun _=>by simp) (fun _=>⟨bn,a8⟩)
    (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at zf
  rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*ueJ e by rw[mul_assoc,d]]
  rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((4:ℕ):ℝ)/3))=8*ueJ e by
    rw[←mul_assoc,mul_assoc 6,d];norm_num;ring] at zf
  interval_cases e<;>norm_num[ueJ,ue3] at zf ⊢<;>linarith only[zf]
 have dv:C X∣B:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,not_ne_iff.mp bn,coeff_zero]
 obtain ⟨B',be⟩:=dv
 have rn:=v'.rn
 rw[be,resultant_C_mul_right] at rn
 have rn':resultant H B' 4 e≠0:=by intro z;simp[z] at rn
 have rd:(resultant H B 4 e).rootMultiplicity 0=(resultant H B' 4 e).rootMultiplicity 0+4:=by
  rw[be,resultant_C_mul_right]
  simpa [mul_comm] using YPf rn' 4
 have bd:B'.natDegree<=e:=by
  have b:=v.bd
  rwa [be,natDegree_C_mul X_ne_zero] at b
 have st:Inputs H B' 4 e P Q (shade a 1) (fun i=>shade a 1 i+3) (YOq a p 0 1):=by
  refine ⟨v'.hd.le,v'.hn,bd,rn',Or.inl pr,v'.qn,v'.pq,v'.fn,v'.eq,?_,?_⟩
  ·intro i
   unfold YOq YOs
   have:=eq i
   omega
  intro i
  let y:=(P i).eval 0/(Q i).eval 0
  obtain ⟨A,deg,pay⟩:=fixed y
  have ea:B+h*A=C X*(B'+H*A):=by rw[be,fac,pow_one];ring
  rw[ea,natDegree_C_mul X_ne_zero] at deg
  refine ⟨_,deg,by rw[add_sub_cancel_left];exact dvd_mul_right _ _,
   fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
  intro j meet
  have act:(P j).eval 0=y*(Q j).eval 0:=by
   unfold y
   rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
   rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
  have u:=pay j act
  rw[ea,YPe,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at u
  apply dvd_trans _ u
  apply pow_dvd_pow
  have:=eq j
  dsimp only
  omega
 obtain ⟨R,T,Ht,U,hu,hz,_,_,_,hr,_,_,paid⟩:=
   st.uAux (D:=1) (extra:=0) pos pm trial (fun _=>rfl)
     fd fp (fun i=>by simpa only [eq i] using pay i)
     cl (ue3 e) (by unfold ue3;split_ifs<;>norm_num)
 have zf:=paid (ueJ e/Fintype.card I) 1
 rw[rd,Nat.cast_add]
 rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*ueJ e by rw[mul_assoc,d]]
 norm_num at hu hr
 interval_cases e<;>norm_num[ueJ,ue3] at zf ⊢<;>linarith only[zf,hu,hz,hr]
variable {w d:ℕ} {z:ℝ}
theorem K8a {x:L}
  (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:YOM h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (he:13<=e)
  (trial:Trial H 4 P Q p w) (ww:w+d=3)
  (paint:Paint P Q p H x d) (hz:z=ueJ e) (top:e<=15)
  (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  umF h B e P Q a p 0<=knW e:=by
 obtain ⟨v',eq,_⟩:=v.reduce fac
 have he':(13:ℝ)<=e:=by exact_mod_cast he
 apply le_trans _ (show (13:ℝ)-(e:ℝ)<=knW e from le_max_left _ _)
 rcases paint.classes v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨ne,⟨u⟩,s⟩
 ·obtain rfl: w=2:=by omega
  exact zlU v fac pr fixed unit he top trial u.some fd fp pay
 ·obtain rfl: w=2:=by omega
  exact zlU v fac pr fixed unit he top trial u fd fp pay
 ·refine (ko4 (c:=7) v fac pr fixed unit lo (by omega) trial u _ (22/5) z hz rfl
    (by unfold ue3;split_ifs<;>norm_num) (Or.inr fun i h=>by rw[s] at h;omega)).trans ?_
  rcases show d=2\/d=3 by omega with rfl|rfl<;>subst z
  all_goals first
   | rw[show w=1 by omega];interval_cases e<;>norm_num[ueJ,ue3]
   | rw[show w=0 by omega];interval_cases e<;>norm_num[ueJ,ue3]
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
